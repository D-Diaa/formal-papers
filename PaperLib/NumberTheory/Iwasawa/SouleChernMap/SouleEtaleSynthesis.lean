module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.CyclotomicHilbertNinety
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.EtaleChernIsomorphism
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.InverseLimitSymbol
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.TameBoundaryLocalization

/-!
# $S$-Integral $p$-Adic Étale Chern–Tate Symbols and Tate's Cyclotomic Hilbert-90 Torsion Synthesis

Under standard Lean axioms, this synthesis module unites the four `SouleChernMap` pillars
(`InverseLimitSymbol`, `TameBoundaryLocalization`, `CyclotomicHilbertNinety`, and
`EtaleChernIsomorphism`) to construct the $S$-integral mod-$p^n$ and $\mathbb{Z}_p$-linear
inverse-limit étale Chern–Tate maps $c_{2, 2, n}^{(S)}$ and $c_{2, 2}^{(S)}$, establish their
localization snake-sequence and pro-$p$ completion compatibilities, and prove Tate's cyclotomic
Hilbert-90 torsion symbol formulas, prime-cyclotomic transfer–restriction descent, and Bockstein
injectivity/torsion propagation across all prime powers $p^n$, following J. Tate (*Invent. Math.*
**36**, 1976, 257–274) and C. Soulé (*Invent. Math.* **55**, 1979, 251–295):

1. **$S$-integral $p$-adic étale Chern–Tate maps and localization compatibility**: composes the
   Dedekind-domain $S$-tame kernel `TameBoundaryLocalization.tameKernel R F S` with the mod-$p^n$
   Galois symbol `ProjectiveGaloisSymbol.galoisSymbol` and inverse-limit Tate symbol
   `InverseLimitSymbol.pAdicTateSymbolLinear` to define $c_{2, 2, n}^{(S)}$ and $c_{2, 2}^{(S)}$,
   identifies them with `ChernTwistDescent.modPowChernMap` and
   `EtaleChernIsomorphism.padicChernMap`,
   proves naturality in $S_1 \subseteq S_2$ and exactness against `relTameConnectingHom`, and
   characterizes the infinitely $p$-divisible kernel $p^\infty K_2^{\mathrm{tame}}(R, F, S)$.
2. **Tate's cyclotomic Hilbert-90 torsion symbols and Bockstein injectivity propagation**: shows
   that every root of unity defines an $S$-unit and an $S$-integral torsion symbol
   $\theta_\zeta^{(S)}$ satisfying Tate's cyclic Kummer coboundary formula, establishes
   prime-cyclotomic transfer–restriction isomorphisms on `CohomLevel` and `CohomInverseLimit`, and
   propagates level-$1$ injectivity and bijectivity of $c_{2, 2, 1}^{(S)}$ across all $p^n$,
   identifying reduced $p$-primary $K_2^{\mathrm{tame}}(R, F, S)$-torsion (and $K_2^{\mathrm{M}}(F)$
   torsion when bounded) with the inverse-limit and universal-coefficient torsion quotients.

## Main declarations

* `Iwasawa.SouleEtaleSynthesis.CohomLevel`,
  `Iwasawa.SouleEtaleSynthesis.cohomStepTransition`,
  `Iwasawa.SouleEtaleSynthesis.cohomInverseLimitEquivProjLim`,
  `Iwasawa.SouleEtaleSynthesis.quotSMulTopEquivModPowQuotient`,
  `Iwasawa.SouleEtaleSynthesis.sUnitTameSymbol`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernUnmod`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernLevel`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralPadicChernAddHom`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralPadicChern`.
* `Iwasawa.SouleEtaleSynthesis.cohomInverseLimitEquivProjLim_sIntegralPadicChern`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralPadicChern_eq_proPChernMap_comp`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernLevel_naturality`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralPadicChern_naturality`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernLevel_comp_relTameConnectingHom_eq_zero`,
  `Iwasawa.SouleEtaleSynthesis.exact_relTameConnectingHom_sIntegralChernLevel_of_injective`,
  `Iwasawa.SouleEtaleSynthesis.ker_sIntegralPadicChernAddHom_eq_pInfSubgroup_of_injective`.
* `Iwasawa.SouleEtaleSynthesis.sUnitOfPowEqOne`,
  `Iwasawa.SouleEtaleSynthesis.sUnitRootTorsionSymbol`,
  `Iwasawa.SouleEtaleSynthesis.sUnit_kummer_coboundary_eq_sUnitRootTorsionSymbol`,
  `Iwasawa.SouleEtaleSynthesis.cyclotomicCohomLevelTransferEquiv`,
  `Iwasawa.SouleEtaleSynthesis.cyclotomicCohomInverseLimitTransferEquiv`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernLevel_injective_of_bockstein_ladder`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralChernLevel_injective_of_pDivisible_univCoeff`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralReducedPPowerTorsionEquivCohomLim`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralTateDivisibleTorsionEquiv`,
  `Iwasawa.SouleEtaleSynthesis.sIntegralTateCotorsionEquiv`,
  `Iwasawa.SouleEtaleSynthesis.milnorReducedPPowerTorsionEquivCohomLim`.
-/

public section

open Function IsDedekindDomain MilnorKTheory Submodule
open PaperLib.NumberTheory.Iwasawa.ChernTwistDescent
  PaperLib.NumberTheory.Iwasawa.CyclotomicHilbertNinety
  PaperLib.NumberTheory.Iwasawa.EtaleChernIsomorphism
open PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
  PaperLib.NumberTheory.Iwasawa.SteinbergNormDescent
open PaperLib.NumberTheory.Iwasawa.TameBoundaryLocalization
open TauCeti TauCeti.ContCohomology
open scoped Cyclotomic Pointwise TensorProduct WithZero

namespace PaperLib.NumberTheory.Iwasawa.SouleEtaleSynthesis

attribute [local instance]
  PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol.locallyCompactSpace_absoluteGaloisGroup
  instAddCommGroupKummerTensorSquare
  instModuleZModKummerTensorSquare
  instTopologicalSpaceKummerTensorSquare
  discreteTopology_kummerTensorSquare
  instDistribMulActionKummerTensorSquare
  smulCommClass_zmod_galois_kummerTensorSquare
  continuousSMul_kummerTensorSquare
  instModuleZModCohomKummerTensorSquare
  instModulePadicIntCohomInverseLimit
  projLimPadicSMul
  projLimPadicModule
  modPowZModModule

/-! ### 1. The $S$-Integral $p$-Adic Étale Chern–Tate Symbol and Localization Compatibility -/

section SIntegralChernConstruction

/-- Level-$n$ continuous Galois cohomology group
$H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
abbrev CohomLevel (F : Type*) [Field F] (p n : ℕ) : Type _ :=
  H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ n))

/-- Single-step transition homomorphism
$r_{p^{n+1}, p^n} : H^2_{\mathrm{cont}}(G_F, \mu_{p^{n+1}}^{\otimes 2}) \to_+
H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def cohomStepTransition (F : Type*) [Field F] (p n : ℕ) :
    CohomLevel F p (n + 1) →+ CohomLevel F p n :=
  cohomTransition F (pow_dvd_pow p n.le_succ)

/-- Canonical $\mathbb{Z}_p$-linear equivalence identifying `CohomInverseLimit F p` with
`ChernTwistDescent.ProjLim (CohomLevel F p) (cohomStepTransition F p)`. -/
@[expose]
noncomputable def cohomInverseLimitEquivProjLim (F : Type*) [Field F] (p : ℕ) [hp : Fact p.Prime] :
    CohomInverseLimit F p ≃ₗ[ℤ_[p]] ProjLim (CohomLevel F p) (cohomStepTransition F p) where
  toFun c := ⟨c.1, fun n ↦ c.2 n.le_succ⟩
  invFun w := ⟨w.1, fun {m n} hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [cohomTransition_id F (pow_ne_zero m hp.out.ne_zero), AddMonoidHom.id_apply]
    | succ k hmk ih =>
      have hcomp := cohomTransition_comp F (pow_ne_zero m hp.out.ne_zero)
        (pow_dvd_pow p hmk) (pow_dvd_pow p k.le_succ)
      have happ := DFunLike.congr_fun hcomp (w.1 (k + 1))
      rw [AddMonoidHom.comp_apply] at happ
      exact happ.symm.trans ((congrArg (cohomTransition F (pow_dvd_pow p hmk)) (w.2 k)).trans ih)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem val_cohomInverseLimitEquivProjLim_apply (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (c : CohomInverseLimit F p) (n : ℕ) :
    (cohomInverseLimitEquivProjLim F p c).1 n = cohomInverseLimitProj F p n c :=
  rfl

/-- Canonical additive equivalence identifying `QuotSMulTop (p ^ n : ℤ) K` with
`ChernTwistDescent.ModPowQuotient p K n`. -/
@[expose]
noncomputable def quotSMulTopEquivModPowQuotient (p : ℕ) (K : Type*) [AddCommGroup K] (n : ℕ) :
    QuotSMulTop (p ^ n : ℤ) K ≃+ ModPowQuotient p K n where
  toFun := Submodule.liftQ ((p ^ n : ℤ) • (⊤ : Submodule ℤ K))
    (modPowMk p K n).toIntLinearMap fun x hx ↦ by
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, modPowMk_eq_zero_iff]
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨y, (natCast_zsmul y (p ^ n)).symm⟩
  invFun := QuotientAddGroup.lift (pPowSubgroup p K n)
    ((p ^ n : ℤ) • (⊤ : Submodule ℤ K)).mkQ.toAddMonoidHom fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      change (Submodule.Quotient.mk ((p ^ n) • y) : QuotSMulTop (p ^ n : ℤ) K) = 0
      rw [Submodule.Quotient.mk_eq_zero, ← natCast_zsmul, Nat.cast_pow]
      exact Submodule.smul_mem_pointwise_smul y (p ^ n : ℤ) ⊤ trivial
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := modPowMk_surjective p K n q
    rfl
  map_add' := map_add _

@[simp]
theorem quotSMulTopEquivModPowQuotient_mk (p : ℕ) (K : Type*) [AddCommGroup K] (n : ℕ) (x : K) :
    quotSMulTopEquivModPowQuotient p K n (Submodule.Quotient.mk x) = modPowMk p K n x :=
  rfl

@[simp]
theorem quotSMulTopEquivModPowQuotient_symm_mk (p : ℕ) (K : Type*) [AddCommGroup K] (n : ℕ)
    (x : K) :
    (quotSMulTopEquivModPowQuotient p K n).symm (modPowMk p K n x) = Submodule.Quotient.mk x :=
  rfl

section DedekindContext

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- The $S$-integral tame symbol $\{u, w\}_S \in K_2^{\mathrm{tame}}(R, F, S)$ attached to a pair
of $S$-units $u, w \in \mathcal{O}_{F, S}^\times$. -/
@[expose]
noncomputable def sUnitTameSymbol (S : Set (HeightOneSpectrum R)) (u w : S.unit F) :
    tameKernel R F S :=
  ⟨symbol₂ (u : Fˣ) (w : Fˣ), symbol₂_sUnit_mem_tameKernel R F S u w⟩

@[simp]
theorem coe_sUnitTameSymbol (S : Set (HeightOneSpectrum R)) (u w : S.unit F) :
    (sUnitTameSymbol R F S u w : MilnorKGroup F 2) = symbol₂ (u : Fˣ) (w : Fˣ) :=
  rfl

/-- **Unmodded level-$n$ $S$-integral Chern–Tate homomorphism**
$c_{2, 2, n}^{(S), \mathrm{unmod}} : K_2^{\mathrm{tame}}(R, F, S) \to_+
H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ for $(p : F) \in F^\times$. -/
@[expose]
noncomputable def sIntegralChernUnmod (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F))
    (n : ℕ) : tameKernel R F S →+ CohomLevel F p n :=
  (galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n)).comp
    (tameKernel R F S).subtype.toAddMonoidHom

@[simp]
theorem sIntegralChernUnmod_apply (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F))
    (n : ℕ) (z : tameKernel R F S) :
    sIntegralChernUnmod R F S p hp n z =
      galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) z.1 :=
  rfl

/-- Step-level compatibility $r_{p^{n+1}, p^n} \circ c_{2, 2, n+1}^{(S), \mathrm{unmod}} =
c_{2, 2, n}^{(S), \mathrm{unmod}}$. -/
theorem cohomStepTransition_comp_sIntegralChernUnmod (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) (n : ℕ) :
    (cohomStepTransition F p n).comp (sIntegralChernUnmod R F S p hp (n + 1)) =
      sIntegralChernUnmod R F S p hp n := by
  ext z
  exact cohomTransition_step_galoisSymbolUnmod F hp n z.1

/-- **Level-$n$ mod-$p^n$ $S$-integral étale Chern–Tate homomorphism**
$c_{2, 2, n}^{(S)} : K_2^{\mathrm{tame}}(R, F, S) / p^n \to_+
H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def sIntegralChernLevel (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F))
    (n : ℕ) : QuotSMulTop (p ^ n : ℤ) (tameKernel R F S) →+ CohomLevel F p n :=
  (galoisSymbol F (p ^ n) (by simpa using hp.pow n)).comp
    (QuotSMulTop.map (p ^ n : ℤ) (tameKernel R F S).subtype).toAddMonoidHom

@[simp]
theorem sIntegralChernLevel_mk (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F))
    (n : ℕ) (z : tameKernel R F S) :
    sIntegralChernLevel R F S p hp n (Submodule.Quotient.mk z) =
      galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) z.1 :=
  rfl

/-- Evaluation of $c_{2, 2, n}^{(S)}$ on the mod-$p^n$ class of an $S$-unit symbol $\{u, w\}_S$
recovers the Kummer cup product $\kappa_{p^n}(u) \smile \kappa_{p^n}(w)$. -/
theorem sIntegralChernLevel_sUnitTameSymbol (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) (n : ℕ) (u w : S.unit F) :
    sIntegralChernLevel R F S p hp n (Submodule.Quotient.mk (sUnitTameSymbol R F S u w)) =
      kummerCupSymbol F (p ^ n) (by simpa using hp.pow n) (u : Fˣ) (w : Fˣ) := by
  rw [sIntegralChernLevel_mk, coe_sUnitTameSymbol, galoisSymbolUnmod_symbol₂]

/-- Identification of `sIntegralChernLevel` with `ChernTwistDescent.modPowChernMap` along
`quotSMulTopEquivModPowQuotient`. -/
theorem sIntegralChernLevel_eq_modPowChernMap (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) (n : ℕ) (q : QuotSMulTop (p ^ n : ℤ) (tameKernel R F S)) :
    sIntegralChernLevel R F S p hp n q =
      modPowChernMap p (sIntegralChernUnmod R F S p hp) n
        (quotSMulTopEquivModPowQuotient p (tameKernel R F S) n q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [sIntegralChernLevel_mk, quotSMulTopEquivModPowQuotient_mk, modPowChernMap_mk,
    sIntegralChernUnmod_apply]

/-- Underlying additive $S$-integral inverse-limit Chern–Tate homomorphism
$c_{2, 2}^{(S), \mathbb{Z}} : K_2^{\mathrm{tame}}(R, F, S) \to_+
\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def sIntegralPadicChernAddHom (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) : tameKernel R F S →+ CohomInverseLimit F p :=
  (pAdicTateSymbol F p hp).comp (tameKernel R F S).subtype.toAddMonoidHom

@[simp]
theorem sIntegralPadicChernAddHom_apply (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) (z : tameKernel R F S) :
    sIntegralPadicChernAddHom R F S p hp z = pAdicTateSymbol F p hp z.1 :=
  rfl

/-- **The $\mathbb{Z}_p$-linear $S$-integral $p$-adic étale Chern–Tate map** (Soulé 1979, §III.1;
Tate 1976, §6)
$c_{2, 2}^{(S)} : \mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(R, F, S) \to_{\mathbb{Z}_p}
\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ for a prime $p$ invertible in $F$.
-/
@[expose]
noncomputable def sIntegralPadicChern (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : F)) :
    ℤ_[p] ⊗[ℤ] tameKernel R F S →ₗ[ℤ_[p]] CohomInverseLimit F p :=
  (pAdicTateSymbolLinear F p hp).comp
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
      (tameKernel R F S).subtype)

@[simp]
theorem sIntegralPadicChern_tmul (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : F)) (α : ℤ_[p]) (z : tameKernel R F S) :
    sIntegralPadicChern R F S p hp (α ⊗ₜ[ℤ] z) = α • pAdicTateSymbol F p hp z.1 := by
  change pAdicTateSymbolLinear F p hp (α ⊗ₜ[ℤ] z.1) = α • pAdicTateSymbol F p hp z.1
  rw [pAdicTateSymbolLinear_tmul]

theorem sIntegralPadicChern_one_tmul (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : F)) (z : tameKernel R F S) :
    sIntegralPadicChern R F S p hp ((1 : ℤ_[p]) ⊗ₜ[ℤ] z) =
      sIntegralPadicChernAddHom R F S p hp z := by
  rw [sIntegralPadicChern_tmul, one_smul, sIntegralPadicChernAddHom_apply]

/-- Level-$n$ projection of $c_{2, 2}^{(S)}(1 \otimes z)$ recovers $c_{2, 2, n}^{(S)}(\bar{z})$. -/
theorem cohomInverseLimitProj_sIntegralPadicChern_one_tmul (S : Set (HeightOneSpectrum R)) (p : ℕ)
    [Fact p.Prime] (hp : IsUnit (p : F)) (n : ℕ) (z : tameKernel R F S) :
    cohomInverseLimitProj F p n (sIntegralPadicChern R F S p hp ((1 : ℤ_[p]) ⊗ₜ[ℤ] z)) =
      sIntegralChernLevel R F S p hp n (Submodule.Quotient.mk z) := by
  rw [sIntegralPadicChern_one_tmul, sIntegralPadicChernAddHom_apply,
    cohomInverseLimitProj_pAdicTateSymbol, sIntegralChernLevel_mk]

/-- Uniqueness of `sIntegralPadicChern R F S p hp`: it is the unique $\mathbb{Z}_p$-linear map
agreeing with `sIntegralPadicChernAddHom R F S p hp` on $1 \otimes z$. -/
theorem sIntegralPadicChern_unique (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : F)) {Ψ : ℤ_[p] ⊗[ℤ] tameKernel R F S →ₗ[ℤ_[p]] CohomInverseLimit F p}
    (hΨ : ∀ z : tameKernel R F S, Ψ ((1 : ℤ_[p]) ⊗ₜ[ℤ] z) =
      sIntegralPadicChernAddHom R F S p hp z) :
    Ψ = sIntegralPadicChern R F S p hp := by
  refine LinearMap.ext fun t ↦ ?_
  refine TensorProduct.inductionOn
    (motive := fun t ↦ Ψ t = sIntegralPadicChern R F S p hp t) t
    (fun α z ↦ ?_) fun u v hu hv ↦ by
      rw [map_add, map_add, hu, hv]
  have h1 : α ⊗ₜ[ℤ] z = α • ((1 : ℤ_[p]) ⊗ₜ[ℤ] z) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, hΨ, sIntegralPadicChern_one_tmul]

/-- **Compatibility with `EtaleChernIsomorphism.padicChernMap`**: under
`cohomInverseLimitEquivProjLim F p`, `sIntegralPadicChern R F S p hp` coincides identically with
`padicChernMap p (sIntegralChernUnmod R F S p hp)`. -/
theorem cohomInverseLimitEquivProjLim_sIntegralPadicChern (S : Set (HeightOneSpectrum R)) (p : ℕ)
    [Fact p.Prime] (hp : IsUnit (p : F)) :
    (cohomInverseLimitEquivProjLim F p).toLinearMap.comp (sIntegralPadicChern R F S p hp) =
      padicChernMap p (sIntegralChernUnmod R F S p hp)
        (cohomStepTransition_comp_sIntegralChernUnmod R F S p hp) := by
  refine LinearMap.restrictScalars_injective ℤ (TensorProduct.ext' fun α z ↦ ?_)
  refine ProjLim.ext fun n ↦ ?_
  rw [LinearMap.restrictScalars_apply, LinearMap.comp_apply, sIntegralPadicChern_tmul,
    LinearEquiv.coe_toLinearMap, val_cohomInverseLimitEquivProjLim_apply,
    cohomInverseLimitProj_smul_padicInt, cohomInverseLimitProj_pAdicTateSymbol,
    LinearMap.restrictScalars_apply, val_padicChernMap_tmul, sIntegralChernUnmod_apply]

/-- **Pro-$p$ completion factorization of $c_{2, 2}^{(S)}$**: `sIntegralPadicChern` factors through
`tensorToProPCompletion p (tameKernel R F S)` and `proPChernMap`. -/
theorem sIntegralPadicChern_eq_proPChernMap_comp (S : Set (HeightOneSpectrum R)) (p : ℕ)
    [Fact p.Prime] (hp : IsUnit (p : F)) :
    sIntegralPadicChern R F S p hp =
      (cohomInverseLimitEquivProjLim F p).symm.toLinearMap.comp
        ((proPChernMap p (sIntegralChernUnmod R F S p hp)
            (cohomStepTransition_comp_sIntegralChernUnmod R F S p hp)).comp
          (tensorToProPCompletion p (tameKernel R F S))) := by
  have h1 := cohomInverseLimitEquivProjLim_sIntegralPadicChern R F S p hp
  rw [padicChernMap_eq_proPChernMap_comp] at h1
  refine LinearMap.ext fun t ↦ (cohomInverseLimitEquivProjLim F p).injective ?_
  have ht := DFunLike.congr_fun h1 t
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] using ht

/-- **Naturality of $c_{2, 2, n}^{(S)}$ in the ramification locus $S_1 \subseteq S_2$**. -/
theorem sIntegralChernLevel_naturality {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂)
    (p : ℕ) (hp : IsUnit (p : F)) (n : ℕ) (q : QuotSMulTop (p ^ n : ℤ) (tameKernel R F S₁)) :
    sIntegralChernLevel R F S₂ p hp n
        (QuotSMulTop.map (p ^ n : ℤ) (tameKernelInclusion R F hS) q) =
      sIntegralChernLevel R F S₁ p hp n q := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [QuotSMulTop.map_apply_mk, sIntegralChernLevel_mk, coe_tameKernelInclusion,
    sIntegralChernLevel_mk]

/-- **Naturality of the $\mathbb{Z}_p$-linear Chern map $c_{2, 2}^{(S)}$ in $S_1 \subseteq S_2$**.
-/
theorem sIntegralPadicChern_naturality {S₁ S₂ : Set (HeightOneSpectrum R)} (hS : S₁ ≤ S₂)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) :
    (sIntegralPadicChern R F S₂ p hp).comp
        (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
          (tameKernelInclusion R F hS)) =
      sIntegralPadicChern R F S₁ p hp := by
  refine sIntegralPadicChern_unique R F S₁ p hp fun z ↦ ?_
  change sIntegralPadicChern R F S₂ p hp ((1 : ℤ_[p]) ⊗ₜ[ℤ] tameKernelInclusion R F hS z) = _
  rw [sIntegralPadicChern_one_tmul, sIntegralPadicChernAddHom_apply, coe_tameKernelInclusion,
    sIntegralPadicChernAddHom_apply]

/-- **Snake-sequence annihilation**: for disjoint $S, T \subseteq \Sigma(R)$ with surjective
relative boundary $\partial_T$, $c_{2, 2, n}^{(S)}$ vanishes identically along the mod-$p^n$ snake
connecting homomorphism `relTameConnectingHom`. -/
theorem sIntegralChernLevel_comp_relTameConnectingHom_eq_zero
    {S T : Set (HeightOneSpectrum R)} (hST : Disjoint S T)
    (hsurj : Surjective (relTameBoundary R F S T)) (p : ℕ) (hp : IsUnit (p : F)) (n : ℕ) :
    (sIntegralChernLevel R F S p hp n).comp
        (relTameConnectingHom R F hST hsurj p n).toAddMonoidHom = 0 := by
  ext y
  change sIntegralChernLevel R F S p hp n (relTameConnectingHom R F hST hsurj p n y) = 0
  rw [← sIntegralChernLevel_naturality R F (Set.subset_union_left (s := S) (t := T)) p hp n]
  have h0 : QuotSMulTop.map (p ^ n : ℤ)
      (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T)))
      (relTameConnectingHom R F hST hsurj p n y) = 0 :=
    (exact_tameLocalization_snake_δ_quot R F hST hsurj p n _).mpr ⟨y, rfl⟩
  rw [h0, map_zero]

/-- **Localization kernel identification**: when $c_{2, 2, n}^{(S \cup T)}$ is injective on the
enlarged tame kernel, $\ker(c_{2, 2, n}^{(S)})$ equals $\mathrm{im}(\delta_{S, T, p^n})$, giving an
exact sequence $(\prod_{v \in T} k(v)^\times)[p^n] \xrightarrow{\delta} K_2^{\mathrm{tame}}(S)/p^n
\xrightarrow{c_{2, 2, n}^{(S)}} H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
theorem exact_relTameConnectingHom_sIntegralChernLevel_of_injective
    {S T : Set (HeightOneSpectrum R)} (hST : Disjoint S T)
    (hsurj : Surjective (relTameBoundary R F S T)) (p : ℕ) (hp : IsUnit (p : F)) (n : ℕ)
    (hinj : Injective (sIntegralChernLevel R F (S ∪ T) p hp n)) :
    Exact (relTameConnectingHom R F hST hsurj p n).toAddMonoidHom
      (sIntegralChernLevel R F S p hp n) ∧
    Exact
      (QuotSMulTop.map (p ^ n : ℤ)
        (tameKernelInclusion R F (Set.subset_union_left (s := S) (t := T))))
      (QuotSMulTop.map (p ^ n : ℤ) (relTameBoundary R F S T)) := by
  refine ⟨fun q ↦ ⟨fun hq ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩,
    exact_tameLocalization_snake_quot R F hST hsurj p n⟩
  · rw [← sIntegralChernLevel_naturality R F
      (Set.subset_union_left (s := S) (t := T)) p hp n] at hq
    have hmap0 := (injective_iff_map_eq_zero _).mp hinj _ hq
    exact (exact_tameLocalization_snake_δ_quot R F hST hsurj p n q).mp hmap0
  · rw [← hy]
    exact DFunLike.congr_fun
      (sIntegralChernLevel_comp_relTameConnectingHom_eq_zero R F hST hsurj p hp n) y

/-- **Divisible subgroup inclusion**: $p^\infty K_2^{\mathrm{tame}}(R, F, S) \subseteq
\ker(c_{2, 2}^{(S), \mathbb{Z}})$. -/
theorem pInfSubgroup_le_ker_sIntegralPadicChernAddHom (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) :
    (pInfSubgroup p (tameKernel R F S)).toAddSubgroup ≤
      (sIntegralPadicChernAddHom R F S p hp).ker := by
  intro z hz
  rw [AddMonoidHom.mem_ker, sIntegralPadicChernAddHom_apply]
  refine (pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol F p hp) ?_
  rw [mem_pPrimaryDivisibleSubgroup_iff]
  intro n _
  have hmem := mem_pInfSubgroup_iff.mp hz n
  obtain ⟨w, -, hw⟩ := hmem
  refine ⟨w.1, ?_⟩
  have hw' : (p ^ n : ℤ) • w = z := hw
  have hval := congrArg (Subtype.val : tameKernel R F S → MilnorKGroup F 2) hw'
  rw [SetLike.val_smul, ← Nat.cast_pow, natCast_zsmul] at hval
  exact hval

/-- **Intrinsic divisible kernel equality**: if every level-$n$ $S$-integral Chern–Tate map
$c_{2, 2, n}^{(S)}$ ($n \ge 1$) is injective, then
$\ker(c_{2, 2}^{(S), \mathbb{Z}}) = p^\infty K_2^{\mathrm{tame}}(R, F, S)$. -/
theorem ker_sIntegralPadicChernAddHom_eq_pInfSubgroup_of_injective (S : Set (HeightOneSpectrum R))
    (p : ℕ) (hp : IsUnit (p : F))
    (hinj : ∀ n : ℕ, 1 ≤ n → Injective (sIntegralChernLevel R F S p hp n)) :
    (sIntegralPadicChernAddHom R F S p hp).ker =
      (pInfSubgroup p (tameKernel R F S)).toAddSubgroup := by
  refine le_antisymm (fun z hz ↦ ?_) (pInfSubgroup_le_ker_sIntegralPadicChernAddHom R F S p hp)
  change z ∈ pInfSubgroup p (tameKernel R F S)
  rw [mem_pInfSubgroup_iff]
  intro n
  cases n with
  | zero =>
    rw [pow_zero, one_smul]
    exact Submodule.mem_top
  | succ k =>
    have hproj := congrArg (cohomInverseLimitProj F p (k + 1)) hz
    rw [sIntegralPadicChernAddHom_apply, cohomInverseLimitProj_pAdicTateSymbol, map_zero,
      ← sIntegralChernLevel_mk R F S p hp (k + 1) z] at hproj
    have hmk0 := (injective_iff_map_eq_zero _).mp
      (hinj (k + 1) (Nat.succ_le_succ (Nat.zero_le k))) _ hproj
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk0

/-- **Ambient divisible trace equality**: when every ambient mod-$p^n$ Galois symbol $h_{F, p^n}$
($n \ge 1$) is injective, $\ker(c_{2, 2}^{(S), \mathbb{Z}}) = K_2^{\mathrm{tame}}(R, F, S) \cap
\bigcap_{n \ge 1} p^n K_2^{\mathrm{M}}(F)$. -/
theorem ker_sIntegralPadicChernAddHom_eq_comap_pPrimaryDivisible_of_ambient_injective
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F))
    (hinj : ∀ n : ℕ, 1 ≤ n →
      Injective (galoisSymbol F (p ^ n) (by simpa using hp.pow n))) :
    (sIntegralPadicChernAddHom R F S p hp).ker =
      (pPrimaryDivisibleSubgroup F p).comap (tameKernel R F S).subtype.toAddMonoidHom := by
  ext z
  rw [AddMonoidHom.mem_ker, sIntegralPadicChernAddHom_apply, ← AddMonoidHom.mem_ker,
    ker_pAdicTateSymbol_eq_pPrimaryDivisibleSubgroup_of_injective F p hp hinj,
    AddSubgroup.mem_comap]
  rfl

end DedekindContext

end SIntegralChernConstruction

/-! ### 2. Tate's Cyclotomic Hilbert-90 Torsion Symbols and Bockstein Injectivity Propagation -/

section TateCyclotomicHilbertNinety

/-- Every root of unity $\zeta \in E^\times$ satisfying $\zeta^m = 1$ ($m > 0$) has $v$-adic
valuation $1$ at every height-one prime $v \in \Sigma(R)$ of a Dedekind domain $R \subseteq E$. -/
theorem valuation_eq_one_of_pow_eq_one (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (v : HeightOneSpectrum R)
    {m : ℕ} (hm : 0 < m) {ζ : Eˣ} (hζ : ζ ^ m = 1) :
    v.valuation E (ζ : E) = 1 := by
  have hpow : v.valuation E (ζ : E) ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hζ, Units.val_one, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le hm.ne').mp hpow

/-- Every root of unity $\zeta \in E^\times$ ($\zeta^m = 1$, $m > 0$) belongs to
$\mathcal{O}_{E, S}^\times$ for every set of places $S \subseteq \Sigma(R)$. -/
@[expose]
def sUnitOfPowEqOne (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (S : Set (HeightOneSpectrum R))
    {m : ℕ} (hm : 0 < m) (ζ : Eˣ) (hζ : ζ ^ m = 1) : S.unit E :=
  ⟨ζ, fun v _ ↦ valuation_eq_one_of_pow_eq_one R E v hm hζ⟩

/-- **$S$-integral root-of-unity torsion symbol**
$\theta_\zeta^{(S)} : \mathrm{Additive}(\mathcal{O}_{E, S}^\times) \to_{\mathbb{Z}}
K_2^{\mathrm{tame}}(R, E, S)[m]$ sending $\log u \mapsto \{\zeta, u\}_S$ for $\zeta^m = 1$
($m > 0$). -/
@[expose]
noncomputable def sUnitRootTorsionSymbol (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (S : Set (HeightOneSpectrum R))
    {m : ℕ} (hm : 0 < m) (ζ : Eˣ) (hζ : ζ ^ m = 1) :
    Additive (S.unit E) →ₗ[ℤ] Submodule.torsionBy ℤ (tameKernel R E S) (m : ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun x :=
        ⟨sUnitTameSymbol R E S (sUnitOfPowEqOne R E S hm ζ hζ) (Additive.toMul x),
          (Submodule.mem_torsionBy_iff _ _).mpr <| Subtype.ext <| by
            rw [SetLike.val_smul, natCast_zsmul, coe_sUnitTameSymbol]
            exact nsmul_symbol₂_eq_zero_of_pow_eq_one hζ ((Additive.toMul x : S.unit E) : Eˣ)⟩
      map_zero' := Subtype.ext <| Subtype.ext <| by
        simp [sUnitTameSymbol]
      map_add' x y := Subtype.ext <| Subtype.ext <| by
        change symbol₂ ζ (((Additive.toMul x * Additive.toMul y : S.unit E) : Eˣ)) =
          symbol₂ ζ ((Additive.toMul x : S.unit E) : Eˣ) +
            symbol₂ ζ ((Additive.toMul y : S.unit E) : Eˣ)
        exact symbol₂_mul_right ζ _ _ }

@[simp]
theorem coe_sUnitRootTorsionSymbol_ofMul (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (S : Set (HeightOneSpectrum R))
    {m : ℕ} (hm : 0 < m) (ζ : Eˣ) (hζ : ζ ^ m = 1) (u : S.unit E) :
    ((sUnitRootTorsionSymbol R E S hm ζ hζ (Additive.ofMul u) : tameKernel R E S) :
      MilnorKGroup E 2) =
      (rootTorsionSymbol ζ hζ (Additive.ofMul (u : Eˣ)) : MilnorKGroup E 2) :=
  (coe_rootTorsionSymbol_ofMul ζ hζ (u : Eˣ)).symm

/-- For $m = p^n$ ($p > 0$), every image of `sUnitRootTorsionSymbol` lies in the $p$-primary
torsion $K_2^{\mathrm{tame}}(R, E, S)[p^\infty]$. -/
theorem sUnitRootTorsionSymbol_mem_pPowerTorsion (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (S : Set (HeightOneSpectrum R))
    {p : ℕ} (hp0 : 0 < p) (n : ℕ) (ζ : Eˣ) (hζ : ζ ^ (p ^ n) = 1) (x : Additive (S.unit E)) :
    (sUnitRootTorsionSymbol R E S (pow_pos hp0 n) ζ hζ x : tameKernel R E S) ∈
      TauCeti.pPowerTorsion p ℤ (tameKernel R E S) := by
  rw [TauCeti.mem_pPowerTorsion_iff]
  have hm : ((p ^ n : ℕ) : ℤ) •
      (sUnitRootTorsionSymbol R E S (pow_pos hp0 n) ζ hζ x : tameKernel R E S) = 0 :=
    (Submodule.mem_torsionBy_iff _ _).mp
      (sUnitRootTorsionSymbol R E S (pow_pos hp0 n) ζ hζ x).2
  rw [natCast_zsmul] at hm
  exact ⟨n, hm⟩

/-- Evaluation of $c_{2, 2, n}^{(S), \mathrm{unmod}}$ on $\theta_\zeta^{(S)}(\log u)$ gives the
Kummer cup symbol $\kappa_{p^n}(\zeta) \smile \kappa_{p^n}(u)$. -/
theorem sIntegralChernUnmod_sUnitRootTorsionSymbol (R : Type*) [CommRing R] [IsDedekindDomain R]
    (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] (S : Set (HeightOneSpectrum R))
    {p : ℕ} (hp0 : 0 < p) (hp : IsUnit (p : E)) (n : ℕ) (ζ : Eˣ) (hζ : ζ ^ (p ^ n) = 1)
    (u : S.unit E) :
    sIntegralChernUnmod R E S p hp n
        (sUnitRootTorsionSymbol R E S (pow_pos hp0 n) ζ hζ (Additive.ofMul u) :
          tameKernel R E S) =
      kummerCupSymbol E (p ^ n) (by simpa using hp.pow n) ζ (u : Eˣ) := by
  rw [sIntegralChernUnmod_apply, coe_sUnitRootTorsionSymbol_ofMul, coe_rootTorsionSymbol_ofMul,
    galoisSymbolUnmod_symbol₂]

/-- **$S$-integral cyclic Kummer coboundary formula** (Tate 1976, Theorem 5.1): if $\sigma$ fixes
$u \in \mathcal{O}_{E, S}^\times$ and translates $\beta \in \mathcal{O}_{E, S}^\times$ by a root of
unity $\zeta$ ($\sigma(\beta) = \zeta \beta$, $\zeta^m = 1$), then $(\mathrm{id} - \sigma_*)$ maps
$\{\beta^{-1}, u\}_S \in K_2^{\mathrm{tame}}(R, E, S)$ to $\theta_\zeta^{(S)}(\log u)$. -/
theorem sUnit_kummer_coboundary_eq_sUnitRootTorsionSymbol (R : Type*) [CommRing R]
    [IsDedekindDomain R] (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    (S : Set (HeightOneSpectrum R)) (σ : E →+* E) {m : ℕ} (hm : 0 < m)
    (ζ : Eˣ) (β u : S.unit E) (hζ : ζ ^ m = 1)
    (hσu : Units.map (σ : E →* E) (u : Eˣ) = (u : Eˣ))
    (hσβ : Units.map (σ : E →* E) (β : Eˣ) = ζ * (β : Eˣ)) :
    (sUnitTameSymbol R E S β⁻¹ u : MilnorKGroup E 2) -
        MilnorKGroup.map 2 σ (sUnitTameSymbol R E S β⁻¹ u : MilnorKGroup E 2) =
      ((sUnitRootTorsionSymbol R E S hm ζ hζ (Additive.ofMul u) : tameKernel R E S) :
        MilnorKGroup E 2) := by
  rw [coe_sUnitTameSymbol, Subgroup.coe_inv, coe_sUnitRootTorsionSymbol_ofMul]
  exact kummer_coboundary_eq_rootTorsionSymbol σ ζ (β : Eˣ) (u : Eˣ) hζ hσu hσβ

/-- **Prime-cyclotomic transfer–restriction isomorphism on level-$n$ continuous cohomology**
$H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}) \simeq_{\mathbb{Z}/p^n\mathbb{Z}}
H^2_{\mathrm{cont}}(G_{F(\zeta_p)}, \mu_{p^n}^{\otimes 2})^\Delta$ across $\Delta =
\mathrm{Gal}(F(\zeta_p)/F)$, where $\gcd(|\Delta|, p) = 1$ (`coprime_card_gal_adjoin`). -/
@[expose]
noncomputable def cyclotomicCohomLevelTransferEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : ℕ} (hp : p.Prime) {ζ : E} (hζ : IsPrimitiveRoot ζ p) (n : ℕ)
    [Fintype (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E))]
    (ρ : Representation (ZMod (p ^ n))
      (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F] IntermediateField.adjoin F ({ζ} : Set E))
      (CohomLevel (IntermediateField.adjoin F ({ζ} : Set E)) p n))
    (res : CohomLevel F p n →ₗ[ZMod (p ^ n)]
      CohomLevel (IntermediateField.adjoin F ({ζ} : Set E)) p n)
    (cor : CohomLevel (IntermediateField.adjoin F ({ζ} : Set E)) p n →ₗ[ZMod (p ^ n)]
      CohomLevel F p n)
    (hres_inv : ∀ δ c, ρ δ (res c) = res c)
    (hcr : ∀ c, cor (res c) =
      (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
        IntermediateField.adjoin F ({ζ} : Set E)) : ZMod (p ^ n)) • c)
    (hrc : ∀ m, res (cor m) = ρ.norm m) :
    CohomLevel F p n ≃ₗ[ZMod (p ^ n)] ρ.invariants :=
  cyclotomicGalZModTransferEquiv hp hζ n ρ res cor hres_inv hcr hrc

/-- **Prime-cyclotomic transfer–restriction isomorphism on `CohomInverseLimit` over $\mathbb{Z}_p$**
identifying $\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}) \simeq_{\mathbb{Z}_p}
(\varprojlim_n H^2_{\mathrm{cont}}(G_{F(\zeta_p)}, \mu_{p^n}^{\otimes 2}))^\Delta$. -/
@[expose]
noncomputable def cyclotomicCohomInverseLimitTransferEquiv {F E : Type*} [Field F] [Field E]
    [Algebra F E] {p : ℕ} [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    [Fintype (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
      IntermediateField.adjoin F ({ζ} : Set E))]
    (ρ : Representation ℤ_[p]
      (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F] IntermediateField.adjoin F ({ζ} : Set E))
      (CohomInverseLimit (IntermediateField.adjoin F ({ζ} : Set E)) p))
    (res : CohomInverseLimit F p →ₗ[ℤ_[p]]
      CohomInverseLimit (IntermediateField.adjoin F ({ζ} : Set E)) p)
    (cor : CohomInverseLimit (IntermediateField.adjoin F ({ζ} : Set E)) p →ₗ[ℤ_[p]]
      CohomInverseLimit F p)
    (hres_inv : ∀ δ c, ρ δ (res c) = res c)
    (hcr : ∀ c, cor (res c) =
      (Fintype.card (IntermediateField.adjoin F ({ζ} : Set E) ≃ₐ[F]
        IntermediateField.adjoin F ({ζ} : Set E)) : ℤ_[p]) • c)
    (hrc : ∀ m, res (cor m) = ρ.norm m) :
    CohomInverseLimit F p ≃ₗ[ℤ_[p]] ρ.invariants :=
  cyclotomicGalPadicTransferEquiv hζ ρ res cor hres_inv hcr hrc

section BocksteinAndTorsionSynthesis

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Unconditional outgoing Bockstein commutativity for $c_{2, 2, n}^{(S)}$:
$r_{p^{n+1}, p^n}(c_{2, 2, n+1}^{(S)}(y)) = c_{2, 2, n}^{(S)}(\pi_{1, n}(y))$ for all
$n \in \mathbb{N}$. -/
theorem cohomStepTransition_sIntegralChernLevel_quotBocksteinOut (S : Set (HeightOneSpectrum R))
    (p : ℕ) (hp : IsUnit (p : F)) (n : ℕ)
    (y : QuotSMulTop (p ^ (n + 1) : ℤ) (tameKernel R F S)) :
    cohomStepTransition F p n (sIntegralChernLevel R F S p hp (n + 1) y) =
      sIntegralChernLevel R F S p hp n (quotBocksteinOut (tameKernel R F S) p 1 n y) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [quotBocksteinOut_mk, sIntegralChernLevel_mk, sIntegralChernLevel_mk]
  exact cohomTransition_step_galoisSymbolUnmod F hp n z.1

/-- **Tate's Bockstein injectivity propagation for $c_{2, 2, n}^{(S)}$** (Tate 1976, Prop. 2.3 /
Thm. 6.1): injectivity of $c_{2, 2, 1}^{(S)}$ and of the cohomological Bockstein inclusions
$j_n : H^2_{\mathrm{cont}}(G_F, \mu_p^{\otimes 2}) \to_+
H^2_{\mathrm{cont}}(G_F, \mu_{p^{n+1}}^{\otimes 2})$ implies injectivity of $c_{2, 2, n}^{(S)}$ for
every $n \in \mathbb{N}$ and identifies
$\ker(c_{2, 2}^{(S), \mathbb{Z}}) = p^\infty K_2^{\mathrm{tame}}(R, F, S)$. -/
theorem sIntegralChernLevel_injective_of_bockstein_ladder (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F))
    (j : ∀ n, CohomLevel F p 1 →+ CohomLevel F p (n + 1))
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      sIntegralChernLevel R F S p hp (n + 1)
        (quotBocksteinIn (tameKernel R F S) p 1 n x) =
      j n (sIntegralChernLevel R F S p hp 1 x))
    (hh₁ : Injective (sIntegralChernLevel R F S p hp 1))
    (hj : ∀ n, 1 ≤ n → Injective (j n)) :
    (∀ n : ℕ, Injective (sIntegralChernLevel R F S p hp n)) ∧
      (sIntegralPadicChernAddHom R F S p hp).ker =
        (pInfSubgroup p (tameKernel R F S)).toAddSubgroup := by
  have hinj_pos : ∀ n, 1 ≤ n → Injective (sIntegralChernLevel R F S p hp n) :=
    tate_injective_of_bockstein_ladder (sIntegralChernLevel R F S p hp) j
      (cohomStepTransition F p) hcomm_in
      (fun n _ y ↦ cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y) hh₁ hj
  refine ⟨fun n ↦ ?_,
    ker_sIntegralPadicChernAddHom_eq_pInfSubgroup_of_injective R F S p hp hinj_pos⟩
  cases n with
  | zero =>
    have hsub : Subsingleton (QuotSMulTop (p ^ 0 : ℤ) (tameKernel R F S)) :=
      subsingleton_quotSMulTop_pow_of_pDivisible (p := 1) (fun a ↦ ⟨a, one_smul ℕ a⟩) 0
    exact fun _ _ _ ↦ hsub.elim _ _
  | succ k =>
    exact hinj_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- **Tate's Bockstein bijectivity propagation for $c_{2, 2, n}^{(S)}$**: if $c_{2, 2, 1}^{(S)}$ is
bijective and $0 \to H^2_1 \xrightarrow{j_n} H^2_{n+1} \xrightarrow{r_{n+1, n}} H^2_n$ is exact for
all $n \ge 1$, then $c_{2, 2, n}^{(S)}$ is bijective for every $n \in \mathbb{N}$. -/
theorem sIntegralChernLevel_bijective_of_bockstein_ladder (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F))
    (j : ∀ n, CohomLevel F p 1 →+ CohomLevel F p (n + 1))
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      sIntegralChernLevel R F S p hp (n + 1)
        (quotBocksteinIn (tameKernel R F S) p 1 n x) =
      j n (sIntegralChernLevel R F S p hp 1 x))
    (hh₁ : Bijective (sIntegralChernLevel R F S p hp 1))
    (hj : ∀ n, 1 ≤ n → Injective (j n))
    (hex : ∀ n, 1 ≤ n → Exact (j n) (cohomStepTransition F p n)) :
    ∀ n : ℕ, Bijective (sIntegralChernLevel R F S p hp n) := by
  have hbij_pos : ∀ n, 1 ≤ n → Bijective (sIntegralChernLevel R F S p hp n) :=
    tate_bijective_of_bockstein_ladder (sIntegralChernLevel R F S p hp) j
      (cohomStepTransition F p) hcomm_in
      (fun n _ y ↦ cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y)
      hh₁ hj hex
  intro n
  cases n with
  | zero =>
    have hsubD : Subsingleton (QuotSMulTop (p ^ 0 : ℤ) (tameKernel R F S)) :=
      subsingleton_quotSMulTop_pow_of_pDivisible (p := 1) (fun a ↦ ⟨a, one_smul ℕ a⟩) 0
    have hsubC : Subsingleton (CohomLevel F p 0) :=
      subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)
    exact ⟨fun _ _ _ ↦ hsubD.elim _ _, fun y ↦ ⟨0, hsubC.elim _ y⟩⟩
  | succ k =>
    exact hbij_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- **$p$-Divisible universal-coefficient injectivity for $c_{2, 2, n}^{(S)}$** (Tate 1976,
Theorem 6.1): if $A$ is $p$-divisible in universal-coefficient exact sequences
$A / p^n A \xrightarrow{\delta_n} H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})
\xrightarrow{\rho_n} B[p^n] \to 0$ compatible with $c_{2, 2, 1}^{(S)}$ and `cohomStepTransition`,
then injectivity of $c_{2, 2, 1}^{(S)}$ implies injectivity of $c_{2, 2, n}^{(S)}$ for all
$n \in \mathbb{N}$ and $\ker(c_{2, 2}^{(S), \mathbb{Z}}) = p^\infty K_2^{\mathrm{tame}}(R, F, S)$.
-/
theorem sIntegralChernLevel_injective_of_pDivisible_univCoeff (S : Set (HeightOneSpectrum R))
    (p : ℕ) (hp : IsUnit (p : F)) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ CohomLevel F p n)
    (ρ : ∀ n, CohomLevel F p n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (sIntegralChernLevel R F S p hp (n + 1)
        (quotBocksteinIn (tameKernel R F S) p 1 n x)) : B) =
      (ρ 1 (sIntegralChernLevel R F S p hp 1 x) : B))
    (hρ_step : ∀ n, 1 ≤ n → ∀ c,
      (ρ n (cohomStepTransition F p n c) : B) = (p : ℤ) • (ρ (n + 1) c : B))
    (hh₁ : Injective (sIntegralChernLevel R F S p hp 1)) :
    (∀ n : ℕ, Injective (sIntegralChernLevel R F S p hp n)) ∧
      (sIntegralPadicChernAddHom R F S p hp).ker =
        (pInfSubgroup p (tameKernel R F S)).toAddSubgroup := by
  have hinj_pos : ∀ n, 1 ≤ n → Injective (sIntegralChernLevel R F S p hp n) :=
    tate_injective_of_pDivisible_univCoeff hdiv δ ρ hex hsurj (sIntegralChernLevel R F S p hp)
      hcomm_in (fun n hn y ↦ by
        rw [← cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y,
          hρ_step n hn]) hh₁
  refine ⟨fun n ↦ ?_,
    ker_sIntegralPadicChernAddHom_eq_pInfSubgroup_of_injective R F S p hp hinj_pos⟩
  cases n with
  | zero =>
    have hsub : Subsingleton (QuotSMulTop (p ^ 0 : ℤ) (tameKernel R F S)) :=
      subsingleton_quotSMulTop_pow_of_pDivisible (p := 1) (fun a ↦ ⟨a, one_smul ℕ a⟩) 0
    exact fun _ _ _ ↦ hsub.elim _ _
  | succ k =>
    exact hinj_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- **$p$-Divisible universal-coefficient bijectivity for $c_{2, 2, n}^{(S)}$**: under the
hypotheses of `sIntegralChernLevel_injective_of_pDivisible_univCoeff`, bijectivity of
$c_{2, 2, 1}^{(S)}$ propagates to bijectivity of $c_{2, 2, n}^{(S)}$ for every $n \in \mathbb{N}$.
-/
theorem sIntegralChernLevel_bijective_of_pDivisible_univCoeff (S : Set (HeightOneSpectrum R))
    (p : ℕ) (hp : IsUnit (p : F)) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ CohomLevel F p n)
    (ρ : ∀ n, CohomLevel F p n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (sIntegralChernLevel R F S p hp (n + 1)
        (quotBocksteinIn (tameKernel R F S) p 1 n x)) : B) =
      (ρ 1 (sIntegralChernLevel R F S p hp 1 x) : B))
    (hρ_step : ∀ n, 1 ≤ n → ∀ c,
      (ρ n (cohomStepTransition F p n c) : B) = (p : ℤ) • (ρ (n + 1) c : B))
    (hh₁ : Bijective (sIntegralChernLevel R F S p hp 1)) :
    ∀ n : ℕ, Bijective (sIntegralChernLevel R F S p hp n) := by
  have hbij_pos : ∀ n, 1 ≤ n → Bijective (sIntegralChernLevel R F S p hp n) :=
    tate_bijective_of_pDivisible_univCoeff hdiv δ ρ hex hsurj (sIntegralChernLevel R F S p hp)
      hcomm_in (fun n hn y ↦ by
        rw [← cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y,
          hρ_step n hn]) hh₁
  intro n
  cases n with
  | zero =>
    have hsubD : Subsingleton (QuotSMulTop (p ^ 0 : ℤ) (tameKernel R F S)) :=
      subsingleton_quotSMulTop_pow_of_pDivisible (p := 1) (fun a ↦ ⟨a, one_smul ℕ a⟩) 0
    have hsubC : Subsingleton (CohomLevel F p 0) :=
      subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)
    exact ⟨fun _ _ _ ↦ hsubD.elim _ _, fun y ↦ ⟨0, hsubC.elim _ y⟩⟩
  | succ k =>
    exact hbij_pos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- **Tate's reduced $p$-primary torsion isomorphism on $K_2^{\mathrm{tame}}(R, F, S)$** (Tate 1976,
Theorems 3.1 & 6.1): when $p^e \cdot K_2^{\mathrm{tame}}(R, F, S)[p^\infty] \subseteq
p^\infty K_2^{\mathrm{tame}}(R, F, S)$ and $c_{2, 2, n}^{(S)}$ is bijective for all $n \ge 1$, the
reduced $p$-primary torsion of $K_2^{\mathrm{tame}}(R, F, S)$ is $\mathbb{Z}$-linearly isomorphic to
$(\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}))[p^\infty]$. -/
@[expose]
noncomputable def sIntegralReducedPPowerTorsionEquivCohomLim (S : Set (HeightOneSpectrum R))
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) {e : ℕ}
    (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ (tameKernel R F S),
      p ^ e • y ∈ pInfSubgroup p (tameKernel R F S))
    (hbij : ∀ n : ℕ, 1 ≤ n → Bijective (sIntegralChernLevel R F S p hp n)) :
    (TauCeti.pPowerTorsion p ℤ (tameKernel R F S) ⧸
        (pInfSubgroup p (tameKernel R F S)).comap
          (TauCeti.pPowerTorsion p ℤ (tameKernel R F S)).subtype) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (CohomInverseLimit F p) := by
  have hSub0 : Subsingleton (CohomLevel F p 0) :=
    subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)
  let eInv := @tateReducedPPowerTorsionEquivProjLim p (tameKernel R F S) _ e hbound
    (CohomLevel F p) _ hSub0 (cohomStepTransition F p) (sIntegralChernLevel R F S p hp) hbij
    (fun n _ y ↦ cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y)
  let eLimZ : invLimSubmodule (cohomStepTransition F p) ≃ₗ[ℤ] CohomInverseLimit F p :=
    { toFun z := (cohomInverseLimitEquivProjLim F p).symm ⟨z.1, z.2⟩
      invFun c := ⟨c.1, fun n ↦ c.2 n.le_succ⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let eTor : TauCeti.pPowerTorsion p ℤ (invLimSubmodule (cohomStepTransition F p)) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (CohomInverseLimit F p) :=
    { toFun x := ⟨eLimZ x.1, TauCeti.mapsTo_pPowerTorsion eLimZ.toLinearMap x.2⟩
      invFun y := ⟨eLimZ.symm y.1, TauCeti.mapsTo_pPowerTorsion eLimZ.symm.toLinearMap y.2⟩
      left_inv x := Subtype.ext (eLimZ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (eLimZ.apply_symm_apply y.1)
      map_add' x₁ x₂ := Subtype.ext (map_add eLimZ x₁.1 x₂.1)
      map_smul' c x := Subtype.ext (map_smul eLimZ c x.1) }
  exact eInv.trans eTor

/-- **End-to-end divisible universal-coefficient torsion isomorphism for
$K_2^{\mathrm{tame}}(R, F, S)$**: bijectivity of $c_{2, 2, 1}^{(S)}$ in a $p$-divisible
universal-coefficient tower yields $K_2^{\mathrm{tame}}(R, F, S)[p^\infty] / (\dots)
\simeq_{\mathbb{Z}} (\varprojlim_n B[p^n])[p^\infty]$. -/
@[expose]
noncomputable def sIntegralTateDivisibleTorsionEquiv (S : Set (HeightOneSpectrum R))
    (p : ℕ) (hp : IsUnit (p : F)) {A B : Type*} [AddCommGroup A] [AddCommGroup B] {e : ℕ}
    (hdiv : ∀ a : A, ∃ b : A, p • b = a)
    (hbound : ∀ y ∈ TauCeti.pPowerTorsion p ℤ (tameKernel R F S),
      p ^ e • y ∈ pInfSubgroup p (tameKernel R F S))
    (δ : ∀ n, QuotSMulTop (p ^ n : ℤ) A →+ CohomLevel F p n)
    (ρ : ∀ n, CohomLevel F p n →+ Submodule.torsionBy ℤ B (p ^ n : ℤ))
    (hex : ∀ n, 1 ≤ n → Exact (δ n) (ρ n))
    (hsurj : ∀ n, 1 ≤ n → Surjective (ρ n))
    (hcomm_in : ∀ n, 1 ≤ n → ∀ x,
      (ρ (n + 1) (sIntegralChernLevel R F S p hp (n + 1)
        (quotBocksteinIn (tameKernel R F S) p 1 n x)) : B) =
      (ρ 1 (sIntegralChernLevel R F S p hp 1 x) : B))
    (hρ_step : ∀ n, 1 ≤ n → ∀ c,
      (ρ n (cohomStepTransition F p n c) : B) = (p : ℤ) • (ρ (n + 1) c : B))
    (hh₁ : Bijective (sIntegralChernLevel R F S p hp 1)) :
    (TauCeti.pPowerTorsion p ℤ (tameKernel R F S) ⧸
        (pInfSubgroup p (tameKernel R F S)).comap
          (TauCeti.pPowerTorsion p ℤ (tameKernel R F S)).subtype) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ
        (invLimSubmodule (H := fun n ↦ Submodule.torsionBy ℤ B (p ^ n : ℤ))
          (torsionMulP B p)) :=
  tateDivisibleUnivCoeffProjLimEquiv hdiv hbound δ ρ hex hsurj
    (sIntegralChernLevel R F S p hp) hcomm_in
    (fun n hn y ↦ by
      rw [← cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y,
        hρ_step n hn]) hh₁

/-- **Tate's Theorem 6.2 cotorsion comparison for $K_2^{\mathrm{tame}}(R, F, S)$**: identifies
$K_2^{\mathrm{tame}}(R, F, S)[p^\infty] / (\dots) \simeq_{\mathbb{Z}} C / p^\infty C$ for a
$p$-primary torsion module $C$ equipped with compatible Kummer–Bockstein bijections
$g_n : C / p^n C \xrightarrow{\sim} H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def sIntegralTateCotorsionEquiv (S : Set (HeightOneSpectrum R)) (p : ℕ)
    (hp : IsUnit (p : F)) {C : Type*} [AddCommGroup C] {e e' : ℕ}
    (hboundK : ∀ y ∈ TauCeti.pPowerTorsion p ℤ (tameKernel R F S),
      p ^ e • y ∈ pInfSubgroup p (tameKernel R F S))
    (hCtor : ∀ c : C, c ∈ TauCeti.pPowerTorsion p ℤ C)
    (hboundC : ∀ c : C, p ^ e' • c ∈ pInfSubgroup p C)
    (hbij : ∀ n : ℕ, 1 ≤ n → Bijective (sIntegralChernLevel R F S p hp n))
    (g : ∀ n, QuotSMulTop (p ^ n : ℤ) C →+ CohomLevel F p n)
    (gbij : ∀ n : ℕ, 1 ≤ n → Bijective (g n))
    (gcomm : ∀ n : ℕ, 1 ≤ n → ∀ y,
      cohomStepTransition F p n (g (n + 1) y) = g n (quotBocksteinOut C p 1 n y)) :
    (TauCeti.pPowerTorsion p ℤ (tameKernel R F S) ⧸
        (pInfSubgroup p (tameKernel R F S)).comap
          (TauCeti.pPowerTorsion p ℤ (tameKernel R F S)).subtype) ≃ₗ[ℤ]
      (C ⧸ pInfSubgroup p C) :=
  have hSub0 : Subsingleton (CohomLevel F p 0) :=
    subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)
  @tateThm62TorsionEquivCotorsion p (tameKernel R F S) C _ _ e e' hboundK hCtor hboundC
    (CohomLevel F p) _ hSub0 (cohomStepTransition F p) (sIntegralChernLevel R F S p hp) hbij
    (fun n _ y ↦ cohomStepTransition_sIntegralChernLevel_quotBocksteinOut R F S p hp n y)
    g gbij gcomm

/-- **Ambient Milnor $K_2^{\mathrm{M}}(F)$ torsion identification when
$p^\infty K_2^{\mathrm{M}}(F)$ vanishes on torsion**: when $p^e \cdot K_2^{\mathrm{M}}(F)[p^\infty]
= 0$ and every $h_{F, p^n}$ ($n \ge 1$) is bijective, $K_2^{\mathrm{M}}(F)[p^\infty]
\simeq_{\mathbb{Z}} (\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}))[p^\infty]$. -/
@[expose]
noncomputable def milnorReducedPPowerTorsionEquivCohomLim (p : ℕ) [Fact p.Prime]
    (hp : IsUnit (p : F)) {e : ℕ}
    (hzero : ∀ y ∈ TauCeti.pPowerTorsion p ℤ (MilnorKGroup F 2), p ^ e • y = 0)
    (hbij : ∀ n : ℕ, 1 ≤ n →
      Bijective (galoisSymbol F (p ^ n) (by simpa using hp.pow n))) :
    TauCeti.pPowerTorsion p ℤ (MilnorKGroup F 2) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (CohomInverseLimit F p) := by
  have hSub0 : Subsingleton (CohomLevel F p 0) :=
    subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)
  have hcomap : (pInfSubgroup p (MilnorKGroup F 2)).comap
      (TauCeti.pPowerTorsion p ℤ (MilnorKGroup F 2)).subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hmem : x.1 ∈ TauCeti.pPowerTorsion p ℤ (MilnorKGroup F 2) ⊓
        pInfSubgroup p (MilnorKGroup F 2) := ⟨x.2, hx⟩
    rw [pPowerTorsion_inf_pInf_eq_bot_of_bounded hzero, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  let eInv := @tateReducedPPowerTorsionEquivProjLim p (MilnorKGroup F 2) _ e
    (fun y hy ↦ by
      rw [hzero y hy]
      exact zero_mem _)
    (CohomLevel F p) _ hSub0 (cohomStepTransition F p)
    (fun n ↦ galoisSymbol F (p ^ n) (by simpa using hp.pow n)) hbij
    (fun n _ y ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [quotBocksteinOut_mk, galoisSymbol_mk, galoisSymbol_mk]
      exact cohomTransition_step_galoisSymbolUnmod F hp n x)
  let eLimZ : invLimSubmodule (cohomStepTransition F p) ≃ₗ[ℤ] CohomInverseLimit F p :=
    { toFun z := (cohomInverseLimitEquivProjLim F p).symm ⟨z.1, z.2⟩
      invFun c := ⟨c.1, fun n ↦ c.2 n.le_succ⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let eTor : TauCeti.pPowerTorsion p ℤ (invLimSubmodule (cohomStepTransition F p)) ≃ₗ[ℤ]
      TauCeti.pPowerTorsion p ℤ (CohomInverseLimit F p) :=
    { toFun x := ⟨eLimZ x.1, TauCeti.mapsTo_pPowerTorsion eLimZ.toLinearMap x.2⟩
      invFun y := ⟨eLimZ.symm y.1, TauCeti.mapsTo_pPowerTorsion eLimZ.symm.toLinearMap y.2⟩
      left_inv x := Subtype.ext (eLimZ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (eLimZ.apply_symm_apply y.1)
      map_add' x₁ x₂ := Subtype.ext (map_add eLimZ x₁.1 x₂.1)
      map_smul' c x := Subtype.ext (map_smul eLimZ c x.1) }
  exact (Submodule.quotEquivOfEqBot _ hcomap).symm.trans (eInv.trans eTor)

end BocksteinAndTorsionSynthesis

end TateCyclotomicHilbertNinety

end PaperLib.NumberTheory.Iwasawa.SouleEtaleSynthesis
