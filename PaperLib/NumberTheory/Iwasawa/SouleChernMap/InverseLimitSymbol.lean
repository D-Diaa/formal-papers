module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ProjectiveGaloisSymbol
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
public import TauCeti.NumberTheory.Padics.InverseLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.Basic

/-!
# Compatible Towers of Mod-$p^n$ Galois Symbols and the $p$-Adic Tate Symbol on $K_2$

Building on `PaperLib.NumberTheory.Iwasawa.SouleChernMap.ProjectiveGaloisSymbol`, this module
constructs the $p$-primary continuous Galois cohomology inverse limit
$\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ with its canonical
$\mathbb{Z}_p$-module structure, assembles Tate's $p$-adic inverse-limit Galois symbol
$\hat{h}_{F, p} : K_2^{\mathrm{M}}(F) \to \varprojlim_n H^2_{\mathrm{cont}}(G_F,
\mu_{p^n}^{\otimes 2})$ and its $\mathbb{Z}_p$-linear extension
$\hat{h}^{\mathbb{Z}_p}_{F, p} : \mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{M}}(F) \to
\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ for $(p : F) \in F^\times$, proves
that the infinitely $p$-divisible subgroup $\bigcap_{n \ge 1} p^n K_2^{\mathrm{M}}(F)$ lies in
$\ker(\hat{h}_{F, p})$ (with equality whenever all mod-$p^n$ symbols are injective), establishes the
mod-$2$ quaternion-norm and Hilbert-symbol vanishing criteria together with concrete nonvanishing
and torsion witnesses over $\mathbb{R}$ and $\mathbb{Q}$, and proves characteristic-$p$ collapse
and sharpness counterexamples under standard Lean axioms.

## Main declarations

- `Iwasawa.InverseLimitSymbol.CohomInverseLimitSubgroup`,
  `Iwasawa.InverseLimitSymbol.CohomInverseLimit`,
  `Iwasawa.InverseLimitSymbol.cohomInverseLimitProj`,
  `Iwasawa.InverseLimitSymbol.instModulePadicIntCohomInverseLimit`,
  `Iwasawa.InverseLimitSymbol.cohomInverseLimitBaseChange`.
- `Iwasawa.InverseLimitSymbol.pAdicTateSymbol`,
  `Iwasawa.InverseLimitSymbol.pAdicTateSymbol_baseChange`,
  `Iwasawa.InverseLimitSymbol.pAdicTateSymbolLinear`,
  `Iwasawa.InverseLimitSymbol.pPrimaryDivisibleSubgroup`,
  `Iwasawa.InverseLimitSymbol.pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol`,
  `Iwasawa.InverseLimitSymbol.ker_pAdicTateSymbol_eq_pPrimaryDivisibleSubgroup_of_injective`.
- `Iwasawa.InverseLimitSymbol.mu2TensorEquivTrivialF2`,
  `Iwasawa.InverseLimitSymbol.cohomMu2TensorAddEquivCohomF2`,
  `Iwasawa.InverseLimitSymbol.galoisSymbol_two_symbol₂_eq_zero_iff`,
  `Iwasawa.InverseLimitSymbol.galoisSymbol_two_symbol₂_eq_zero_iff_hilbertSymbol`,
  `Iwasawa.InverseLimitSymbol.galoisSymbol_real_two_neg_one_ne_zero`,
  `Iwasawa.InverseLimitSymbol.galoisSymbol_rat_two_neg_one_ne_zero`,
  `Iwasawa.InverseLimitSymbol.pAdicTateSymbol_rat_two_neg_one_ne_zero`,
  `Iwasawa.InverseLimitSymbol.pAdicTateSymbolLinear_rat_two_neg_one_ne_zero`,
  `Iwasawa.InverseLimitSymbol.pAdicTateSymbol_rat_odd_neg_one_eq_zero`,
  `Iwasawa.InverseLimitSymbol.one_tmul_symbol₂_neg_one_eq_zero_of_odd`.
- `Iwasawa.InverseLimitSymbol.subsingleton_cohomInverseLimit_of_charP`,
  `Iwasawa.InverseLimitSymbol.finiteField_charP_both_subsingleton`,
  `Iwasawa.InverseLimitSymbol.nontrivial_milnorKGroup_laurentSeries_zmod_of_odd`,
  `Iwasawa.InverseLimitSymbol.nontrivial_quotSMulTop_milnorKGroup_iteratedLaurent_charP`,
  `Iwasawa.InverseLimitSymbol.not_exists_injective_quotSMulTop_to_cohom_charP`.
-/

public section

open scoped Pointwise TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol

open PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol MilnorKTheory TauCeti
  TauCeti.ContCohomology
open _root_.ContinuousCohomology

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

/-! ### 1. The $p$-Primary Cohomology Inverse Limit and $\mathbb{Z}_p$-Module Structure -/

section InverseLimitConstruction

variable (F : Type*) [Field F]

/-- The additive subgroup of compatible cohomology families in
$\prod_{n : \mathbb{N}} H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def CohomInverseLimitSubgroup (p : ℕ) :
    AddSubgroup (∀ n : ℕ, H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ n))) where
  carrier := {c | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), cohomTransition F (pow_dvd_pow p h) (c n) = c m}
  zero_mem' _ _ _ := map_zero _
  add_mem' {x y} hx hy m n h := by
    rw [Pi.add_apply, map_add, hx h, hy h, Pi.add_apply]
  neg_mem' {x} hx m n h := by
    rw [Pi.neg_apply, map_neg, hx h, Pi.neg_apply]

/-- The $p$-primary continuous Galois cohomology inverse limit
$\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
abbrev CohomInverseLimit (p : ℕ) : Type _ :=
  ↥(CohomInverseLimitSubgroup F p)

/-- Level-$n$ projection $\mathrm{proj}_n : \varprojlim_k H^2_{\mathrm{cont}}(G_F,
\mu_{p^k}^{\otimes 2}) \to H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[expose]
noncomputable def cohomInverseLimitProj (p n : ℕ) :
    CohomInverseLimit F p →+ H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ n)) :=
  (Pi.evalAddMonoidHom
    (fun k : ℕ ↦ H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ k))) n).comp
    (CohomInverseLimitSubgroup F p).subtype

/-- Pointwise evaluation of `cohomInverseLimitProj F p n`. -/
@[grind =]
theorem cohomInverseLimitProj_apply (p n : ℕ) (c : CohomInverseLimit F p) :
    cohomInverseLimitProj F p n c = c.1 n :=
  rfl

/-- Extensionality for `CohomInverseLimit F p`: two inverse-limit elements agree iff all of their
level-$n$ projections agree. -/
@[ext]
theorem cohomInverseLimit_ext {p : ℕ} {c₁ c₂ : CohomInverseLimit F p}
    (h : ∀ n : ℕ, cohomInverseLimitProj F p n c₁ = cohomInverseLimitProj F p n c₂) : c₁ = c₂ :=
  Subtype.ext (funext h)

/-- Compatibility of `cohomInverseLimitProj` with `cohomTransition` for $m \le n$. -/
@[simp]
theorem cohomTransition_cohomInverseLimitProj {p m n : ℕ} (hmn : m ≤ n)
    (c : CohomInverseLimit F p) :
    cohomTransition F (pow_dvd_pow p hmn) (cohomInverseLimitProj F p n c) =
      cohomInverseLimitProj F p m c :=
  c.2 hmn

section PadicModule

variable (p : ℕ) [Fact p.Prime]

/-- Levelwise multiplication by $\alpha \bmod p^n$ preserves compatibility in
`CohomInverseLimitSubgroup F p`. -/
theorem padic_smul_mem_cohomInverseLimit (α : ℤ_[p]) (c : CohomInverseLimit F p) :
    (fun n : ℕ ↦ PadicInt.toZModPow n α • c.1 n) ∈ CohomInverseLimitSubgroup F p := by
  intro m n hmn
  dsimp only
  let k : ℤ := ZMod.cast (PadicInt.toZModPow n α)
  have hk_n : (k : ZMod (p ^ n)) = PadicInt.toZModPow n α := ZMod.intCast_zmod_cast _
  have hk_m : PadicInt.toZModPow m α = (k : ZMod (p ^ m)) := by
    rw [← PadicInt.cast_toZModPow m n hmn α, ← hk_n, ZMod.cast_intCast (pow_dvd_pow p hmn)]
  rw [← hk_n, Int.cast_smul_eq_zsmul, map_zsmul, c.2 hmn, hk_m, Int.cast_smul_eq_zsmul]

/-- Canonical $\mathbb{Z}_p$-module structure on
$\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ acting at level $n$ via
`PadicInt.toZModPow n`. -/
@[instance_reducible, expose]
noncomputable def instModulePadicIntCohomInverseLimit :
    Module ℤ_[p] (CohomInverseLimit F p) where
  smul α c := ⟨fun n ↦ PadicInt.toZModPow n α • c.1 n, padic_smul_mem_cohomInverseLimit F p α c⟩
  one_smul c := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n 1 • c.1 n = c.1 n
    rw [map_one, one_smul]
  mul_smul α β c := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n (α * β) • c.1 n =
      PadicInt.toZModPow n α • (PadicInt.toZModPow n β • c.1 n)
    rw [map_mul, mul_smul]
  smul_zero α := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n α • (0 : H2 _ _) = 0
    rw [smul_zero]
  smul_add α c₁ c₂ := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n α • (c₁.1 n + c₂.1 n) =
      PadicInt.toZModPow n α • c₁.1 n + PadicInt.toZModPow n α • c₂.1 n
    rw [smul_add]
  add_smul α β c := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n (α + β) • c.1 n =
      PadicInt.toZModPow n α • c.1 n + PadicInt.toZModPow n β • c.1 n
    rw [map_add, add_smul]
  zero_smul c := Subtype.ext <| funext fun n ↦ by
    change PadicInt.toZModPow n 0 • c.1 n = 0
    rw [map_zero, zero_smul]

attribute [local instance] instModulePadicIntCohomInverseLimit

/-- Level-$n$ projection of $\alpha \cdot c$ for $\alpha \in \mathbb{Z}_p$ and
$c \in \varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$. -/
@[grind =]
theorem cohomInverseLimitProj_smul_padicInt (n : ℕ) (α : ℤ_[p]) (c : CohomInverseLimit F p) :
    cohomInverseLimitProj F p n (α • c) =
      PadicInt.toZModPow n α • cohomInverseLimitProj F p n c :=
  rfl

/-- Compatibility of the $\mathbb{Z}_p$-action and integer scalar multiplication on
`CohomInverseLimit F p`. -/
@[simp]
theorem intCast_smul_cohomInverseLimit (k : ℤ) (c : CohomInverseLimit F p) :
    (k : ℤ_[p]) • c = k • c := by
  refine cohomInverseLimit_ext F fun n ↦ ?_
  rw [cohomInverseLimitProj_smul_padicInt, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul]

end PadicModule

attribute [local instance] instModulePadicIntCohomInverseLimit

/-! ### 2. The $p$-Adic Tate Symbol, $\mathbb{Z}_p$-Linear Extension, and Divisible Kernel -/

/-- **The $p$-adic inverse-limit Tate symbol** (Tate 1976, §2)
$\hat{h}_{F, p} : K_2^{\mathrm{M}}(F) \to \varprojlim_n H^2_{\mathrm{cont}}(G_F,
\mu_{p^n}^{\otimes 2})$ for $(p : F) \in F^\times$. -/
@[expose]
noncomputable def pAdicTateSymbol (p : ℕ) (hp : IsUnit (p : F)) :
    MilnorKGroup F 2 →+ CohomInverseLimit F p where
  toFun x := ⟨fun n ↦ galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x,
    fun {_ _} hmn ↦ cohomTransition_pow_le_galoisSymbolUnmod F hp hmn x⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' x y := Subtype.ext <| funext fun _ ↦ map_add _ x y

/-- Level-$n$ projection of `pAdicTateSymbol F p hp x` equals
`galoisSymbolUnmod F (p ^ n) _ x`. -/
@[simp, grind =]
theorem cohomInverseLimitProj_pAdicTateSymbol (p : ℕ) (hp : IsUnit (p : F)) (n : ℕ)
    (x : MilnorKGroup F 2) :
    cohomInverseLimitProj F p n (pAdicTateSymbol F p hp x) =
      galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x :=
  rfl

/-- Level-$n$ projection of `pAdicTateSymbol F p hp x` agrees with the mod-$p^n$ Galois symbol
`galoisSymbol F (p ^ n)` evaluated on $\bar{x}_{p^n}$. -/
theorem cohomInverseLimitProj_pAdicTateSymbol_eq_galoisSymbol (p : ℕ) (hp : IsUnit (p : F))
    (n : ℕ) (x : MilnorKGroup F 2) :
    cohomInverseLimitProj F p n (pAdicTateSymbol F p hp x) =
      galoisSymbol F (p ^ n) (by simpa using hp.pow n) (Submodule.Quotient.mk x) :=
  rfl

/-- Uniqueness of `pAdicTateSymbol F p hp`: it is the unique homomorphism whose level-$n$
projections are `galoisSymbolUnmod F (p ^ n)`. -/
theorem pAdicTateSymbol_unique (p : ℕ) (hp : IsUnit (p : F))
    {Φ : MilnorKGroup F 2 →+ CohomInverseLimit F p}
    (hΦ : ∀ (n : ℕ) (x : MilnorKGroup F 2),
      cohomInverseLimitProj F p n (Φ x) =
        galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x) :
    Φ = pAdicTateSymbol F p hp :=
  AddMonoidHom.ext fun x ↦ cohomInverseLimit_ext F fun n ↦ hΦ n x

/-- Inverse-limit cohomological pullback
$\widehat{\mathrm{res}}_\tau : \varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}) \to
\varprojlim_n H^2_{\mathrm{cont}}(G_L, \mu_{p^n}^{\otimes 2})$ along an $F$-embedding of separable
closures $\tau : F^{\mathrm{s}} \to_F L^{\mathrm{s}}$. -/
@[expose]
noncomputable def cohomInverseLimitBaseChange {L : Type*} [Field L] [Algebra F L] (p : ℕ)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    CohomInverseLimit F p →+ CohomInverseLimit L p where
  toFun c := ⟨fun n ↦ cohomBaseChange (p ^ n) τ (c.1 n), fun {_ _} hmn ↦ by
    dsimp only
    rw [cohomTransition_cohomBaseChange F (pow_dvd_pow p hmn) τ (c.1 _), c.2 hmn]⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero _
  map_add' x y := Subtype.ext <| funext fun n ↦ map_add (cohomBaseChange (p ^ n) τ) (x.1 n) (y.1 n)

/-- Level-$n$ projection of `cohomInverseLimitBaseChange F p τ`. -/
@[simp]
theorem cohomInverseLimitProj_baseChange {L : Type*} [Field L] [Algebra F L] (p n : ℕ)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (c : CohomInverseLimit F p) :
    cohomInverseLimitProj L p n (cohomInverseLimitBaseChange F p τ c) =
      cohomBaseChange (p ^ n) τ (cohomInverseLimitProj F p n c) :=
  rfl

/-- **Base-change functoriality of `pAdicTateSymbol` along field extensions**. -/
theorem pAdicTateSymbol_baseChange {L : Type*} [Field L] [Algebra F L] (p : ℕ)
    (hp : IsUnit (p : F)) (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (x : MilnorKGroup F 2) :
    cohomInverseLimitBaseChange F p τ (pAdicTateSymbol F p hp x) =
      pAdicTateSymbol L p (by simpa using hp.map (algebraMap F L))
        (MilnorKGroup.map 2 (algebraMap F L) x) := by
  refine cohomInverseLimit_ext L fun n ↦ ?_
  rw [cohomInverseLimitProj_baseChange, cohomInverseLimitProj_pAdicTateSymbol,
    cohomInverseLimitProj_pAdicTateSymbol, galoisSymbolUnmod_baseChange]

/-- Underlying $\mathbb{Z}$-bilinear map $(\alpha, x) \mapsto \alpha \cdot \hat{h}_{F, p}(x)$ for
a prime $p$ invertible in $F$. -/
@[expose]
noncomputable def pAdicTateSymbolBilinear (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) :
    ℤ_[p] →ₗ[ℤ] MilnorKGroup F 2 →ₗ[ℤ] CohomInverseLimit F p :=
  LinearMap.mk₂ ℤ (fun (α : ℤ_[p]) (x : MilnorKGroup F 2) ↦ α • pAdicTateSymbol F p hp x)
    (fun α₁ α₂ x ↦ add_smul α₁ α₂ _)
    (fun k α x ↦ by rw [zsmul_eq_mul, mul_smul, intCast_smul_cohomInverseLimit])
    (fun α x₁ x₂ ↦ by rw [map_add, smul_add])
    (fun k α x ↦ by
      rw [map_zsmul, ← intCast_smul_cohomInverseLimit F p k, ← mul_smul, mul_comm, mul_smul,
        intCast_smul_cohomInverseLimit])

/-- **The $\mathbb{Z}_p$-linear extension of the $p$-adic Tate symbol**
$\hat{h}^{\mathbb{Z}_p}_{F, p} : \mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{M}}(F) \to
\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ for a prime $p$ invertible in $F$. -/
@[expose]
noncomputable def pAdicTateSymbolLinear (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) :
    ℤ_[p] ⊗[ℤ] MilnorKGroup F 2 →ₗ[ℤ_[p]] CohomInverseLimit F p where
  toFun := TensorProduct.lift (pAdicTateSymbolBilinear F p hp)
  map_add' := map_add _
  map_smul' β t := by
    let L := TensorProduct.lift (pAdicTateSymbolBilinear F p hp)
    change L (β • t) = β • L t
    refine TensorProduct.inductionOn (motive := fun t ↦ L (β • t) = β • L t) t
      (fun α x ↦ ?_) fun u v hu hv ↦ ?_
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
      change (β * α) • pAdicTateSymbol F p hp x = β • (α • pAdicTateSymbol F p hp x)
      exact mul_smul β α _
    · rw [smul_add, map_add, map_add, smul_add, hu, hv]

/-- Evaluation of `pAdicTateSymbolLinear F p hp` on a pure tensor $\alpha \otimes x$. -/
@[simp, grind =]
theorem pAdicTateSymbolLinear_tmul (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) (α : ℤ_[p])
    (x : MilnorKGroup F 2) :
    pAdicTateSymbolLinear F p hp (α ⊗ₜ[ℤ] x) = α • pAdicTateSymbol F p hp x := by
  simp [pAdicTateSymbolLinear, pAdicTateSymbolBilinear]

/-- Evaluation of `pAdicTateSymbolLinear F p hp` on $1 \otimes x$ recovers
`pAdicTateSymbol F p hp x`. -/
theorem pAdicTateSymbolLinear_one_tmul (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F))
    (x : MilnorKGroup F 2) :
    pAdicTateSymbolLinear F p hp (1 ⊗ₜ[ℤ] x) = pAdicTateSymbol F p hp x := by
  rw [pAdicTateSymbolLinear_tmul, one_smul]

/-- Uniqueness of `pAdicTateSymbolLinear`: any $\mathbb{Z}_p$-linear map agreeing with
`pAdicTateSymbol` on $1 \otimes x$ equals `pAdicTateSymbolLinear`. -/
theorem pAdicTateSymbolLinear_unique (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F))
    {Ψ : ℤ_[p] ⊗[ℤ] MilnorKGroup F 2 →ₗ[ℤ_[p]] CohomInverseLimit F p}
    (hΨ : ∀ x : MilnorKGroup F 2, Ψ (1 ⊗ₜ[ℤ] x) = pAdicTateSymbol F p hp x) :
    Ψ = pAdicTateSymbolLinear F p hp := by
  refine LinearMap.ext fun t ↦ ?_
  refine TensorProduct.inductionOn
    (motive := fun t ↦ Ψ t = pAdicTateSymbolLinear F p hp t) t
    (fun α x ↦ ?_) fun u v hu hv ↦ by rw [map_add, map_add, hu, hv]
  have h1 : α ⊗ₜ[ℤ] x = α • ((1 : ℤ_[p]) ⊗ₜ[ℤ] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, map_smul, hΨ, pAdicTateSymbolLinear_one_tmul]

/-- At level $m = 1$, $H^2_{\mathrm{cont}}(G_F, \mu_1^{\otimes 2})$ is trivial (`Subsingleton`). -/
theorem subsingleton_cohom_kummerTensorSquare_of_eq_one {m : ℕ} (hm : m = 1) :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)) := by
  subst hm
  refine ⟨fun x y ↦ ?_⟩
  have hx := nsmul_cohom_kummerTensorSquare_eq_zero F 1 x
  have hy := nsmul_cohom_kummerTensorSquare_eq_zero F 1 y
  rw [one_nsmul] at hx hy
  exact hx.trans hy.symm

/-- The subgroup $\bigcap_{n \ge 1} p^n K_2^{\mathrm{M}}(F)$ of infinitely $p$-divisible elements
in $K_2^{\mathrm{M}}(F)$, indexed over `k : ℕ` via exponent `k + 1 ≥ 1`. -/
@[expose]
noncomputable def pPrimaryDivisibleSubgroup (p : ℕ) : AddSubgroup (MilnorKGroup F 2) :=
  ⨅ k : ℕ, (p ^ (k + 1)) • (⊤ : AddSubgroup (MilnorKGroup F 2))

/-- Membership characterization for `pPrimaryDivisibleSubgroup F p`: $x \in \bigcap_{n \ge 1}
p^n K_2^{\mathrm{M}}(F)$ iff for every $n \ge 1$ there exists $y \in K_2^{\mathrm{M}}(F)$ with
$p^n \cdot y = x$. -/
theorem mem_pPrimaryDivisibleSubgroup_iff {p : ℕ} {x : MilnorKGroup F 2} :
    x ∈ pPrimaryDivisibleSubgroup F p ↔
      ∀ n : ℕ, 1 ≤ n → ∃ y : MilnorKGroup F 2, (p ^ n) • y = x := by
  rw [pPrimaryDivisibleSubgroup, AddSubgroup.mem_iInf]
  refine ⟨fun h n hn ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := h (n - 1)
    exact ⟨y, by rwa [Nat.sub_add_cancel hn] at hy⟩
  · obtain ⟨y, hy⟩ := h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨y, trivial, hy⟩

/-- Kernel characterization: $x \in \ker(\hat{h}_{F, p})$ iff
$h^{\mathrm{unmod}}_{F, p^n}(x) = 0$ for every $n \ge 1$. -/
theorem mem_ker_pAdicTateSymbol_iff {p : ℕ} (hp : IsUnit (p : F)) {x : MilnorKGroup F 2} :
    x ∈ (pAdicTateSymbol F p hp).ker ↔
      ∀ n : ℕ, 1 ≤ n →
        galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x = 0 := by
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun hx n _ ↦ ?_, fun hx ↦ ?_⟩
  · have h := congrArg (cohomInverseLimitProj F p n) hx
    rw [cohomInverseLimitProj_pAdicTateSymbol, map_zero] at h
    exact h
  · refine cohomInverseLimit_ext F fun n ↦ ?_
    rw [map_zero, cohomInverseLimitProj_pAdicTateSymbol]
    cases n with
    | zero =>
      exact (subsingleton_cohom_kummerTensorSquare_of_eq_one F (pow_zero p)).elim _ _
    | succ k =>
      exact hx (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- Vanishing of `pAdicTateSymbol F p hp x` implies vanishing of the level-$1$ mod-$p$ Galois
symbol `galoisSymbol F p hp (Submodule.Quotient.mk x)`. -/
theorem galoisSymbol_eq_zero_of_pAdicTateSymbol_eq_zero {p : ℕ} (hp : IsUnit (p : F))
    {x : MilnorKGroup F 2} (hx : pAdicTateSymbol F p hp x = 0) :
    galoisSymbol F p hp (Submodule.Quotient.mk x) = 0 := by
  have h1 : galoisSymbolUnmod F (p ^ 1) (by simpa using hp.pow 1) x = 0 :=
    (mem_ker_pAdicTateSymbol_iff F hp).mp hx 1 le_rfl
  rw [galoisSymbol_mk]
  have aux : ∀ (m : ℕ) (hm : IsUnit (m : F)),
      m = p → galoisSymbolUnmod F m hm x = 0 → galoisSymbolUnmod F p hp x = 0 := by
    rintro m hm rfl h0
    exact h0
  exact aux (p ^ 1) _ (pow_one p) h1

/-- **Divisible subgroup inclusion**: $\bigcap_{n \ge 1} p^n K_2^{\mathrm{M}}(F) \subseteq
\ker(\hat{h}_{F, p})$ for every $p$ invertible in $F$. -/
theorem pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol (p : ℕ) (hp : IsUnit (p : F)) :
    pPrimaryDivisibleSubgroup F p ≤ (pAdicTateSymbol F p hp).ker := by
  intro x hx
  rw [mem_ker_pAdicTateSymbol_iff]
  intro n hn
  obtain ⟨y, rfl⟩ := (mem_pPrimaryDivisibleSubgroup_iff F).mp hx n hn
  rw [map_nsmul, nsmul_cohom_kummerTensorSquare_eq_zero]

/-- **Tate's kernel equality criterion**: if every mod-$p^n$ Galois symbol $h_{F, p^n}$ ($n \ge 1$)
is injective, then $\ker(\hat{h}_{F, p}) = \bigcap_{n \ge 1} p^n K_2^{\mathrm{M}}(F)$. -/
theorem ker_pAdicTateSymbol_eq_pPrimaryDivisibleSubgroup_of_injective (p : ℕ) (hp : IsUnit (p : F))
    (hinj : ∀ n : ℕ, 1 ≤ n →
      Function.Injective (galoisSymbol F (p ^ n) (by simpa using hp.pow n))) :
    (pAdicTateSymbol F p hp).ker = pPrimaryDivisibleSubgroup F p := by
  refine le_antisymm (fun x hx ↦ ?_) (pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol F p hp)
  rw [mem_pPrimaryDivisibleSubgroup_iff]
  intro n hn
  have hx_n := (mem_ker_pAdicTateSymbol_iff F hp).mp hx n hn
  have hker := (ker_galoisSymbolUnmod_eq_iff_injective (by simpa using hp.pow n)).mpr (hinj n hn)
  have hmem : x ∈ LinearMap.ker (galoisSymbolUnmod F (p ^ n)
      (by simpa using hp.pow n)).toIntLinearMap := hx_n
  rw [hker] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  rw [DistribSMul.toLinearMap_apply, natCast_zsmul] at hy
  exact ⟨y, hy⟩

end InverseLimitConstruction

/-! ### 3. Mod-$2$ Norm Criterion and Concrete Witnesses over $\mathbb{R}$ and $\mathbb{Q}$ -/

section ModTwoAndRationalWitnesses

section ModTwoGeneral

attribute [local instance] TopRep.distribMulAction

/-- Continuity of the trivial $G_F$-action on `(trivialF2 (AbsoluteGaloisGroup F)).V`. -/
theorem continuousSMul_trivialF2 (F : Type*) [Field F] :
    ContinuousSMul (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V :=
  (isSmoothDiscrete_trivialF2 (AbsoluteGaloisGroup F)).continuousSMul

attribute [local instance] continuousSMul_trivialF2

variable (F : Type*) [Field F] [Invertible (2 : F)]

omit [Invertible (2 : F)] in
/-- Triviality of the diagonal $G_F$-action on $\mu_2^{\otimes 2}$. -/
@[simp]
theorem mu2Tensor_smul_eq_self (g : AbsoluteGaloisGroup F) (z : KummerTensorSquare F 2) :
    g • z = z := by
  refine inductionOn F 2 (motive := fun z ↦ g • z = z) z
    (fun x y ↦ by rw [smul_tmul, mu2_smul_eq_self, mu2_smul_eq_self])
    fun a b ha hb ↦ by rw [smul_add, ha, hb]

/-- Canonical additive equivalence $\mu_2(F^{\mathrm{s}})^{\otimes 2} \simeq_+ \mathbb{F}_2$
identifying `KummerTensorSquare F 2` with the trivial $\mathbb{F}_2$ coefficient carrier
`(trivialF2 (AbsoluteGaloisGroup F)).V`. -/
@[expose]
noncomputable def mu2TensorEquivTrivialF2 :
    KummerTensorSquare F 2 ≃+ (trivialF2 (AbsoluteGaloisGroup F)).V :=
  let eLin : KummerCoeff F 2 ≃ₗ[ZMod 2] ZMod 2 :=
    (mu2EquivZMod2 F).toLinearEquiv (ZMod.map_smul _)
  ((equivTensorProduct F 2).trans
    ((TensorProduct.congr eLin eLin).trans
      (TensorProduct.lid (ZMod 2) (ZMod 2)))).toAddEquiv.trans
    (trivialF2Equiv (AbsoluteGaloisGroup F)).symm

/-- Evaluation of `mu2TensorEquivTrivialF2 F` on pure tensors intertwines
`kummerTensorPairing F 2` with `trivialF2Pairing (AbsoluteGaloisGroup F)`. -/
@[simp]
theorem mu2TensorEquivTrivialF2_tmul (x y : KummerCoeff F 2) :
    mu2TensorEquivTrivialF2 F (tmul F 2 x y) =
      trivialF2Pairing (AbsoluteGaloisGroup F) (kummerCoeffEquiv F x) (kummerCoeffEquiv F y) := by
  apply (trivialF2Equiv (AbsoluteGaloisGroup F)).injective
  simp [mu2TensorEquivTrivialF2, trivialF2Pairing_apply, smul_eq_mul]

/-- $G_F$-equivariance of `mu2TensorEquivTrivialF2 F`. -/
theorem mu2TensorEquivTrivialF2_equivariant (g : AbsoluteGaloisGroup F)
    (z : KummerTensorSquare F 2) :
    mu2TensorEquivTrivialF2 F (g • z) = g • mu2TensorEquivTrivialF2 F z := by
  have htriv : g • mu2TensorEquivTrivialF2 F z = mu2TensorEquivTrivialF2 F z :=
    trivialF2_ρ_apply_apply (AbsoluteGaloisGroup F) g _
  rw [mu2Tensor_smul_eq_self, htriv]

/-- Additive equivalence induced by an equality of objects in `TopModuleCat ℤ`. -/
@[expose]
def topModuleEqToAddEquiv {X Y : TopModuleCat ℤ} (h : X = Y) : X ≃+ Y where
  toFun := (CategoryTheory.eqToHom h).hom
  invFun := (CategoryTheory.eqToHom h.symm).hom
  left_inv y := by
    subst h
    rfl
  right_inv y := by
    subst h
    rfl
  map_add' := map_add (CategoryTheory.eqToHom h).hom

/-- Pointwise evaluation of `topModuleEqToAddEquiv`. -/
@[simp]
theorem topModuleEqToAddEquiv_apply {X Y : TopModuleCat ℤ} (h : X = Y) (x : X) :
    topModuleEqToAddEquiv h x = (CategoryTheory.eqToHom h).hom x :=
  rfl

/-- Canonical additive isomorphism $H^2_{\mathrm{cont}}(G_F, \mu_2^{\otimes 2}) \simeq_+
H^2_{\mathrm{cont}}(G_F, \mathbb{F}_2)$. -/
@[expose]
noncomputable def cohomMu2TensorAddEquivCohomF2 :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F 2) ≃+
      continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup F)) :=
  (explicitCoeff2Equiv (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
    (mu2TensorEquivTrivialF2 F) continuous_of_discreteTopology continuous_of_discreteTopology
    (mu2TensorEquivTrivialF2_equivariant F)).trans
    ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (trivialF2 (AbsoluteGaloisGroup F)).V).trans
      (topModuleEqToAddEquiv
        (congrArg (continuousCohomology 2)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))))

/-- Pointwise evaluation of `cohomMu2TensorAddEquivCohomF2 F`. -/
theorem cohomMu2TensorAddEquivCohomF2_apply
    (c : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)) :
    cohomMu2TensorAddEquivCohomF2 F c =
      (CategoryTheory.eqToHom (congrArg (continuousCohomology 2)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V
          (explicitCoeff2Equiv (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
            (mu2TensorEquivTrivialF2 F) continuous_of_discreteTopology
            continuous_of_discreteTopology (mu2TensorEquivTrivialF2_equivariant F) c)) := by
  rw [cohomMu2TensorAddEquivCohomF2, AddEquiv.trans_apply, AddEquiv.trans_apply,
    topModuleEqToAddEquiv_apply]

/-- `cohomMu2TensorAddEquivCohomF2 F` carries $h^{\mathrm{unmod}}_{F, 2}(\{a, b\})$ to the mod-$2$
Kummer cup product `[a] ∪ [b]` in $H^2_{\mathrm{cont}}(G_F, \mathbb{F}_2)$. -/
theorem cohomMu2TensorAddEquivCohomF2_galoisSymbolUnmod (a b : Fˣ) :
    cohomMu2TensorAddEquivCohomF2 F
        (galoisSymbolUnmod F 2 (isUnit_of_invertible (2 : F)) (symbol₂ a b)) =
      (trivialF2TopPairing (AbsoluteGaloisGroup F)).cup 1 1 (kummerClass a) (kummerClass b) := by
  let hcK : Continuous (kummerCoeffEquiv F) := continuous_of_discreteTopology
  let hcT : Continuous (mu2TensorEquivTrivialF2 F) := continuous_of_discreteTopology
  have ha : kummerClass a =
      (CategoryTheory.eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V
          (explicitCoeff1Equiv (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
            hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
            (kummerMap F 2 (isUnit_of_invertible (2 : F)) a).toAdd)) := by
    rw [kummerClass_def, explicitIso_kummerMap, kummerCohomMap_explicitH1]
  have hb : kummerClass b =
      (CategoryTheory.eqToHom (congrArg (continuousCohomology 1)
          (ofDiscreteModule_trivialF2 (AbsoluteGaloisGroup F)))).hom
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (trivialF2 (AbsoluteGaloisGroup F)).V
          (explicitCoeff1Equiv (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
            hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
            (kummerMap F 2 (isUnit_of_invertible (2 : F)) b).toAdd)) := by
    rw [kummerClass_def, explicitIso_kummerMap, kummerCohomMap_explicitH1]
  have hcup := trivialF2TopPairing_cup_one_one_explicitH1 (AbsoluteGaloisGroup F)
    (explicitCoeff1Equiv (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
      hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
      (kummerMap F 2 (isUnit_of_invertible (2 : F)) a).toAdd)
    (explicitCoeff1Equiv (AbsoluteGaloisGroup F) (KummerCoeff F 2) (kummerCoeffEquiv F)
      hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
      (kummerMap F 2 (isUnit_of_invertible (2 : F)) b).toAdd)
  rw [← ha, ← hb] at hcup
  rw [cohomMu2TensorAddEquivCohomF2_apply, hcup]
  refine congrArg _ (congrArg _ ?_)
  have h1 := congrArg
    (explicitCoeff2Equiv (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
      (mu2TensorEquivTrivialF2 F) hcT continuous_of_discreteTopology
      (mu2TensorEquivTrivialF2_equivariant F))
    (galoisSymbolUnmod_symbol₂ (isUnit_of_invertible (2 : F)) a b)
  have h2 := explicitCoeff2Equiv_apply (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
    (mu2TensorEquivTrivialF2 F) hcT continuous_of_discreteTopology
    (mu2TensorEquivTrivialF2_equivariant F)
    (kummerCupSymbol F 2 (isUnit_of_invertible (2 : F)) a b)
  have h2b := congrArg
    (explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F 2)
      { (mu2TensorEquivTrivialF2 F).toAddMonoidHom with
        map_smul' := mu2TensorEquivTrivialF2_equivariant F } hcT)
    (kummerCupSymbol_def F 2 (isUnit_of_invertible (2 : F)) a b)
  have h3 := explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F 2)
    (KummerCoeff F 2) (KummerTensorSquare F 2) (trivialF2 (AbsoluteGaloisGroup F)).V
    (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
    (kummerTensorPairing F 2) continuous_of_discreteTopology (kummerTensorPairing_smul F 2)
    (trivialF2Pairing (AbsoluteGaloisGroup F)) continuous_of_discreteTopology
    (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F))
    { (kummerCoeffEquiv F).toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant F }
    { (kummerCoeffEquiv F).toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant F }
    { (mu2TensorEquivTrivialF2 F).toAddMonoidHom with
      map_smul' := mu2TensorEquivTrivialF2_equivariant F }
    hcK hcK hcT (fun x y ↦ mu2TensorEquivTrivialF2_tmul F x y)
    (kummerMap F 2 (isUnit_of_invertible (2 : F)) a).toAdd
    (kummerMap F 2 (isUnit_of_invertible (2 : F)) b).toAdd
  have h4a := explicitCoeff1Equiv_apply (AbsoluteGaloisGroup F) (KummerCoeff F 2)
    (kummerCoeffEquiv F) hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
    (kummerMap F 2 (isUnit_of_invertible (2 : F)) a).toAdd
  have h4b := explicitCoeff1Equiv_apply (AbsoluteGaloisGroup F) (KummerCoeff F 2)
    (kummerCoeffEquiv F) hcK continuous_of_discreteTopology (kummerCoeffEquiv_equivariant F)
    (kummerMap F 2 (isUnit_of_invertible (2 : F)) b).toAdd
  have h4 := congrArg₂
    (fun u v ↦ explicitCup11 (AbsoluteGaloisGroup F) (trivialF2 (AbsoluteGaloisGroup F)).V
      (trivialF2 (AbsoluteGaloisGroup F)).V (trivialF2 (AbsoluteGaloisGroup F)).V
      (trivialF2Pairing (AbsoluteGaloisGroup F)) continuous_of_discreteTopology
      (trivialF2Pairing_smul_smul (AbsoluteGaloisGroup F)) u v)
    h4a.symm h4b.symm
  exact ((h1.trans h2).trans h2b).trans (h3.trans h4)

/-- **Mod-$2$ Galois symbol quaternion-norm criterion**: over any field $F$ in which $2$ is
invertible, $h_{F, 2}(\overline{\{a, b\}}) = 0$ iff $b = x^2 - a y^2$ has a solution in $F$. -/
theorem galoisSymbol_two_symbol₂_eq_zero_iff (a b : Fˣ) :
    galoisSymbol F 2 (isUnit_of_invertible (2 : F)) (Submodule.Quotient.mk (symbol₂ a b)) = 0 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2 := by
  rw [galoisSymbol_mk, ← (cohomMu2TensorAddEquivCohomF2 F).map_eq_zero_iff,
    cohomMu2TensorAddEquivCohomF2_galoisSymbolUnmod, cup_kummerClass_eq_zero_iff]

/-- **Mod-$2$ Galois symbol Hilbert-symbol criterion**: $h_{F, 2}(\overline{\{a, b\}}) = 0$ iff the
norm-equation Hilbert symbol $(a, b)_F$ equals $+1$. -/
theorem galoisSymbol_two_symbol₂_eq_zero_iff_hilbertSymbol (a b : Fˣ) :
    galoisSymbol F 2 (isUnit_of_invertible (2 : F)) (Submodule.Quotient.mk (symbol₂ a b)) = 0 ↔
      hilbertSymbol a b = 1 :=
  (galoisSymbol_two_symbol₂_eq_zero_iff F a b).trans (hilbertSymbol_eq_one_iff a b).symm

end ModTwoGeneral

/-- Over $\mathbb{R}$, the mod-$2$ Galois symbol evaluates nontrivially on $\{-1, -1\}$:
$h_{\mathbb{R}, 2}(\overline{\{-1, -1\}}) \neq 0$. -/
theorem galoisSymbol_real_two_neg_one_ne_zero :
    galoisSymbol ℝ 2 (by norm_num) (Submodule.Quotient.mk (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ))) ≠ 0 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  change galoisSymbol ℝ 2 (isUnit_of_invertible (2 : ℝ))
      (Submodule.Quotient.mk (symbol₂ (-1 : ℝˣ) (-1 : ℝˣ))) ≠ 0
  rw [Ne, galoisSymbol_two_symbol₂_eq_zero_iff]
  rintro ⟨x, y, hxy⟩
  have hneg : ((-1 : ℝˣ) : ℝ) = -1 := by norm_num
  rw [hneg] at hxy
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Over $\mathbb{Q}$, the mod-$2$ Galois symbol evaluates nontrivially on $\{-1, -1\}$:
$h_{\mathbb{Q}, 2}(\overline{\{-1, -1\}}) \neq 0$. -/
theorem galoisSymbol_rat_two_neg_one_ne_zero :
    galoisSymbol ℚ 2 (by norm_num) (Submodule.Quotient.mk (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ))) ≠ 0 := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  change galoisSymbol ℚ 2 (isUnit_of_invertible (2 : ℚ))
      (Submodule.Quotient.mk (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ))) ≠ 0
  rw [Ne, galoisSymbol_two_symbol₂_eq_zero_iff]
  rintro ⟨x, y, hxy⟩
  have hneg : ((-1 : ℚˣ) : ℚ) = -1 := by norm_num
  rw [hneg] at hxy
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- **Concrete $2$-adic inverse-limit witness over $\mathbb{Q}$**:
$\hat{h}_{\mathbb{Q}, 2}(\{-1, -1\}) \neq 0$ in
$\varprojlim_n H^2_{\mathrm{cont}}(G_{\mathbb{Q}}, \mu_{2^n}^{\otimes 2})$. -/
theorem pAdicTateSymbol_rat_two_neg_one_ne_zero :
    pAdicTateSymbol ℚ 2 (by norm_num) (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 := fun h0 ↦
  galoisSymbol_rat_two_neg_one_ne_zero
    (galoisSymbol_eq_zero_of_pAdicTateSymbol_eq_zero ℚ (by norm_num) h0)

/-- **Concrete $\mathbb{Z}_2$-linearized Tate symbol witness over $\mathbb{Q}$**:
$\hat{h}^{\mathbb{Z}_2}_{\mathbb{Q}, 2}(1 \otimes \{-1, -1\}) \neq 0$. -/
theorem pAdicTateSymbolLinear_rat_two_neg_one_ne_zero :
    pAdicTateSymbolLinear ℚ 2 (by norm_num) (1 ⊗ₜ[ℤ] symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) ≠ 0 := by
  rw [pAdicTateSymbolLinear_one_tmul]
  exact pAdicTateSymbol_rat_two_neg_one_ne_zero

/-- $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ does not lie in the $2$-divisible subgroup
$\bigcap_{n \ge 1} 2^n K_2^{\mathrm{M}}(\mathbb{Q})$. -/
theorem symbol₂_neg_one_notMem_pPrimaryDivisibleSubgroup_rat_two :
    symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) ∉ pPrimaryDivisibleSubgroup ℚ 2 := fun hmem ↦
  pAdicTateSymbol_rat_two_neg_one_ne_zero
    (pPrimaryDivisibleSubgroup_le_ker_pAdicTateSymbol ℚ 2 (by norm_num) hmem)

/-- **Prime-to-$p$ torsion witness over $\mathbb{Q}$ for odd primes $p$**: the symbol
$\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ is nonzero, yet maps to $0$ under the $p$-adic
inverse-limit Tate symbol $\hat{h}_{\mathbb{Q}, p}$ for every odd prime $p$. -/
theorem pAdicTateSymbol_rat_odd_neg_one_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) ≠ 0 ∧
      pAdicTateSymbol ℚ p (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))
        (symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) = 0 := by
  refine ⟨symbol₂_neg_one_ne_zero_rat, cohomInverseLimit_ext ℚ fun n ↦ ?_⟩
  rw [cohomInverseLimitProj_pAdicTateSymbol_eq_galoisSymbol, map_zero]
  exact (galoisSymbol_prime_pow_neg_one_of_odd hp hp2
    (IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) n (-1 : ℚˣ)).1

/-- After base change to $\mathbb{Z}_p$ for an odd prime $p$, the $2$-torsion element
$\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ vanishes already in
$\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{M}}(\mathbb{Q})$:
$1 \otimes \{-1, -1\} = 0$. -/
theorem one_tmul_symbol₂_neg_one_eq_zero_of_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (1 : ℤ_[p]) ⊗ₜ[ℤ] symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) = 0 := by
  have hp : p.Prime := Fact.out
  have hcop : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  have hnorm : ‖((2 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hcop
  have hu : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    simpa using hnorm
  obtain ⟨u, hu_eq⟩ := hu
  have hmul : (↑u⁻¹ : ℤ_[p]) * ((2 : ℤ) : ℤ_[p]) = 1 := by
    change (↑u⁻¹ : ℤ_[p]) * (2 : ℤ_[p]) = 1
    rw [← hu_eq, Units.inv_mul]
  calc
    (1 : ℤ_[p]) ⊗ₜ[ℤ] symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)
      = ((↑u⁻¹ : ℤ_[p]) * ((2 : ℤ) : ℤ_[p])) ⊗ₜ[ℤ] symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) := by rw [hmul]
    _ = ((2 : ℤ) • (↑u⁻¹ : ℤ_[p])) ⊗ₜ[ℤ] symbol₂ (-1 : ℚˣ) (-1 : ℚˣ) := by
          rw [zsmul_eq_mul, mul_comm]
    _ = (↑u⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] ((2 : ℤ) • symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) :=
          TensorProduct.smul_tmul (2 : ℤ) (↑u⁻¹ : ℤ_[p]) _
    _ = 0 := by rw [two_zsmul_symbol₂_self, TensorProduct.tmul_zero]

end ModTwoAndRationalWitnesses

/-! ### 4. Characteristic-$p$ Collapse and Sharpness Counterexamples -/

section CharacteristicPSharpness

/-- In characteristic $p$, every $p$-power Kummer coefficient module $\mu_{p^n}(F^{\mathrm{s}})$ is
trivial (`Subsingleton`). -/
theorem subsingleton_kummerCoeff_pow_of_charP (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (n : ℕ) : Subsingleton (KummerCoeff F (p ^ n)) := by
  have hcharS : CharP (SeparableClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective p
  have hexp : ExpChar (SeparableClosure F) p := ExpChar.prime Fact.out
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : KummerCoeff F (p ^ n), z = 0 := fun z ↦ by
    have hz : (z.toMul : (SeparableClosure F)ˣ) ∈
        rootsOfUnity (p ^ n * 1) (SeparableClosure F) := by
      simpa only [mul_one] using z.toMul.2
    rw [mem_rootsOfUnity_prime_pow_mul_iff (SeparableClosure F) p n 1, rootsOfUnity_one,
      Subgroup.mem_bot] at hz
    exact Additive.toMul.injective (Subtype.ext hz)
  exact (hzero x).trans (hzero y).symm

/-- In characteristic $p$, every $p$-power Kummer tensor square $\mu_{p^n}^{\otimes 2}$ is
trivial. -/
theorem subsingleton_kummerTensorSquare_pow_of_charP (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (n : ℕ) : Subsingleton (KummerTensorSquare F (p ^ n)) := by
  have hsub := subsingleton_kummerCoeff_pow_of_charP F p n
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  have hzero : ∀ z : KummerTensorSquare F (p ^ n), z = 0 := fun z ↦
    inductionOn F (p ^ n) (motive := fun z ↦ z = 0) z
      (fun x _ ↦ by rw [hsub.elim x 0, zero_tmul_kummer])
      fun _ _ ha hb ↦ by rw [ha, hb, add_zero]
  exact (hzero z₁).trans (hzero z₂).symm

/-- In characteristic $p$, $H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2}) = 0$ for every
$n \in \mathbb{N}$. -/
theorem subsingleton_cohom_kummerTensorSquare_pow_of_charP (F : Type*) [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (n : ℕ) :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ n))) := by
  have hsub := subsingleton_kummerTensorSquare_pow_of_charP F p n
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  have hzero : ∀ c : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F (p ^ n)), c = 0 := fun c ↦ by
    induction c using QuotientAddGroup.induction_on with
    | H z =>
      have hz : z = 0 := Subtype.ext (funext fun q ↦ hsub.elim (z.1 q) 0)
      rw [hz, QuotientAddGroup.mk_zero]
  exact (hzero c₁).trans (hzero c₂).symm

private lemma subsingleton_cohom_kummerTensorSquare_of_charP (F : Type*) [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F p)) := by
  have h1 := subsingleton_cohom_kummerTensorSquare_pow_of_charP F p 1
  rwa [pow_one] at h1

/-- In characteristic $p$, the entire inverse limit
$\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{p^n}^{\otimes 2})$ vanishes (`Subsingleton`). -/
theorem subsingleton_cohomInverseLimit_of_charP (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] : Subsingleton (CohomInverseLimit F p) :=
  ⟨fun _ _ ↦ cohomInverseLimit_ext F fun n ↦
    (subsingleton_cohom_kummerTensorSquare_pow_of_charP F p n).elim _ _⟩

/-- Over any finite field $F$ of characteristic $p$, both
$K_2^{\mathrm{M}}(F) / p K_2^{\mathrm{M}}(F)$ and $H^2_{\mathrm{cont}}(G_F, \mu_p^{\otimes 2})$
vanish simultaneously. -/
theorem finiteField_charP_both_subsingleton (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    Subsingleton (QuotSMulTop (p : ℤ) (MilnorKGroup F 2)) ∧
      Subsingleton (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F p)) := by
  have : Fact (2 ≤ 2) := ⟨le_rfl⟩
  exact ⟨Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _),
    subsingleton_cohom_kummerTensorSquare_of_charP F p⟩

private lemma charP_laurentSeries (K : Type*) [Field K] (p : ℕ) [CharP K p] :
    CharP (LaurentSeries K) p := by
  refine ⟨fun n ↦ ?_⟩
  have hinj : Function.Injective (HahnSeries.C : K →+* LaurentSeries K) :=
    HahnSeries.C_injective
  rw [← map_natCast HahnSeries.C, map_eq_zero_iff HahnSeries.C hinj, CharP.cast_eq_zero_iff K p]

/-- Over $\mathbb{F}_p((t))$ (`LaurentSeries (ZMod p)`) for any odd prime $p$, $K_2^{\mathrm{M}}$
is nontrivial, whereas $H^2_{\mathrm{cont}}(G_{\mathbb{F}_p((t))}, \mu_p^{\otimes 2}) = 0$. -/
theorem nontrivial_milnorKGroup_laurentSeries_zmod_of_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    CharP (LaurentSeries (ZMod p)) p ∧
      Nontrivial (MilnorKGroup (LaurentSeries (ZMod p)) 2) ∧
      Subsingleton (H2 (AbsoluteGaloisGroup (LaurentSeries (ZMod p)))
        (KummerTensorSquare (LaurentSeries (ZMod p)) p)) := by
  have hchar : CharP (LaurentSeries (ZMod p)) p := charP_laurentSeries (ZMod p) p
  have hp : p.Prime := Fact.out
  have hneg1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod p) = 1 := congrArg Units.val h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  let eRes : (IsLocalRing.ResidueField (PowerSeries (ZMod p)))ˣ ≃* (ZMod p)ˣ :=
    Units.mapEquiv (PowerSeries.residueFieldOfPowerSeries (k := ZMod p)).toMulEquiv
  obtain ⟨z, hz⟩ := tameHom_surjective (PowerSeries (ZMod p)) (LaurentSeries (ZMod p))
    (eRes.symm (-1 : (ZMod p)ˣ))
  have hz_ne : Multiplicative.toAdd z ≠ 0 := by
    intro h0
    have h1 : tameHom (PowerSeries (ZMod p)) (LaurentSeries (ZMod p)) z = 1 := by
      rw [← ofAdd_toAdd z, h0, ofAdd_zero, map_one]
    rw [hz] at h1
    exact hneg1 (eRes.symm.injective (h1.trans (map_one eRes.symm).symm))
  exact ⟨hchar, ⟨⟨Multiplicative.toAdd z, 0, hz_ne⟩⟩,
    subsingleton_cohom_kummerTensorSquare_of_charP (LaurentSeries (ZMod p)) p⟩

private lemma hahnSeries_order_pow {K : Type*} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) :
    ∀ k : ℕ, (f ^ k).order = k • f.order
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k hf) hf, hahnSeries_order_pow hf k,
      succ_nsmul]

/-- **Characteristic-$p$ sharpness counterexample for
$K_2^{\mathrm{M}}(F) / p K_2^{\mathrm{M}}(F)$** (valid for **every** prime $p$, including $p = 2$):
over the characteristic-$p$ iterated Laurent series field $F = \mathbb{F}_p((u))((T))$, the mod-$p$
Milnor $K_2$ quotient $K_2^{\mathrm{M}}(F) / p K_2^{\mathrm{M}}(F)$ is nontrivial, whereas
$H^2_{\mathrm{cont}}(G_F, \mu_p^{\otimes 2}) = 0$. -/
theorem nontrivial_quotSMulTop_milnorKGroup_iteratedLaurent_charP (p : ℕ) [Fact p.Prime] :
    let F := LaurentSeries (LaurentSeries (ZMod p))
    CharP F p ∧ ¬ IsUnit (p : F) ∧
      Nontrivial (QuotSMulTop (p : ℤ) (MilnorKGroup F 2)) ∧
      Subsingleton (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F p)) := by
  let κ := LaurentSeries (ZMod p)
  let F := LaurentSeries κ
  have hcharκ : CharP κ p := charP_laurentSeries (ZMod p) p
  have hcharF : CharP F p := charP_laurentSeries κ p
  have hnot_unit : ¬ IsUnit (p : F) := by
    rw [CharP.cast_eq_zero F p]
    exact not_isUnit_zero
  let u : κˣ :=
    { val := HahnSeries.single (1 : ℤ) (1 : ZMod p)
      inv := HahnSeries.single (-1 : ℤ) (1 : ZMod p)
      val_inv := by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one]
      inv_val := by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one] }
  have hu_not_pow : ¬ ∃ g : κˣ, g ^ p = u := by
    rintro ⟨g, hg⟩
    have hpow_ord : ((g ^ p : κˣ) : κ).order = p • (g : κ).order := by
      rw [Units.val_pow_eq_pow_val]
      exact hahnSeries_order_pow g.ne_zero p
    have hu_ord : (u : κ).order = 1 :=
      HahnSeries.order_single (one_ne_zero : (1 : ZMod p) ≠ 0)
    have heq : (p : ℤ) * (g : κ).order = 1 := by
      simpa [nsmul_eq_mul, hu_ord] using
        hpow_ord.symm.trans (congrArg HahnSeries.order (congrArg Units.val hg))
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    rcases le_or_gt (g : κ).order 0 with hle | hgt
    · nlinarith
    · have hge1 : (1 : ℤ) ≤ (g : κ).order := hgt
      nlinarith
  let eRes : (IsLocalRing.ResidueField (PowerSeries κ))ˣ ≃* κˣ :=
    Units.mapEquiv (PowerSeries.residueFieldOfPowerSeries (k := κ)).toMulEquiv
  obtain ⟨z, hz⟩ := tameHom_surjective (PowerSeries κ) F (eRes.symm u)
  have hmk_ne : (Submodule.Quotient.mk (Multiplicative.toAdd z) :
      QuotSMulTop (p : ℤ) (MilnorKGroup F 2)) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨w, -, hw⟩ := h0
    rw [DistribSMul.toLinearMap_apply] at hw
    apply hu_not_pow
    refine ⟨eRes (tameHom (PowerSeries κ) F (Multiplicative.ofAdd w)), ?_⟩
    apply eRes.symm.injective
    rw [map_pow, MulEquiv.symm_apply_apply, ← map_pow, ← ofAdd_nsmul, ← natCast_zsmul, hw,
      ofAdd_toAdd, hz]
  exact ⟨hcharF, hnot_unit, ⟨⟨Submodule.Quotient.mk (Multiplicative.toAdd z), 0, hmk_ne⟩⟩,
    subsingleton_cohom_kummerTensorSquare_of_charP F p⟩

/-- **Sharpness of $(p : F) \in F^\times$**: for every prime $p$, over the characteristic-$p$ field
$F = \mathbb{F}_p((u))((T))$, no injective function (in particular no injective group homomorphism)
exists from $K_2^{\mathrm{M}}(F) / p K_2^{\mathrm{M}}(F)$ into
$H^2_{\mathrm{cont}}(G_F, \mu_p^{\otimes 2})$. -/
theorem not_exists_injective_quotSMulTop_to_cohom_charP (p : ℕ) [Fact p.Prime] :
    let F := LaurentSeries (LaurentSeries (ZMod p))
    ¬ ∃ f : QuotSMulTop (p : ℤ) (MilnorKGroup F 2) →
        H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F p),
      Function.Injective f := by
  obtain ⟨_, _, hnt, hsub⟩ := nontrivial_quotSMulTop_milnorKGroup_iteratedLaurent_charP p
  dsimp only
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hxy⟩ := hnt
  exact hxy (hf (hsub.elim (f x) (f y)))

end CharacteristicPSharpness

end PaperLib.NumberTheory.Iwasawa.InverseLimitSymbol
