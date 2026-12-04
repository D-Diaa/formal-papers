module

public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.DwyerFriedlanderChern
public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.SouleEtaleSynthesis
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.TateTwistTower
public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent

/-!
# Garland–Quillen Finiteness Synthesis and Surjectivity of the Odd-Prime Étale Chern Class

Following H. Garland (*Ann. of Math.* (2) **94** (1971), 534–548), D. Quillen (*Lecture Notes in
Math.* **341** (1973), 179–198), J. Tate (*Invent. Math.* **36** (1976), 257–274, Theorem 6.2),
C. Soulé (*Invent. Math.* **55** (1979), 251–295, Theorem 1), and W. G. Dwyer and
E. M. Friedlander (*Trans. Amer. Math. Soc.* **292** (1985), 247–280), this module synthesizes
tame-kernel localization, Tate's global Galois symbol, and projective-limit étale cohomology under
standard Lean axioms alone:

1. **Unconditional Prime-to-$p$ Localization Isomorphisms ($K_2^{\mathrm{tame}}(\mathcal{O}_F)$ vs
   $K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p})$)**: for every number field $F$ and rational prime
   $p$, the relative tame boundary cokernel along $S_p = \mathrm{primesAbovePrimeSet}\,F\,p$ is
   annihilated elementwise by integers coprime to $p$, inducing canonical unconditional isomorphisms
   on $p^m$-torsion, mod-$p^m$ quotients, and $\mathbb{Z}_p$-tensor completions between
   `algebraicK2TameKernel (𝓞 F) F` and `algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)`.
2. **Snake-Lemma Diagram Chase from Tate's Global Galois Symbol to Mod-$p^m$ Chern Surjectivity**:
   constructs the mod-$p^m$ $S$-integral étale Chern and Dwyer–Friedlander weight-$2$ maps on
   `algebraicK2STameKernel R F S`, establishes the 4-term mod-$p^m$ localization snake sequence,
   and proves by snake-lemma diagram chase that surjectivity of Tate's global Galois symbol
   $h_{F, p^m}$ plus injectivity of the local Kummer boundary comparison yields surjectivity onto
   unramified degree-$2$ cohomology (with kernel equal to $\mathrm{im}(\delta_{S, p^m})$ when
   $h_{F, p^m}$ is injective).
3. **Garland–Quillen Finiteness Synthesis and $p$-Adic Étale Chern Surjectivity**: constructs the
   $\mathbb{Z}_p$-linear $S$-integral and integral $p$-adic étale Chern maps, promotes finite
   generation (in particular Garland–Quillen finiteness) of $K_2^{\mathrm{tame}}(\mathcal{O}_F)$ and
   mod-$p^m$ surjectivity to surjectivity onto projective-limit cohomology and continuous $p$-adic
   Tate-twist cohomology `continuousCohomology 2 (TateTwistTower.padicTopRep χ 2)`, and proves via
   primary-component $\mathbb{Z}_p$-tensor surjectivity that finiteness of $K_2(\mathcal{O}_F)$
   yields an **untensored** surjective étale Chern homomorphism out of
   `Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` with finite target.
4. **Unconditional Rational Odd-Prime Producers and Dyadic $p = 2$ Sharpness**: over $\mathbb{Q}$,
   for every odd prime $p \neq 2$, `#K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}}) = 2` forces
   vanishing of $p^m$-torsion, mod-$p^m$ quotients, and $\mathbb{Z}_p$-tensors on both
   $K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}})$ and
   $K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}, S_p})$, contrasted with an explicit nontrivial
   $3$-adic producer on $\{\mathfrak{p}_3, \mathfrak{p}_7\}$ ($3 \mid 7 - 1$) and nontrivial dyadic
   $2$-adic completion (`Nat.card = 2`) at $p = 2$.

## Main declarations

* `Iwasawa.QuillenChernSurjection.algebraicK2TameToSTameLinear`,
  `Iwasawa.QuillenChernSurjection.algebraicK2TameKernelTorsionEquivSPrime`,
  `Iwasawa.QuillenChernSurjection.algebraicK2TameKernelModPowEquivSPrime`,
  `Iwasawa.QuillenChernSurjection.algebraicK2TameKernelPadicTensorEquivSPrime`.
* `Iwasawa.QuillenChernSurjection.algebraicK2SIntegralChernUnmod`,
  `Iwasawa.QuillenChernSurjection.algebraicK2SIntegralChernLevel`,
  `Iwasawa.QuillenChernSurjection.dwyerFriedlanderSIntegralChernLevel`,
  `Iwasawa.QuillenChernSurjection.sTameConnectingHom`,
  `Iwasawa.QuillenChernSurjection.tate_snake_chase_surjective_and_exact`.
* `Iwasawa.QuillenChernSurjection.algebraicK2SIntegralPadicChern`,
  `Iwasawa.QuillenChernSurjection.algebraicK2IntegralPadicChern`,
  `Iwasawa.QuillenChernSurjection.surjective_padicChern_of_fg_tameKernel`,
  `Iwasawa.QuillenChernSurjection.surjective_padicTopRepH2_of_fg_tameKernel`,
  `Iwasawa.QuillenChernSurjection.surjective_one_tmul_padicIntTensor_of_finite`,
  `Iwasawa.QuillenChernSurjection.exists_surjective_untensored_chern_of_finite_algebraicK2`.
* `Iwasawa.QuillenChernSurjection.oddPrime_subsingleton_rat_tameKernel_completions`,
  `Iwasawa.QuillenChernSurjection.ratThreeSevenModThreeProducer`,
  `Iwasawa.QuillenChernSurjection.ratThreeSevenPadicThreeTensorProducer`,
  `Iwasawa.QuillenChernSurjection.ratDyadicPadicTensorProducer`,
  `Iwasawa.QuillenChernSurjection.dyadic_nontrivial_and_card_padicTensor_rat_tameKernel`.
-/

public section

open PaperLib.Algebra.KTheory
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
open TauCeti.ContCohomology
open PaperLib PaperLib.Algebra.KTheory PaperLib.Iwasawa PaperLib.Iwasawa.TateTwistTower
open PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.ChernCokernel
open PaperLib.NumberTheory.Iwasawa.SouleEtaleSynthesis
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped DirectSum NumberField Pointwise TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection

universe u v

/-! ### Scoped Module and Topology Instances for Cohomology Towers and Tate Twists -/

/-- Scoped `ℤ_[p]`-module instance on `InverseLimitSymbol.CohomInverseLimit F p`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instModulePadicIntCohomInverseLimit (F : Type u) [Field F] (p : ℕ)
    [Fact p.Prime] :
    Module ℤ_[p] (InverseLimitSymbol.CohomInverseLimit F p) :=
  InverseLimitSymbol.instModulePadicIntCohomInverseLimit F p

/-- Scoped `ℤ_[p]`-scalar action on `ChernTwistDescent.ProjLim H r`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instProjLimPadicSMul (p : ℕ) [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} :
    SMul ℤ_[p] (ChernTwistDescent.ProjLim H r) :=
  ChernTwistDescent.projLimPadicSMul

/-- Scoped `ℤ_[p]`-module structure on `ChernTwistDescent.ProjLim H r`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instProjLimPadicModule (p : ℕ) [Fact p.Prime] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} :
    Module ℤ_[p] (ChernTwistDescent.ProjLim H r) :=
  ChernTwistDescent.projLimPadicModule

/-- Scoped `ZMod (p ^ n)`-module structure on `ChernTwistDescent.ModPowQuotient p K n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instModPowZModModule (p : ℕ) (K : Type u) [AddCommGroup K] (n : ℕ) :
    Module (ZMod (p ^ n)) (ChernTwistDescent.ModPowQuotient p K n) :=
  ChernTwistDescent.modPowZModModule p K n

/-- Scoped additive group instance on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instAddCommGroupModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    AddCommGroup (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instAddCommGroup χ r n

/-- Scoped discrete topology instance on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instTopologicalSpaceModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    TopologicalSpace (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instTopologicalSpace χ r n

/-- Scoped `DiscreteTopology` witness on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instDiscreteTopologyModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    DiscreteTopology (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instDiscreteTopology χ r n

/-- Scoped group scalar action on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instSMulGModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    SMul G (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instSMulG χ r n

/-- Scoped distributive group action on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instDistribMulActionGModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    DistribMulAction G (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instDistribMulActionG χ r n

/-- Scoped continuous group action on `CyclotomicTwist.ModPowTateTwist χ r n`
(`\label{def:qcs-opkf-padic-chern}`). -/
scoped instance instContinuousSMulGModPowTateTwist {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) :
    ContinuousSMul G (CyclotomicTwist.ModPowTateTwist χ r n) :=
  CyclotomicTwist.ModPowTateTwist.instContinuousSMulG χ r n

/-- Scoped primality witness `Fact (Nat.Prime 2)` (`\label{def:qcs-opkf-producers}`). -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Scoped primality witness `Fact (Nat.Prime 3)` (`\label{def:qcs-opkf-producers}`). -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨by decide⟩

/-- Scoped primality witness `Fact (Nat.Prime 7)` (`\label{def:qcs-opkf-producers}`). -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

/-! ### 1. Prime-to-$p$ Localization Isomorphisms ($K_2^{\mathrm{tame}}(\mathcal{O}_F)$ vs
$K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p})$) -/

section PrimeToPLocalization

/-- Vanishing of $p^m$-torsion, mod-$p^m$ quotients, and $\mathbb{Z}_p$-tensor product for any
abelian group whose elements are annihilated by integers coprime to $p$
(`\label{thm:qcs-opkf-coprime-localization}`). -/
theorem subsingleton_torsion_quot_padicTensor_of_coprime_ann {M : Type u} [AddCommGroup M]
    (p : ℕ) [hp : Fact p.Prime] (hann : ∀ x : M, ∃ k : ℕ, k.Coprime p ∧ k • x = 0) :
    (∀ m : ℕ, Subsingleton (Submodule.torsionBy ℤ M ((p ^ m : ℕ) : ℤ))) ∧
      (∀ m : ℕ, Subsingleton (QuotSMulTop ((p ^ m : ℕ) : ℤ) M)) ∧
      Subsingleton (ℤ_[p] ⊗[ℤ] M) := by
  have hdiv : ∀ (m : ℕ) (x : M),
      ∃ w : ℤ, ((p ^ m : ℕ) : ℤ) • (w • x) = x := fun m x ↦ by
    obtain ⟨k, hcop, hk0⟩ := hann x
    obtain ⟨u, w, huw⟩ := (hcop.pow_right m).isCoprime
    have hk_z : (k : ℤ) • x = 0 := by rw [natCast_zsmul, hk0]
    have hu_z : (u * (k : ℤ)) • x = 0 := by rw [mul_smul, hk_z, smul_zero]
    refine ⟨w, ?_⟩
    calc
      ((p ^ m : ℕ) : ℤ) • (w • x)
          = (w * ((p ^ m : ℕ) : ℤ)) • x := by rw [← mul_smul, mul_comm]
      _ = 0 + (w * ((p ^ m : ℕ) : ℤ)) • x := (zero_add _).symm
      _ = (u * (k : ℤ) + w * ((p ^ m : ℕ) : ℤ)) • x := by rw [← hu_z, ← add_smul]
      _ = (1 : ℤ) • x := by rw [huw]
      _ = x := one_smul ℤ x
  refine ⟨fun m ↦ ⟨fun x y ↦ Subtype.ext ?_⟩, fun m ↦ ⟨fun q₁ q₂ ↦ ?_⟩, ⟨fun t₁ t₂ ↦ ?_⟩⟩
  · have hx0 : x.1 = 0 := by
      obtain ⟨w, hw⟩ := hdiv m x.1
      rw [← hw, smul_comm, (Submodule.mem_torsionBy_iff _ _).mp x.2, smul_zero]
    have hy0 : y.1 = 0 := by
      obtain ⟨w, hw⟩ := hdiv m y.1
      rw [← hw, smul_comm, (Submodule.mem_torsionBy_iff _ _).mp y.2, smul_zero]
    exact hx0.trans hy0.symm
  · have hq0 : ∀ q : QuotSMulTop ((p ^ m : ℕ) : ℤ) M, q = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨w, hw⟩ := hdiv m x
      rw [← hw, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul (w • x) ((p ^ m : ℕ) : ℤ) ⊤ trivial
    exact (hq0 q₁).trans (hq0 q₂).symm
  · have ht0 : ∀ t : ℤ_[p] ⊗[ℤ] M, t = 0 := fun t ↦
      TensorProduct.inductionOn t
        (fun α x ↦ by
          obtain ⟨k, hcop, hk0⟩ := hann x
          have hndvd : ¬ p ∣ k := hp.out.coprime_iff_not_dvd.mp hcop.symm
          exact TauCeti.AddCommGroup.tmul_eq_zero_of_nsmul_eq_zero hndvd hk0 α)
        (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
    exact (ht0 t₁).trans (ht0 t₂).symm

/-- Canonical $p^m$-torsion isomorphism induced by an injective $\mathbb{Z}$-linear map whose
cokernel in an exact sequence is annihilated by integers coprime to $p$
(`\label{def:qcs-opkf-coprime-localization}`). -/
@[expose]
def torsionEquivOfCoprimeCokernel {A B Q : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Q] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] Q} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (p : ℕ) [Fact p.Prime]
    (hann : ∀ y : Q, ∃ k : ℕ, k.Coprime p ∧ k • y = 0) (m : ℕ) :
    Submodule.torsionBy ℤ A ((p ^ m : ℕ) : ℤ) ≃ₗ[ℤ]
      Submodule.torsionBy ℤ B ((p ^ m : ℕ) : ℤ) :=
  LinearEquiv.ofBijective (TauCeti.torsionByMap ((p ^ m : ℕ) : ℤ) f) <| by
    have hinj := TauCeti.injective_torsionByMap (r := ((p ^ m : ℕ) : ℤ)) hf
    have hex := TauCeti.exact_torsionByMap (r := ((p ^ m : ℕ) : ℤ)) hfg hf
    have hsub : Subsingleton (Submodule.torsionBy ℤ Q ((p ^ m : ℕ) : ℤ)) :=
      (subsingleton_torsion_quot_padicTensor_of_coprime_ann p hann).1 m
    refine ⟨hinj, fun y ↦ (hex y).mp (@Subsingleton.elim _ hsub _ _)⟩

/-- Canonical mod-$p^m$ quotient isomorphism induced by an injective $\mathbb{Z}$-linear map whose
cokernel in an exact sequence is annihilated by integers coprime to $p$
(`\label{def:qcs-opkf-coprime-localization}`). -/
@[expose]
def quotEquivOfCoprimeCokernel {A B Q : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Q] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] Q} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (p : ℕ) [Fact p.Prime]
    (hann : ∀ y : Q, ∃ k : ℕ, k.Coprime p ∧ k • y = 0) (m : ℕ) :
    QuotSMulTop ((p ^ m : ℕ) : ℤ) A ≃ₗ[ℤ] QuotSMulTop ((p ^ m : ℕ) : ℤ) B :=
  LinearEquiv.ofBijective (QuotSMulTop.map ((p ^ m : ℕ) : ℤ) f) <| by
    have hfg_res : Function.Exact f g.rangeRestrict := hfg.rangeRestrict
    have hann_res : ∀ y : LinearMap.range g, ∃ k : ℕ, k.Coprime p ∧ k • y = 0 := fun y ↦ by
      obtain ⟨k, hcop, hk0⟩ := hann y.1
      exact ⟨k, hcop, Subtype.ext hk0⟩
    obtain ⟨hsub_tors, hsub_quot, -⟩ :=
      subsingleton_torsion_quot_padicTensor_of_coprime_ann p hann_res
    have hex_left := TauCeti.exact_torsionByδ_quotSMulTop_map
      (r := ((p ^ m : ℕ) : ℤ)) hfg_res hf g.surjective_rangeRestrict
    have hex_right := QuotSMulTop.map_exact ((p ^ m : ℕ) : ℤ) hfg_res g.surjective_rangeRestrict
    have hinj : Function.Injective (QuotSMulTop.map ((p ^ m : ℕ) : ℤ) f) :=
      (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        obtain ⟨t, rfl⟩ := (hex_left q).mp hq
        rw [@Subsingleton.elim _ (hsub_tors m) t 0, map_zero]
    have hsurj : Function.Surjective (QuotSMulTop.map ((p ^ m : ℕ) : ℤ) f) := fun q ↦
      (hex_right q).mp (@Subsingleton.elim _ (hsub_quot m) _ _)
    exact ⟨hinj, hsurj⟩

/-- Canonical $\mathbb{Z}_p$-linear tensor isomorphism induced by an injective $\mathbb{Z}$-linear
map whose cokernel in an exact sequence is annihilated by integers coprime to $p$
(`\label{def:qcs-opkf-coprime-localization}`). -/
@[expose]
def padicTensorEquivOfCoprimeCokernel {A B Q : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup Q] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] Q} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (p : ℕ) [hp : Fact p.Prime]
    (hann : ∀ y : Q, ∃ k : ℕ, k.Coprime p ∧ k • y = 0) :
    (ℤ_[p] ⊗[ℤ] A) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] B) :=
  let kOf (b : B) : ℕ := (hann (g b)).choose
  let hkCop (b : B) : (kOf b).Coprime p := (hann (g b)).choose_spec.1
  let hkAnn (b : B) : kOf b • g b = 0 := (hann (g b)).choose_spec.2
  let hkUnit (b : B) : IsUnit ((kOf b : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_natCast_iff.mpr (hp.out.coprime_iff_not_dvd.mp (hkCop b).symm)
  let uOf (b : B) : ℤ_[p]ˣ := (hkUnit b).unit
  let hlift (b : B) : ∃ a : A, f a = kOf b • b :=
    (hfg (kOf b • b)).mp (by rw [map_nsmul, hkAnn b])
  let aOf (b : B) : A := (hlift b).choose
  let haOf (b : B) : f (aOf b) = kOf b • b := (hlift b).choose_spec
  let retPt (b : B) : ℤ_[p] ⊗[ℤ] A := (↑(uOf b)⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] aOf b
  let hcast_tmul : ∀ {M : Type u} [AddCommGroup M] (k : ℕ) (m : M),
      ((k : ℕ) : ℤ_[p]) ⊗ₜ[ℤ] m = (1 : ℤ_[p]) ⊗ₜ[ℤ] (k • m) := fun k m ↦ by
    have hk1 : ((k : ℕ) : ℤ_[p]) = (k : ℤ) • (1 : ℤ_[p]) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_one]
    rw [hk1, TensorProduct.smul_tmul, natCast_zsmul]
  let hindep : ∀ (b : B) (k : ℕ) (u : ℤ_[p]ˣ) (hu : (u : ℤ_[p]) = ((k : ℕ) : ℤ_[p]))
      (a : A) (ha : f a = k • b),
      retPt b = (↑u⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] a := fun b k u hu a ha ↦ by
    have hfa : f (k • aOf b) = f (kOf b • a) := by
      rw [map_nsmul, map_nsmul, haOf b, ha, ← mul_nsmul', ← mul_nsmul', mul_comm]
    have ha_eq : k • aOf b = kOf b • a := hf hfa
    refine ((u * uOf b).isUnit.smul_left_cancel).mp ?_
    change ((u : ℤ_[p]) * (uOf b : ℤ_[p])) • ((↑(uOf b)⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] aOf b) =
      ((u : ℤ_[p]) * (uOf b : ℤ_[p])) • ((↑u⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] a)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_assoc (u : ℤ_[p]), Units.mul_inv, mul_one,
      mul_comm (u : ℤ_[p]) (uOf b : ℤ_[p]), mul_assoc (uOf b : ℤ_[p]), Units.mul_inv, mul_one,
      hu, IsUnit.unit_spec (hkUnit b), hcast_tmul, hcast_tmul, ha_eq]
  let hcancel_left : ∀ (k₁ : ℕ) (u₁ u₂ : ℤ_[p]ˣ)
      (hu₁ : (u₁ : ℤ_[p]) = ((k₁ : ℕ) : ℤ_[p])) (a : A),
      ((↑u₂⁻¹ * ↑u₁⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] (k₁ • a)) = (↑u₂⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] a :=
    fun k₁ u₁ u₂ hu₁ a ↦ by
      have h1 : k₁ • a = (k₁ : ℤ) • a := (natCast_zsmul a k₁).symm
      rw [h1, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, ← hu₁,
        mul_left_comm (u₁ : ℤ_[p]) (↑u₂⁻¹ : ℤ_[p]) (↑u₁⁻¹ : ℤ_[p]),
        Units.mul_inv, mul_one]
  let retLin : B →ₗ[ℤ] (ℤ_[p] ⊗[ℤ] A) :=
    AddMonoidHom.toIntLinearMap
      { toFun := retPt
        map_zero' := by
          rw [hindep 0 1 1 (by simp) 0 (by simp), inv_one, Units.val_one,
            TensorProduct.tmul_zero]
        map_add' := fun b₁ b₂ ↦ by
          have hu_mul : ((uOf b₁ * uOf b₂ : ℤ_[p]ˣ) : ℤ_[p]) =
              ((kOf b₁ * kOf b₂ : ℕ) : ℤ_[p]) := by
            rw [Units.val_mul, IsUnit.unit_spec (hkUnit b₁), IsUnit.unit_spec (hkUnit b₂),
              Nat.cast_mul]
          have ha_add : f (kOf b₂ • aOf b₁ + kOf b₁ • aOf b₂) =
              (kOf b₁ * kOf b₂) • (b₁ + b₂) := by
            rw [map_add, map_nsmul, map_nsmul, haOf b₁, haOf b₂, smul_add,
              ← mul_nsmul', ← mul_nsmul', mul_comm (kOf b₂) (kOf b₁)]
          rw [hindep (b₁ + b₂) (kOf b₁ * kOf b₂) (uOf b₁ * uOf b₂) hu_mul _ ha_add,
            TensorProduct.tmul_add]
          congr 1
          · rw [mul_inv_rev, Units.val_mul, mul_comm (↑(uOf b₂)⁻¹ : ℤ_[p]) (↑(uOf b₁)⁻¹ : ℤ_[p])]
            exact hcancel_left (kOf b₂) (uOf b₂) (uOf b₁)
              (IsUnit.unit_spec (hkUnit b₂)) (aOf b₁)
          · rw [mul_inv_rev, Units.val_mul]
            exact hcancel_left (kOf b₁) (uOf b₁) (uOf b₂)
              (IsUnit.unit_spec (hkUnit b₁)) (aOf b₂) }
  let bil : ℤ_[p] →ₗ[ℤ_[p]] B →ₗ[ℤ] (ℤ_[p] ⊗[ℤ] A) :=
    { toFun := fun α ↦
        { toFun := fun b ↦ α • retLin b
          map_add' := fun b₁ b₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun n b ↦ by rw [map_smul, RingHom.id_apply, smul_comm α n] }
      map_add' := fun α₁ α₂ ↦ LinearMap.ext fun b ↦ add_smul α₁ α₂ (retLin b)
      map_smul' := fun c α ↦ LinearMap.ext fun b ↦ mul_smul c α (retLin b) }
  let fwd : (ℤ_[p] ⊗[ℤ] A) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] B) :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) f
  let bwd : (ℤ_[p] ⊗[ℤ] B) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] A) :=
    TensorProduct.AlgebraTensorModule.lift bil
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.restrictScalars_injective ℤ (TensorProduct.ext' fun α b ↦ by
      change fwd (α • retPt b) = α ⊗ₜ[ℤ] b
      rw [map_smul]
      change α • ((↑(uOf b)⁻¹ : ℤ_[p]) ⊗ₜ[ℤ] f (aOf b)) = α ⊗ₜ[ℤ] b
      rw [haOf b, ← natCast_zsmul b, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
        ← IsUnit.unit_spec (hkUnit b), mul_comm (uOf b : ℤ_[p]), Units.inv_mul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]))
    (LinearMap.restrictScalars_injective ℤ (TensorProduct.ext' fun α a ↦ by
      change α • retPt (f a) = α ⊗ₜ[ℤ] a
      rw [hindep (f a) 1 1 (by simp) a (one_smul ℕ (f a)).symm, inv_one, Units.val_one,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]))

/-- Canonical $\mathbb{Z}$-linear inclusion of `algebraicK2TameKernel R F` into
`algebraicK2STameKernel R F S` (`\label{def:qcs-opkf-coprime-localization}`). -/
@[expose]
def algebraicK2TameToSTameLinear (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    algebraicK2TameKernel R F →ₗ[ℤ] algebraicK2STameKernel R F S :=
  (AddSubgroup.inclusion (algebraicK2TameKernel_le_sTameKernel R F S)).toIntLinearMap

/-- Underlying coercion of `algebraicK2TameToSTameLinear R F S`
(`\label{thm:qcs-opkf-coprime-localization}`). -/
@[scoped simp]
theorem coe_algebraicK2TameToSTameLinear_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (z : algebraicK2TameKernel R F) :
    (algebraicK2TameToSTameLinear R F S z : Additive (AlgebraicK2 F)) = z.1 :=
  rfl

/-- Exactness of `algebraicK2TameToSTameLinear R F S` with
`algebraicK2RelTameBoundary R F ∅ S` (`\label{thm:qcs-opkf-coprime-localization}`). -/
theorem exact_tameToSTame_relTameBoundary (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    Function.Exact (algebraicK2TameToSTameLinear R F S)
      (algebraicK2RelTameBoundary R F ∅ S).toIntLinearMap := by
  intro z
  change algebraicK2RelTameBoundary R F ∅ S z = 0 ↔
    ∃ x : algebraicK2TameKernel R F, algebraicK2TameToSTameLinear R F S x = z
  rw [DirectSum.ext_iff]
  constructor
  · intro hz
    have hmem : z.1 ∈ algebraicK2TameKernel R F := by
      rw [mem_algebraicK2TameKernel_iff]
      intro v
      by_cases hvS : v ∈ S
      · simpa [algebraicK2RelTameBoundary_apply] using hz ⟨v, hvS, Set.notMem_empty v⟩
      · exact mem_algebraicK2STameKernel_iff.mp z.2 v hvS
    exact ⟨⟨z.1, hmem⟩, rfl⟩
  · rintro ⟨x, rfl⟩ ⟨v, _⟩
    simpa [algebraicK2RelTameBoundary_apply] using mem_algebraicK2TameKernel_iff.mp x.2 v

/-- Every element of $\bigoplus_{v \in S_p \setminus \emptyset}
\mathrm{Additive}((\mathcal{O}_F / \mathfrak{p}_v)^\times)$ over a number field $F$ is annihilated
by a positive integer coprime to $p$ (`\label{thm:qcs-opkf-coprime-localization}`). -/
theorem exists_coprime_nsmul_eq_zero_primesAboveResidueSum (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime]
    (y : ⨁ v : {v : HeightOneSpectrum (𝓞 F) // v ∈ primesAbovePrimeSet F p \ ∅},
      Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) :
    ∃ k : ℕ, k.Coprime p ∧ k • y = 0 := by
  classical
  induction y using DirectSum.induction_on with
  | zero => exact ⟨1, Nat.coprime_one_left p, smul_zero 1⟩
  | of v x =>
    have hv : v.1 ∈ primesAbovePrimeSet F p := v.2.1
    have hcop1 := coprime_card_residueUnits_primePow_of_mem_primesAbovePrimeSet F hp.out hv 1
    rw [pow_one] at hcop1
    have hfinDvr : Finite (Additive (IsLocalRing.ResidueField
        (Localization.AtPrime v.1.asIdeal))ˣ) :=
      MinkowskiReduction.finite_additive_units_residueField F v.1
    have hfinAdd : Finite (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) :=
      (quotientUnitsEquivDvrResidueUnits (𝓞 F) v.1).toEquiv.finite_iff.mpr hfinDvr
    have hfinU : Finite (𝓞 F ⧸ v.1.asIdeal)ˣ :=
      Additive.ofMul.finite_iff.mpr hfinAdd
    let hFintypeU : Fintype (𝓞 F ⧸ v.1.asIdeal)ˣ := Fintype.ofFinite (𝓞 F ⧸ v.1.asIdeal)ˣ
    have hcard_eq : Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) =
        @Fintype.card (𝓞 F ⧸ v.1.asIdeal)ˣ hFintypeU := by
      rw [Nat.card_congr Additive.toMul, @Nat.card_eq_fintype_card _ hFintypeU]
    have hx0 : Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ) • x = 0 := by
      rw [hcard_eq]
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_zero, @pow_card_eq_one _ _ hFintypeU]
    refine ⟨Nat.card (Additive (𝓞 F ⧸ v.1.asIdeal)ˣ), hcop1, ?_⟩
    rw [← map_nsmul, hx0, map_zero]
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨k₁, hcop₁, hk₁⟩ := hy₁
    obtain ⟨k₂, hcop₂, hk₂⟩ := hy₂
    refine ⟨k₁ * k₂, hcop₁.mul_left hcop₂, ?_⟩
    rw [smul_add, mul_comm k₁ k₂, mul_nsmul', hk₁, smul_zero, zero_add,
      mul_comm k₂ k₁, mul_nsmul', hk₂, smul_zero]

/-- **Unconditional $p^m$-Torsion Prime-Localization Isomorphism**: for every number field $F$,
prime $p$, and $m \in \mathbb{N}$, inclusion induces a canonical isomorphism
$K_2^{\mathrm{tame}}(\mathcal{O}_F)[p^m] \simeq_{\mathbb{Z}}
K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p})[p^m]$ (`\label{def:qcs-opkf-sprime-equivs}`). -/
@[expose]
def algebraicK2TameKernelTorsionEquivSPrime (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Submodule.torsionBy ℤ (algebraicK2TameKernel (𝓞 F) F) ((p ^ m : ℕ) : ℤ) ≃ₗ[ℤ]
      Submodule.torsionBy ℤ
        (algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) ((p ^ m : ℕ) : ℤ) :=
  torsionEquivOfCoprimeCokernel
    (AddSubgroup.inclusion_injective
      (algebraicK2TameKernel_le_sTameKernel (𝓞 F) F (primesAbovePrimeSet F p)))
    (exact_tameToSTame_relTameBoundary (𝓞 F) F (primesAbovePrimeSet F p))
    p (exists_coprime_nsmul_eq_zero_primesAboveResidueSum F p) m

/-- **Unconditional Mod-$p^m$ Prime-Localization Isomorphism**: for every number field $F$, prime
$p$, and $m \in \mathbb{N}$, inclusion induces a canonical isomorphism
$K_2^{\mathrm{tame}}(\mathcal{O}_F) / p^m \simeq_{\mathbb{Z}}
K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p}) / p^m$ (`\label{def:qcs-opkf-sprime-equivs}`). -/
@[expose]
def algebraicK2TameKernelModPowEquivSPrime (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (m : ℕ) :
    QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2TameKernel (𝓞 F) F) ≃ₗ[ℤ]
      QuotSMulTop ((p ^ m : ℕ) : ℤ)
        (algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) :=
  quotEquivOfCoprimeCokernel
    (AddSubgroup.inclusion_injective
      (algebraicK2TameKernel_le_sTameKernel (𝓞 F) F (primesAbovePrimeSet F p)))
    (exact_tameToSTame_relTameBoundary (𝓞 F) F (primesAbovePrimeSet F p))
    p (exists_coprime_nsmul_eq_zero_primesAboveResidueSum F p) m

/-- **Unconditional $\mathbb{Z}_p$-Tensor Prime-Localization Isomorphism**: for every number field
$F$ and prime $p$, inclusion induces a canonical $\mathbb{Z}_p$-linear isomorphism
$\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathcal{O}_F) \simeq_{\mathbb{Z}_p}
\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p})$
(`\label{def:qcs-opkf-sprime-equivs}`). -/
@[expose]
def algebraicK2TameKernelPadicTensorEquivSPrime (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (ℤ_[p] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F) ≃ₗ[ℤ_[p]]
      (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) :=
  padicTensorEquivOfCoprimeCokernel
    (AddSubgroup.inclusion_injective
      (algebraicK2TameKernel_le_sTameKernel (𝓞 F) F (primesAbovePrimeSet F p)))
    (exact_tameToSTame_relTameBoundary (𝓞 F) F (primesAbovePrimeSet F p))
    p (exists_coprime_nsmul_eq_zero_primesAboveResidueSum F p)

/-- Evaluation of `algebraicK2TameKernelPadicTensorEquivSPrime F p` on a pure tensor `α ⊗ₜ[ℤ] z`
(`\label{thm:qcs-opkf-sprime-equivs}`). -/
@[scoped simp]
theorem algebraicK2TameKernelPadicTensorEquivSPrime_tmul (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (z : algebraicK2TameKernel (𝓞 F) F) :
    algebraicK2TameKernelPadicTensorEquivSPrime F p (α ⊗ₜ[ℤ] z) =
      α ⊗ₜ[ℤ] algebraicK2TameToSTameLinear (𝓞 F) F (primesAbovePrimeSet F p) z :=
  rfl

end PrimeToPLocalization

/-! ### 2. $S$-Integral Mod-$p^m$ Chern Maps and Snake-Lemma Diagram Chase from Tate's Symbol -/

section SnakeLemmaDiagramChase

/-- Invertibility of `((p ^ m : ℕ) : F)` from `IsUnit (p : F)` (`\label{thm:qcs-opkf-snake}`). -/
theorem isUnit_primePow_cast {F : Type u} [Field F] {p : ℕ} (hp : IsUnit (p : F)) (m : ℕ) :
    IsUnit ((p ^ m : ℕ) : F) := by
  rw [Nat.cast_pow]
  exact hp.pow m

/-- Unmodded level-$m$ $S$-integral Chern–Tate homomorphism on `algebraicK2STameKernel R F S`
(`\label{def:qcs-opkf-sintegral-level}`). -/
@[expose]
def algebraicK2SIntegralChernUnmod (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ) :
    algebraicK2STameKernel R F S →+ SouleEtaleSynthesis.CohomLevel F p m :=
  (algebraicK2GaloisSymbolUnmod F (p ^ m) (isUnit_primePow_cast hp m)).comp
    (algebraicK2STameKernel R F S).subtype

/-- Pointwise evaluation of `algebraicK2SIntegralChernUnmod`
(`\label{thm:qcs-opkf-sintegral-level}`). -/
@[scoped simp]
theorem algebraicK2SIntegralChernUnmod_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ)
    (z : algebraicK2STameKernel R F S) :
    algebraicK2SIntegralChernUnmod R F S p hp m z =
      algebraicK2GaloisSymbolUnmod F (p ^ m) (isUnit_primePow_cast hp m) z.1 :=
  rfl

/-- Step-level tower compatibility for `algebraicK2SIntegralChernUnmod`
(`\label{thm:qcs-opkf-sintegral-level}`). -/
theorem cohomStepTransition_comp_algebraicK2SIntegralChernUnmod (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ) :
    (SouleEtaleSynthesis.cohomStepTransition F p m).comp
        (algebraicK2SIntegralChernUnmod R F S p hp (m + 1)) =
      algebraicK2SIntegralChernUnmod R F S p hp m := by
  ext z
  have htr := cohomTransition_algebraicK2ModGaloisSymbol F (pow_dvd_pow p m.le_succ)
    (isUnit_primePow_cast hp (m + 1)) (Submodule.Quotient.mk z.1)
  rw [algebraicK2ModTransition_mk, algebraicK2ModGaloisSymbol_mk,
    algebraicK2ModGaloisSymbol_mk] at htr
  exact htr

/-- Mod-$p^m$ $S$-integral étale Chern–Tate homomorphism
$c_{S, m} : K_2^{\mathrm{tame}}(R_S) / p^m \to H^2_{\mathrm{cont}}(G_F, \mu_{p^m}^{\otimes 2})$
(`\label{def:qcs-opkf-sintegral-level}`). -/
@[expose]
def algebraicK2SIntegralChernLevel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ) :
    QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S) →+
      SouleEtaleSynthesis.CohomLevel F p m :=
  (algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)).comp
    (QuotSMulTop.map ((p ^ m : ℕ) : ℤ)
      (algebraicK2STameKernel R F S).subtype.toIntLinearMap).toAddMonoidHom

/-- Evaluation of `algebraicK2SIntegralChernLevel` on a quotient class
(`\label{thm:qcs-opkf-sintegral-level}`). -/
@[scoped simp]
theorem algebraicK2SIntegralChernLevel_mk (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ)
    (z : algebraicK2STameKernel R F S) :
    algebraicK2SIntegralChernLevel R F S p hp m (Submodule.Quotient.mk z) =
      algebraicK2GaloisSymbolUnmod F (p ^ m) (isUnit_primePow_cast hp m) z.1 := by
  change algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)
    (QuotSMulTop.map ((p ^ m : ℕ) : ℤ)
      (algebraicK2STameKernel R F S).subtype.toIntLinearMap (Submodule.Quotient.mk z)) = _
  rw [QuotSMulTop.map_apply_mk]
  exact algebraicK2ModGaloisSymbol_mk F (p ^ m) (isUnit_primePow_cast hp m) z.1

/-- Identification of `algebraicK2SIntegralChernLevel` with `ChernTwistDescent.modPowChernMap`
(`\label{thm:qcs-opkf-sintegral-level}`). -/
theorem algebraicK2SIntegralChernLevel_eq_modPowChernMap (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ)
    (q : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S)) :
    algebraicK2SIntegralChernLevel R F S p hp m q =
      ChernTwistDescent.modPowChernMap p (algebraicK2SIntegralChernUnmod R F S p hp) m
        (SouleEtaleSynthesis.quotSMulTopEquivModPowQuotient p
          (algebraicK2STameKernel R F S) m q) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [algebraicK2SIntegralChernLevel_mk,
    SouleEtaleSynthesis.quotSMulTopEquivModPowQuotient_mk,
    ChernTwistDescent.modPowChernMap_mk, algebraicK2SIntegralChernUnmod_apply]

/-- Mod-$p^m$ Dwyer–Friedlander weight-$2$ $S$-integral étale Chern homomorphism
(`souleChernFactor 2 = -1`, `\label{def:qcs-opkf-sintegral-level}`). -/
@[expose]
def dwyerFriedlanderSIntegralChernLevel (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ) :
    QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S) →+
      SouleEtaleSynthesis.CohomLevel F p m :=
  DwyerFriedlander.souleChernMap 2 (algebraicK2SIntegralChernLevel R F S p hp m)

/-- Pointwise identity `dwyerFriedlanderSIntegralChernLevel = - algebraicK2SIntegralChernLevel`
(`\label{thm:qcs-opkf-sintegral-level}`). -/
@[scoped simp]
theorem dwyerFriedlanderSIntegralChernLevel_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ)
    (q : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S)) :
    dwyerFriedlanderSIntegralChernLevel R F S p hp m q =
      -algebraicK2SIntegralChernLevel R F S p hp m q := by
  change DwyerFriedlander.souleChernMap 2
    (algebraicK2SIntegralChernLevel R F S p hp m) q = _
  rw [DwyerFriedlander.souleChernMap_apply, DwyerFriedlander.souleChernFactor_two,
    neg_one_smul]

/-- Exactness of `0 → algebraicK2STameKernel R F S → Additive (AlgebraicK2 F) → im(∂_S) → 0`
as $\mathbb{Z}$-modules (`\label{thm:qcs-opkf-snake}`). -/
theorem exact_sTameKernel_sTameBoundaryRange (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) :
    Function.Exact (algebraicK2STameKernel R F S).subtype.toIntLinearMap
      (algebraicK2STameBoundary R F S).toIntLinearMap.rangeRestrict := by
  intro z
  rw [Subtype.ext_iff]
  change algebraicK2STameBoundary R F S z = 0 ↔
    ∃ x : algebraicK2STameKernel R F S, (x : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) = z
  exact ⟨fun hz ↦ ⟨⟨z, hz⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩

/-- Mod-$p^m$ snake connecting homomorphism
$\delta_{S, p^m} : \mathrm{im}(\partial_{\notin S})[p^m] \to K_2^{\mathrm{tame}}(R_S) / p^m$
associated to $0 \to K_2^{\mathrm{tame}}(R_S) \to K_2(F) \to \mathrm{im}(\partial_{\notin S}) \to 0$
(`\label{def:qcs-opkf-snake}`). -/
@[expose]
def sTameConnectingHom (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p m : ℕ) :
    Submodule.torsionBy ℤ
        (LinearMap.range (algebraicK2STameBoundary R F S).toIntLinearMap) ((p ^ m : ℕ) : ℤ) →ₗ[ℤ]
      QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S) :=
  TauCeti.torsionByδ ((p ^ m : ℕ) : ℤ)
    (exact_sTameKernel_sTameBoundaryRange R F S)
    (AddSubgroup.subtype_injective (algebraicK2STameKernel R F S))
    (algebraicK2STameBoundary R F S).toIntLinearMap.surjective_rangeRestrict

/-- **Tate's Localization–Ramification Snake-Lemma Diagram Chase** (Tate 1976, Theorem 6.2;
Soulé 1979, §III.1): given an unramified cohomology subgroup $H_{\mathrm{et}} =
\ker(\partial_{\mathrm{coh}}) \le H^2_{\mathrm{cont}}(G_F, \mu_{p^m}^{\otimes 2})$ and a local
Kummer boundary comparison $\kappa : \mathrm{im}(\partial_{\notin S}) / p^m \to C$ intertwining
`algebraicK2ModGaloisSymbol` with $\partial_{\mathrm{coh}}$:
1. both `algebraicK2SIntegralChernLevel` and `dwyerFriedlanderSIntegralChernLevel` land inside
   $H_{\mathrm{et}}$;
2. if `algebraicK2ModGaloisSymbol` is surjective and $\kappa$ is injective, both maps surject onto
   $H_{\mathrm{et}}$;
3. if `algebraicK2ModGaloisSymbol` is injective, $\ker(c_{S, m}) = \mathrm{im}(\delta_{S, p^m})$
(`\label{thm:qcs-opkf-snake}`). -/
theorem tate_snake_chase_surjective_and_exact (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) (hp : IsUnit (p : F)) (m : ℕ)
    {C : Type*} [AddCommGroup C]
    (H_et : AddSubgroup (SouleEtaleSynthesis.CohomLevel F p m))
    (dCoh : SouleEtaleSynthesis.CohomLevel F p m →+ C)
    (hram : H_et = dCoh.ker)
    (κ : QuotSMulTop ((p ^ m : ℕ) : ℤ)
      (LinearMap.range (algebraicK2STameBoundary R F S).toIntLinearMap) →+ C)
    (hcomm : ∀ q : QuotSMulTop ((p ^ m : ℕ) : ℤ) (Additive (AlgebraicK2 F)),
      dCoh (algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m) q) =
        κ (QuotSMulTop.map ((p ^ m : ℕ) : ℤ)
          (algebraicK2STameBoundary R F S).toIntLinearMap.rangeRestrict q)) :
    (∀ q₀ : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S),
        algebraicK2SIntegralChernLevel R F S p hp m q₀ ∈ H_et ∧
          dwyerFriedlanderSIntegralChernLevel R F S p hp m q₀ ∈ H_et) ∧
      (Function.Surjective (algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)) →
        Function.Injective κ →
        (∀ c ∈ H_et, ∃ q₀ : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S),
            algebraicK2SIntegralChernLevel R F S p hp m q₀ = c) ∧
          (∀ c ∈ H_et, ∃ q₀ : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S),
            dwyerFriedlanderSIntegralChernLevel R F S p hp m q₀ = c)) ∧
      (Function.Injective (algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)) →
        Function.Exact (sTameConnectingHom R F S p m).toAddMonoidHom
          (algebraicK2SIntegralChernLevel R F S p hp m)) := by
  let ιQ := QuotSMulTop.map ((p ^ m : ℕ) : ℤ)
    (algebraicK2STameKernel R F S).subtype.toIntLinearMap
  let dQ := QuotSMulTop.map ((p ^ m : ℕ) : ℤ)
    (algebraicK2STameBoundary R F S).toIntLinearMap.rangeRestrict
  have hex_quot : Function.Exact ιQ dQ :=
    QuotSMulTop.map_exact ((p ^ m : ℕ) : ℤ)
      (exact_sTameKernel_sTameBoundaryRange R F S)
      (algebraicK2STameBoundary R F S).toIntLinearMap.surjective_rangeRestrict
  have hex_δ : Function.Exact (sTameConnectingHom R F S p m) ιQ :=
    TauCeti.exact_torsionByδ_quotSMulTop_map
      (exact_sTameKernel_sTameBoundaryRange R F S)
      (AddSubgroup.subtype_injective (algebraicK2STameKernel R F S))
      (algebraicK2STameBoundary R F S).toIntLinearMap.surjective_rangeRestrict
  have himg : ∀ q₀ : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S),
      algebraicK2SIntegralChernLevel R F S p hp m q₀ ∈ H_et ∧
        dwyerFriedlanderSIntegralChernLevel R F S p hp m q₀ ∈ H_et := fun q₀ ↦ by
    have hc_mem : algebraicK2SIntegralChernLevel R F S p hp m q₀ ∈ H_et := by
      rw [hram, AddMonoidHom.mem_ker]
      change dCoh (algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)
        (ιQ q₀)) = 0
      rw [hcomm (ιQ q₀), hex_quot.apply_apply_eq_zero q₀, map_zero]
    have hdf_mem : dwyerFriedlanderSIntegralChernLevel R F S p hp m q₀ ∈ H_et := by
      rw [dwyerFriedlanderSIntegralChernLevel_apply]
      exact H_et.neg_mem hc_mem
    exact ⟨hc_mem, hdf_mem⟩
  refine ⟨himg, fun hsurj_gal hinj_κ ↦ ?_, fun hinj_gal q₀ ↦ ?_⟩
  · have hsurj_chern : ∀ c ∈ H_et,
        ∃ q₀ : QuotSMulTop ((p ^ m : ℕ) : ℤ) (algebraicK2STameKernel R F S),
          algebraicK2SIntegralChernLevel R F S p hp m q₀ = c := fun c hc ↦ by
      have hc_ker : dCoh c = 0 := by rwa [hram, AddMonoidHom.mem_ker] at hc
      obtain ⟨q, hq⟩ := hsurj_gal c
      have hκ0 : κ (dQ q) = 0 := by
        rw [← hcomm q, hq, hc_ker]
      have hd0 : dQ q = 0 := hinj_κ (hκ0.trans (map_zero κ).symm)
      obtain ⟨q₀, hq₀⟩ := (hex_quot q).mp hd0
      refine ⟨q₀, ?_⟩
      change algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m) (ιQ q₀) = c
      rw [hq₀, hq]
    refine ⟨hsurj_chern, fun c hc ↦ ?_⟩
    obtain ⟨q₀, hq₀⟩ := hsurj_chern (-c) (H_et.neg_mem hc)
    exact ⟨q₀, by rw [dwyerFriedlanderSIntegralChernLevel_apply, hq₀, neg_neg]⟩
  · constructor
    · intro h0
      have hι0 : ιQ q₀ = 0 :=
        hinj_gal (h0.trans (map_zero _).symm)
      exact (hex_δ q₀).mp hι0
    · rintro ⟨y, rfl⟩
      change algebraicK2ModGaloisSymbol F (p ^ m) (isUnit_primePow_cast hp m)
        (ιQ (sTameConnectingHom R F S p m y)) = 0
      rw [hex_δ.apply_apply_eq_zero y, map_zero]

end SnakeLemmaDiagramChase

/-! ### 3. Garland–Quillen Finiteness Synthesis and Surjectivity of the Odd-Prime Étale Chern Map -/

section GarlandQuillenSurjectivity

/-- $\mathbb{Z}_p$-linear $S$-integral $p$-adic étale Chern–Tate homomorphism
$c_{2, 2}^{(S)} : \mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(R_S) \to_{\mathbb{Z}_p}
\varprojlim_m H^2_{\mathrm{cont}}(G_F, \mu_{p^m}^{\otimes 2})$
(`\label{def:qcs-opkf-padic-chern}`). -/
@[expose]
def algebraicK2SIntegralPadicChern (R : Type u) [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F)) :
    ℤ_[p] ⊗[ℤ] algebraicK2STameKernel R F S →ₗ[ℤ_[p]]
      InverseLimitSymbol.CohomInverseLimit F p :=
  (SouleEtaleSynthesis.cohomInverseLimitEquivProjLim F p).symm.toLinearMap.comp
    (EtaleChernIsomorphism.padicChernMap p
      (algebraicK2SIntegralChernUnmod R F S p hp)
      (cohomStepTransition_comp_algebraicK2SIntegralChernUnmod R F S p hp))

/-- Level-$m$ projection of `algebraicK2SIntegralPadicChern` on `(1 : ℤ_[p]) ⊗ₜ[ℤ] z` recovers
`algebraicK2SIntegralChernLevel` (`\label{thm:qcs-opkf-padic-chern}`). -/
@[scoped simp]
theorem cohomInverseLimitProj_algebraicK2SIntegralPadicChern_one_tmul (R : Type u) [CommRing R]
    [IsDedekindDomain R] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : F))
    (m : ℕ) (z : algebraicK2STameKernel R F S) :
    InverseLimitSymbol.cohomInverseLimitProj F p m
        (algebraicK2SIntegralPadicChern R F S p hp ((1 : ℤ_[p]) ⊗ₜ[ℤ] z)) =
      algebraicK2SIntegralChernLevel R F S p hp m (Submodule.Quotient.mk z) := by
  let cLim := algebraicK2SIntegralPadicChern R F S p hp ((1 : ℤ_[p]) ⊗ₜ[ℤ] z)
  have hval := SouleEtaleSynthesis.val_cohomInverseLimitEquivProjLim_apply F p cLim m
  rw [← hval]
  dsimp only [cLim, algebraicK2SIntegralPadicChern, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply, EtaleChernIsomorphism.val_padicChernMap_tmul, map_one,
    one_smul, algebraicK2SIntegralChernUnmod_apply, algebraicK2SIntegralChernLevel_mk]

/-- Integral $\mathbb{Z}_p$-linear étale Chern–Tate homomorphism out of
`ℤ_[p] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` over a number field `F`, defined via
`algebraicK2TameKernelPadicTensorEquivSPrime` (`\label{def:qcs-opkf-padic-chern}`). -/
@[expose]
def algebraicK2IntegralPadicChern (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime] :
    ℤ_[p] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F →ₗ[ℤ_[p]]
      InverseLimitSymbol.CohomInverseLimit F p :=
  (algebraicK2SIntegralPadicChern (𝓞 F) F (primesAbovePrimeSet F p) p
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))).comp
    (algebraicK2TameKernelPadicTensorEquivSPrime F p).toLinearMap

/-- **Garland–Quillen Projective-Limit Chern Surjectivity**: for any number field $F$, prime $p$,
and projective tower $(H_m, r_m)$ of $\mathbb{Z}/p^m\mathbb{Z}$-modules receiving levelwise
surjective mod-$p^m$ Chern maps from $K_2^{\mathrm{tame}}(\mathcal{O}_{F, S_p})$, finite generation
of `algebraicK2TameKernel (𝓞 F) F` implies surjectivity of both the $S_p$-integral and integral
$\mathbb{Z}_p$-linear Chern maps onto `ProjLim H r` (`\label{thm:qcs-opkf-padic-chern}`). -/
theorem surjective_padicChern_of_fg_tameKernel (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime]
    (hfg : AddGroup.FG (algebraicK2TameKernel (𝓞 F) F))
    {H : ℕ → Type u} [∀ m, AddCommGroup (H m)] [∀ m, Module (ZMod (p ^ m)) (H m)]
    {r : ∀ m, H (m + 1) →+ H m}
    (c : ∀ m, algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p) →+ H m)
    (hc : ∀ m, (r m).comp (c (m + 1)) = c m)
    (hsurj : ∀ m, Function.Surjective (ChernTwistDescent.modPowChernMap p c m)) :
    Function.Surjective (EtaleChernIsomorphism.padicChernMap p c hc) ∧
      Function.Surjective
        ((EtaleChernIsomorphism.padicChernMap p c hc).comp
          (algebraicK2TameKernelPadicTensorEquivSPrime F p).toLinearMap) := by
  classical
  have hfinS : (primesAbovePrimeSet F p).Finite := finite_primesAbovePrimeSet F hp.out.ne_zero
  let Sfin : Finset (HeightOneSpectrum (𝓞 F)) := hfinS.toFinset
  have hS_eq : (Sfin : Set (HeightOneSpectrum (𝓞 F))) = primesAbovePrimeSet F p :=
    Set.Finite.coe_toFinset hfinS
  have hfg_fin : AddGroup.FG
      (algebraicK2STameKernel (𝓞 F) F (Sfin : Set (HeightOneSpectrum (𝓞 F)))) :=
    (fg_and_finite_algebraicK2STameKernel_iff F Sfin).1.mpr hfg
  let eCongr : algebraicK2STameKernel (𝓞 F) F (Sfin : Set (HeightOneSpectrum (𝓞 F))) ≃+
      algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p) :=
    AddEquiv.addSubgroupCongr (congrArg (algebraicK2STameKernel (𝓞 F) F) hS_eq)
  have hfgS : AddGroup.FG (algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) :=
    @AddGroup.fg_of_surjective _ _ _ _ hfg_fin eCongr.toAddMonoidHom eCongr.surjective
  have hsurjS : Function.Surjective (EtaleChernIsomorphism.padicChernMap p c hc) :=
    @EtaleChernIsomorphism.padicChernMap_surjective_of_fg p hp _ H _ hfgS _ _ r c hc hsurj
  exact ⟨hsurjS, hsurjS.comp (algebraicK2TameKernelPadicTensorEquivSPrime F p).surjective⟩

/-- Specialization of `surjective_padicChern_of_fg_tameKernel` to `algebraicK2IntegralPadicChern`
and `algebraicK2SIntegralPadicChern` when every `algebraicK2SIntegralChernLevel` is surjective
(`\label{thm:qcs-opkf-padic-chern}`). -/
theorem surjective_algebraicK2IntegralPadicChern_of_fg (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime]
    (hfg : AddGroup.FG (algebraicK2TameKernel (𝓞 F) F))
    (hsurj : ∀ m, Function.Surjective
      (algebraicK2SIntegralChernLevel (𝓞 F) F (primesAbovePrimeSet F p) p
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) m)) :
    Function.Surjective
        (algebraicK2SIntegralPadicChern (𝓞 F) F (primesAbovePrimeSet F p) p
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))) ∧
      Function.Surjective (algebraicK2IntegralPadicChern F p) := by
  let hpF : IsUnit (p : F) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hsurj_mod : ∀ m, Function.Surjective
      (ChernTwistDescent.modPowChernMap p
        (algebraicK2SIntegralChernUnmod (𝓞 F) F (primesAbovePrimeSet F p) p hpF) m) := fun m y ↦ by
    obtain ⟨q, hq⟩ := hsurj m y
    refine ⟨SouleEtaleSynthesis.quotSMulTopEquivModPowQuotient p _ m q, ?_⟩
    rw [← algebraicK2SIntegralChernLevel_eq_modPowChernMap, hq]
  obtain ⟨h1, -⟩ := surjective_padicChern_of_fg_tameKernel F p hfg
    (algebraicK2SIntegralChernUnmod (𝓞 F) F (primesAbovePrimeSet F p) p hpF)
    (cohomStepTransition_comp_algebraicK2SIntegralChernUnmod (𝓞 F) F
      (primesAbovePrimeSet F p) p hpF)
    hsurj_mod
  have hsurjS : Function.Surjective
      (algebraicK2SIntegralPadicChern (𝓞 F) F (primesAbovePrimeSet F p) p hpF) :=
    (SouleEtaleSynthesis.cohomInverseLimitEquivProjLim F p).symm.surjective.comp h1
  exact ⟨hsurjS, hsurjS.comp (algebraicK2TameKernelPadicTensorEquivSPrime F p).surjective⟩

/-- **Continuous $p$-Adic Tate-Twist Cohomology Surjectivity**: when degree-$1$ finite-level
continuous cohomology $H^1_{\mathrm{cont}}(G, (\mathbb{Z}/p^n\mathbb{Z})(\chi^2))$ is finite for
all $n$ (vanishing ${\varprojlim}^1$), any surjective $\mathbb{Z}_p$-linear Chern map from
`ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)` onto
`(tateCohomologyTower χ 2 2).lim` induces a surjective $\mathbb{Z}_p$-linear étale Chern map from
`ℤ_[p] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` onto `continuousCohomology 2 (padicTopRep χ 2)`
(`\label{thm:qcs-opkf-padic-chern}`). -/
theorem surjective_padicTopRepH2_of_fg_tameKernel (F : Type u) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (hfin1 : ∀ n : ℕ, Finite
      (continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ G (CyclotomicTwist.ModPowTateTwist χ 2 n))))
    (Φ : (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) →ₗ[ℤ_[p]]
      (TateTwistTower.tateCohomologyTower χ 2 2).lim)
    (hΦ : Function.Surjective Φ) :
    Function.Surjective
      ((TateTwistTower.padicCohomologySuccLimEquivOfFinite χ 2 1 hfin1).symm.toLinearMap.comp
        (Φ.comp (algebraicK2TameKernelPadicTensorEquivSPrime F p).toLinearMap)) :=
  (TateTwistTower.padicCohomologySuccLimEquivOfFinite χ 2 1 hfin1).symm.surjective.comp
    (hΦ.comp (algebraicK2TameKernelPadicTensorEquivSPrime F p).surjective)

/-- **Untensored Primary-Component Surjectivity on Finite Abelian Groups**: for every finite
additive commutative group `A` and prime `p`, the canonical map `a ↦ (1 : ℤ_[p]) ⊗ₜ[ℤ] a` from `A`
to `ℤ_[p] ⊗[ℤ] A` is surjective, and `ℤ_[p] ⊗[ℤ] A` is finite
(`\label{thm:qcs-opkf-untensored-finite}`). -/
theorem surjective_one_tmul_padicIntTensor_of_finite (p : ℕ) [Fact p.Prime]
    (A : Type u) [AddCommGroup A] [Finite A] :
    Function.Surjective ((TensorProduct.mk ℤ ℤ_[p] A 1).toAddMonoidHom) ∧
      Finite (ℤ_[p] ⊗[ℤ] A) := by
  have hExp : AddMonoid.ExponentExists A := AddMonoid.ExponentExists.of_finite
  let ePrim := TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor p A hExp
  have hsurj : Function.Surjective ((TensorProduct.mk ℤ ℤ_[p] A 1).toAddMonoidHom) := fun t ↦ by
    obtain ⟨x, rfl⟩ := ePrim.surjective t
    exact ⟨x.1, (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor_apply hExp x).symm⟩
  have hfinPrim : Finite (AddCommGroup.primaryComponent A p) := Subtype.finite
  exact ⟨hsurj, @Finite.of_equiv _ _ hfinPrim ePrim.toEquiv⟩

/-- **Garland–Quillen Untensored Étale Chern Surjectivity and Target Finiteness**: if
`Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))` holds and `algebraicK2IntegralMap (𝓞 F) F`
surjects onto
`algebraicK2TameKernel (𝓞 F) F`, then any surjective homomorphism `Φ` out of
`ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)` into an additive group `H₂`
yields both `Finite H₂` and an **untensored** surjective Chern homomorphism
`ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+ H₂`
(`\label{thm:qcs-opkf-untensored-finite}`). -/
theorem exists_surjective_untensored_chern_of_finite_algebraicK2 (F : Type u) [Field F]
    [NumberField F] (p : ℕ) [Fact p.Prime]
    (hfinK2 : Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)))
    (hloc : (algebraicK2IntegralMap (𝓞 F) F).range = algebraicK2TameKernel (𝓞 F) F)
    {H₂ : Type*} [AddCommGroup H₂]
    (Φ : (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) →+ H₂)
    (hΦ : Function.Surjective Φ) :
    Finite H₂ ∧
      ∃ ch : Additive (AlgebraicK2 (𝓞 F)) →+ H₂, Function.Surjective ch := by
  have hfinAdd : Finite (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F))) :=
    @Finite.of_equiv _ _ hfinK2 Additive.ofMul
  let locHom : Additive (AlgebraicK2 (𝓞 F)) →+ algebraicK2TameKernel (𝓞 F) F :=
    (algebraicK2IntegralMap (𝓞 F) F).codRestrict (algebraicK2TameKernel (𝓞 F) F) fun x ↦ by
      rw [← hloc]
      exact ⟨x, rfl⟩
  have hsurj_loc : Function.Surjective locHom := fun z ↦ by
    have hz : z.1 ∈ (algebraicK2IntegralMap (𝓞 F) F).range := by
      rw [hloc]
      exact z.2
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩
  have hfinTame : Finite (algebraicK2TameKernel (𝓞 F) F) :=
    @Finite.of_surjective _ _ hfinAdd locHom hsurj_loc
  obtain ⟨hsurj_tmul, hfin_tensor0⟩ :=
    @surjective_one_tmul_padicIntTensor_of_finite p _ (algebraicK2TameKernel (𝓞 F) F) _ hfinTame
  let eS := algebraicK2TameKernelPadicTensorEquivSPrime F p
  have hfin_tensorS :
      Finite (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F p)) :=
    @Finite.of_equiv _ _ hfin_tensor0 eS.toEquiv
  have hfinH2 : Finite H₂ := @Finite.of_surjective _ _ hfin_tensorS Φ hΦ
  let ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+ H₂ :=
    Φ.comp (eS.toAddEquiv.toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℤ_[p] (algebraicK2TameKernel (𝓞 F) F) 1).toAddMonoidHom.comp locHom))
  have hsurj_ch : Function.Surjective ch :=
    hΦ.comp (eS.surjective.comp (hsurj_tmul.comp hsurj_loc))
  exact ⟨hfinH2, ch, hsurj_ch⟩

end GarlandQuillenSurjectivity

/-! ### 4. Unconditional Odd-Prime Rational Producers and Dyadic $p = 2$ Sharpness -/

section OddPrimeProducersAndSharpness

/-- **Unconditional Odd-Prime Completion Vanishing over $\mathbb{Q}$**: for every odd prime
$p \neq 2$ and $m \in \mathbb{N}$, $\#K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}}) = 2$ is coprime
to $p$, forcing `Subsingleton` on $p^m$-torsion, mod-$p^m$ quotients, and $\mathbb{Z}_p$-tensors of
both `algebraicK2TameKernel (𝓞 ℚ) ℚ` and
`algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p)`
(`\label{thm:qcs-opkf-rat-odd-prime}`). -/
theorem oddPrime_subsingleton_rat_tameKernel_completions (p : ℕ) [hp : Fact p.Prime]
    (hodd : p ≠ 2) (m : ℕ) :
    Nat.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 ∧
      Subsingleton
        (Submodule.torsionBy ℤ
          (algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p)) ((p ^ m : ℕ) : ℤ)) ∧
      Subsingleton
        (QuotSMulTop ((p ^ m : ℕ) : ℤ)
          (algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p))) ∧
      Subsingleton (ℤ_[p] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) ∧
      Subsingleton
        (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p)) := by
  have hcard : Nat.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 := by
    rw [Nat.card_congr (algebraicK2TameKernelEquivMilnor (𝓞 ℚ) ℚ).toEquiv,
      TameKernelFinite.card_integralTameKernel_ringOfIntegers_rat]
  have hfin : Finite (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard]
      decide)
  let hFintypeK : Fintype (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Fintype.ofFinite (algebraicK2TameKernel (𝓞 ℚ) ℚ)
  have hcop2 : (2 : ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
      hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hdvd).symm
  have hann : ∀ z : algebraicK2TameKernel (𝓞 ℚ) ℚ, ∃ k : ℕ, k.Coprime p ∧ k • z = 0 := fun z ↦ by
    refine ⟨2, hcop2, ?_⟩
    have hfintype : @Fintype.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) hFintypeK = 2 := by
      rw [← @Nat.card_eq_fintype_card _ hFintypeK, hcard]
    rw [← hfintype]
    apply Multiplicative.ofAdd.injective
    let hFintypeM : Fintype (Multiplicative (algebraicK2TameKernel (𝓞 ℚ) ℚ)) := hFintypeK
    rw [ofAdd_nsmul, ofAdd_zero]
    exact @pow_card_eq_one _ _ hFintypeM (Multiplicative.ofAdd z)
  obtain ⟨hsub_tors0, hsub_quot0, hsub_padic0⟩ :=
    subsingleton_torsion_quot_padicTensor_of_coprime_ann p hann
  have hsub_torsS : Subsingleton
      (Submodule.torsionBy ℤ
        (algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p)) ((p ^ m : ℕ) : ℤ)) :=
    @Equiv.subsingleton _ _
      (algebraicK2TameKernelTorsionEquivSPrime ℚ p m).symm.toEquiv (hsub_tors0 m)
  have hsub_quotS : Subsingleton
      (QuotSMulTop ((p ^ m : ℕ) : ℤ)
        (algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p))) :=
    @Equiv.subsingleton _ _
      (algebraicK2TameKernelModPowEquivSPrime ℚ p m).symm.toEquiv (hsub_quot0 m)
  have hsub_padicS : Subsingleton
      (ℤ_[p] ⊗[ℤ] algebraicK2STameKernel (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ p)) :=
    @Equiv.subsingleton _ _
      (algebraicK2TameKernelPadicTensorEquivSPrime ℚ p).symm.toEquiv hsub_padic0
  exact ⟨hcard, hsub_torsS, hsub_quotS, hsub_padic0, hsub_padicS⟩

/-- Explicit nontrivial odd-prime mod-$3$ producer in
$K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q}, \{\mathfrak{p}_3, \mathfrak{p}_7\}) / 3$
normalized to `1 : ZMod 3` (`\label{def:qcs-opkf-producers}`). -/
@[expose]
def ratThreeSevenModThreeProducer :
    QuotSMulTop (3 : ℤ)
      (TameBoundaryLocalization.tameKernel ℤ ℚ
        {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7}) :=
  TameBoundaryLocalization.tameKernelRatThreeSevenModThreeEquiv.symm (1 : ZMod 3)

/-- Explicit nontrivial $3$-adic tensor producer in
$\mathbb{Z}_3 \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathbb{Z}, \mathbb{Q},
\{\mathfrak{p}_3, \mathfrak{p}_7\})$ (`\label{def:qcs-opkf-producers}`). -/
@[expose]
def ratThreeSevenPadicThreeTensorProducer :
    ℤ_[3] ⊗[ℤ]
      TameBoundaryLocalization.tameKernel ℤ ℚ
        {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7} :=
  (1 : ℤ_[3]) ⊗ₜ[ℤ]
    (Submodule.Quotient.mk_surjective _ ratThreeSevenModThreeProducer).choose

/-- Explicit real-Hilbert Steinberg generator
$\{-1, -1\} \in K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}})$ inside
`algebraicK2TameKernel (𝓞 ℚ) ℚ` (`\label{def:qcs-opkf-producers}`). -/
@[expose]
def ratRingOfIntegersSteinbergGenerator : algebraicK2TameKernel (𝓞 ℚ) ℚ :=
  ⟨algebraicK2IntegralMap (𝓞 ℚ) ℚ
      (Additive.ofMul (Algebra.KTheory.milnorSym (-1 : (𝓞 ℚ)ˣ) (-1 : (𝓞 ℚ)ˣ))),
    algebraicK2IntegralMap_milnorSym_mem_tameKernel (𝓞 ℚ) ℚ (-1 : (𝓞 ℚ)ˣ) (-1 : (𝓞 ℚ)ˣ)⟩

/-- Explicit dyadic $2$-adic tensor producer
`(1 : ℤ_[2]) ⊗ₜ[ℤ] ratRingOfIntegersSteinbergGenerator` in
`ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ` (`\label{def:qcs-opkf-producers}`). -/
@[expose]
def ratDyadicPadicTensorProducer :
    ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ :=
  (1 : ℤ_[2]) ⊗ₜ[ℤ] ratRingOfIntegersSteinbergGenerator

/-- Non-vanishing of `ratThreeSevenModThreeProducer` and `ratThreeSevenPadicThreeTensorProducer` at
the odd prime $p = 3$ when $\ell = 7 \equiv 1 \pmod 3$ is inverted
(`\label{thm:qcs-opkf-dyadic-sharpness}`). -/
theorem ratThreeSevenProducers_ne_zero :
    ratThreeSevenModThreeProducer ≠ 0 ∧
      3 • ratThreeSevenModThreeProducer = 0 ∧
      ratThreeSevenPadicThreeTensorProducer ≠ 0 := by
  let e37 : QuotSMulTop (3 : ℤ)
      (TameBoundaryLocalization.tameKernel ℤ ℚ
        {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7}) ≃ₗ[ℤ] ZMod 3 :=
    TameBoundaryLocalization.tameKernelRatThreeSevenModThreeEquiv
  have hev1 : e37 ratThreeSevenModThreeProducer = (1 : ZMod 3) :=
    e37.apply_symm_apply (1 : ZMod 3)
  have hmod_ne : ratThreeSevenModThreeProducer ≠ 0 := by
    intro h0
    have h01 : (0 : ZMod 3) = (1 : ZMod 3) :=
      e37.toLinearMap.toAddMonoidHom.map_zero'.symm.trans ((congrArg e37 h0).symm.trans hev1)
    exact absurd h01 (by decide)
  have hmod_ann : 3 • ratThreeSevenModThreeProducer = 0 := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ratThreeSevenModThreeProducer
    rw [← hx]
    change (Submodule.Quotient.mk ((3 : ℕ) • x) :
      QuotSMulTop (3 : ℤ)
        (TameBoundaryLocalization.tameKernel ℤ ℚ
          {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7})) = 0
    rw [← natCast_zsmul, Nat.cast_ofNat, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul x (3 : ℤ) ⊤ trivial
  refine ⟨hmod_ne, hmod_ann, ?_⟩
  intro ht0
  let π : TameBoundaryLocalization.tameKernel ℤ ℚ
      {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7} →ₗ[ℤ] ZMod 3 :=
    e37.toLinearMap.comp ((3 : ℤ) • (⊤ : Submodule ℤ _)).mkQ
  let bil : ℤ_[3] →ₗ[ℤ]
      TameBoundaryLocalization.tameKernel ℤ ℚ
        {RationalTameKernel.ratPlace 3, RationalTameKernel.ratPlace 7} →ₗ[ℤ] ZMod 3 :=
    { toFun := fun c ↦
        { toFun := fun x ↦ PadicInt.toZMod c * π x
          map_add' := fun x y ↦ by rw [map_add, mul_add]
          map_smul' := fun n x ↦ by
            rw [map_smul, RingHom.id_apply, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm] }
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun x ↦ by
        change PadicInt.toZMod (c₁ + c₂) * π x =
          PadicInt.toZMod c₁ * π x + PadicInt.toZMod c₂ * π x
        rw [map_add, add_mul]
      map_smul' := fun n c ↦ LinearMap.ext fun x ↦ by
        change PadicInt.toZMod (n • c) * π x = n • (PadicInt.toZMod c * π x)
        rw [zsmul_eq_mul, map_mul, map_intCast, zsmul_eq_mul, mul_assoc] }
  let z₀ := (Submodule.Quotient.mk_surjective _ ratThreeSevenModThreeProducer).choose
  have hz₀ : Submodule.Quotient.mk z₀ = ratThreeSevenModThreeProducer :=
    (Submodule.Quotient.mk_surjective _ ratThreeSevenModThreeProducer).choose_spec
  have heval : TensorProduct.lift bil ratThreeSevenPadicThreeTensorProducer = (1 : ZMod 3) := by
    dsimp only [ratThreeSevenPadicThreeTensorProducer]
    rw [TensorProduct.lift.tmul]
    change PadicInt.toZMod (1 : ℤ_[3]) * e37 (Submodule.Quotient.mk z₀) = 1
    rw [map_one, hz₀, one_mul]
    exact hev1
  have h10 : (1 : ZMod 3) = (0 : ZMod 3) :=
    heval.symm.trans
      ((congrArg (TensorProduct.lift bil) ht0).trans
        (TensorProduct.lift bil).toAddMonoidHom.map_zero')
  exact absurd h10 (by decide)

/-- **Dyadic $p = 2$ Sharpness over $\mathbb{Q}$**: in contrast to odd primes $p \neq 2$ where
$\mathbb{Z}_p \otimes_{\mathbb{Z}} K_2^{\mathrm{tame}}(\mathcal{O}_{\mathbb{Q}})$ vanishes, at
$p = 2$ `algebraicK2IntegralPadicChern ℚ 2` sends `ratDyadicPadicTensorProducer` to a nonzero
class in `CohomInverseLimit ℚ 2`, so `ratDyadicPadicTensorProducer ≠ 0` and
`Nat.card (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2`
(`\label{thm:qcs-opkf-dyadic-sharpness}`). -/
theorem dyadic_nontrivial_and_card_padicTensor_rat_tameKernel :
    algebraicK2IntegralPadicChern ℚ 2 ratDyadicPadicTensorProducer ≠ 0 ∧
      ratDyadicPadicTensorProducer ≠ 0 ∧
      Nontrivial (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) ∧
      Nat.card (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 := by
  have hgen_val : (ratRingOfIntegersSteinbergGenerator : Additive (AlgebraicK2 ℚ)) =
      Additive.ofMul (Algebra.KTheory.milnorSym (-1 : ℚˣ) (-1 : ℚˣ)) := by
    have hmap : Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom (-1 : (𝓞 ℚ)ˣ) = (-1 : ℚˣ) := by
      ext
      simp
    change Additive.ofMul (PaperLib.Algebra.KTheory.AlgebraicK2.map (algebraMap (𝓞 ℚ) ℚ)
      (Algebra.KTheory.milnorSym (-1 : (𝓞 ℚ)ˣ) (-1 : (𝓞 ℚ)ˣ))) = _
    rw [Algebra.KTheory.milnorSym_map, hmap]
  have hchern_eq : algebraicK2IntegralPadicChern ℚ 2 ratDyadicPadicTensorProducer =
      InverseLimitSymbol.pAdicTateSymbol ℚ 2 (by norm_num)
        (MilnorKTheory.symbol₂ (-1 : ℚˣ) (-1 : ℚˣ)) := by
    refine InverseLimitSymbol.cohomInverseLimit_ext ℚ fun m ↦ ?_
    dsimp only [algebraicK2IntegralPadicChern, ratDyadicPadicTensorProducer,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [algebraicK2TameKernelPadicTensorEquivSPrime_tmul,
      cohomInverseLimitProj_algebraicK2SIntegralPadicChern_one_tmul,
      algebraicK2SIntegralChernLevel_mk,
      InverseLimitSymbol.cohomInverseLimitProj_pAdicTateSymbol]
    change ProjectiveGaloisSymbol.galoisSymbolUnmod ℚ (2 ^ m) _
        (algebraicK2FieldAddEquivChromaticMilnor ℚ
          (algebraicK2TameToSTameLinear (𝓞 ℚ) ℚ (primesAbovePrimeSet ℚ 2)
            ratRingOfIntegersSteinbergGenerator).1) = _
    rw [coe_algebraicK2TameToSTameLinear_apply, hgen_val,
      algebraicK2FieldAddEquivChromaticMilnor_milnorSym]
  have hchern_ne : algebraicK2IntegralPadicChern ℚ 2 ratDyadicPadicTensorProducer ≠ 0 := by
    rw [hchern_eq]
    exact InverseLimitSymbol.pAdicTateSymbol_rat_two_neg_one_ne_zero
  have hprod_ne : ratDyadicPadicTensorProducer ≠ 0 := fun h0 ↦ by
    apply hchern_ne
    rw [h0, map_zero]
  have hnt : Nontrivial (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    ⟨⟨ratDyadicPadicTensorProducer, 0, hprod_ne⟩⟩
  have hcardK : Nat.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 := by
    rw [Nat.card_congr (algebraicK2TameKernelEquivMilnor (𝓞 ℚ) ℚ).toEquiv,
      TameKernelFinite.card_integralTameKernel_ringOfIntegers_rat]
  have hfinK : Finite (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcardK]
      decide)
  have hExp : AddMonoid.ExponentExists (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
    AddMonoid.ExponentExists.of_finite
  let ePrim := TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor 2
    (algebraicK2TameKernel (𝓞 ℚ) ℚ) hExp
  have hprim_top : AddCommGroup.primaryComponent (algebraicK2TameKernel (𝓞 ℚ) ℚ) 2 = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨1, ?_⟩
    rw [pow_one]
    let hFintypeK : Fintype (algebraicK2TameKernel (𝓞 ℚ) ℚ) :=
      Fintype.ofFinite (algebraicK2TameKernel (𝓞 ℚ) ℚ)
    have hfintype : @Fintype.card (algebraicK2TameKernel (𝓞 ℚ) ℚ) hFintypeK = 2 := by
      rw [← @Nat.card_eq_fintype_card _ hFintypeK, hcardK]
    rw [← hfintype]
    apply Multiplicative.ofAdd.injective
    let hFintypeM : Fintype (Multiplicative (algebraicK2TameKernel (𝓞 ℚ) ℚ)) := hFintypeK
    rw [ofAdd_nsmul, ofAdd_zero]
    exact @pow_card_eq_one _ _ hFintypeM (Multiplicative.ofAdd z)
  have hcard_prim :
      Nat.card (AddCommGroup.primaryComponent (algebraicK2TameKernel (𝓞 ℚ) ℚ) 2) = 2 := by
    rw [hprim_top, Nat.card_congr (AddSubgroup.topEquiv.toEquiv), hcardK]
  have hcard_tensor : Nat.card (ℤ_[2] ⊗[ℤ] algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 := by
    rw [← Nat.card_congr ePrim.toEquiv, hcard_prim]
  exact ⟨hchern_ne, hprod_ne, hnt, hcard_tensor⟩

end OddPrimeProducersAndSharpness

end PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
