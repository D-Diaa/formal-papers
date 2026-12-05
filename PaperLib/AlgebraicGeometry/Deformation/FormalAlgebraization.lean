/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import PaperLib.AlgebraicGeometry.AdicThickeningSystem.AdicProjectiveLimit
public import PaperLib.AlgebraicGeometry.Deformation.FormalTower
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.GradedModuleSheaf
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.RingTheory.PowerSeries.AdicComplete
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.IsTensorProduct
import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.RingTheory.AdicCompletion.Finite
/-! # Grothendieck's Existence / Formal Algebraization Theorem (ÉGA III₁ Thm. 5.4.5)
Grothendieck (1961) §5.4 & Illusie (1971): Mittag–Leffler, `artinRees_pow_inf_eq_pow_smul`,
`FormalCoherentSystem`, `grothendieck_formal_algebraization`, witnesses, and counterexamples. -/
public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Pointwise
  IsAdicComplete ProjectiveSpectrum TopologicalSpace
open Submodule (mkQ mapQ liftQ factorPow quotEquivOfEq)
open LinearMap (quotKerEquivOfSurjective codRestrict)
open DirectSum (decompose sum_support_decompose decomposeLinearEquiv decompose_of_mem_same
  decompose_of_mem_ne)
open scoped DirectSum TensorProduct
namespace PaperLib.AlgebraicGeometry.Deformation
universe u v
private lemma map_pow_smul_le {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (I : Ideal R) (n : ℕ) (f : A →ₗ[R] B) :
    Submodule.map f (I ^ (n + 1) • ⊤) ≤ I ^ (n + 1) • ⊤ := by
  rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top

private lemma isInternal_iff {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (G : ι → Submodule R M) : DirectSum.IsInternal G ↔ iSupIndep G ∧ ⨆ i, G i = ⊤ :=
  DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top G
/-! ### 1. Mittag–Leffler Exactness, Artinian Stabilization, and Artin–Rees -/
section MittagLeffler
variable {R : Type u} [CommRing R] {K M Q : ℕ → Type v}
  [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)] [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, Module R (Q n)]
/-- Inverse system `(M n, θ n)` satisfies the **Mittag–Leffler condition**. -/
@[expose] def IsMittagLefflerSystem (θ : ∀ n, M (n + 1) →ₗ[R] M n) : Prop :=
  ∀ m, ∃ k, ∃ hmk : m ≤ k, ∀ n (hkn : k ≤ n),
    LinearMap.range (θLE θ (hmk.trans hkn)) = LinearMap.range (θLE θ hmk)

/-- Every inverse system of Artinian `R`-modules satisfies `IsMittagLefflerSystem`. -/
theorem isMittagLefflerSystem_of_isArtinian (θ : ∀ n, M (n + 1) →ₗ[R] M n)
    [∀ n, IsArtinian R (M n)] : IsMittagLefflerSystem θ := fun m ↦ by
  obtain ⟨d, hd⟩ := wellFoundedGT_iff_monotone_chain_condition.mp
    (inferInstance : WellFoundedGT (Submodule R (M m))ᵒᵈ)
    ⟨fun j ↦ OrderDual.toDual (LinearMap.range (θLE θ (Nat.le_add_right m j))), fun i j hij ↦ by
      change LinearMap.range (θLE θ (Nat.le_add_right m j)) ≤ _
      rw [← θLE_comp θ (Nat.le_add_right m i) (Nat.add_le_add_left hij m)]
      exact LinearMap.range_comp_le_range _ _⟩
  have hle {a b} (ha : m ≤ a) (hb : m ≤ b) (h : a = b) :
      LinearMap.range (θLE θ ha) = LinearMap.range (θLE θ hb) := by subst h; rfl
  exact ⟨m + d, Nat.le_add_right m d, fun n hn ↦
    (hle ((Nat.le_add_right m d).trans hn) (Nat.le_add_right m (n - m)) (by omega)).trans
      (congrArg OrderDual.ofDual (hd (n - m) (by omega)).symm)⟩

/-- Over a Noetherian local ring `(R, 𝔪)`, any finite `R`-module killed by `𝔪^(n+1)` is Artinian. -/
theorem isArtinian_of_finite_of_pow_smul_eq_bot [IsLocalRing R] [IsNoetherianRing R]
    {N : Type v} [AddCommGroup N] [Module R N] [Module.Finite R N] {n : ℕ}
    (hann : ((maximalIdeal R) ^ (n + 1) • (⊤ : Submodule R N)) = ⊥) : IsArtinian R N := by
  let I : Ideal R := maximalIdeal R ^ (n + 1)
  let _ : Module (R ⧸ I) N := Module.compHom N <| Ideal.Quotient.lift I
    (Algebra.lsmul R R N).toRingHom fun r hr ↦ LinearMap.ext fun x ↦
      (Submodule.mem_bot R).mp (hann ▸ Submodule.smul_mem_smul hr (Submodule.mem_top : x ∈ ⊤))
  have : IsScalarTower R (R ⧸ I) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := Module.Finite.of_restrictScalars_finite R (R ⧸ I) N; have : IsArtinian (R ⧸ I) N :=
    isArtinian_of_tower (R ⧸ I) inferInstance
  exact ⟨(RelHomClass.wellFounded (⟨fun S : Submodule R N ↦ ⟨S.toAddSubmonoid, fun q _ hx ↦
    Quotient.inductionOn' q fun r ↦ S.smul_mem r hx⟩, fun h ↦ lt_iff_le_not_ge.mpr ⟨fun _ hx ↦
      h.le hx, fun hle ↦ h.not_ge fun _ hx ↦ hle hx⟩⟩ : RelHom (LT.lt (α := Submodule R N))
      (LT.lt (α := Submodule (R ⧸ I) N))) (wellFounded_lt (α := Submodule (R ⧸ I) N))).apply⟩

/-- Over Noetherian local `(R, 𝔪)`, finite `R`-module systems killed by `𝔪^(n+1)` are ML. -/
theorem isMittagLefflerSystem_of_finite_quotient_maximalIdeal_pow
    [IsLocalRing R] [IsNoetherianRing R] (θ : ∀ n, M (n + 1) →ₗ[R] M n) [∀ n, Module.Finite R (M n)]
    (hann : ∀ n, ((maximalIdeal R) ^ (n + 1) • (⊤ : Submodule R (M n))) = ⊥) :
    IsMittagLefflerSystem θ :=
  have : ∀ n, IsArtinian R (M n) := fun n ↦ isArtinian_of_finite_of_pow_smul_eq_bot (hann n)
  isMittagLefflerSystem_of_isArtinian θ

private lemma θLE_comp_map {θ : ∀ n, K (n + 1) →ₗ[R] K n} {θ' : ∀ n, M (n + 1) →ₗ[R] M n}
    (f : ∀ n, K n →ₗ[R] M n) (hf : ∀ n x, θ' n (f (n + 1) x) = f n (θ n x))
    {m n : ℕ} (h : m ≤ n) (x : K n) : θLE θ' h (f n x) = f m (θLE θ h x) := by
  induction n, h using Nat.le_induction with
  | base => simp [θLE_refl]
  | succ k hk ih =>
    rw [θLE_succ_of_le θ' hk, θLE_succ_of_le θ hk]; exact (congrArg _ (hf k x)).trans (ih _)

/-- **Mittag–Leffler exactness**: `varprojlim` preserves short exactness when `(K_n)` is ML. -/
theorem exact_adicProjectiveLimitMap_of_isMittagLeffler
    {θK : ∀ n, K (n + 1) →ₗ[R] K n} {θM : ∀ n, M (n + 1) →ₗ[R] M n} {θQ : ∀ n, Q (n + 1) →ₗ[R] Q n}
    (ι : ∀ n, K n →ₗ[R] M n) (π : ∀ n, M n →ₗ[R] Q n)
    (hι : ∀ n x, θM n (ι (n + 1) x) = ι n (θK n x)) (hπ : ∀ n x, θQ n (π (n + 1) x) = π n (θM n x))
    (hinj : ∀ n, Function.Injective (ι n)) (hsurj : ∀ n, Function.Surjective (π n))
    (hex : ∀ n, Function.Exact (ι n) (π n)) (hML : IsMittagLefflerSystem θK) :
    Function.Injective (adicProjectiveLimitMap ι hι) ∧
      Function.Exact (adicProjectiveLimitMap ι hι) (adicProjectiveLimitMap π hπ) ∧
      Function.Surjective (adicProjectiveLimitMap π hπ) := by
  refine ⟨fun _ _ h ↦ Subtype.ext <| funext fun n ↦ hinj n <| by
      simpa only [adicProjectiveLimitMap_apply_val] using
        congrArg (fun z : adicProjectiveLimit θM ↦ z.1 n) h,
    fun m ↦ ⟨fun hm ↦ ?_, by rintro ⟨k, rfl⟩; ext n; simp only [adicProjectiveLimitMap_apply_val]
                             exact (hex n _).mpr ⟨k.1 n, rfl⟩⟩, fun q ↦ ?_⟩
  · choose k hk using fun n ↦ (hex n (m.1 n)).mp <| by
      have hn := congrArg (fun z : adicProjectiveLimit θQ ↦ z.1 n) hm
      rwa [adicProjectiveLimitMap_apply_val] at hn
    exact ⟨⟨k, (mem_adicProjectiveLimit_iff θK k).mpr fun n ↦ hinj n <| by
        rw [← hι n, hk (n + 1), θ_adicProjectiveLimit_val θM n m, hk n]⟩,
      Subtype.ext (funext fun n ↦ by rw [adicProjectiveLimitMap_apply_val, hk n])⟩
  · choose k₀ hmk₀ hstab₀ using hML
    let k : ℕ → ℕ := Nat.rec (k₀ 0) fun n prev ↦ max (k₀ (n + 1)) prev
    have hk_ge m : k₀ m ≤ k m := by cases m <;> [exact le_rfl; exact le_max_left _ _]
    have hk_mono n : k n ≤ k (n + 1) := le_max_right _ _; have hmk m := (hmk₀ m).trans (hk_ge m)
    let stab m := LinearMap.range (θLE θK (hmk m))
    have hst m n (hkn : k m ≤ n) : LinearMap.range (θLE θK ((hmk m).trans hkn)) = stab m :=
      (hstab₀ m n ((hk_ge m).trans hkn)).trans (hstab₀ m (k m) (hk_ge m)).symm
    have hstab_surj m y (hy : y ∈ stab m) : ∃ z, z ∈ stab (m + 1) ∧ θK m z = y :=
      let ⟨w, hw⟩ := (hst m (k (m + 1)) (hk_mono m)).symm ▸ hy
      ⟨θLE θK (hmk (m + 1)) w, ⟨w, rfl⟩, by rw [← θLE_self_succ θK m, θLE_comp_apply]; exact hw⟩
    have hq_le {m n} (h : m ≤ n) : θLE θQ h (q.1 n) = q.1 m := by
      simpa only [adicProjectiveLimitProj_apply] using θLE_adicProjectiveLimitProj_apply θQ h q
    choose s hs using fun n ↦ hsurj (k n) (q.1 (k n)); let a n := θLE θM (hmk n) (s n)
    have hdiff n : ∃ d, d ∈ stab n ∧ θM n (a (n + 1)) - a n = ι n d :=
      let ⟨u, hu⟩ := (hex (k n) _).mp (show π (k n) (θLE θM (hk_mono n) (s (n + 1)) - s n) = 0 by
        rw [map_sub, ← θLE_comp_map π hπ, hs (n + 1), hs n, hq_le (hk_mono n), sub_self])
      ⟨θLE θK (hmk n) u, ⟨u, rfl⟩, by
        dsimp only [a]; rw [← θLE_comp_map ι hι (hmk n) u, hu, map_sub, θLE_comp_apply,
          ← θLE_self_succ θM n, θLE_comp_apply]⟩
    choose d hd_stab hd_eq using hdiff
    let cP : ∀ n, { x : K n // x ∈ stab n } := Nat.rec ⟨0, zero_mem _⟩ fun n p ↦
      let h := hstab_surj n (p.1 + d n) (add_mem p.2 (hd_stab n)); ⟨h.choose, h.choose_spec.1⟩
    have hc n : θK n (cP (n + 1)).1 = (cP n).1 + d n :=
      (hstab_surj n ((cP n).1 + d n) (add_mem (cP n).2 (hd_stab n))).choose_spec.2
    refine ⟨⟨fun n ↦ a n - ι n (cP n).1, (mem_adicProjectiveLimit_iff θM _).mpr fun n ↦ by
        rw [map_sub, hι n, hc n, map_add, ← hd_eq n]; abel⟩, Subtype.ext <| funext fun n ↦ by
      rw [adicProjectiveLimitMap_apply_val, map_sub,
        show π n (a n) = q.1 n by rw [← θLE_comp_map π hπ (hmk n) (s n), hs n, hq_le (hmk n)],
        (hex n _).mpr ⟨(cP n).1, rfl⟩, sub_zero]⟩
end MittagLeffler
section ArtinReesAndCompleteRigidity
variable {R : Type u} [CommRing R]
/-- **Artin–Rees topological comparison**: `(I ^ n • ⊤) ⊓ N = I ^ (n - c) • ((I ^ c • ⊤) ⊓ N)`. -/
theorem artinRees_pow_inf_eq_pow_smul [IsNoetherianRing R] (I : Ideal R)
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M) :
    ∃ c, ∀ n, c ≤ n → (I ^ n • (⊤ : Submodule R M)) ⊓ N =
      I ^ (n - c) • ((I ^ c • (⊤ : Submodule R M)) ⊓ N) := Ideal.exists_pow_inf_eq_pow_smul I N

/-- Quotient base-change criterion: surjective `f` with kernel `J • ⊤` gives `IsBaseChange`. -/
theorem isBaseChange_quotient_of_surjective_ker (J : Ideal R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module (R ⧸ J) N]
    [IsScalarTower R (R ⧸ J) N] (f : M →ₗ[R] N) (hsurj : Function.Surjective f)
    (hker : LinearMap.ker f = (J • (⊤ : Submodule R M))) : IsBaseChange (R ⧸ J) f := by
  let eR : ((R ⧸ J) ⊗[R] M) ≃ₗ[R] N := (TensorProduct.quotTensorEquivQuotSMul M J).trans
    ((quotEquivOfEq _ _ hker.symm).trans (quotKerEquivOfSurjective f hsurj))
  have ht (r : R) (x : M) : eR (Ideal.Quotient.mk J r ⊗ₜ[R] x) = r • f x := by
    dsimp only [eR, LinearEquiv.trans_apply]; rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
    exact map_smul f r x
  let eQ : ((R ⧸ J) ⊗[R] M) ≃ₗ[R ⧸ J] N :=
    { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
      map_add' := eR.map_add, map_smul' := fun q z ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        induction z using TensorProduct.inductionOn with
        | tmul s x => obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
                      change eR ((Ideal.Quotient.mk J r * Ideal.Quotient.mk J a) ⊗ₜ[R] x) = _
                      rw [← map_mul, ht, ht, mul_smul]; exact (algebraMap_smul (R ⧸ J) r _).symm
        | add x y hx hy => change eR (Ideal.Quotient.mk J r • (x + y)) = _
                           rw [smul_add, eR.map_add, eR.map_add, smul_add, hx, hy] }
  exact IsBaseChange.of_equiv eQ fun x ↦ by
    change eR (Ideal.Quotient.mk J 1 ⊗ₜ[R] x) = f x; rw [ht, one_smul]

/-- **Complete Hom rigidity**: mod-`I^(n+1)` reductions recover Homs over complete `(R, I)`. -/
theorem bijective_linearMap_adicReduction [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Function.Bijective (fun (f : M →ₗ[R] N) ↦
      (⟨fun n ↦ mapQ (I ^ (n + 1) • ⊤) (I ^ (n + 1) • ⊤) f
          (by rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
              exact Submodule.smul_mono le_rfl le_top), fun _ ↦ by ext _; rfl⟩ :
        { φ : ∀ n : ℕ, (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) →ₗ[R]
            (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) //
          ∀ n : ℕ, (factorPow I N (Nat.le_succ (n + 1))).comp (φ (n + 1)) =
            (φ n).comp (factorPow I M (Nat.le_succ (n + 1))) })) := by
  have := IsAdicComplete.of_finite I N; let eN := completeEquivAdicProjectiveLimitFactorPow I N
  refine ⟨fun f₁ f₂ hEq ↦ LinearMap.ext fun m ↦ sub_eq_zero.mp (IsHausdorff.haus' (I := I)
    (f₁ m - f₂ m) fun n ↦ by
      rw [SModEq.sub_mem, sub_zero]; rcases n with _ | n
      · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact trivial
      · exact (Submodule.Quotient.eq _).mp <|
          congrArg (fun p ↦ p.1 n (Submodule.Quotient.mk m)) hEq),
    fun ⟨φ, hφ⟩ ↦ let ψ : M →ₗ[R] adicProjectiveLimit (M := fun n ↦
          N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) (fun n ↦ factorPow I N (Nat.le_succ (n + 1))) :=
        codRestrict _ (LinearMap.pi fun n ↦ (φ n).comp (mkQ (I ^ (n + 1) • ⊤))) fun m ↦
          (mem_adicProjectiveLimit_iff _ _).mpr fun n ↦ LinearMap.congr_fun (hφ n) _
      ⟨eN.symm.toLinearMap.comp ψ, Subtype.ext (funext fun n ↦ LinearMap.ext fun q ↦
        Quotient.inductionOn' q fun m ↦ by
          change Submodule.Quotient.mk (eN.symm (ψ m)) = φ n (Submodule.Quotient.mk m)
          rw [← completeEquivAdicProjectiveLimitFactorPow_apply_val I N]
          exact congrArg (fun z ↦ z.1 n) (eN.apply_symm_apply (ψ m)))⟩⟩
end ArtinReesAndCompleteRigidity
/-! ### 2. Data-Only Formal Graded Rings, `FormalCoherentSystem`, and `FormalProjectiveTower` -/
section FormalSystems
/-- Data-only inverse system `(S_n, ρ_n)` of `ℕ`-graded `R`-algebras. Zero `: Prop` fields. -/
structure FormalGradedRing (R : Type u) [CommRing R] : Type (u + 1) where
  /-- Level-`n` graded coordinate ring `S_n`. -/ ring : ℕ → Type u
  /-- `CommRing` instance on `ring n`. -/ [instCommRing : ∀ n, CommRing (ring n)]
  /-- `R`-algebra instance on `ring n`. -/ [instAlgebra : ∀ n, Algebra R (ring n)]
  /-- Degree-`d` piece `S_{n, d}`. -/ grade : ∀ n, ℕ → Submodule R (ring n)
  /-- Transition `S_{n+1} →ₐ[R] S_n`. -/ transition : ∀ n, ring (n + 1) →ₐ[R] ring n
section
variable {R : Type u} [CommRing R]
instance instFormalGradedRingCommRing (S : FormalGradedRing R) (n : ℕ) : CommRing (S.ring n) :=
  S.instCommRing n

instance instFormalGradedRingAlgebra (S : FormalGradedRing R) (n : ℕ) : Algebra R (S.ring n) :=
  S.instAlgebra n

/-- Data-only inverse system `(M_n, α_n)` of `ℤ`-graded modules over `S`. Zero `: Prop` fields. -/
structure FormalCoherentModule (S : FormalGradedRing R) : Type (u + 1) where
  /-- Level-`n` carrier `F_n`. -/ carrier : ℕ → Type u
  /-- `AddCommGroup` on `carrier n`. -/ [instAddCommGroup : ∀ n, AddCommGroup (carrier n)]
  /-- `S_n`-module on `carrier n`. -/ [instModule : ∀ n, Module (S.ring n) (carrier n)]
  /-- `R`-module on `carrier n`. -/ [instModuleR : ∀ n, Module R (carrier n)]
  /-- Degree-`d` piece `F_{n, d}`. -/ grade : ∀ n, ℤ → Submodule R (carrier n)
  /-- Transition `F_{n+1} →ₗ[R] F_n`. -/ transition : ∀ n, carrier (n + 1) →ₗ[R] carrier n

/-- Canonical alias `FormalCoherentSystem` for inverse systems of coherent sheaves / modules. -/
abbrev FormalCoherentSystem (S : FormalGradedRing R) : Type (u + 1) := FormalCoherentModule S

instance instFormalCoherentModuleAddCommGroup {S : FormalGradedRing R}
    (F : FormalCoherentSystem S) (n : ℕ) : AddCommGroup (F.carrier n) := F.instAddCommGroup n

instance instFormalCoherentModuleModule {S : FormalGradedRing R}
    (F : FormalCoherentSystem S) (n : ℕ) : Module (S.ring n) (F.carrier n) := F.instModule n

instance instFormalCoherentModuleModuleR {S : FormalGradedRing R}
    (F : FormalCoherentSystem S) (n : ℕ) : Module R (F.carrier n) := F.instModuleR n

/-- Data-only levelwise morphism between two `FormalCoherentSystem`s over `S`. -/
@[ext] structure FormalCoherentHom {S : FormalGradedRing R} (F G : FormalCoherentSystem S) :
    Type u where
  /-- Level-`n` map `F_n →ₗ[R] G_n`. -/ app : ∀ n, F.carrier n →ₗ[R] G.carrier n
end
/-- Data-only formal projective scheme tower `(X_n, ι_n, ℒ_n, β_n)` over `spf I`. -/
structure FormalProjectiveTower (R : Type u) [CommRing R] (I : Ideal R) : Type (u + 1) where
  /-- Level-`n` scheme `X_n`. -/ level : ℕ → Scheme.{u}
  /-- Map `X_n ⟶ (spf I).X n`. -/ proj : ∀ n, level n ⟶ (AdicThickeningSystem.spf I).X n
  /-- Transition `X_n ⟶ X_{n+1}`. -/ step : ∀ n, level n ⟶ level (n + 1)
  /-- Invertible sheaf `ℒ_n`. -/ lineBundle : ∀ n, InvertibleSheaf (level n)
  /-- Pullback iso `(step n)^* ℒ_{n+1} ≅ ℒ_n`. -/ pullbackIso : ∀ n,
    (Scheme.Modules.pullback (step n)).obj (lineBundle (n + 1)).obj ≅ (lineBundle n).obj

private lemma isInternal_of_pointwise {R : Type u} [CommRing R] {ι : Type*} [DecidableEq ι]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    {G : ∀ n, ι → Submodule R (M n)} (hint : ∀ n, DirectSum.IsInternal (G n))
    {L : Submodule R (∀ n, M n)} (Glim : ι → Submodule R L)
    (hmem : ∀ i (x : L), x ∈ Glim i → ∀ n, x.1 n ∈ G n i) (hspan : ⨆ i, Glim i = ⊤) :
    DirectSum.IsInternal Glim :=
  (isInternal_iff _).mpr ⟨iSupIndep_def.mpr fun d ↦ Submodule.disjoint_def.mpr fun x hxd hxs ↦
    Subtype.ext (funext fun n ↦ Submodule.disjoint_def.mp
      (iSupIndep_def.mp ((isInternal_iff _).mp (hint n)).1 d) (x.1 n) (hmem d x hxd n) <|
      Submodule.iSup_induction' (fun i ↦ ⨆ (_ : i ≠ d), Glim i)
        (motive := fun z _ ↦ z.1 n ∈ ⨆ (i) (_ : i ≠ d), G n i)
        (fun i _ hz ↦ Submodule.iSup_induction' (fun _ : i ≠ d ↦ Glim i)
          (motive := fun w _ ↦ w.1 n ∈ ⨆ (j) (_ : j ≠ d), G n j)
          (fun hi w hw ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hmem i w hw n)))
          (zero_mem _) (fun _ _ _ _ ↦ add_mem) hz) (zero_mem _) (fun _ _ _ _ ↦ add_mem) hxs), hspan⟩

@[instance_reducible] private def gradedAlgebraTransfer {R₁ R₂ A : Type*} [CommRing R₁]
    [CommRing R₂] [CommRing A] [Algebra R₁ A] [Algebra R₂ A] {G₁ : ℕ → Submodule R₁ A}
    (G₂ : ℕ → Submodule R₂ A) [GradedAlgebra G₁] (hmem : ∀ d x, x ∈ G₂ d ↔ x ∈ G₁ d) :
    GradedAlgebra G₂ := by
  have : SetLike.GradedMonoid G₂ :=
    { one_mem := (hmem 0 1).mpr (SetLike.GradedOne.one_mem (A := G₁)),
      mul_mem _ _ _ _ hx hy :=
        (hmem _ _).mpr (SetLike.GradedMul.mul_mem ((hmem _ _).mp hx) ((hmem _ _).mp hy)) }
  let toM : (⨁ d, G₂ d) →+ (⨁ d, G₁ d) := DirectSum.map fun d ↦
    ⟨⟨fun x ↦ ⟨x.1, (hmem d _).mp x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  let invM : (⨁ d, G₁ d) →+ (⨁ d, G₂ d) := DirectSum.map fun d ↦
    ⟨⟨fun x ↦ ⟨x.1, (hmem d _).mpr x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  exact DirectSum.IsInternal.gradedAlgebra <| by
    change Function.Bijective (DirectSum.coeAddMonoidHom G₂)
    rw [show DirectSum.coeAddMonoidHom G₂ = (DirectSum.coeAddMonoidHom G₁).comp toM from
      DirectSum.addHom_ext fun _ _ ↦ rfl]
    refine (DirectSum.Decomposition.isInternal G₁).comp
      (Function.bijective_iff_has_inverse.mpr ⟨invM,
        fun z ↦ DirectSum.induction_on z (by simp) (fun _ _ ↦ by simp [toM, invM]) (by simp_all),
        fun z ↦ DirectSum.induction_on z (by simp) (fun _ _ ↦ by simp [toM, invM]) (by simp_all)⟩)

/-- Submodule of compatible sequences lying pointwise in a family of submodules `G n`. -/
@[expose] def gradedLimitSub {R : Type u} [CommRing R] {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    (θ : ∀ n, M (n + 1) →ₗ[R] M n) (G : ∀ n, Submodule R (M n)) : Submodule R (∀ n, M n) :=
  ⟨⟨⟨{ x | (∀ n, θ n (x (n + 1)) = x n) ∧ ∀ n, x n ∈ G n },
      fun hx hy ↦ ⟨fun n ↦ by rw [Pi.add_apply, map_add, hx.1 n, hy.1 n]; rfl,
        fun n ↦ add_mem (hx.2 n) (hy.2 n)⟩⟩,
    ⟨fun n ↦ map_zero (θ n), fun n ↦ zero_mem (G n)⟩⟩,
    fun r _ hx ↦ ⟨fun n ↦ by rw [Pi.smul_apply, map_smul, hx.1 n]; rfl,
      fun n ↦ Submodule.smul_mem (G n) r (hx.2 n)⟩⟩

/-- Equivalence between compatible homogeneous sequences in `H` and `adicProjectiveLimit`. -/
@[expose] def gradedLimitEquiv {R : Type u} [CommRing R] {M : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] {θ : ∀ n, M (n + 1) →ₗ[R] M n}
    {L : Submodule R (∀ n, M n)} {G : ∀ n, Submodule R (M n)}
    (θd : ∀ n, G (n + 1) →ₗ[R] G n) (hθ : ∀ n (x : G (n + 1)), (θd n x).1 = θ n x.1)
    (hL : ∀ (x : L) n, θ n (x.1 (n + 1)) = x.1 n)
    (hmem : ∀ (x : ∀ n, M n), (∀ n, θ n (x (n + 1)) = x n) → (∀ n, x n ∈ G n) → x ∈ L)
    (H : Submodule R L) (hH : ∀ x : L, x ∈ H ↔ ∀ n, x.1 n ∈ G n) :
    H ≃ₗ[R] adicProjectiveLimit (M := fun n ↦ G n) θd :=
  { toFun x := ⟨fun n ↦ ⟨x.1.1 n, (hH x.1).mp x.2 n⟩,
      (mem_adicProjectiveLimit_iff _ _).mpr fun n ↦ Subtype.ext ((hθ n _).trans (hL x.1 n))⟩,
    invFun y := ⟨⟨fun n ↦ (y.1 n).1, hmem _ (fun n ↦ (hθ n _).symm.trans
      (congrArg Subtype.val (θ_adicProjectiveLimit_val _ n y))) fun n ↦ (y.1 n).2⟩,
      (hH _).mpr fun n ↦ (y.1 n).2⟩,
    left_inv _ := Subtype.ext (Subtype.ext (funext fun _ ↦ rfl)),
    right_inv _ := Subtype.ext (funext fun _ ↦ Subtype.ext rfl),
    map_add' _ _ := Subtype.ext (funext fun _ ↦ Subtype.ext rfl),
    map_smul' _ _ := Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }

private lemma map_decompose_eq {R A B ι : Type*} [DecidableEq ι] [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {G₁ : ι → Submodule R A}
    [DirectSum.Decomposition G₁] {G₂ : ι → Submodule R B} [DirectSum.Decomposition G₂]
    (f : A →ₗ[R] B) (hf : ∀ i (x : G₁ i), f x.1 ∈ G₂ i) {d : ι} {p : A} {y : B}
    (hy : y ∈ G₂ d) (hfp : f p = y) : f (DirectSum.decompose G₁ p d).1 = y := by
  classical
  have h0 := congrArg ((G₂ d).subtype.comp <|
    (DirectSum.component R ι (fun i ↦ G₂ i) d).comp (decomposeLinearEquiv G₂).toLinearMap)
    (show ∑ i ∈ (decompose G₁ p).support, f (decompose G₁ p i).1 = y by
      rw [← map_sum, sum_support_decompose]; exact hfp)
  rw [map_sum, Finset.sum_eq_single d] at h0
  · change (decompose G₂ _ d).1 = (decompose G₂ _ d).1 at h0
    rwa [decompose_of_mem_same G₂ (hf d _), decompose_of_mem_same G₂ hy] at h0
  · intro i _ hid; change (decompose G₂ _ d).1 = 0; rw [decompose_of_mem_ne G₂ (hf i _) hid]
  · intro hd; rw [DFinsupp.notMem_support_iff.mp hd, ZeroMemClass.coe_zero, map_zero, map_zero]

private lemma surjective_and_ker_of_degEquiv {R : Type u} [CommRing R] (I : Ideal R)
    [IsNoetherianRing R] [IsAdicComplete I R] {ι : Type*} [DecidableEq ι]
    {L : Type u} [AddCommGroup L] [Module R L] (Glim : ι → Submodule R L)
    [DirectSum.Decomposition Glim] {M : ℕ → Type u} [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (G : ∀ n, ι → Submodule R (M n)) [∀ n, DirectSum.Decomposition (G n)]
    (θd : ∀ (d : ι) (n : ℕ), G (n + 1) d →ₗ[R] G n d) (p : ∀ n, L →ₗ[R] M n)
    (hp_gr : ∀ n d (x : Glim d), p n x.1 ∈ G n d)
    (eLim : ∀ d : ι, Glim d ≃ₗ[R] adicProjectiveLimit (M := fun n ↦ G n d) (θd d))
    (heLim_val : ∀ n d (x : Glim d), ((eLim d x).1 n).1 = p n x.1)
    (hAnn : ∀ n d, (I ^ (n + 1) • (⊤ : Submodule R (G n d))) = ⊥)
    (hSurj : ∀ n d, Function.Surjective (θd d n))
    (hKer : ∀ n d, LinearMap.ker (θd d n) = (I ^ (n + 1) • (⊤ : Submodule R (G (n + 1) d))))
    (hFin : ∀ d, Module.Finite R (G 0 d)) (n : ℕ) :
    Function.Surjective (p n) ∧ LinearMap.ker (p n) = (I ^ (n + 1) • (⊤ : Submodule R L)) := by
  classical
  have hIfg : I.FG := IsNoetherian.noetherian I
  refine ⟨fun y ↦ Submodule.iSup_induction' (G n) (motive := fun z _ ↦ ∃ x : L, p n x = z)
      (fun d z hz ↦ let ⟨w, hw⟩ := adicProjectiveLimitProj_surjective (fun k ↦ hSurj k d) n ⟨z, hz⟩
        ⟨((eLim d).symm w).1, by
          rw [← heLim_val n d ((eLim d).symm w), LinearEquiv.apply_symm_apply]
          exact congrArg Subtype.val ((adicProjectiveLimitProj_apply _ n w) ▸ hw)⟩)
      ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h1, h2]⟩)
      (((isInternal_iff _).mp (DirectSum.Decomposition.isInternal (G n))).2 ▸ Submodule.mem_top),
    le_antisymm (fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx; rw [(sum_support_decompose Glim x).symm]
      refine Submodule.sum_mem _ fun d _ ↦ ?_; have : Module.Finite R (G 0 d) := hFin d
      have hz : eLim d (decompose Glim x d) ∈ (I ^ (n + 1) • (⊤ : Submodule R _)) := by
        rw [← ker_adicProjectiveLimitProj (I := I) hIfg (fun k ↦ hAnn k d) (fun k ↦ hSurj k d)
          (fun k ↦ hKer k d) n, LinearMap.mem_ker, adicProjectiveLimitProj_apply]
        exact Subtype.ext <| (heLim_val n d _).trans
          (map_decompose_eq (p n) (hp_gr n) (zero_mem _) hx)
      exact map_pow_smul_le I n (Glim d).subtype ⟨_, map_pow_smul_le I n (eLim d).symm.toLinearMap
        ⟨_, hz, (eLim d).symm_apply_apply _⟩, rfl⟩)
      (Submodule.smul_le.mpr fun r hr x _ ↦ by
        rw [LinearMap.mem_ker, map_smul, (sum_support_decompose (G n) (p n x)).symm,
          Finset.smul_sum]
        exact Finset.sum_eq_zero fun d _ ↦ congrArg (Subtype.val : G n d → M n) <|
          (Submodule.mem_bot R).mp (hAnn n d ▸ Submodule.smul_mem_smul hr Submodule.mem_top))⟩
namespace FormalGradedRing
variable {R : Type u} [CommRing R] (S : FormalGradedRing R)
/-- Transitions of `S` preserve the `ℕ`-grading. -/
@[expose] def IsGradedTransition : Prop :=
  ∀ (n d : ℕ) (x : S.ring (n + 1)), x ∈ S.grade (n + 1) d → S.transition n x ∈ S.grade n d

/-- Degree-`d` `R`-linear transition `S_{n+1, d} →ₗ[R] S_{n, d}`. -/
@[expose] def degTransition (hgr : S.IsGradedTransition) (d n : ℕ) :
    S.grade (n + 1) d →ₗ[R] S.grade n d :=
  ⟨⟨fun x ↦ ⟨S.transition n x.1, hgr n d x.1 x.2⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
    fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩

/-- Adic coherence predicate on `S` with respect to `I : Ideal R`. -/
@[expose] def IsAdic (I : Ideal R) : Prop :=
  ∃ hgr : S.IsGradedTransition, (∀ n, (I ^ (n + 1) • (⊤ : Submodule R (S.ring n))) = ⊥) ∧
    (∀ n d, (I ^ (n + 1) • (⊤ : Submodule R (S.grade n d))) = ⊥) ∧
    (∀ n d, Function.Surjective (S.degTransition hgr d n)) ∧
    (∀ n d, LinearMap.ker (S.degTransition hgr d n) =
      (I ^ (n + 1) • (⊤ : Submodule R (S.grade (n + 1) d)))) ∧
    (∀ d, Module.Finite R (S.grade 0 d))

/-- Special-fiber degree-one generation of `S.ring 0`. -/
@[expose] def IsDegOneGeneratedZero : Prop :=
  ∃ (r : ℕ) (g : Fin r → S.grade 0 1), ∀ d, 0 < d →
    (S.grade 0 d : Set (S.ring 0)) ⊆ Algebra.adjoin R (Set.range fun i : Fin r ↦ (g i).1)

/-- Degree-`d` compatible sequences as an `R`-submodule of `∀ n, S.ring n`. -/
@[expose] def limitGradeSub (d : ℕ) : Submodule R (∀ n, S.ring n) :=
  gradedLimitSub (fun n ↦ (S.transition n).toLinearMap) (fun n ↦ S.grade n d)

/-- **Homogeneous projective limit graded algebra** `S_∞ = ⨁_{d ≥ 0} varprojlim_n S_{n, d}`. -/
@[expose] def limitRing (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) :
    Subalgebra R (∀ n, S.ring n) where
  carrier := (⨆ d, S.limitGradeSub d : Submodule R (∀ n, S.ring n))
  one_mem' :=
    Submodule.mem_iSup_of_mem 0 ⟨fun n ↦ map_one (S.transition n), fun n ↦ (hmon n).one_mem⟩
  mul_mem' {x y} hx hy := Submodule.iSup_induction' S.limitGradeSub
    (motive := fun x _ ↦ x * y ∈ ⨆ d, S.limitGradeSub d) (fun i a ha ↦ Submodule.iSup_induction'
      S.limitGradeSub (motive := fun y _ ↦ a * y ∈ ⨆ d, S.limitGradeSub d)
      (fun j b hb ↦ Submodule.mem_iSup_of_mem (i + j) ⟨fun n ↦ by
          change S.transition n (a (n + 1) * b (n + 1)) = a n * b n
          rw [map_mul]; exact congrArg₂ (· * ·) (ha.1 n) (hb.1 n),
        fun n ↦ (hmon n).mul_mem (ha.2 n) (hb.2 n)⟩)
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact add_mem h1 h2) hy)
    (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact add_mem h1 h2) hx
  add_mem' := add_mem; zero_mem' := zero_mem _
  algebraMap_mem' r := Submodule.mem_iSup_of_mem 0 ⟨fun n ↦ (S.transition n).commutes r, fun n ↦ by
    change algebraMap R (S.ring n) r ∈ S.grade n 0
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (hmon n).one_mem⟩

/-- Elements of `S.limitRing hmon` satisfy the inverse-system transition equations. -/
theorem limitRing_compat (hmon : ∀ n, SetLike.GradedMonoid (S.grade n))
    (x : S.limitRing hmon) (n : ℕ) : S.transition n (x.1 (n + 1)) = x.1 n :=
  Submodule.iSup_induction' S.limitGradeSub (motive := fun z _ ↦ S.transition n (z (n + 1)) = z n)
    (fun _ _ hz ↦ hz.1 n) (map_zero _)
    (fun _ _ _ _ h1 h2 ↦ by rw [Pi.add_apply, map_add, h1, h2]; rfl) x.2

/-- Degree-`d` homogeneous piece of `S.limitRing hmon`. -/
@[expose] def limitGrade (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) (d : ℕ) :
    Submodule R (S.limitRing hmon) :=
  ⟨⟨⟨{ x | ∀ n, x.1 n ∈ S.grade n d }, fun hx hy n ↦ add_mem (hx n) (hy n)⟩, fun _ ↦ zero_mem _⟩,
    fun r _ hx n ↦ Submodule.smul_mem _ r (hx n)⟩

/-- Canonical `GradedAlgebra` instance on `S.limitRing hmon`. -/
@[instance_reducible] def gradedAlgebraLimitGrade [∀ n, GradedAlgebra (S.grade n)] :
    GradedAlgebra (S.limitGrade fun _ ↦ inferInstance) := by
  let hmon : ∀ n, SetLike.GradedMonoid (S.grade n) := fun _ ↦ inferInstance
  have : SetLike.GradedMonoid (S.limitGrade hmon) :=
    { one_mem n := (hmon n).one_mem, mul_mem _ _ _ _ hx hy n := (hmon n).mul_mem (hx n) (hy n) }
  exact DirectSum.IsInternal.gradedAlgebra <|
    isInternal_of_pointwise (fun n ↦ DirectSum.Decomposition.isInternal (S.grade n))
      (L := (S.limitRing hmon).toSubmodule) (S.limitGrade hmon) (fun _ _ hx ↦ hx)
      (eq_top_iff.mpr fun x _ ↦ Submodule.iSup_induction' S.limitGradeSub
        (motive := fun z hz ↦ (⟨z, hz⟩ : S.limitRing hmon) ∈ ⨆ d, S.limitGrade hmon d)
        (fun d _ hz ↦ Submodule.mem_iSup_of_mem d hz.2) (zero_mem _) (fun _ _ _ _ ↦ add_mem) x.2)

/-- Canonical `R`-linear equivalence `S.limitGrade hmon d ≃ₗ[R] adicProjectiveLimit`. -/
@[expose] def limitGradeEquiv (hmon : ∀ n, SetLike.GradedMonoid (S.grade n))
    (hgr : S.IsGradedTransition) (d : ℕ) : S.limitGrade hmon d ≃ₗ[R]
      adicProjectiveLimit (M := fun n ↦ S.grade n d) (S.degTransition hgr d) :=
  gradedLimitEquiv (L := (S.limitRing hmon).toSubmodule) (S.degTransition hgr d) (fun _ _ ↦ rfl)
    (fun x n ↦ S.limitRing_compat hmon x n)
    (fun _ h1 h2 ↦ Submodule.mem_iSup_of_mem d ⟨h1, h2⟩) (S.limitGrade hmon d) (fun _ ↦ Iff.rfl)

/-- Level-`n` projection `S_∞ →ₐ[R] S_n`. -/
@[expose] def limitProj (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) (n : ℕ) :
    S.limitRing hmon →ₐ[R] S.ring n :=
  ⟨⟨⟨⟨fun x ↦ x.1 n, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Level-`n` evaluation of `S.limitGradeEquiv` agrees with `S.limitProj`. -/
@[simp] theorem limitGradeEquiv_apply (hmon : ∀ n, SetLike.GradedMonoid (S.grade n))
    (hgr : S.IsGradedTransition) (d n : ℕ) (x : S.limitGrade hmon d) :
    ((S.limitGradeEquiv hmon hgr d x).1 n).1 = S.limitProj hmon n x.1 := rfl

/-- `(R ⧸ I^(n+1))`-algebra structure on `S.ring n` induced by `I^(n+1)`-annihilation. -/
@[instance_reducible, expose] def quotAlgebra (I : Ideal R)
    (hRingAnn : ∀ n, (I ^ (n + 1) • (⊤ : Submodule R (S.ring n))) = ⊥) (n : ℕ) :
    Algebra (R ⧸ I ^ (n + 1)) (S.ring n) :=
  RingHom.toAlgebra <| Ideal.Quotient.lift (I ^ (n + 1)) (algebraMap R (S.ring n)) fun r hr ↦ by
    have h0 : r • (1 : S.ring n) = 0 :=
      (Submodule.mem_bot R).mp (hRingAnn n ▸ Submodule.smul_mem_smul hr Submodule.mem_top)
    simpa [Algebra.smul_def] using h0

/-- Degree-`d` piece `S.grade n d` viewed as an `(R ⧸ I^(n+1))`-submodule of `S.ring n`. -/
@[expose] def quotGrade (I : Ideal R)
    (hRingAnn : ∀ n, (I ^ (n + 1) • (⊤ : Submodule R (S.ring n))) = ⊥) (n d : ℕ) :
    let _ := S.quotAlgebra I hRingAnn n; Submodule (R ⧸ I ^ (n + 1)) (S.ring n) :=
  let _ := S.quotAlgebra I hRingAnn n; ⟨(S.grade n d).toAddSubmonoid, fun q _ hx ↦
    Quotient.inductionOn' q fun r ↦ by
      change algebraMap R (S.ring n) r * _ ∈ _
      rw [← Algebra.smul_def]; exact (S.grade n d).smul_mem r hx⟩

/-- `GradedAlgebra` instance on `S.quotGrade I hRingAnn n`. -/
@[instance_reducible] def gradedAlgebraQuotGrade (I : Ideal R)
    (hRingAnn : ∀ n, (I ^ (n + 1) • (⊤ : Submodule R (S.ring n))) = ⊥) (n : ℕ)
    [GradedAlgebra (S.grade n)] :
    let _ := S.quotAlgebra I hRingAnn n; GradedAlgebra (S.quotGrade I hRingAnn n) :=
  let _ := S.quotAlgebra I hRingAnn n; gradedAlgebraTransfer (G₁ := S.grade n) _ (fun _ _ ↦ Iff.rfl)

/-- Structure-sheaf `FormalCoherentSystem` of `S` viewed as a `ℤ`-graded self-module. -/
@[expose] def asCoherentSystem : FormalCoherentSystem S where
  carrier := S.ring; instAddCommGroup _ := inferInstance; instModule _ := inferInstance
  instModuleR _ := inferInstance; transition n := (S.transition n).toLinearMap
  grade n d := match d with | .ofNat k => S.grade n k | .negSucc _ => ⊥
end FormalGradedRing
namespace FormalCoherentModule
variable {R : Type u} [CommRing R] {S : FormalGradedRing R} (F : FormalCoherentSystem S)
/-- Serre twist `F(m)` of `F`, shifting every level's `ℤ`-grading by `m`. -/
@[expose] def twist (m : ℤ) : FormalCoherentSystem S where
  carrier := F.carrier; instAddCommGroup := F.instAddCommGroup; instModule := F.instModule
  instModuleR := F.instModuleR; grade n k := F.grade n (k + m); transition := F.transition

/-- Associated quasi-coherent sheaf `F_n~` on `Proj (S.grade n)` at level `n`. -/
@[expose] def levelSheaf (n : ℕ) [GradedRing (S.grade n)]
    [GradedModuleAction (S.grade n) (F.grade n)] : (Proj (S.grade n)).Modules :=
  Proj.gradedModuleSheaf (S.grade n) (F.grade n)

/-- Transitions of `F` preserve grading and are `S.transition`-semilinear. -/
@[expose] def IsGradedSemilinear : Prop :=
  (∀ n (d : ℤ) x, x ∈ F.grade (n + 1) d → F.transition n x ∈ F.grade n d) ∧
  (∀ n (a : S.ring (n + 1)) x, F.transition n (a • x) = S.transition n a • F.transition n x)

/-- Degree-`d` `R`-linear transition `F_{n+1, d} →ₗ[R] F_{n, d}`. -/
@[expose] def degTransition (hgr : F.IsGradedSemilinear) (d : ℤ) (n : ℕ) :
    F.grade (n + 1) d →ₗ[R] F.grade n d :=
  ⟨⟨fun x ↦ ⟨F.transition n x.1, hgr.1 n d x.1 x.2⟩, fun _ _ ↦ Subtype.ext (map_add _ _ _)⟩,
    fun _ _ ↦ Subtype.ext (map_smul _ _ _)⟩

/-- Adic coherence predicate on `F` over `S` with respect to `I : Ideal R`. -/
@[expose] def IsAdicCoherent (I : Ideal R) : Prop :=
  ∃ hgr : F.IsGradedSemilinear, (∀ n, IsScalarTower R (S.ring n) (F.carrier n)) ∧
    (∀ n, GradedModuleAction (S.grade n) (F.grade n)) ∧
    (∀ n, Nonempty (DirectSum.Decomposition (F.grade n))) ∧
    (∀ n (d : ℤ), (I ^ (n + 1) • (⊤ : Submodule R (F.grade n d))) = ⊥) ∧
    (∀ n (d : ℤ), Function.Surjective (F.degTransition hgr d n)) ∧
    (∀ n (d : ℤ), LinearMap.ker (F.degTransition hgr d n) =
      (I ^ (n + 1) • (⊤ : Submodule R (F.grade (n + 1) d)))) ∧
    (∀ d : ℤ, Module.Finite R (F.grade 0 d)) ∧
    (∃ (s : ℕ) (e : Fin s → ℤ) (g : ∀ j : Fin s, F.grade 0 (e j)), ∀ (d : ℤ) (y : F.grade 0 d),
      ∃ c : ∀ j : Fin s, S.grade 0 (d - e j).toNat,
        y.1 = ∑ j : Fin s, if _ : 0 ≤ d - e j then (c j).1 • (g j).1 else 0)

/-- Serre twisting preserves `IsAdicCoherent`. -/
theorem twist_isAdicCoherent (I : Ideal R) (hF : F.IsAdicCoherent I) (m : ℤ) :
    (F.twist m).IsAdicCoherent I := by
  classical
  rcases hF with ⟨hgr, hTow, hAct, hDec, hAnn, hSurj, hKer, hFin, s, e, g, hg⟩
  refine ⟨⟨fun n d ↦ hgr.1 n (d + m), hgr.2⟩, hTow, fun n ↦ ⟨fun {k d a x} ha hx ↦ by
      have h := (hAct n).smul_mem ha hx; rwa [← add_assoc] at h⟩, fun n ↦ ?_,
    fun n d ↦ hAnn n (d + m), fun n d ↦ hSurj n (d + m), fun n d ↦ hKer n (d + m),
    fun d ↦ hFin (d + m), s, fun j ↦ e j - m, fun j ↦ ⟨(g j).1, by
      change (g j).1 ∈ F.grade 0 (e j - m + m); rw [sub_add_cancel]; exact (g j).2⟩, fun d y ↦ by
      obtain ⟨c, hc⟩ := hg (d + m) y; have heq j : d - (e j - m) = d + m - e j := by omega
      exact ⟨fun j ↦ ⟨(c j).1, by rw [heq j]; exact (c j).2⟩, hc.trans <| Finset.sum_congr rfl
        fun j _ ↦ by
          dsimp only; by_cases h1 : 0 ≤ d + m - e j <;> simp only [heq j, h1, ↓reduceDIte] <;> rfl⟩⟩
  let _ := (hDec n).some
  have hint := (isInternal_iff (F.grade n)).mp (DirectSum.Decomposition.isInternal (F.grade n))
  exact ⟨((isInternal_iff _).mpr ⟨hint.1.comp (Equiv.addRight m).injective,
    (Equiv.iSup_comp (g := F.grade n) (Equiv.addRight m)).trans hint.2⟩).chooseDecomposition⟩

/-- Degree-`d` compatible sequences as an `R`-submodule of `∀ n, F.carrier n`. -/
@[expose] def limitGradeSub (d : ℤ) : Submodule R (∀ n, F.carrier n) :=
  gradedLimitSub F.transition (fun n ↦ F.grade n d)

/-- **Algebraized graded module** `L = ⨁_{d : ℤ} varprojlim_n F_{n, d}`. -/
@[expose] def limitModule : Submodule R (∀ n, F.carrier n) := ⨆ d : ℤ, F.limitGradeSub d

/-- Degree-`d` homogeneous piece of `F.limitModule`. -/
@[expose] def limitGrade (d : ℤ) : Submodule R F.limitModule :=
  ⟨⟨⟨{ x | ∀ n, x.1 n ∈ F.grade n d }, fun hx hy n ↦ add_mem (hx n) (hy n)⟩, fun _ ↦ zero_mem _⟩,
    fun r _ hx n ↦ Submodule.smul_mem _ r (hx n)⟩

/-- Level-`n` projection `F.limitModule →ₗ[R] F.carrier n`. -/
@[expose] def limitProj (n : ℕ) : F.limitModule →ₗ[R] F.carrier n :=
  ⟨⟨fun x ↦ x.1 n, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
end FormalCoherentModule
/-- Compatibility predicate for a `FormalCoherentHom`. -/
@[expose] def FormalCoherentHom.IsCompatible {R : Type u} [CommRing R] {S : FormalGradedRing R}
    {F G : FormalCoherentSystem S} (φ : FormalCoherentHom F G) : Prop :=
  (∀ n x, G.transition n (φ.app (n + 1) x) = φ.app n (F.transition n x)) ∧
  (∀ n (a : S.ring n) x, φ.app n (a • x) = a • φ.app n x) ∧
  (∀ n (d : ℤ) x, x ∈ F.grade n d → φ.app n x ∈ G.grade n d)

/-- Any `I`-adic `FormalGradedRing` yields an `I`-adic coherent structure-sheaf system. -/
theorem FormalGradedRing.asCoherentSystem_isAdicCoherent {R : Type u} [CommRing R] (I : Ideal R)
    (S : FormalGradedRing R) [hGA : ∀ n, GradedAlgebra (S.grade n)] (hadic : S.IsAdic I) :
    S.asCoherentSystem.IsAdicCoherent I := by
  classical
  rcases hadic with ⟨hgr, _, hAnn, hSurj, hKer, hFin⟩
  refine ⟨⟨fun n d ↦ (match d with | .ofNat k => hgr n k | .negSucc _ => fun x hx ↦
      show (S.transition n x : _) = 0 from (hx : (x : S.ring (n + 1)) = 0).symm ▸ map_zero _),
    fun n a x ↦ map_mul (S.transition n) a x⟩,
    fun n ↦ (inferInstance : IsScalarTower R (S.ring n) (S.ring n)),
    fun n ↦ ⟨fun {k d a x} ha hx ↦ by cases d with
      | ofNat _ => exact (hGA n).mul_mem ha hx
      | negSucc _ => have hx0 : x = 0 := hx; rw [hx0, smul_zero]; exact zero_mem _⟩,
    fun n ↦ ?_,
    fun n d ↦ d.casesOn (hAnn n) fun _ ↦ eq_bot_iff.mpr fun x _ ↦ Subtype.ext x.2,
    fun n d ↦ d.casesOn (hSurj n) fun _ y ↦ ⟨0, (map_zero _).trans (Subtype.ext y.2.symm)⟩,
    fun n d ↦ d.casesOn (hKer n) fun _ ↦ (eq_bot_iff.mpr fun x _ ↦ Subtype.ext x.2).trans
      (eq_bot_iff.mpr fun x _ ↦ Subtype.ext x.2).symm,
    fun d ↦ d.casesOn hFin fun _ ↦ (inferInstance : Module.Finite R (⊥ : Submodule R (S.ring 0))),
    1, fun _ ↦ 0, fun _ ↦ ⟨(1 : S.ring 0), (hGA 0).one_mem⟩, fun d y ↦ by cases d with
      | ofNat k => exact ⟨fun _ ↦ y, by
          let y0 : S.ring 0 := y.1
          simp only [Int.ofNat_eq_natCast, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            sub_zero, Nat.cast_nonneg, ↓reduceDIte, Finset.sum_const, Finset.card_singleton,
            one_smul]
          exact (mul_one y0).symm⟩
      | negSucc _ => have hy0 : y.1 = 0 := y.2; exact ⟨fun _ ↦ 0, by simp [hy0]⟩⟩
  have hint := (isInternal_iff (S.grade n)).mp (DirectSum.Decomposition.isInternal _)
  refine ⟨((isInternal_iff _).mpr ⟨iSupIndep_def.mpr fun d ↦ ?_, top_unique <|
    hint.2 ▸ iSup_le fun k ↦ le_iSup_of_le (Int.ofNat k) le_rfl⟩).chooseDecomposition⟩
  cases d with
  | negSucc _ => exact disjoint_bot_left
  | ofNat k => refine (iSupIndep_def.mp hint.1 k).mono_right (iSup₂_le fun i h ↦ ?_); cases i with
    | negSucc _ => exact bot_le
    | ofNat j => exact le_iSup₂_of_le j (fun hj ↦ h (congrArg Int.ofNat hj)) le_rfl
end FormalSystems
/-! ### 3. Coordinate Ring Lifting, Formal Completion, and Grothendieck's Existence Theorem -/
section FormalAlgebraizationTheorem
variable {R : Type u} [CommRing R]
namespace FormalGradedRing
/-- Every degree-`d` piece `S.limitGrade hmon d` is a finitely generated `R`-module. -/
theorem finite_limitGrade (I : Ideal R) [IsAdicComplete I R] (S : FormalGradedRing R)
    (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) (hadic : S.IsAdic I) (d : ℕ) :
    Module.Finite R (S.limitGrade hmon d) := by
  rcases hadic with ⟨hgr, _, hAnn, hSurj, hKer, hFin⟩; have := hFin d
  have := finite_adicProjectiveLimit (I := I) (θ := S.degTransition hgr d) (hAnn · d) (hSurj · d)
    (hKer · d); exact Module.Finite.equiv (S.limitGradeEquiv hmon hgr d).symm

/-- `S.limitProj hmon n` maps `S.limitGrade hmon d` surjectively onto `S.grade n d`. -/
theorem limitProj_grade_surjective (I : Ideal R) (S : FormalGradedRing R)
    (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) (hadic : S.IsAdic I) (n d : ℕ)
    (y : S.grade n d) : ∃ x : S.limitGrade hmon d, S.limitProj hmon n x.1 = y.1 :=
  let ⟨hgr, _, _, hSurj, _, _⟩ := hadic
  let ⟨z, hz⟩ := adicProjectiveLimitProj_surjective (fun k ↦ hSurj k d) n y
  ⟨(S.limitGradeEquiv hmon hgr d).symm z,
    congrArg Subtype.val (adicProjectiveLimitProj_apply _ n z ▸ hz)⟩

/-- Over complete Noetherian `(R, I)`, `S.limitProj hmon n` is surjective, kernel `I^(n+1)•⊤`. -/
theorem limitProj_surjective_and_ker (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R]
    (S : FormalGradedRing R) [∀ k, GradedAlgebra (S.grade k)] (hadic : S.IsAdic I) (n : ℕ) :
    let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
    Function.Surjective (S.limitProj hmon n) ∧ LinearMap.ker (S.limitProj hmon n).toLinearMap =
      (I ^ (n + 1) • (⊤ : Submodule R (S.limitRing hmon))) := by
  intro hmon; rcases hadic with ⟨hgr, _, hA, hS, hK, hF⟩; let _ := S.gradedAlgebraLimitGrade
  exact surjective_and_ker_of_degEquiv I (S.limitGrade hmon) S.grade (S.degTransition hgr)
    (fun k ↦ (S.limitProj hmon k).toLinearMap) (fun k _ x ↦ x.2 k)
    (S.limitGradeEquiv hmon hgr) (fun _ _ _ ↦ rfl) hA hS hK hF n

open _root_.SymmetricAlgebra in
/-- **Nakayama lifting of homogeneous degree-one generators** from `S.ring 0` to `S.limitRing`. -/
theorem exists_degOneGen_limitRing (I : Ideal R) [IsAdicComplete I R] (S : FormalGradedRing R)
    (hmon : ∀ n, SetLike.GradedMonoid (S.grade n)) [GradedAlgebra (S.grade 0)]
    (hadic : S.IsAdic I) (hgen0 : S.IsDegOneGeneratedZero) :
    ∃ (r : ℕ) (v : (Fin r → R) →ₗ[R] S.limitGrade hmon 1), ∀ d, 0 < d →
      (S.limitGrade hmon d : Set (S.limitRing hmon)) ⊆
        Algebra.adjoin R (Set.range fun m : Fin r → R ↦ (v m).1) := by
  classical
  rcases hadic with ⟨hgr, hRingAnn, hAnn, hSurj, hKer, hFin⟩; rcases hgen0 with ⟨r, g0, hg0⟩
  let lG := S.limitGrade hmon
  choose g hg using fun i : Fin r ↦
    S.limitProj_grade_surjective I hmon ⟨hgr, hRingAnn, hAnn, hSurj, hKer, hFin⟩ 0 1 (g0 i)
  let v0 := Fintype.linearCombination R g0; let v := Fintype.linearCombination R g
  let _ : SetLike.GradedMonoid lG :=
    { one_mem n := (hmon n).one_mem, mul_mem _ _ _ _ hx hy n := (hmon n).mul_mem (hx n) (hy n) }
  let f0 := gradedLift R (S.grade 0) v0; let f := gradedLift R lG v
  have hcomp0 p : S.limitProj hmon 0 (f p) = f0 p := by
    rw [gradedLift_apply, gradedLift_apply]
    exact AlgHom.congr_fun (algHom_ext (F := (S.limitProj hmon 0).comp (lift ((lG 1).subtype ∘ₗ v)))
      (G := lift ((S.grade 0 1).subtype ∘ₗ v0)) <| LinearMap.ext fun m ↦ by
        simp [v, v0, Fintype.linearCombination_apply, map_sum, map_smul, hg]) p
  have hf_adj p : f p ∈ Algebra.adjoin R (Set.range fun m : Fin r → R ↦ (v m).1) := by
    rw [gradedLift_apply]
    let lA : SymmetricAlgebra R (Fin r → R) →ₐ[R] Algebra.adjoin R (Set.range fun m ↦ (v m).1) :=
      lift ⟨⟨fun m ↦ ⟨(v m).1, Algebra.subset_adjoin ⟨m, rfl⟩⟩, fun _ _ ↦ Subtype.ext (by simp)⟩,
        fun _ _ ↦ Subtype.ext (by simp)⟩
    exact AlgHom.congr_fun (algHom_ext (F := (Algebra.adjoin R _).val.comp lA)
      (G := lift ((lG 1).subtype ∘ₗ v)) (LinearMap.ext fun m ↦ by simp [lA])) p ▸ (lA p).2
  refine ⟨r, v, fun d hd x hx ↦ ?_⟩
  let symG := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin r → R)
  have := Module.Finite.of_basis ((Pi.basisFun R (Fin r)).symmetricAlgebraHomogeneous d)
  obtain ⟨N, π, hπ⟩ := Module.Finite.exists_fin' R (symG d)
  let fd : symG d →ₗ[R] lG d := ⟨⟨fun p ↦ ⟨f p.1, f.map_mem p.2⟩, fun _ _ ↦ Subtype.ext (map_add _
    _ _)⟩, fun c a ↦ Subtype.ext (by change f (c • a.1) = c • f a.1
                                     rw [gradedLift_apply, gradedLift_apply]; exact map_smul _ _ _)⟩
  let Ψ := (S.limitGradeEquiv hmon hgr d).toLinearMap.comp (fd.comp π)
  have hΨ0 : Function.Surjective ((adicProjectiveLimitProj (M := fun n ↦ S.grade n d)
      (S.degTransition hgr d) 0).comp Ψ) := fun y0 ↦ by
    have hsub : Algebra.adjoin R (Set.range fun i : Fin r ↦ (g0 i).1) ≤
        Algebra.adjoin R (Set.range fun m : Fin r → R ↦ (v0 m).1) :=
      Algebra.adjoin_le fun _ ⟨i, hi⟩ ↦ Algebra.subset_adjoin ⟨Pi.single i 1, by
        simpa [v0, Fintype.linearCombination_apply] using hi⟩
    obtain ⟨p, hp⟩ := adjoin_range_subset_range_gradedLift R (S.grade 0) v0 (hsub (hg0 d hd y0.2))
    obtain ⟨c, hc⟩ := hπ (decompose symG p d); refine ⟨c, Subtype.ext ?_⟩
    rw [LinearMap.comp_apply, adicProjectiveLimitProj_apply]
    change S.limitProj hmon 0 (f (π c).1) = y0.1; rw [hcomp0, hc, gradedLift_apply]
    exact map_decompose_eq (f := (lift ((S.grade 0 1).subtype ∘ₗ v0)).toLinearMap)
      (fun i z ↦ by simpa [f0, gradedLift_apply] using f0.map_mem z.2) y0.2
      (by simpa [f0, gradedLift_apply] using hp)
  obtain ⟨c, hc⟩ := adicProjectiveLimit_surjective_of_proj_zero_surjective
    (I := I) (hAnn · d) (hSurj · d) (hKer · d) Ψ hΨ0 (S.limitGradeEquiv hmon hgr d ⟨x, hx⟩)
  have hx_eq : x = f (π c).1 :=
    (congrArg Subtype.val ((S.limitGradeEquiv hmon hgr d).injective hc)).symm
  exact hx_eq ▸ hf_adj (π c).1
end FormalGradedRing
section FormalCompletion
variable (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R]
  (S : FormalGradedRing R) [∀ k, GradedAlgebra (S.grade k)] (hadic : S.IsAdic I)
  {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module (S.limitRing (fun _ ↦ inferInstance)) M]
  [IsScalarTower R (S.limitRing (fun _ ↦ inferInstance)) M]
  [Module (S.limitRing (fun _ ↦ inferInstance)) N]
  [IsScalarTower R (S.limitRing (fun _ ↦ inferInstance)) N]
/-- Quotient `S.ring n`-module structure on `M ⧸ I^(n+1) • ⊤` via `S.limitProj hmon n`. -/
@[instance_reducible, expose] def quotModuleOfLimitProj (n : ℕ) :
    Module (S.ring n) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) :=
  let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
  let A := S.limitRing hmon; let J := I ^ (n + 1) • (⊤ : Submodule R M)
  let hsk := S.limitProj_surjective_and_ker I hadic n
  let ρA : A →+* Module.End R (M ⧸ J) :=
    { toFun a := mapQ J J (Algebra.lsmul R R M a) (by
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top),
      map_one' := by ext x; exact congrArg _ (one_smul A x)
      map_mul' _ _ := by ext x; exact congrArg _ (mul_smul _ _ x)
      map_zero' := by ext x; exact congrArg _ (zero_smul A x)
      map_add' _ _ := by ext x; exact congrArg _ (add_smul _ _ x) }
  Module.compHom _ <| (Ideal.Quotient.lift _ ρA fun a ha ↦ by
    ext m; refine (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.smul_induction_on
      (p := fun x ↦ x • m ∈ J) (hsk.2 ▸ ha : a ∈ I ^ (n + 1) • (⊤ : Submodule R A))
      (fun r hr _ _ ↦ by rw [smul_assoc]; exact Submodule.smul_mem_smul hr Submodule.mem_top)
      (fun _ _ h1 h2 ↦ by rw [add_smul]; exact add_mem h1 h2)).comp
    (RingHom.quotientKerEquivOfSurjective (f := (S.limitProj hmon n).toRingHom)
      hsk.1).symm.toRingHom

/-- `I`-adic completion functor sending `(M, ℳ)` to its `FormalCoherentSystem S`. -/
@[expose] def formalCompletionSystem (ℳ : ℤ → Submodule R M) : FormalCoherentSystem S where
  carrier n := M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))
  instAddCommGroup _ := inferInstance; instModule n := quotModuleOfLimitProj I S hadic n
  instModuleR _ := inferInstance; transition n := factorPow I M (Nat.le_succ (n + 1))
  grade n d := Submodule.map (mkQ (I ^ (n + 1) • (⊤ : Submodule R M))) (ℳ d)

/-- Scalar action of `S.limitProj hmon n a` on `(formalCompletionSystem I S hadic ℳ).carrier n`. -/
theorem formalCompletionSystem_smul_mk (ℳ : ℤ → Submodule R M) (n : ℕ)
    (a : S.limitRing (fun _ ↦ inferInstance)) (m : M) :
    let q : (formalCompletionSystem I S hadic ℳ).carrier n := Submodule.Quotient.mk m
    S.limitProj (fun _ ↦ inferInstance) n a • q =
      (Submodule.Quotient.mk (a • m) : (formalCompletionSystem I S hadic ℳ).carrier n) := by
  let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance; intro q
  let e := RingHom.quotientKerEquivOfSurjective (f := (S.limitProj hmon n).toRingHom)
    (S.limitProj_surjective_and_ker I hadic n).1
  have h1 := e.symm_apply_apply (Ideal.Quotient.mk (RingHom.ker (S.limitProj hmon n).toRingHom) a)
  have hcomp (f : S.ring n →+* Module.End R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))) s x :
      (Module.compHom _ f).smul s x = f s x := rfl
  change (quotModuleOfLimitProj I S hadic (M := M) n).smul (S.limitProj hmon n a)
    (Submodule.Quotient.mk m) = _
  unfold quotModuleOfLimitProj; rw [hcomp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, show e.symm (S.limitProj hmon n a) = Ideal.Quotient.mk _ a from h1]; rfl

/-- Scalar tower `R → S.ring n → End((formalCompletionSystem I S hadic ℳ).carrier n)`. -/
instance instIsScalarTowerFormalCompletion (ℳ : ℤ → Submodule R M) (n : ℕ) :
    IsScalarTower R (S.ring n) ((formalCompletionSystem I S hadic ℳ).carrier n) :=
  IsScalarTower.of_algebraMap_smul fun r q ↦ Quotient.inductionOn' q fun m ↦ by
    let qm : (formalCompletionSystem I S hadic ℳ).carrier n := Submodule.Quotient.mk m
    change S.limitProj (fun _ ↦ inferInstance) n (algebraMap R _ r) • qm = r • qm
    rw [formalCompletionSystem_smul_mk I S hadic ℳ]; exact congrArg _ (algebraMap_smul _ r m)

/-- `R` and `S.ring n` scalar actions commute on `(formalCompletionSystem ...).carrier n`. -/
instance instSMulCommClassFormalCompletion (ℳ : ℤ → Submodule R M) (n : ℕ) :
    SMulCommClass R (S.ring n) ((formalCompletionSystem I S hadic ℳ).carrier n) :=
  ⟨fun r s q ↦ by rw [← algebraMap_smul (S.ring n) r (s • q), ← algebraMap_smul (S.ring n) r q,
    smul_smul, mul_comm, ← smul_smul]⟩

/-- Scalar tower `IsScalarTower R (S.ring n)` for `quotModuleOfLimitProj`. -/
theorem isScalarTower_quotModuleOfLimitProj (n : ℕ) :
    let _ := quotModuleOfLimitProj I S hadic (M := M) n
    IsScalarTower R (S.ring n) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) :=
  instIsScalarTowerFormalCompletion I S hadic (fun _ ↦ ⊥) n

/-- Commutativity `SMulCommClass R (S.ring n)` for `quotModuleOfLimitProj`. -/
theorem smulCommClass_quotModuleOfLimitProj (n : ℕ) :
    let _ := quotModuleOfLimitProj I S hadic (M := M) n
    SMulCommClass R (S.ring n) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) :=
  instSMulCommClassFormalCompletion I S hadic (fun _ ↦ ⊥) n

/-- Action of `I`-adic completion on graded `S.limitRing`-linear morphisms. -/
@[expose] def formalCompletionHom (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N)
    (f : M →ₗ[S.limitRing (fun _ ↦ inferInstance)] N) : FormalCoherentHom
      (formalCompletionSystem I S hadic ℳ) (formalCompletionSystem I S hadic 𝒩) :=
  ⟨fun n ↦ mapQ (I ^ (n + 1) • ⊤) (I ^ (n + 1) • ⊤) (f.restrictScalars R) (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)⟩

/-- `formalCompletionHom` of a degree-preserving `S.limitRing`-linear map is compatible. -/
theorem formalCompletionHom_isCompatible (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N)
    (f : M →ₗ[S.limitRing (fun _ ↦ inferInstance)] N)
    (hf : ∀ (d : ℤ) (x : M), x ∈ ℳ d → f x ∈ 𝒩 d) :
    (formalCompletionHom I S hadic ℳ 𝒩 f).IsCompatible :=
  let CM := formalCompletionSystem I S hadic ℳ; let CN := formalCompletionSystem I S hadic 𝒩
  ⟨fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl, fun n s x ↦ by
      obtain ⟨a, rfl⟩ := (S.limitProj_surjective_and_ker I hadic n).1 s
      refine Quotient.inductionOn' x fun m ↦ ?_
      let qm : CM.carrier n := Submodule.Quotient.mk m
      let qfm : CN.carrier n := Submodule.Quotient.mk (f m)
      change (formalCompletionHom I S hadic ℳ 𝒩 f).app n (S.limitProj _ n a • qm) =
        S.limitProj _ n a • qfm
      rw [formalCompletionSystem_smul_mk I S hadic ℳ n a m,
        formalCompletionSystem_smul_mk I S hadic 𝒩 n a (f m)]
      exact congrArg Submodule.Quotient.mk (f.map_smul a m),
    fun _ d _ ⟨x, hx, hEq⟩ ↦ ⟨f x, hf d x hx, hEq ▸ rfl⟩⟩

/-- `GradedModuleAction` on each level of `formalCompletionSystem`. -/
theorem gradedModuleActionFormalCompletion (ℳ : ℤ → Submodule R M)
    [GradedModuleAction (S.limitGrade (fun _ ↦ inferInstance)) ℳ] (n : ℕ) :
    GradedModuleAction (S.grade n) ((formalCompletionSystem I S hadic ℳ).grade n) :=
  ⟨fun {k _ s _} hs ⟨x, hx, hEq⟩ ↦ by
    obtain ⟨a, ha⟩ := S.limitProj_grade_surjective I (fun _ ↦ inferInstance) hadic n k ⟨s, hs⟩
    subst hEq; change S.limitProj _ n a.1 = s at ha; rw [← ha]
    let qx : (formalCompletionSystem I S hadic ℳ).carrier n := Submodule.Quotient.mk x
    change S.limitProj _ n a.1 • qx ∈ _; rw [formalCompletionSystem_smul_mk I S hadic ℳ n a.1 x]
    exact ⟨a.1 • x, GradedModuleAction.smul_mem a.2 hx, rfl⟩⟩
end FormalCompletion
private lemma mem_pow_smul_grade_iff {M : Type u} [AddCommGroup M] [Module R M]
    (ℳ : ℤ → Submodule R M) [DirectSum.Decomposition ℳ] (I : Ideal R) (n : ℕ) (d : ℤ) (y : ℳ d) :
    y.1 ∈ (I ^ (n + 1) • (⊤ : Submodule R M)) ↔ y ∈ (I ^ (n + 1) • (⊤ : Submodule R (ℳ d))) :=
  ⟨fun hy ↦ by
    let pD : M →ₗ[R] ℳ d := (DirectSum.component R ℤ (fun i ↦ ℳ i) d).comp
      (decomposeLinearEquiv ℳ).toLinearMap
    exact (Subtype.ext (decompose_of_mem_same ℳ y.2) : pD y.1 = y) ▸
      map_pow_smul_le I n pD ⟨_, hy, rfl⟩,
   fun hy ↦ map_pow_smul_le I n (ℳ d).subtype ⟨y, hy, rfl⟩⟩

/-- **Serre twisting surjectivity**: `m > -(k + 2)` kills `H¹(ℙ^{k+1}_R, 𝒪(m))`, lifting `H⁰`. -/
theorem serre_twist_sections_surjective (k : ℕ) (m : ℤ) (hm : -((k + 2 : ℕ) : ℤ) < m)
    (S_ex : ShortComplex (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R
      (Fin (k + 2) → R))).Modules) (hS : S_ex.ShortExact)
    (hX₁ : S_ex.X₁ = Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (k + 2) → R)) m) :
    Function.Surjective (S_ex.g.app ⊤) :=
  Scheme.Modules.sections_surjective hS <| by
    rw [hX₁]; exact Module.Basis.subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (Pi.basisFun R (Fin (k + 2))) (by simpa using hm) Nat.one_pos

/-- Projective scheme, ample `𝒪_X(1)`, and coupled `FormalProjectiveTower` for `S`. -/
@[expose] def FormalGradedRing.HasProjectiveAlgebraization [IsLocalRing R] (S : FormalGradedRing R)
    [∀ k, GradedAlgebra (S.grade k)] : Prop :=
  let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
  let lG := S.limitGrade hmon; let _ : GradedAlgebra lG := S.gradedAlgebraLimitGrade
  let _ : (Proj lG).Over (Spec (.of R)) := ⟨Proj.toSpecCoeff lG⟩
  (Proj lG).IsProjectiveOver R ∧ IsProper (Proj.toSpecCoeff lG) ∧
    (∃ (r : ℕ) (a : ULift.{u} (Fin r) → S.limitRing hmon) (ha : ∀ i, a i ∈ lG 1)
      (hcover : ⨆ i, Proj.basicOpen lG (a i) = ⊤), (LineBundleClass.mk ⟨Proj.twistingSheaf lG
        (1 : ℕ), Proj.isInvertible_twistingSheaf_of_iSup_eq_top a ha hcover 1⟩).IsAmple) ∧
    ∃ (hRingAnn : ∀ k, ((maximalIdeal R) ^ (k + 1) • (⊤ : Submodule R (S.ring k))) = ⊥)
      (T : FormalProjectiveTower R (maximalIdeal R)) (ι : ∀ n, T.level n ⟶ Proj lG), ∀ n,
        let _ := S.quotAlgebra (maximalIdeal R) hRingAnn n
        let _ := S.gradedAlgebraQuotGrade (maximalIdeal R) hRingAnn n
        T.level n = Proj (S.quotGrade (maximalIdeal R) hRingAnn n) ∧
          IsPullback (ι n) (T.proj n) (Proj.toSpecCoeff lG)
            ((AdicThickeningSystem.spfToSpec (maximalIdeal R)).app n) ∧
          T.step n ≫ ι (n + 1) = ι n ∧ Nonempty ((Scheme.Modules.pullback (ι n)).obj
            (Proj.twistingSheaf lG 1) ≅ (T.lineBundle n).obj)

/-- Essential surjectivity and level-`n` sheaf algebraization for a `FormalCoherentSystem` `F`. -/
@[expose] def FormalCoherentModule.HasAlgebraization [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {S : FormalGradedRing R} [∀ k, GradedAlgebra (S.grade k)]
    (hadic : S.IsAdic (maximalIdeal R)) (F : FormalCoherentSystem S) : Prop :=
  let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
  ∃ (_ : Module (S.limitRing hmon) F.limitModule)
    (_ : IsScalarTower R (S.limitRing hmon) F.limitModule)
    (_ : GradedModuleAction (S.limitGrade hmon) F.limitGrade)
    (_ : DirectSum.Decomposition F.limitGrade),
    Module.Finite (S.limitRing hmon) F.limitModule ∧ (∀ d : ℤ, Module.Finite R (F.limitGrade d)) ∧
    let C := formalCompletionSystem (maximalIdeal R) S hadic F.limitGrade
    ∀ n, have _ := gradedModuleActionFormalCompletion (maximalIdeal R) S hadic F.limitGrade n
      ∃ e : C.carrier n ≃ₗ[S.ring n] F.carrier n,
        (∀ (d : ℤ) (x : C.carrier n), x ∈ C.grade n d ↔ e x ∈ F.grade n d) ∧
        (∀ x : F.limitModule, e (Submodule.Quotient.mk x) = F.limitProj n x) ∧
        ∀ [GradedModuleAction (S.grade n) (F.grade n)],
          Nonempty (Proj.gradedModuleSheaf (S.grade n) (C.grade n) ≅ F.levelSheaf n)

open _root_.SymmetricAlgebra in
private lemma grothendieck_part1_aux [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (S : FormalGradedRing R) [∀ k, GradedAlgebra (S.grade k)]
    (hadic : S.IsAdic (maximalIdeal R)) (hgen0 : S.IsDegOneGeneratedZero) :
    S.HasProjectiveAlgebraization := by
  classical
  let I := maximalIdeal R; let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
  let lG := S.limitGrade hmon; let _ := S.gradedAlgebraLimitGrade
  let _ : (Proj lG).Over (Spec (.of R)) := ⟨Proj.toSpecCoeff lG⟩
  obtain ⟨r, v, hv⟩ := S.exists_degOneGen_limitRing I hmon hadic hgen0
  let f := gradedLift R lG v
  let hf := HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range f fun i hi ↦
    (hv i hi).trans (adjoin_range_subset_range_gradedLift R _ v)
  have : IsClosedImmersion (Proj.map f hf) := Proj.isClosedImmersion_map_gradedLift _ hv
  have : (Proj.map f hf).IsOver (Spec (.of R)) := ⟨by
    change Proj.map f hf ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin r → R) = Proj.toSpecCoeff lG
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ f hf (gradedLift_gradedZeroRingHom_algebraMap R _ v)⟩
  have hProj := Scheme.IsProjectiveOver.of_isClosedImmersion (R := R) (Proj.map f hf)
  have := QuasiCompact.compactSpace_of_compactSpace (Proj.map f hf)
  let b := Pi.basisFun R (Fin r); let a : ULift.{u} (Fin r) → _ := fun i ↦ (v (b i.down)).1
  have ha i : a i ∈ lG 1 := (v (b i.down)).2
  have hcover : ⨆ i, Proj.basicOpen lG (a i) = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R
      (Fin r → R) b b.span_eq).symm ▸ Opens.mem_top ((Proj.map f hf).base x))
    exact Opens.mem_iSup.mpr ⟨⟨i⟩, by
      change (v (b i)).1 ∉ (x : ProjectiveSpectrum lG).asHomogeneousIdeal
      rwa [← gradedLift_ι R lG v (b i)]⟩
  have hRingAnn := hadic.choose_spec.1; let _ := S.quotAlgebra I hRingAnn
  let qG := S.quotGrade I hRingAnn; let _ := fun k ↦ S.gradedAlgebraQuotGrade I hRingAnn k
  let fn n : lG →+*ᵍ qG n := { __ := (S.limitProj hmon n).toRingHom, map_mem := fun hx ↦ hx n }
  have hirr_f n := HomogeneousIdeal.irrelevant_le_map_of_surjective (fn n)
    (S.limitProj_surjective_and_ker I hadic n).1
  have hcovn n : ⨆ i, Proj.basicOpen (qG n) (fn n (a i)) = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (hcover.symm ▸ Opens.mem_top ((Proj.map (fn n) (hirr_f n)).base x))
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  let tn n : qG (n + 1) →+*ᵍ qG n :=
    { __ := (S.transition n).toRingHom, map_mem := fun hx ↦ hadic.choose n _ _ hx }
  have hirr_t n := HomogeneousIdeal.irrelevant_le_map_of_surjective (tn n) fun y ↦
    Submodule.iSup_induction' (S.grade n) (motive := fun z _ ↦ ∃ x : S.ring (n + 1), tn n x = z)
      (fun d z hz ↦ let ⟨x, hx⟩ := hadic.choose_spec.2.2.1 n d ⟨z, hz⟩; ⟨x.1, congrArg (·.1) hx⟩)
      ⟨0, map_zero _⟩ (fun _ _ _ _ ⟨x₁, h1⟩ ⟨x₂, h2⟩ ↦ ⟨x₁ + x₂, by rw [map_add, h1, h2]⟩)
      (((isInternal_iff _).mp (DirectSum.Decomposition.isInternal (S.grade n))).2 ▸
        Submodule.mem_top)
  let T : FormalProjectiveTower R I := ⟨fun n ↦ Proj (qG n), fun n ↦ Proj.toSpecCoeff (qG n),
    fun n ↦ Proj.map (tn n) (hirr_t n), fun n ↦ ⟨Proj.twistingSheaf (qG n) 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (𝒜 := qG n) (fun i ↦ fn n (a i))
        (fun i ↦ ha i n) (hcovn n) 1⟩, fun n ↦ Proj.pullbackTwistingSheafIso (tn n) (hirr_t n)
      (fun i ↦ fn (n + 1) (a i)) (fun i ↦ ha i (n + 1)) (hcovn (n + 1)) 1⟩
  refine ⟨hProj, Scheme.IsProjectiveOver.isProper (R := R) (X := Proj lG),
    ⟨r, a, ha, hcover, Proj.isAmple_twistingSheaf a ha hcover Nat.one_pos⟩, hRingAnn, T,
    fun n ↦ Proj.map (fn n) (hirr_f n), fun n ↦ ?_⟩
  have _ : IsScalarTower R (R ⧸ I ^ (n + 1)) (S.ring n) := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨hsurj, hker⟩ := S.limitProj_surjective_and_ker I hadic n
  exact ⟨rfl, (by
      rw [AdicThickeningSystem.spfToSpec_app]
      exact Proj.isPullback_map_of_isBaseChange lG (fn n) (S.limitProj hmon n).commutes
        (isBaseChange_quotient_of_surjective_ker (I ^ (n + 1))
          (S.limitProj hmon n).toLinearMap hsurj hker)),
    by rw [← Proj.map_comp]; congr 1; ext x; exact S.limitRing_compat hmon x n,
    ⟨Proj.pullbackTwistingSheafIso (fn n) (hirr_f n) a ha hcover 1⟩⟩

private lemma grothendieck_part3_aux [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (S : FormalGradedRing R) [∀ k, GradedAlgebra (S.grade k)]
    (hadic : S.IsAdic (maximalIdeal R)) (F : FormalCoherentSystem S)
    (hF : F.IsAdicCoherent (maximalIdeal R)) : F.HasAlgebraization hadic := by
  classical
  let I := maximalIdeal R; let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
  let A := S.limitRing hmon
  rcases hF with ⟨hgrF, hTow, hAct, hDec, hAnnF, hSurjF, hKerF, hFinF, s, eDeg, g0, hg0⟩
  have hcompat (x : F.limitModule) n : F.transition n (x.1 (n + 1)) = x.1 n :=
    Submodule.iSup_induction' F.limitGradeSub (motive := fun z _ ↦ F.transition n (z (n + 1)) = z n)
      (fun _ _ hz ↦ hz.1 n) (map_zero _) (fun _ _ _ _ h1 h2 ↦ by
        rw [Pi.add_apply, map_add, h1, h2]; rfl) x.2
  have hsmul_mem (a : A) (x : F.limitModule) : (fun n ↦ a.1 n • x.1 n) ∈ F.limitModule :=
    Submodule.iSup_induction' S.limitGradeSub
      (motive := fun u _ ↦ (fun n ↦ u n • x.1 n) ∈ F.limitModule)
      (fun k u hu ↦ Submodule.iSup_induction' F.limitGradeSub
        (motive := fun v _ ↦ (fun n ↦ u n • v n) ∈ F.limitModule)
        (fun d v hv ↦ Submodule.mem_iSup_of_mem ((k : ℤ) + d)
          ⟨fun n ↦ by change F.transition n (u (n + 1) • v (n + 1)) = u n • v n
                      rw [hgrF.2]; exact congrArg₂ (· • ·) (hu.1 n) (hv.1 n),
           fun n ↦ (hAct n).smul_mem (hu.2 n) (hv.2 n)⟩)
        (by convert F.limitModule.zero_mem using 1; exact funext fun _ ↦ smul_zero _)
        (fun _ _ _ _ h1 h2 ↦ by convert add_mem h1 h2 using 1; exact funext fun _ ↦ smul_add _ _ _)
        x.2) (by convert F.limitModule.zero_mem using 1; exact funext fun _ ↦ zero_smul _ _)
      (fun _ _ _ _ h1 h2 ↦ by convert add_mem h1 h2 using 1; exact funext fun _ ↦ add_smul _ _ _)
      a.2
  let instMod : Module A F.limitModule :=
    { smul a x := ⟨fun n ↦ a.1 n • x.1 n, hsmul_mem a x⟩,
      one_smul _ := Subtype.ext (funext fun n ↦ one_smul (S.ring n) _), mul_smul _ _ _ :=
        Subtype.ext (funext fun _ ↦ mul_smul _ _ _), smul_zero _ := Subtype.ext (funext fun _ ↦
        smul_zero _), smul_add _ _ _ := Subtype.ext (funext fun _ ↦ smul_add _ _ _),
      add_smul _ _ _ := Subtype.ext (funext fun _ ↦ add_smul _ _ _), zero_smul _ :=
        Subtype.ext (funext fun n ↦ zero_smul (S.ring n) _) }
  have instTow : IsScalarTower R A F.limitModule := IsScalarTower.of_algebraMap_smul fun r x ↦
    Subtype.ext (funext fun n ↦ by have := hTow n; exact algebraMap_smul (S.ring n) r (x.1 n))
  have instAct : GradedModuleAction (S.limitGrade hmon) F.limitGrade :=
    ⟨fun {_ _ _ _} ha hx n ↦ (hAct n).smul_mem (ha n) (hx n)⟩
  let instDec : DirectSum.Decomposition F.limitGrade := (isInternal_of_pointwise
    (fun n ↦ by let _ := (hDec n).some; exact DirectSum.Decomposition.isInternal (F.grade n))
    F.limitGrade (fun _ _ hx ↦ hx) (eq_top_iff.mpr fun x _ ↦ Submodule.iSup_induction'
      F.limitGradeSub (motive := fun z hz ↦ (⟨z, hz⟩ : F.limitModule) ∈ ⨆ d : ℤ, F.limitGrade d)
      (fun d _ hz ↦ Submodule.mem_iSup_of_mem d hz.2) (zero_mem _) (fun _ _ _ _ ↦ add_mem)
      x.2)).chooseDecomposition
  let eLim d : F.limitGrade d ≃ₗ[R] adicProjectiveLimit (M := fun n ↦ F.grade n d)
      (F.degTransition hgrF d) := gradedLimitEquiv (L := F.limitModule) (F.degTransition hgrF d)
    (fun _ _ ↦ rfl) hcompat (fun _ h1 h2 ↦ Submodule.mem_iSup_of_mem d ⟨h1, h2⟩)
    (F.limitGrade d) (fun _ ↦ Iff.rfl)
  have hFinLim (d : ℤ) : Module.Finite R (F.limitGrade d) := by
    have := hFinF d; have := finite_adicProjectiveLimit (I := I) (θ := F.degTransition hgrF d)
      (hAnnF · d) (hSurjF · d) (hKerF · d); exact Module.Finite.equiv (eLim d).symm
  have hsurj_d n d (y : F.grade n d) : ∃ x : F.limitGrade d, F.limitProj n x.1 = y.1 :=
    let ⟨z, hz⟩ := adicProjectiveLimitProj_surjective (fun k ↦ hSurjF k d) n y
    ⟨(eLim d).symm z, congrArg Subtype.val ((adicProjectiveLimitProj_apply _ n z) ▸ hz)⟩
  choose gL hgL using fun j : Fin s ↦ hsurj_d 0 (eDeg j) (g0 j)
  have hFinA : Module.Finite A F.limitModule := by
    refine Module.Finite.of_surjective (Fintype.linearCombination A (fun j ↦ (gL j).1)) fun x ↦ ?_
    have hdeg_span d (y : F.limitGrade d) : ∃ c : Fin s → A,
        Fintype.linearCombination A (fun j ↦ (gL j).1) c = y.1 := by
      let Dom := ∀ j : Fin s, S.limitGrade hmon (d - eDeg j).toNat
      have _ j := S.finite_limitGrade I hmon hadic (d - eDeg j).toNat
      obtain ⟨N, π, hπ⟩ := Module.Finite.exists_fin' R Dom
      let φj (j : Fin s) : S.limitGrade hmon (d - eDeg j).toNat →ₗ[R] F.limitGrade d :=
        if hj : 0 ≤ d - eDeg j then ⟨⟨fun c ↦ ⟨c.1 • (gL j).1, fun n ↦ by
            change c.1.1 n • (gL j).1.1 n ∈ F.grade n d
            have heq : ((d - eDeg j).toNat : ℤ) + eDeg j = d := by omega
            simpa only [heq] using (hAct n).smul_mem (c.2 n) ((gL j).2 n)⟩,
          fun _ _ ↦ Subtype.ext (add_smul _ _ _)⟩, fun _ _ ↦ Subtype.ext (smul_assoc _ _ _)⟩ else 0
      let φd : Dom →ₗ[R] F.limitGrade d := ∑ j, (φj j).comp (LinearMap.proj j)
      have hφd (c : Dom) : (φd c).1 =
          ∑ j, if _ : 0 ≤ d - eDeg j then (c j).1 • (gL j).1 else 0 := by
        simp only [φd, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.comp_apply, φj]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
      let Ψ := (eLim d).toLinearMap.comp (φd.comp π)
      have hΨ0 : Function.Surjective ((adicProjectiveLimitProj (M := fun n ↦ F.grade n d)
          (F.degTransition hgrF d) 0).comp Ψ) := fun y0 ↦ by
        obtain ⟨c0, hc0⟩ := hg0 d y0
        choose cL hcL using fun j ↦
          S.limitProj_grade_surjective I hmon hadic 0 (d - eDeg j).toNat (c0 j)
        obtain ⟨u, hu⟩ := hπ cL; refine ⟨u, Subtype.ext ?_⟩
        rw [LinearMap.comp_apply, adicProjectiveLimitProj_apply]
        change (φd (π u)).1.1 0 = y0.1; rw [hu, hφd, hc0, Submodule.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          split_ifs <;> [exact congrArg₂ (· • ·) (hcL j) (hgL j); rfl]
      obtain ⟨u, hu⟩ := adicProjectiveLimit_surjective_of_proj_zero_surjective
        (I := I) (hAnnF · d) (hSurjF · d) (hKerF · d) Ψ hΨ0 (eLim d y)
      exact ⟨fun j ↦ if _ : 0 ≤ d - eDeg j then (π u j).1 else 0, by
        rw [Fintype.linearCombination_apply]
        exact (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp).trans
          ((hφd (π u)).symm.trans (congrArg Subtype.val ((eLim d).injective hu)))⟩
    rw [(sum_support_decompose F.limitGrade x).symm]
    choose c hc using fun d ↦ hdeg_span d (decompose F.limitGrade x d)
    exact ⟨∑ d ∈ (decompose F.limitGrade x).support, c d,
      (map_sum _ _ _).trans (Finset.sum_congr rfl fun d _ ↦ hc d)⟩
  refine ⟨instMod, instTow, instAct, instDec, hFinA, hFinLim, fun n ↦ ?_⟩
  let _ : ∀ k, DirectSum.Decomposition (F.grade k) := fun k ↦ (hDec k).some
  obtain ⟨hsurj_n, hker_n⟩ := surjective_and_ker_of_degEquiv I F.limitGrade F.grade
    (F.degTransition hgrF) F.limitProj (fun k _ x ↦ x.2 k) eLim (fun _ _ _ ↦ rfl)
    hAnnF hSurjF hKerF hFinF n
  let CL := formalCompletionSystem I S hadic F.limitGrade
  let eR : CL.carrier n ≃ₗ[R] F.carrier n :=
    (quotEquivOfEq _ _ hker_n.symm).trans (quotKerEquivOfSurjective (F.limitProj n) hsurj_n)
  let eS : CL.carrier n ≃ₗ[S.ring n] F.carrier n :=
    { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
      map_add' := eR.map_add, map_smul' := fun s q ↦ by
        obtain ⟨a, rfl⟩ := (S.limitProj_surjective_and_ker I hadic n).1 s
        refine Quotient.inductionOn' q fun x ↦ ?_
        let qx : CL.carrier n := Submodule.Quotient.mk x
        change eR (S.limitProj hmon n a • qx) = S.limitProj hmon n a • eR qx
        rw [formalCompletionSystem_smul_mk I S hadic F.limitGrade n a x]; rfl }
  have heS_gr (d : ℤ) (q : CL.carrier n) : q ∈ CL.grade n d ↔ eS q ∈ F.grade n d := by
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact hx n, fun hq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj_d n d ⟨eS q, hq⟩; exact ⟨x.1, x.2, eS.injective hx⟩
  have _ := gradedModuleActionFormalCompletion I S hadic F.limitGrade n
  exact ⟨eS, heS_gr, fun _ ↦ rfl, ⟨Proj.gradedModuleSheaf.mapIso (S.grade n) (CL.grade n)
    (F.grade n) eS (fun _ _ ↦ heS_gr _ _)⟩⟩

/-- **Graded-coordinate-ring realization of ÉGA III₁ §5.4 Thm. 5.4.5**: under degreewise
surjectivity (`S.IsAdic`, `F.IsAdicCoherent`), builds `FormalProjectiveTower` from `S`, proves
full faithfulness on graded modules, and proves essential surjectivity with sheaf recovery. -/
theorem grothendieck_formal_algebraization [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (S : FormalGradedRing R) [∀ k, GradedAlgebra (S.grade k)]
    (hadic : S.IsAdic (maximalIdeal R)) (hgen0 : S.IsDegOneGeneratedZero) :
    let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
    S.HasProjectiveAlgebraization ∧
    (∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [Module (S.limitRing hmon) M] [IsScalarTower R (S.limitRing hmon) M]
      [Module (S.limitRing hmon) N] [IsScalarTower R (S.limitRing hmon) N]
      (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N)
      [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
      [∀ d, Module.Finite R (ℳ d)] [∀ d, Module.Finite R (𝒩 d)]
      [GradedModuleAction (S.limitGrade hmon) ℳ] [GradedModuleAction (S.limitGrade hmon) 𝒩],
      Function.Bijective
        (fun (f : { f : M →ₗ[S.limitRing hmon] N // ∀ (d : ℤ) (x : M), x ∈ ℳ d → f x ∈ 𝒩 d }) ↦
          (⟨formalCompletionHom (maximalIdeal R) S hadic ℳ 𝒩 f.1,
            formalCompletionHom_isCompatible (maximalIdeal R) S hadic ℳ 𝒩 f.1 f.2⟩ :
            { φ : FormalCoherentHom (formalCompletionSystem (maximalIdeal R) S hadic ℳ)
                (formalCompletionSystem (maximalIdeal R) S hadic 𝒩) // φ.IsCompatible }))) ∧
    (∀ (F : FormalCoherentSystem S), F.IsAdicCoherent (maximalIdeal R) →
      F.HasAlgebraization hadic) := by
  classical
  let I := maximalIdeal R; intro hmon; let _ := S.gradedAlgebraLimitGrade
  refine ⟨grothendieck_part1_aux S hadic hgen0, ?_, fun F hF ↦ grothendieck_part3_aux S hadic F hF⟩
  intro M N _ _ _ _ _ _ _ _ ℳ 𝒩 _ _ _ _ _ _
  let CM := formalCompletionSystem I S hadic ℳ; let CN := formalCompletionSystem I S hadic 𝒩
  have hdeg_haus (d : ℤ) (y : 𝒩 d) (hy : ∀ n, y.1 ∈ (I ^ (n + 1) • (⊤ : Submodule R N))) :
      y = 0 := have := IsAdicComplete.of_finite I (𝒩 d)
    IsHausdorff.haus' (I := I) y fun n ↦ by
      rw [SModEq.sub_mem, sub_zero]; rcases n with _ | n
      · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact trivial
      · exact (mem_pow_smul_grade_iff 𝒩 I n d y).mp (hy n)
  refine ⟨fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq ↦ Subtype.ext (LinearMap.ext fun m ↦ ?_),
    fun ⟨φ, htr, hsm, hgr⟩ ↦ ?_⟩
  · rw [(sum_support_decompose ℳ m).symm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ sub_eq_zero.mp <| congrArg Subtype.val <|
      hdeg_haus d ⟨f₁ (decompose ℳ m d).1 - f₂ (decompose ℳ m d).1,
        sub_mem (hf₁ d _ (decompose ℳ m d).2) (hf₂ d _ (decompose ℳ m d).2)⟩ fun n ↦
          (Submodule.Quotient.eq _).mp (congrArg
            (fun p ↦ p.1.app n (Submodule.Quotient.mk (decompose ℳ m d).1)) hEq)
  · let mkM (d : ℤ) n : (ℳ d ⧸ (I ^ (n + 1) • (⊤ : Submodule R (ℳ d)))) →ₗ[R]
        M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)) := liftQ _ ((mkQ (I ^ (n + 1) • ⊤)).comp
          (ℳ d).subtype) <| by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
                               exact Submodule.map_le_iff_le_comap.mp (map_pow_smul_le I n _)
    let eN (d : ℤ) n : (𝒩 d ⧸ (I ^ (n + 1) • (⊤ : Submodule R (𝒩 d)))) ≃ₗ[R]
        (Submodule.map (mkQ (I ^ (n + 1) • (⊤ : Submodule R N))) (𝒩 d)) :=
      let g : 𝒩 d →ₗ[R] Submodule.map (mkQ (I ^ (n + 1) • (⊤ : Submodule R N))) (𝒩 d) :=
        codRestrict _ ((mkQ (I ^ (n + 1) • ⊤)).comp (𝒩 d).subtype) fun y ↦ ⟨y.1, y.2, rfl⟩
      (quotEquivOfEq _ _ (show LinearMap.ker g = (I ^ (n + 1) • (⊤ : Submodule R (𝒩 d))) by
        ext y; rw [LinearMap.mem_ker, Subtype.ext_iff]
        change (Submodule.Quotient.mk y.1 : N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) = 0 ↔ _
        rw [Submodule.Quotient.mk_eq_zero]; exact mem_pow_smul_grade_iff 𝒩 I n d y).symm).trans
        (quotKerEquivOfSurjective g fun ⟨_, y, hy, hEq⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext hEq⟩)
    have hlift_deg (d : ℤ) : ∃ fd : ℳ d →ₗ[R] 𝒩 d, ∀ n (x : ℳ d),
        Submodule.Quotient.mk (fd x).1 = φ.app n (Submodule.Quotient.mk x.1) := by
      let ψ n := (eN d n).symm.toLinearMap.comp <| codRestrict _ ((φ.app n).comp (mkM d n))
        fun q ↦ Quotient.inductionOn' q fun x ↦ hgr n d _ ⟨x.1, x.2, rfl⟩
      have hψ n : (factorPow I (𝒩 d) (Nat.le_succ (n + 1))).comp (ψ (n + 1)) =
          (ψ n).comp (factorPow I (ℳ d) (Nat.le_succ (n + 1))) := by
        ext x; apply (eN d n).injective; apply Subtype.ext
        have hfac (y : 𝒩 d ⧸ (I ^ (n + 2) • (⊤ : Submodule R (𝒩 d)))) :
            (eN d n (factorPow I (𝒩 d) (Nat.le_succ (n + 1)) y)).1 =
              factorPow I N (Nat.le_succ (n + 1)) (eN d (n + 1) y).1 :=
          Quotient.inductionOn' y fun _ ↦ rfl
        simp only [LinearMap.comp_apply, ψ, LinearEquiv.coe_toLinearMap]
        rw [hfac, (eN d (n + 1)).apply_symm_apply, (eN d n).apply_symm_apply]
        exact htr n (Submodule.Quotient.mk x.1)
      obtain ⟨fd, hfd⟩ := (bijective_linearMap_adicReduction I).2 ⟨ψ, hψ⟩
      exact ⟨fd, fun n x ↦ (congrArg (fun p ↦ (eN d n (p.1 n (Submodule.Quotient.mk x))).1)
        hfd).trans (congrArg Subtype.val ((eN d n).apply_symm_apply
          ⟨φ.app n (Submodule.Quotient.mk x.1), hgr n d _ ⟨x.1, x.2, rfl⟩⟩))⟩
    choose fd hfd using hlift_deg
    let fR : M →ₗ[R] N := (DirectSum.toModule R ℤ N fun d ↦ (𝒩 d).subtype.comp (fd d)).comp
      (decomposeLinearEquiv ℳ).toLinearMap
    have hfR_deg (d : ℤ) (x : ℳ d) : fR x.1 = (fd d x).1 := by simp [fR]
    have hfR_red n (m : M) : Submodule.Quotient.mk (fR m) = φ.app n (Submodule.Quotient.mk m) := by
      let qmkM : M →ₗ[R] CM.carrier n := mkQ _; let qmkN : N →ₗ[R] CN.carrier n := mkQ _
      change qmkN (fR m) = φ.app n (qmkM m)
      rw [(sum_support_decompose ℳ m).symm, map_sum, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by
        change Submodule.Quotient.mk (fR _) = φ.app n (Submodule.Quotient.mk _); rw [hfR_deg, hfd]
    have hfR_smul (a : S.limitRing hmon) (m : M) : fR (a • m) = a • fR m := by
      rw [(sum_support_decompose (S.limitGrade hmon) a).symm, Finset.sum_smul, map_sum,
        Finset.sum_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(sum_support_decompose ℳ m).symm, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      let ak := decompose (S.limitGrade hmon) a k; let md := decompose ℳ m d
      have h1 : ak.1 • md.1 ∈ ℳ (k + d) := GradedModuleAction.smul_mem ak.2 md.2
      refine sub_eq_zero.mp (congrArg Subtype.val <| hdeg_haus (k + d)
        ⟨fR (ak.1 • md.1) - ak.1 • fR md.1, sub_mem
          (by rw [hfR_deg (k + d) ⟨_, h1⟩]; exact (fd _ _).2)
          (by rw [hfR_deg d md]; exact GradedModuleAction.smul_mem ak.2 (fd d md).2)⟩ fun n ↦
          (Submodule.Quotient.eq _).mp ?_)
      rw [hfR_red n (ak.1 • md.1), ← formalCompletionSystem_smul_mk I S hadic ℳ n ak.1 md.1,
        hsm n (S.limitProj hmon n ak.1) (Submodule.Quotient.mk md.1 : CM.carrier n),
        ← hfR_red n md.1, formalCompletionSystem_smul_mk I S hadic 𝒩 n ak.1 (fR md.1)]
    exact ⟨⟨⟨⟨fR, fR.map_add⟩, hfR_smul⟩, fun d x hx ↦
        (hfR_deg d ⟨x, hx⟩).symm ▸ (fd d ⟨x, hx⟩).2⟩, Subtype.ext (FormalCoherentHom.ext
      (funext fun n ↦ LinearMap.ext fun q ↦ Quotient.inductionOn' q fun m ↦ hfR_red n m))⟩
end FormalAlgebraizationTheorem
/-! ### 4. Ground Witnesses and Sharpness Counterexamples -/
section GroundInstancesAndSharpness
/-- Formal homogeneous coordinate ring `(R ⧸ I^(n+1))[X₀, …, X_{k-1}]` of `ℙ^{k-1}`. -/
@[expose] def mvPolyFormalRing (R : Type) [CommRing R] (I : Ideal R) (k : ℕ) :
    FormalGradedRing R where
  ring n := MvPolynomial (Fin k) (R ⧸ I ^ (n + 1))
  grade n d := (MvPolynomial.homogeneousSubmodule (Fin k) (R ⧸ I ^ (n + 1)) d).restrictScalars R
  transition n := MvPolynomial.mapAlgHom
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))))

/-- `GradedAlgebra` instance on each level of `mvPolyFormalRing`. -/
@[instance_reducible] def mvPolyFormalRingGradedAlgebra (R : Type) [CommRing R] (I : Ideal R)
    (k n : ℕ) : GradedAlgebra ((mvPolyFormalRing R I k).grade n) :=
  let _ := MvPolynomial.gradedAlgebra (σ := Fin k) (R := R ⧸ I ^ (n + 1))
  gradedAlgebraTransfer (G₁ := MvPolynomial.homogeneousSubmodule (Fin k) (R ⧸ I ^ (n + 1))) _
    (fun _ _ ↦ Iff.rfl)

open MvPolynomial in
/-- `mvPolyFormalRing R I k` is `I`-adic and degree-one generated on the special fiber. -/
theorem mvPolyFormalRing_isAdic_and_gen (R : Type) [CommRing R] (I : Ideal R) (k : ℕ) :
    (mvPolyFormalRing R I k).IsAdic I ∧ (mvPolyFormalRing R I k).IsDegOneGeneratedZero := by
  let S := mvPolyFormalRing R I k; have hgr : S.IsGradedTransition := fun _ _ _ hp ↦ hp.map _
  have hAnnR n : (I ^ (n + 1) • (⊤ : Submodule R (S.ring n))) = ⊥ :=
    eq_bot_iff.mpr <| Submodule.smul_le.mpr fun r hr (p : MvPolynomial (Fin k) _) _ ↦ by
      change r • p = 0; rw [← algebraMap_smul (R ⧸ I ^ (n + 1)) r p, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
  have hAnnG n d : (I ^ (n + 1) • (⊤ : Submodule R (S.grade n d))) = ⊥ := eq_bot_iff.mpr <|
    Submodule.smul_le.mpr fun r hr p _ ↦ Subtype.ext <|
      (Submodule.mem_bot R).mp (hAnnR n ▸ Submodule.smul_mem_smul hr (Submodule.mem_top : p.1 ∈ ⊤))
  have hSurj n d : Function.Surjective (S.degTransition hgr d n) :=
      fun ⟨(p : MvPolynomial (Fin k) (R ⧸ I ^ (n + 1))), hp⟩ ↦ by
    let fac := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n + 1)))
    have hf : Function.Surjective fac := Ideal.Quotient.factor_surjective _
    let p' := ∑ m ∈ p.support, monomial m (hf (p.coeff m)).choose
    refine ⟨⟨p', Submodule.sum_mem _ fun m hm ↦ isHomogeneous_monomial _
      (by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm))⟩, Subtype.ext ?_⟩
    change map fac p' = p; rw [map_sum]; conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_monomial, (hf _).choose_spec]
  have hKer n d : LinearMap.ker (S.degTransition hgr d n) =
      (I ^ (n + 1) • (⊤ : Submodule R (S.grade (n + 1) d))) :=
    le_antisymm (fun ⟨(p : MvPolynomial (Fin k) (R ⧸ I ^ (n + 2))), hp⟩ h0 ↦ by
      let fac := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) (Nat.le_succ (n + 1)))
      have h0' : map fac p = 0 := Subtype.ext_iff.mp h0
      have hdeg m (hm : m ∈ p.support) : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm)
      rw [show (⟨p, hp⟩ : S.grade (n + 1) d) = ∑ m ∈ p.support.attach,
          (⟨monomial m.1 (p.coeff m.1), isHomogeneous_monomial _ (hdeg m.1 m.2)⟩ : _) from
        Subtype.ext <| by rw [Submodule.coe_sum]; change p = ∑ m ∈ p.support.attach, _
                          rw [Finset.sum_attach _ (fun m ↦ monomial m (p.coeff m)), ← p.as_sum]]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      obtain ⟨r, hr_eq⟩ := Ideal.Quotient.mk_surjective (p.coeff m.1)
      have hrI : r ∈ I ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp <| by
        have hc0 : fac (p.coeff m.1) = 0 := by
          simpa [coeff_map] using congrArg (fun q ↦ q.coeff m.1) h0'
        rwa [← hr_eq, Ideal.Quotient.factor_mk] at hc0
      rw [show (⟨monomial m.1 (p.coeff m.1), isHomogeneous_monomial _ (hdeg m.1 m.2)⟩ :
          S.grade (n + 1) d) = r • ⟨monomial m.1 1, isHomogeneous_monomial _ (hdeg m.1 m.2)⟩
        from Subtype.ext <| by
          change monomial m.1 (p.coeff m.1) =
            r • (monomial m.1 1 : MvPolynomial (Fin k) (R ⧸ I ^ (n + 2)))
          rw [← algebraMap_smul (R ⧸ I ^ (n + 2)) r, smul_monomial, smul_eq_mul, mul_one,
            ← hr_eq]; rfl]
      exact Submodule.smul_mem_smul hrI Submodule.mem_top)
      (Submodule.smul_le.mpr fun r hr x _ ↦ by
        rw [LinearMap.mem_ker, map_smul]; exact (Submodule.mem_bot R).mp <|
          hAnnG n d ▸ Submodule.smul_mem_smul hr (Submodule.mem_top : _ ∈ (⊤ : Submodule R _)))
  have hFin (d : ℕ) : Module.Finite R (S.grade 0 d) := by
    change Module.Finite R ((homogeneousSubmodule (Fin k) (R ⧸ I ^ 1) d).restrictScalars R)
    obtain ⟨s, hs⟩ := homogeneousSubmodule_fg (Fin k) (R ⧸ I ^ 1) d
    exact Module.Finite.iff_fg.mpr ⟨s, le_antisymm (Submodule.span_le.mpr fun x hx ↦
        (hs ▸ Submodule.subset_span hx : x ∈ homogeneousSubmodule (Fin k) (R ⧸ I ^ 1) d))
      fun p hp ↦ Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span R (s : Set _))
        (fun _ h ↦ Submodule.subset_span h) (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun q _ _ hx ↦
          let ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q; hr ▸ by
            rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]; exact Submodule.smul_mem _ r hx)
        (show p ∈ Submodule.span (R ⧸ I ^ 1) (s : Set _) by rwa [hs])⟩
  refine ⟨⟨hgr, hAnnR, hAnnG, hSurj, hKer, hFin⟩, k, fun i ↦ ⟨X i, isHomogeneous_X _ i⟩,
    fun _ _ (p : MvPolynomial (Fin k) (R ⧸ I ^ 1)) _ ↦ ?_⟩
  rw [p.as_sum]; refine Subalgebra.sum_mem _ fun m _ ↦ ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p.coeff m); rw [monomial_eq, ← hr]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) (Subalgebra.prod_mem _ fun i _ ↦
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)

open MvPolynomial in
private lemma nonempty_proj_mvPolyFormalRing (R : Type) [CommRing R] [IsLocalRing R]
    (k : ℕ) (hk : 0 < k) :
    let S := mvPolyFormalRing R (maximalIdeal R) k
    let _ := mvPolyFormalRingGradedAlgebra R (maximalIdeal R) k
    let _ := S.gradedAlgebraLimitGrade
    Nonempty (Proj (S.limitGrade (fun _ ↦ inferInstance))) := by
  intro S _ _; let hmon : ∀ n, SetLike.GradedMonoid (S.grade n) := fun _ ↦ inferInstance
  have : (maximalIdeal R ^ 1).IsMaximal := by rw [pow_one]; exact maximalIdeal.isMaximal R
  let F := R ⧸ maximalIdeal R ^ 1; have : Field F := Ideal.Quotient.field (maximalIdeal R ^ 1)
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 1) F) := MvPolynomial.gradedAlgebra
  let g : S.limitGrade hmon →+*ᵍ homogeneousSubmodule (Fin 1) F :=
    { __ := (rename (fun _ : Fin k ↦ (0 : Fin 1))).toRingHom.comp (S.limitProj hmon 0).toRingHom
      map_mem hx := IsHomogeneous.rename_isHomogeneous (hx 0) }
  refine ⟨⟨HomogeneousIdeal.comap g ⊥, Ideal.comap_isPrime g.toRingHom ⊥, fun hle ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := S.limitProj_grade_surjective (maximalIdeal R) hmon
    (mvPolyFormalRing_isAdic_and_gen R (maximalIdeal R) k).1 0 1 ⟨X ⟨0, hk⟩, isHomogeneous_X _ _⟩
  have h0 : rename (fun _ : Fin k ↦ (0 : Fin 1)) (S.limitProj hmon 0 x.1) = 0 := hle <|
    (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr <|
      (decompose_of_mem_ne (S.limitGrade hmon) x.2 (by decide : 1 ≠ 0) ▸ rfl)
  rw [hx, rename_X] at h0; exact X_ne_zero 0 h0

/-- **Closed `0`-binder witness on `ℙ¹_{ℤ₂}`**: non-empty algebraization of `S.asCoherentSystem`. -/
theorem formalAlgebraization_projLine_padicIntTwo :
    let S := mvPolyFormalRing ℤ_[2] (maximalIdeal ℤ_[2]) 2
    let _ : ∀ k, GradedAlgebra (S.grade k) := mvPolyFormalRingGradedAlgebra ℤ_[2] _ 2
    let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
    let _ : GradedAlgebra (S.limitGrade hmon) := S.gradedAlgebraLimitGrade
    Nonempty (Proj (S.limitGrade hmon)) ∧ S.HasProjectiveAlgebraization ∧
      ∃ h : S.IsAdic (maximalIdeal ℤ_[2]), S.asCoherentSystem.HasAlgebraization h := by
  let S := mvPolyFormalRing ℤ_[2] (maximalIdeal ℤ_[2]) 2
  let _ := mvPolyFormalRingGradedAlgebra ℤ_[2] (maximalIdeal ℤ_[2]) 2
  have ⟨ha, hg⟩ := mvPolyFormalRing_isAdic_and_gen ℤ_[2] (maximalIdeal ℤ_[2]) 2
  have hG := grothendieck_formal_algebraization S ha hg
  exact ⟨nonempty_proj_mvPolyFormalRing ℤ_[2] 2 Nat.two_pos, hG.1, ha,
    hG.2.2 _ (S.asCoherentSystem_isAdicCoherent _ ha)⟩

/-- **Closed `0`-binder witness on `ℙ²_{ℚ⟦X⟧}`**: non-empty algebraization of `𝒪(1)`. -/
theorem formalAlgebraization_projPlane_powerSeriesRat :
    let _ : IsAdicComplete (maximalIdeal ℚ) ℚ := by rw [maximalIdeal_eq_bot]; infer_instance
    let S := mvPolyFormalRing (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)) 3
    let _ : ∀ k, GradedAlgebra (S.grade k) := mvPolyFormalRingGradedAlgebra (PowerSeries ℚ) _ 3
    let hmon : ∀ k, SetLike.GradedMonoid (S.grade k) := fun _ ↦ inferInstance
    let _ : GradedAlgebra (S.limitGrade hmon) := S.gradedAlgebraLimitGrade
    Nonempty (Proj (S.limitGrade hmon)) ∧ S.HasProjectiveAlgebraization ∧
      ∃ h : S.IsAdic (maximalIdeal (PowerSeries ℚ)),
        (S.asCoherentSystem.twist 1).HasAlgebraization h := by
  have : IsAdicComplete (maximalIdeal ℚ) ℚ := by rw [maximalIdeal_eq_bot]; infer_instance
  let S := mvPolyFormalRing (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)) 3
  let _ := mvPolyFormalRingGradedAlgebra (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)) 3
  have ⟨ha, hg⟩ := mvPolyFormalRing_isAdic_and_gen (PowerSeries ℚ) (maximalIdeal _) 3
  have hG := grothendieck_formal_algebraization S ha hg
  exact ⟨nonempty_proj_mvPolyFormalRing (PowerSeries ℚ) 3 (by decide), hG.1, ha,
    hG.2.2 _ (S.asCoherentSystem.twist_isAdicCoherent _ (S.asCoherentSystem_isAdicCoherent _ ha) 1)⟩

/-- **Sharpness (no completeness)**: over `ℤ_{(2)}`, adic reduction on `R →ₗ[R] R` is not full. -/
theorem not_full_without_completeness_localizationIntTwo :
    let hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
    let R := @Localization.AtPrime ℤ _ (Ideal.span {(2 : ℤ)}) hp
    let I := maximalIdeal R
    ¬ Function.Surjective (fun (f : R →ₗ[R] R) ↦
      (⟨fun n ↦ Submodule.mapQ (I ^ (n + 1) • ⊤) (I ^ (n + 1) • ⊤) f
          (by rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
              exact Submodule.smul_mono le_rfl le_top), fun _ ↦ by ext; rfl⟩ :
        { φ : ∀ n : ℕ, (R ⧸ (I ^ (n + 1) • (⊤ : Submodule R R))) →ₗ[R]
            (R ⧸ (I ^ (n + 1) • (⊤ : Submodule R R))) //
          ∀ n : ℕ, (Submodule.factorPow I R (Nat.le_succ (n + 1))).comp (φ (n + 1)) =
            (φ n).comp (Submodule.factorPow I R (Nat.le_succ (n + 1))) })) := by
  intro hp R I hsurj; let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have h2I : algebraMap ℤ R 2 ∈ I :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R p2 2).mpr (Ideal.subset_span rfl)
  let seq (b : ℕ → Bool) (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), if b i then (2 : ℤ) ^ i else 0
  have hlift (b : ℕ → Bool) :
      ∃ f : R →ₗ[R] R, ∀ n, f 1 - algebraMap ℤ R (seq b n) ∈ I ^ (n + 1) := by
    obtain ⟨f, hf⟩ := hsurj ⟨fun n ↦ (algebraMap ℤ R (seq b n)) • LinearMap.id, fun n ↦ by
      ext; refine (Submodule.Quotient.eq _).mpr ?_
      change algebraMap ℤ R (seq b (n + 1)) * 1 - algebraMap ℤ R (seq b n) * 1 ∈ (I ^ (n + 1) • ⊤)
      rw [mul_one, mul_one, ← map_sub, smul_eq_mul, Ideal.mul_top,
        show seq b (n + 1) - seq b n = if b (n + 1) then (2 : ℤ) ^ (n + 1) else 0 by
          simp [seq, Finset.sum_range_succ]]
      split_ifs
      · rw [map_pow]; exact Ideal.pow_mem_pow h2I (n + 1)
      · rw [map_zero]; exact zero_mem _⟩
    exact ⟨f, fun n ↦ by
      have hq := congrArg (fun g ↦ g.1 n (Submodule.Quotient.mk 1)) hf
      change Submodule.Quotient.mk (f 1) = Submodule.Quotient.mk (algebraMap ℤ R (seq b n) * 1)
        at hq
      rwa [mul_one, Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] at hq⟩
  choose F hF using hlift
  have hInj : Function.Injective (fun b ↦ F b 1) := fun b₁ b₂ hEq ↦ funext fun k ↦
    Nat.strong_induction_on k fun k ih ↦ by
      dsimp only at hEq
      obtain ⟨⟨⟨a, ha⟩, t⟩, ht⟩ := (IsLocalization.mem_map_algebraMap_iff p2.primeCompl R).mp
        (show algebraMap ℤ R (seq b₁ k - seq b₂ k) ∈
            Ideal.map (algebraMap ℤ R) (Ideal.span {(2 : ℤ) ^ (k + 1)}) by
          rw [← Ideal.span_singleton_pow, Ideal.map_pow,
            IsLocalization.AtPrime.map_eq_maximalIdeal p2 R, map_sub,
            show algebraMap ℤ R (seq b₁ k) - algebraMap ℤ R (seq b₂ k) =
              (F b₂ 1 - algebraMap ℤ R (seq b₂ k)) - (F b₁ 1 - algebraMap ℤ R (seq b₁ k)) by
              rw [hEq]; ring]
          exact sub_mem (hF b₂ k) (hF b₁ k))
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have hdvd : (2 : ℤ) ^ (k + 1) ∣ (if b₁ k then (2 : ℤ) ^ k else 0) -
          (if b₂ k then (2 : ℤ) ^ k else 0) := by
        rw [show (if b₁ k then (2 : ℤ) ^ k else 0) - (if b₂ k then (2 : ℤ) ^ k else 0) =
            seq b₁ k - seq b₂ k by simp only [seq, Finset.sum_range_succ]; rw [Finset.sum_congr rfl
              fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]]; ring]
        exact (IsCoprime.pow_left <| (Prime.coprime_iff_not_dvd Int.prime_two).mpr fun h2t ↦
          t.2 (Ideal.mem_span_singleton.mpr h2t)).dvd_of_dvd_mul_left ⟨d, IsLocalization.injective
            (M := p2.primeCompl) R (fun _ h ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ h (h0 ▸
              zero_mem _)) (by simpa [map_mul, mul_comm] using ht)⟩
      by_contra hne
      have hd : (2 : ℤ) ^ (k + 1) ∣ (2 : ℤ) ^ k := by
        cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp_all [dvd_neg]
      have hle : (2 : ℕ) ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k)
        (Int.natCast_dvd_natCast.mp (by push_cast; exact hd))
      have : (0 : ℕ) < 2 ^ k := Nat.two_pow_pos k; rw [pow_succ] at hle; omega
  obtain ⟨e, he⟩ := (Function.Injective.countable ((Function.injective_surjInv (show
    Function.Surjective (fun x : ℤ × p2.primeCompl ↦ IsLocalization.mk' R x.1 x.2) from fun r ↦
      let ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p2.primeCompl r
      ⟨(a, s), IsLocalization.mk'_eq_iff_eq_mul.mpr h.symm⟩)).comp hInj)).1
  exact (Bool.not_eq_self _).mp (congrFun (Function.leftInverse_invFun he
    (fun k ↦ !(Function.invFun e k k))).symm (e (fun k ↦ !(Function.invFun e k k))))

open TauCeti.SymmetricAlgebra in
/-- **Non-triviality of `IsAmple` & sharpness of `serre_twist_sections_surjective`** (`k=0, m=-2`):
on `ℙ¹_ℚ`, `𝒪 = 1` is non-ample (`¬ IsAmple`) and `H¹(𝒪(-2))` is nontrivial. -/
theorem not_ample_trivial_lineBundle_projLine_rat :
    ¬ (1 : LineBundleClass (projectiveLine ℚ)).IsAmple ∧ Nontrivial (Scheme.Modules.Cohomology
      (Proj.twistingSheaf (homogeneousSubmodule ℚ (Fin 2 → ℚ)) (-2)) 1) := by
  let 𝒜 := homogeneousSubmodule ℚ (Fin 2 → ℚ); let bF := Pi.basisFun ℚ (Fin 2)
  let baseΓ := Scheme.Modules.baseRingToGlobalSections ℚ (projectiveLine ℚ)
  refine ⟨fun hAmp ↦ ?_, by
    obtain ⟨e⟩ := bF.nonempty_linearEquiv_cohomology_top_twistingSheaf (-2) (n := 0) rfl
    have : Nontrivial (negativeExponents (Fin 2) (-2) →₀ ℚ) :=
      ⟨Finsupp.single ⟨fun _ ↦ (-1 : ℤ), by simp [mem_negativeExponents]⟩ 1, 0,
        Finsupp.single_ne_zero.mpr one_ne_zero⟩
    exact e.symm.injective.nontrivial⟩
  have := LineBundleClass.isAmple_one_iff.mp hAmp
  have hsurjQ : Function.Surjective baseΓ := fun a ↦ by
    obtain ⟨r, hr⟩ := (bijective_toTwistingSheaf_top 0 bF).2
      (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤ a)
    let b0 := bF.symmetricAlgebraHomogeneous 0; let q : ℚ := b0.repr r ∅
    have hrq : r.1 = algebraMap ℚ (_root_.SymmetricAlgebra ℚ (Fin 2 → ℚ)) q := by
      rw [show r = q • b0 ∅ by rw [← b0.sum_repr r, Fintype.sum_unique]; rfl, Submodule.coe_smul,
        show (b0 ∅ : _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ)) = 1 by
          rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply]; rfl,
        Algebra.algebraMap_eq_smul_one]
    exact ⟨q, (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤).injective (Proj.twistingSheaf.ext
      fun _ ↦ by rw [Proj.sectionsLinearEquivTwistingSheafZero_apply_apply, ← hr,
        Proj.toTwistingSheaf_apply_apply, hrq, val_baseRingToGlobalSections_apply])⟩
  have : Subsingleton (Spec Γ(projectiveLine ℚ, ⊤)) := ⟨fun P₁ P₂ ↦ PrimeSpectrum.ext <|
    Ideal.ext fun x ↦ let ⟨q, hq⟩ := hsurjQ x; hq ▸ if h0 : q = 0 then by simp [h0] else
      ⟨fun hx ↦ (P₁.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx ((Ne.isUnit h0).map baseΓ))).elim,
       fun hx ↦ (P₂.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hx ((Ne.isUnit h0).map baseΓ))).elim⟩⟩
  have := (projectiveLine ℚ).toSpecΓ.isOpenEmbedding.injective.subsingleton
  exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ
    ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩
end GroundInstancesAndSharpness
end PaperLib.AlgebraicGeometry.Deformation
