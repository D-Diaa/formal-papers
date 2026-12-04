module

public import PaperLib.NumberTheory.Iwasawa.SouleChernMap.ChernTwistDescent
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.NumberTheory.Padics.InverseLimit
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent

import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.QuotientRing

/-!
# Soulé's Cyclotomic Twisting Descent and the Inverse-Limit Étale Chern Isomorphism

Building on `PaperLib.NumberTheory.Iwasawa.SouleChernMap.ChernTwistDescent`, this module
establishes, under standard Lean axioms, the $p$-adic completion isomorphism for finitely
generated abelian groups, the inverse-limit étale Chern isomorphism, the $p$-primary torsion
identification for finite targets, and concrete two-prime witnesses (Tate, *Invent. Math.* 36,
1976, §6, Theorem 6.2; Soulé, *Invent. Math.* 55, 1979, §§III.1–III.3 and Theorem 1):

1. **$p$-Adic Chern completion maps and unconditional stabilization**: constructs the canonical
   `ℤ_[p]`-linear comparison map `tensorToProPCompletion`
   (`ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProPCompletion p K`) and `padicChernMap`
   (`ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProjLim H r`) factoring through `proPChernMap`, and proves
   unconditional surjectivity when `ProjLim H r` is finite
   (`padicChernMap_surjective_of_finite_projLim`) without requiring `AddGroup.FG K`.
2. **Explicit $p$-adic completion isomorphism for finitely generated abelian groups**: proves that
   when `AddGroup.FG K`, every `ModPowQuotient p K n` is finite (`finite_modPowQuotient_of_fg`) and
   `tensorToProPCompletionEquiv p K` is a `ℤ_[p]`-linear isomorphism
   `ℤ_[p] ⊗[ℤ] K ≃ₗ[ℤ_[p]] ProPCompletion p K`, promoting levelwise surjectivity of
   `modPowChernMap` to surjectivity of `proPChernMap` and `padicChernMap`.
3. **Inverse-limit étale Chern isomorphism, torsion identification, and Soulé tower assembly**:
   proves `padicChernEquiv : (ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProjLim H r` under levelwise bijectivity
   (and along Soulé's cyclotomic twisting tower via
   `soule_padicChernMap_surjective_of_tower_twisting` and
   `soulePadicChernEquiv`), and when `ProjLim H r` is finite proves
   `Subsingleton (K ⧸ AddCommGroup.torsion K)`, `Finite K`, and `K[p^∞] ≃+ ProjLim H r`
   (`primaryComponentChernAddEquiv`) of equal `Nat.card`.
4. **Concrete two-prime non-vacuity witness**: verifies all hypotheses on
   `K = ZMod (p ^ 2) × ZMod q` (`p` odd prime, `q ≠ p` prime, and `(p, q) = (3, 5)`), establishing
   `ℤ_[p] ⊗[ℤ] (ZMod (p ^ 2) × ZMod q) ≃ₗ[ℤ_[p]] ZMod (p ^ 2)` of exact cardinality `p ^ 2`.

## Main declarations

* `Iwasawa.EtaleChernIsomorphism.tensorToProPCompletion`,
  `Iwasawa.EtaleChernIsomorphism.padicChernMap`,
  `Iwasawa.EtaleChernIsomorphism.padicChernMap_eq_proPChernMap_comp`,
  `Iwasawa.EtaleChernIsomorphism.padicChernMap_surjective_of_range_proj_le`,
  `Iwasawa.EtaleChernIsomorphism.padicChernMap_surjective_of_finite_projLim`.
* `Iwasawa.EtaleChernIsomorphism.finite_modPowQuotient_of_fg`,
  `Iwasawa.EtaleChernIsomorphism.tensorToProPCompletion_bijective_of_fg`,
  `Iwasawa.EtaleChernIsomorphism.tensorToProPCompletionEquiv`,
  `Iwasawa.EtaleChernIsomorphism.proPChernMap_surjective_of_fg`,
  `Iwasawa.EtaleChernIsomorphism.padicChernMap_surjective_of_fg`.
* `Iwasawa.EtaleChernIsomorphism.padicChernMap_bijective_of_fg`,
  `Iwasawa.EtaleChernIsomorphism.padicChernEquiv`,
  `Iwasawa.EtaleChernIsomorphism.finite_and_torsion_of_finite_padicTensor`,
  `Iwasawa.EtaleChernIsomorphism.finite_and_natCard_and_torsion_of_bijective`,
  `Iwasawa.EtaleChernIsomorphism.primaryComponentChernAddEquiv`,
  `Iwasawa.EtaleChernIsomorphism.soule_padicChernMap_surjective_of_tower_twisting`,
  `Iwasawa.EtaleChernIsomorphism.soulePadicChernEquiv`.
* `Iwasawa.EtaleChernIsomorphism.twoPrimeModPowChernMap_bijective`,
  `Iwasawa.EtaleChernIsomorphism.twoPrimePadicTensorEquiv`,
  `Iwasawa.EtaleChernIsomorphism.twoPrime_witness`,
  `Iwasawa.EtaleChernIsomorphism.twoPrime_three_five_witness`.
-/

public section

open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.ChernTwistDescent

namespace PaperLib.NumberTheory.Iwasawa.EtaleChernIsomorphism

attribute [local instance] projLimPadicSMul projLimPadicModule modPowZModModule

/-! ### 1. `p`-Adic Chern Completion Maps and Unconditional Finite-Limit Surjectivity -/

section PadicChernAndStabilization

universe u v

/-- Canonical `ℤ_[p]`-linear comparison map `ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProPCompletion p K`. -/
@[expose]
noncomputable def tensorToProPCompletion (p : ℕ) [Fact p.Prime] (K : Type v) [AddCommGroup K] :
    ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProPCompletion p K :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun z := (LinearMap.lsmul ℤ_[p] (ProPCompletion p K) z).restrictScalars ℤ ∘ₗ
        (toProPCompletion p K).toIntLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp [mul_smul] }

@[simp]
theorem tensorToProPCompletion_tmul (p : ℕ) [Fact p.Prime] (K : Type v) [AddCommGroup K]
    (z : ℤ_[p]) (x : K) :
    tensorToProPCompletion p K (z ⊗ₜ[ℤ] x) = z • toProPCompletion p K x := (rfl)

theorem val_tensorToProPCompletion_tmul (p : ℕ) [Fact p.Prime] (K : Type v) [AddCommGroup K]
    (z : ℤ_[p]) (x : K) (n : ℕ) :
    (tensorToProPCompletion p K (z ⊗ₜ[ℤ] x)).1 n =
      PadicInt.toZModPow n z • modPowMk p K n x := (rfl)

/-- The `ℤ_[p]`-linear Chern completion map `c_{ℤ_p} : ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProjLim H r`. -/
@[expose]
noncomputable def padicChernMap (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) :
    ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProjLim H r :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun z := (LinearMap.lsmul ℤ_[p] (ProjLim H r) z).restrictScalars ℤ ∘ₗ
        (ProjLim.lift H r c hc).toIntLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp [mul_smul] }

@[simp]
theorem padicChernMap_tmul (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) (z : ℤ_[p]) (x : K) :
    padicChernMap p c hc (z ⊗ₜ[ℤ] x) = z • ProjLim.lift H r c hc x := (rfl)

theorem val_padicChernMap_tmul (p : ℕ) [Fact p.Prime] {K : Type v} {H : ℕ → Type u}
    [AddCommGroup K] [∀ n, AddCommGroup (H n)] [∀ n, Module (ZMod (p ^ n)) (H n)]
    {r : ∀ n, H (n + 1) →+ H n} (c : ∀ n, K →+ H n)
    (hc : ∀ n, (r n).comp (c (n + 1)) = c n) (z : ℤ_[p]) (x : K) (n : ℕ) :
    (padicChernMap p c hc (z ⊗ₜ[ℤ] x)).1 n = PadicInt.toZModPow n z • c n x := (rfl)

/-- Canonical factorization `c_{ℤ_p} = ĉ ∘ ι_{p, K}`. -/
theorem padicChernMap_eq_proPChernMap_comp (p : ℕ) [Fact p.Prime] {K : Type v}
    {H : ℕ → Type u} [AddCommGroup K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n) :
    padicChernMap p c hc = (proPChernMap p c hc).comp (tensorToProPCompletion p K) :=
  LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun z x ↦ by
    simp [LinearMap.comp_apply, map_smul]

/-- **Unconditional stabilization surjectivity**: for an arbitrary (not necessarily finitely
generated) group `K`, if `ProjLim.proj H r N` is injective and its image is contained in the image
of `c N`, then `ProjLim.lift H r c hc`, `padicChernMap p c hc`, and `proPChernMap p c hc` are all
surjective. -/
theorem padicChernMap_surjective_of_range_proj_le (p : ℕ) [Fact p.Prime] {K : Type v}
    {H : ℕ → Type u} [AddCommGroup K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n) {N : ℕ}
    (hinj : Function.Injective (ProjLim.proj H r N))
    (hrange : (ProjLim.proj H r N).range ≤ (c N).range) :
    Function.Surjective (ProjLim.lift H r c hc) ∧
      Function.Surjective (padicChernMap p c hc) ∧
      Function.Surjective (proPChernMap p c hc) := by
  have hlift : Function.Surjective (ProjLim.lift H r c hc) :=
    projLimLift_surjective_of_range_proj_le c hc hinj hrange
  have hpadic : Function.Surjective (padicChernMap p c hc) := by
    intro y
    obtain ⟨k, rfl⟩ := hlift y
    exact ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] k, by simp⟩
  have hpro : Function.Surjective (proPChernMap p c hc) := by
    intro y
    obtain ⟨t, ht⟩ := hpadic y
    rw [padicChernMap_eq_proPChernMap_comp] at ht
    exact ⟨tensorToProPCompletion p K t, ht⟩
  exact ⟨hlift, hpadic, hpro⟩

/-- **Unconditional Chern surjectivity when `ProjLim H r` is finite**: without assuming
`AddGroup.FG K`, if `ProjLim H r` is finite and every `modPowChernMap p c n` is surjective, then
`padicChernMap p c hc` is surjective. -/
theorem padicChernMap_surjective_of_finite_projLim (p : ℕ) [Fact p.Prime] {K : Type v}
    {H : ℕ → Type u} [AddCommGroup K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    [Finite (ProjLim H r)] (hsurj : ∀ n, Function.Surjective (modPowChernMap p c n)) :
    Function.Surjective (padicChernMap p c hc) := by
  obtain ⟨N, hinj, _⟩ := exists_proj_injective_of_finite p r
  refine (padicChernMap_surjective_of_range_proj_le p c hc hinj ?_).2.1
  rintro _ ⟨y, rfl⟩
  obtain ⟨q, hq⟩ := hsurj N (ProjLim.proj H r N y)
  obtain ⟨k, rfl⟩ := modPowMk_surjective p K N q
  exact ⟨k, hq⟩

end PadicChernAndStabilization

/-! ### 2. Explicit `p`-Adic Completion Isomorphism for Finitely Generated Abelian Groups -/

section FGCompletionIsomorphism

universe u v

private theorem bijective_iff_of_equiv_comm {α β γ δ : Type*} {f : α → β} {g : γ → δ}
    (e₁ : α ≃ γ) (e₂ : β ≃ δ) (hcomm : ∀ a, e₂ (f a) = g (e₁ a)) :
    Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · intro hf
    refine ⟨fun c₁ c₂ hc ↦ e₁.symm.injective (hf.1 (e₂.injective ?_)), fun d ↦ ?_⟩
    · rw [hcomm, hcomm, e₁.apply_symm_apply, e₁.apply_symm_apply, hc]
    · obtain ⟨a, ha⟩ := hf.2 (e₂.symm d)
      exact ⟨e₁ a, by rw [← hcomm, ha, e₂.apply_symm_apply]⟩
  · intro hg
    refine ⟨fun a₁ a₂ ha ↦ e₁.injective (hg.1 ?_), fun b ↦ ?_⟩
    · rw [← hcomm, ← hcomm, ha]
    · obtain ⟨c, hc⟩ := hg.2 (e₂ b)
      exact ⟨e₁.symm c, e₂.injective (by rw [hcomm, e₁.apply_symm_apply, hc])⟩

private theorem proPCompletion_mapLinear_id (p : ℕ) [Fact p.Prime] (M : Type u) [AddCommGroup M] :
    ProPCompletion.mapLinear p (AddMonoidHom.id M) = LinearMap.id := by
  apply LinearMap.ext
  intro y
  apply ProjLim.ext
  intro n
  obtain ⟨x, hx⟩ := modPowMk_surjective p M n (y.1 n)
  rw [LinearMap.id_apply, ProPCompletion.val_mapLinear_apply, ← hx, modPowNormMap_mk,
    AddMonoidHom.id_apply]

private theorem proPCompletion_mapLinear_comp (p : ℕ) [Fact p.Prime] {L : Type*} {M : Type u}
    {N : Type v} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (f : L →+ M) :
    ProPCompletion.mapLinear p (g.comp f) =
      (ProPCompletion.mapLinear p g).comp (ProPCompletion.mapLinear p f) := by
  apply LinearMap.ext
  intro y
  apply ProjLim.ext
  intro n
  obtain ⟨x, hx⟩ := modPowMk_surjective p L n (y.1 n)
  rw [LinearMap.comp_apply, ProPCompletion.val_mapLinear_apply, ProPCompletion.val_mapLinear_apply,
    ProPCompletion.val_mapLinear_apply, ← hx, modPowNormMap_mk, modPowNormMap_mk, modPowNormMap_mk,
    AddMonoidHom.comp_apply]

/-- `ℤ`-linear equivalence `M ≃ₗ[ℤ] N` induces `ProPCompletion p M ≃ₗ[ℤ_[p]] ProPCompletion p N`. -/
private noncomputable def proPCompletionCongrLinear (p : ℕ) [Fact p.Prime] {M : Type u}
    {N : Type v} [AddCommGroup M] [AddCommGroup N] (e : M ≃ₗ[ℤ] N) :
    ProPCompletion p M ≃ₗ[ℤ_[p]] ProPCompletion p N :=
  LinearEquiv.ofLinearMap (ProPCompletion.mapLinear p e.toAddMonoidHom)
    (ProPCompletion.mapLinear p e.symm.toAddMonoidHom)
    (by
      rw [← proPCompletion_mapLinear_comp]
      convert proPCompletion_mapLinear_id p N
      ext x
      exact e.apply_symm_apply x)
    (by
      rw [← proPCompletion_mapLinear_comp]
      convert proPCompletion_mapLinear_id p M
      ext x
      exact e.symm_apply_apply x)

private theorem tensorToProPCompletion_bijective_congr {p : ℕ} [Fact p.Prime] {M : Type u}
    {N : Type v} [AddCommGroup M] [AddCommGroup N] (e : M ≃ₗ[ℤ] N) :
    Function.Bijective (tensorToProPCompletion p M) ↔
      Function.Bijective (tensorToProPCompletion p N) := by
  let eT : (ℤ_[p] ⊗[ℤ] M) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] N) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℤ_[p] ℤ_[p]) e
  let eP : ProPCompletion p M ≃ₗ[ℤ_[p]] ProPCompletion p N :=
    proPCompletionCongrLinear p e
  have hcomm : eP.toLinearMap.comp (tensorToProPCompletion p M) =
      (tensorToProPCompletion p N).comp eT.toLinearMap :=
    LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun z x ↦ by
      simp [eP, proPCompletionCongrLinear, eT, LinearMap.comp_apply, map_smul]
  exact bijective_iff_of_equiv_comm eT.toEquiv eP.toEquiv fun t ↦ DFunLike.congr_fun hcomm t

/-- Binary product decomposition of `ProPCompletion`. -/
private noncomputable def proPCompletionProdEquiv (p : ℕ) [Fact p.Prime] (M₁ : Type u)
    (M₂ : Type v) [AddCommGroup M₁] [AddCommGroup M₂] :
    ProPCompletion p (M₁ × M₂) ≃ₗ[ℤ_[p]] ProPCompletion p M₁ × ProPCompletion p M₂ :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod (ProPCompletion.mapLinear p (AddMonoidHom.fst M₁ M₂))
      (ProPCompletion.mapLinear p (AddMonoidHom.snd M₁ M₂)))
    ((ProPCompletion.mapLinear p (AddMonoidHom.inl M₁ M₂)).comp
        (LinearMap.fst ℤ_[p] (ProPCompletion p M₁) (ProPCompletion p M₂)) +
      (ProPCompletion.mapLinear p (AddMonoidHom.inr M₁ M₂)).comp
        (LinearMap.snd ℤ_[p] (ProPCompletion p M₁) (ProPCompletion p M₂)))
    (LinearMap.ext fun y ↦ Prod.ext
      (ProjLim.ext fun n ↦ by
        obtain ⟨x₁, hx₁⟩ := modPowMk_surjective p M₁ n (y.fst.1 n)
        obtain ⟨x₂, hx₂⟩ := modPowMk_surjective p M₂ n (y.snd.1 n)
        change modPowNormMap p (AddMonoidHom.fst M₁ M₂) n
            (modPowNormMap p (AddMonoidHom.inl M₁ M₂) n (y.fst.1 n) +
              modPowNormMap p (AddMonoidHom.inr M₁ M₂) n (y.snd.1 n)) = y.fst.1 n
        rw [← hx₁, ← hx₂, map_add, modPowNormMap_mk, modPowNormMap_mk, modPowNormMap_mk,
          modPowNormMap_mk]
        simp)
      (ProjLim.ext fun n ↦ by
        obtain ⟨x₁, hx₁⟩ := modPowMk_surjective p M₁ n (y.fst.1 n)
        obtain ⟨x₂, hx₂⟩ := modPowMk_surjective p M₂ n (y.snd.1 n)
        change modPowNormMap p (AddMonoidHom.snd M₁ M₂) n
            (modPowNormMap p (AddMonoidHom.inl M₁ M₂) n (y.fst.1 n) +
              modPowNormMap p (AddMonoidHom.inr M₁ M₂) n (y.snd.1 n)) = y.snd.1 n
        rw [← hx₁, ← hx₂, map_add, modPowNormMap_mk, modPowNormMap_mk, modPowNormMap_mk,
          modPowNormMap_mk]
        simp))
    (LinearMap.ext fun y ↦ ProjLim.ext fun n ↦ by
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := modPowMk_surjective p (M₁ × M₂) n (y.1 n)
      change modPowNormMap p (AddMonoidHom.inl M₁ M₂) n
          (modPowNormMap p (AddMonoidHom.fst M₁ M₂) n (y.1 n)) +
        modPowNormMap p (AddMonoidHom.inr M₁ M₂) n
          (modPowNormMap p (AddMonoidHom.snd M₁ M₂) n (y.1 n)) = y.1 n
      rw [← hx, modPowNormMap_mk, modPowNormMap_mk, modPowNormMap_mk, modPowNormMap_mk]
      change modPowMk p (M₁ × M₂) n (x₁, 0) + modPowMk p (M₁ × M₂) n (0, x₂) =
        modPowMk p (M₁ × M₂) n (x₁, x₂)
      rw [← map_add]
      simp)

private theorem tensorToProPCompletion_prod_bijective {p : ℕ} [Fact p.Prime] {M₁ : Type u}
    {M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂]
    (h₁ : Function.Bijective (tensorToProPCompletion p M₁))
    (h₂ : Function.Bijective (tensorToProPCompletion p M₂)) :
    Function.Bijective (tensorToProPCompletion p (M₁ × M₂)) := by
  let eT := TensorProduct.prodRight ℤ ℤ_[p] ℤ_[p] M₁ M₂
  let eP := proPCompletionProdEquiv p M₁ M₂
  let fProd := LinearMap.prodMap (tensorToProPCompletion p M₁) (tensorToProPCompletion p M₂)
  have hcomm : eP.toLinearMap.comp (tensorToProPCompletion p (M₁ × M₂)) =
      fProd.comp eT.toLinearMap :=
    LinearMap.restrictScalars_injective ℤ <| TensorProduct.ext' fun z x ↦
      Prod.ext
        (ProjLim.ext fun n ↦ by
          simp [eP, proPCompletionProdEquiv, fProd, eT, LinearMap.comp_apply, map_smul])
        (ProjLim.ext fun n ↦ by
          simp [eP, proPCompletionProdEquiv, fProd, eT, LinearMap.comp_apply, map_smul])
  exact (bijective_iff_of_equiv_comm eT.toEquiv eP.toEquiv
    fun t ↦ DFunLike.congr_fun hcomm t).mpr (h₁.prodMap h₂)

/-- Base case `M = ℤ`: `ModPowQuotient p ℤ n ≃+ ZMod (p ^ n)`. -/
private noncomputable def modPowIntEquivZMod (p : ℕ) (n : ℕ) :
    ModPowQuotient p ℤ n ≃+ ZMod (p ^ n) :=
  have hsub : pPowSubgroup p ℤ n = AddSubgroup.zmultiples ((p ^ n : ℕ) : ℤ) := by
    ext x
    simp only [mem_pPowSubgroup_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    · rw [← hy, ← natCast_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [← hy, ← natCast_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
  (QuotientAddGroup.quotientAddEquivOfEq hsub).trans (Int.quotientZMultiplesNatEquivZMod (p ^ n))

@[simp]
private theorem modPowIntEquivZMod_mk (p : ℕ) (n : ℕ) (k : ℤ) :
    modPowIntEquivZMod p n (modPowMk p ℤ n k) = (k : ZMod (p ^ n)) := (rfl)

private theorem zmod_cast_cast_of_dvd {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (x : ZMod c) :
    (ZMod.cast (ZMod.cast x : ZMod b) : ZMod a) = (ZMod.cast x : ZMod a) := by
  rw [← ZMod.intCast_zmod_cast x, ZMod.cast_intCast hbc, ZMod.cast_intCast hab,
    ZMod.cast_intCast (dvd_trans hab hbc)]

private theorem tensorToProPCompletion_int_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (tensorToProPCompletion p ℤ) := by
  let eRid : ℤ_[p] ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] ℤ) :=
    (TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[p] ℤ_[p]).symm
  have hcast_le (a : ∀ n, ZMod (p ^ n))
      (ha : ∀ n, (ZMod.cast (a (n + 1)) : ZMod (p ^ n)) = a n) {m n : ℕ} (hmn : m ≤ n) :
      (ZMod.cast (a n) : ZMod (p ^ m)) = a m := by
    induction n, hmn using Nat.le_induction with
    | base => exact ZMod.cast_id _ _
    | succ k hmk ih =>
      rw [← ih, ← ha k]
      exact (zmod_cast_cast_of_dvd (pow_dvd_pow p hmk) (pow_dvd_pow p k.le_succ) (a (k + 1))).symm
  let toInvLim : ProPCompletion p ℤ →+ PadicInt.inverseLimit p :=
    { toFun y := ⟨fun n ↦ modPowIntEquivZMod p n (y.1 n),
        PadicInt.mem_inverseLimit_iff.mpr fun _ _ hmn ↦
          hcast_le (fun n ↦ modPowIntEquivZMod p n (y.1 n)) (fun n ↦ by
            obtain ⟨k, hk⟩ := modPowMk_surjective p ℤ (n + 1) (y.1 (n + 1))
            have hy := y.2 n
            rw [← hk, modPowTransition_mk] at hy
            rw [← hk, ← hy, modPowIntEquivZMod_mk, modPowIntEquivZMod_mk]
            exact ZMod.cast_intCast (pow_dvd_pow p n.le_succ) k) hmn⟩
      map_zero' := Subtype.ext <| funext fun n ↦ map_zero (modPowIntEquivZMod p n)
      map_add' _ _ := Subtype.ext <| funext fun n ↦ map_add (modPowIntEquivZMod p n) _ _ }
  have htoInvLim_bij : Function.Bijective toInvLim := by
    refine ⟨fun x y hxy ↦ ProjLim.ext fun n ↦ (modPowIntEquivZMod p n).injective
      (congrArg (fun w : PadicInt.inverseLimit p ↦ w.1 n) hxy), fun w ↦ ?_⟩
    refine ⟨⟨fun n ↦ (modPowIntEquivZMod p n).symm (w.1 n), fun n ↦ ?_⟩,
      Subtype.ext <| funext fun n ↦ (modPowIntEquivZMod p n).apply_symm_apply (w.1 n)⟩
    apply (modPowIntEquivZMod p n).injective
    dsimp only
    obtain ⟨k, hk⟩ := modPowMk_surjective p ℤ (n + 1)
      ((modPowIntEquivZMod p (n + 1)).symm (w.1 (n + 1)))
    have hwk : (k : ZMod (p ^ (n + 1))) = w.1 (n + 1) := by
      rw [← modPowIntEquivZMod_mk, hk, (modPowIntEquivZMod p (n + 1)).apply_symm_apply]
    have hw_step : (ZMod.cast (w.1 (n + 1)) : ZMod (p ^ n)) = w.1 n :=
      PadicInt.mem_inverseLimit_iff.mp w.2 n.le_succ
    rw [← hk, modPowTransition_mk, modPowIntEquivZMod_mk, (modPowIntEquivZMod p n).apply_symm_apply,
      ← hw_step, ← hwk, ZMod.cast_intCast (pow_dvd_pow p n.le_succ)]
  let eInv : ProPCompletion p ℤ ≃ PadicInt.inverseLimit p :=
    Equiv.ofBijective toInvLim htoInvLim_bij
  let ePadic := PadicInt.inverseLimitRingEquiv p
  refine (bijective_iff_of_equiv_comm eRid.symm.toEquiv eInv fun t ↦ ?_).mpr ePadic.bijective
  obtain ⟨z, rfl⟩ := eRid.surjective t
  apply Subtype.ext
  funext n
  have heRid : eRid.symm.toEquiv (eRid z) = z := eRid.symm_apply_apply z
  rw [heRid]
  simp only [eInv, Equiv.ofBijective_apply, toInvLim, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eRid,
    TensorProduct.AlgebraTensorModule.rid_symm_apply, ePadic, PadicInt.inverseLimitRingEquiv_apply,
    PadicInt.toInverseLimit_apply]
  rw [val_tensorToProPCompletion_tmul, ZMod.map_smul, modPowIntEquivZMod_mk, Int.cast_one,
    smul_eq_mul, mul_one]

private theorem tensorToProPCompletion_fin_int_bijective (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Function.Bijective (tensorToProPCompletion p (Fin r → ℤ)) := by
  induction r with
  | zero =>
    have hsub₁ : Subsingleton (ℤ_[p] ⊗[ℤ] (Fin 0 → ℤ)) := by
      refine ⟨fun a b ↦ ?_⟩
      have hzero (t : ℤ_[p] ⊗[ℤ] (Fin 0 → ℤ)) : t = 0 :=
        TensorProduct.inductionOn (motive := fun w ↦ w = 0) t
          (fun z x ↦ by rw [Subsingleton.elim x 0, TensorProduct.tmul_zero])
          fun _ _ hs ht ↦ by rw [hs, ht, add_zero]
      exact (hzero a).trans (hzero b).symm
    have hsub₂ : Subsingleton (ProPCompletion p (Fin 0 → ℤ)) := by
      refine ⟨fun a b ↦ ProjLim.ext fun n ↦ ?_⟩
      obtain ⟨x, hx⟩ := modPowMk_surjective p (Fin 0 → ℤ) n (a.1 n)
      obtain ⟨y, hy⟩ := modPowMk_surjective p (Fin 0 → ℤ) n (b.1 n)
      rw [← hx, ← hy, Subsingleton.elim x y]
    exact ⟨fun _ _ _ ↦ hsub₁.elim _ _, fun y ↦ ⟨0, hsub₂.elim _ y⟩⟩
  | succ r ih =>
    let eFin : (Fin (r + 1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin r → ℤ) :=
      { toFun f := (f 0, fun i ↦ f i.succ)
        invFun q i := Fin.cases q.1 q.2 i
        left_inv f := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv q := Prod.ext rfl (funext fun _ ↦ rfl)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    exact (tensorToProPCompletion_bijective_congr eFin).mpr
      (tensorToProPCompletion_prod_bijective (tensorToProPCompletion_int_bijective p) ih)

/-- Base case `M = T` finite: `T[p^∞] → T / p^n T` is bijective for `n ≥ N` once `p^N m` kills `T`
with `p ∤ m`. -/
private theorem primaryToModPow_bijective_of_le {p : ℕ} [hp : Fact p.Prime] {T : Type*}
    [AddCommGroup T] {N m : ℕ} (hm : ¬p ∣ m) (hT : ∀ x : T, (p ^ N * m) • x = 0)
    {n : ℕ} (hn : N ≤ n) :
    Function.Bijective ((modPowMk p T n).comp (AddCommGroup.primaryComponent T p).subtype) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext
    simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, modPowMk_eq_zero_iff] at hx
    obtain ⟨w, hw⟩ := hx
    have hmx : m • x.1 = 0 := by
      rw [← hw, smul_smul]
      have hmul : m * p ^ n = p ^ (n - N) * (p ^ N * m) := by
        calc m * p ^ n = p ^ n * m := mul_comm m (p ^ n)
          _ = (p ^ (n - N) * p ^ N) * m := by rw [← pow_add, Nat.sub_add_cancel hn]
          _ = p ^ (n - N) * (p ^ N * m) := mul_assoc _ _ _
      rw [hmul, ← smul_smul, hT w, nsmul_zero]
    obtain ⟨k, hkx⟩ := AddCommGroup.mem_primaryComponent.mp x.2
    have hcop : Nat.Coprime (p ^ k) m := (hp.out.coprime_iff_not_dvd.mpr hm).pow_left k
    have hgcd := Nat.gcd_eq_gcd_ab (p ^ k) m
    rw [hcop.gcd_eq_one] at hgcd
    have h1 : ((1 : ℤ) • x.1) = 0 := by
      rw [Nat.cast_one.symm, hgcd, add_zsmul, mul_comm ((p ^ k : ℕ) : ℤ), mul_comm (m : ℤ),
        mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hkx, hmx, zsmul_zero, zsmul_zero,
        add_zero]
    exact (one_zsmul x.1).symm.trans h1
  · intro q
    obtain ⟨y, rfl⟩ := modPowMk_surjective p T n q
    have hcop : IsCoprime ((p : ℤ) ^ n) (m : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (hp.out.coprime_iff_not_dvd.mpr hm).pow_left n
    obtain ⟨u, v, huv⟩ := hcop
    let x₀ : T := (v * (m : ℤ)) • y
    have hx₀_mem : x₀ ∈ AddCommGroup.primaryComponent T p := by
      refine AddCommGroup.mem_primaryComponent.mpr ⟨N, ?_⟩
      rw [← natCast_zsmul, smul_smul]
      have hmul : ((p ^ N : ℕ) : ℤ) * (v * (m : ℤ)) = v * ((p ^ N * m : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hmul, mul_zsmul, natCast_zsmul, hT y, zsmul_zero]
    refine ⟨⟨x₀, hx₀_mem⟩, ?_⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply]
    rw [eq_comm, ← sub_eq_zero, ← map_sub, modPowMk_eq_zero_iff]
    refine ⟨u • y, ?_⟩
    rw [← natCast_zsmul, Nat.cast_pow, smul_smul]
    have hlin : ((p : ℤ) ^ n * u) • y = y - x₀ := by
      have hbez : (p : ℤ) ^ n * u = 1 - v * (m : ℤ) := by linear_combination huv
      dsimp only [x₀]
      rw [hbez, sub_zsmul, one_zsmul, ← sub_eq_add_neg]
    exact hlin

private theorem tensorToProPCompletion_bijective_of_finite (p : ℕ) [hp : Fact p.Prime]
    (T : Type*) [AddCommGroup T] [Finite T] :
    Function.Bijective (tensorToProPCompletion p T) := by
  have hExp : AddMonoid.ExponentExists T := AddMonoid.ExponentExists.of_finite
  obtain ⟨N, m, hm, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (AddMonoid.exponent_ne_zero.mpr hExp) p hp.out.ne_one
  have hT : ∀ x : T, (p ^ N * m) • x = 0 := fun x ↦ hd ▸ AddMonoid.exponent_nsmul_eq_zero x
  let φ : AddCommGroup.primaryComponent T p →+ ProPCompletion p T :=
    (toProPCompletion p T).comp (AddCommGroup.primaryComponent T p).subtype
  have hφ_bij : Function.Bijective φ := by
    have hN := primaryToModPow_bijective_of_le (p := p) hm hT (le_refl N)
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ hN.1 ?_, fun y ↦ ?_⟩
    · exact congrArg (fun z : ProPCompletion p T ↦ z.1 N) hx
    · obtain ⟨x, hx⟩ := hN.2 (y.1 N)
      refine ⟨x, ProjLim.ext fun n ↦ ?_⟩
      obtain ⟨z, hz⟩ := (primaryToModPow_bijective_of_le (p := p) hm hT
        (le_max_right n N)).2 (y.1 (max n N))
      have hzx : z = x := hN.1 <| by
        have htr := ProjLim.transitionOfLE_proj (ModPowQuotient p T) (modPowTransition p T)
          (le_max_right n N) y
        have htr_mk : ProjLim.transitionOfLE (ModPowQuotient p T) (modPowTransition p T)
            (le_max_right n N) (modPowMk p T (max n N) z.1) = modPowMk p T N z.1 :=
          ProjLim.transitionOfLE_proj (ModPowQuotient p T) (modPowTransition p T)
            (le_max_right n N) (toProPCompletion p T z.1)
        simp only [ProjLim.proj_apply] at htr
        simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at hx hz ⊢
        rw [← htr_mk, hz, htr, ← hx]
      have htr_n := ProjLim.transitionOfLE_proj (ModPowQuotient p T) (modPowTransition p T)
        (le_max_left n N) y
      have htr_z : ProjLim.transitionOfLE (ModPowQuotient p T) (modPowTransition p T)
          (le_max_left n N) (modPowMk p T (max n N) z.1) = modPowMk p T n z.1 :=
        ProjLim.transitionOfLE_proj (ModPowQuotient p T) (modPowTransition p T)
          (le_max_left n N) (toProPCompletion p T z.1)
      simp only [ProjLim.proj_apply] at htr_n
      simp only [φ, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, val_toProPCompletion_apply]
      simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply] at hz
      rw [← hzx, ← htr_z, hz, htr_n]
  let ePrim := TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor p T hExp
  refine (bijective_iff_of_equiv_comm ePrim.symm.toEquiv (Equiv.refl _) fun t ↦ ?_).mpr hφ_bij
  obtain ⟨x, rfl⟩ := ePrim.surjective t
  have hePrim : ePrim.symm.toEquiv (ePrim x) = x := ePrim.symm_apply_apply x
  rw [hePrim, Equiv.refl_apply,
    TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor_apply,
    tensorToProPCompletion_tmul, one_smul]
  rfl

/-- Structure decomposition of a finitely generated abelian group as `(Fin r → ℤ) × T` with `T`
finite. -/
private theorem exists_linearEquiv_fin_int_prod_finite (K : Type u) [AddCommGroup K]
    [AddGroup.FG K] :
    ∃ (r : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (K ≃ₗ[ℤ] (Fin r → ℤ) × T) := by
  have _ : Module.Finite ℤ K := Module.Finite.iff_addGroup_fg.mpr ‹_›
  obtain ⟨r, ι, hFintype, q, hq, e, ⟨equivK⟩⟩ := Module.equiv_free_prod_directSum ℤ K
  classical
  let Q : ι → Type := fun i ↦ ℤ ⧸ Submodule.span ℤ ({q i ^ e i} : Set ℤ)
  have _ : ∀ i : ι, Finite (Q i) := fun i ↦ by
    have _ : NeZero (q i ^ e i).natAbs :=
      ⟨Int.natAbs_ne_zero.mpr (pow_ne_zero (e i) (hq i).ne_zero)⟩
    exact Finite.of_equiv (ZMod (q i ^ e i).natAbs)
      (Int.quotientSpanEquivZMod (q i ^ e i)).symm.toEquiv
  let _ : Fintype ι := hFintype
  let T : Type := DirectSum ι Q
  have hfinT : Finite T := Finite.of_equiv (∀ i : ι, Q i) DFinsupp.equivFunOnFintype.symm
  let eFree : (Fin r →₀ ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)
  exact ⟨r, T, inferInstance, hfinT, ⟨equivK.trans (eFree.prodCongr (LinearEquiv.refl ℤ T))⟩⟩

/-- Every mod-`p^n` quotient `K / p^n K` of a finitely generated abelian group `K` is finite. -/
theorem finite_modPowQuotient_of_fg (p : ℕ) [hp : Fact p.Prime] (K : Type u) [AddCommGroup K]
    [AddGroup.FG K] (n : ℕ) : Finite (ModPowQuotient p K n) := by
  have _ : Module.Finite ℤ K := Module.Finite.iff_addGroup_fg.mpr ‹_›
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' ℤ K
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  let basisVec (i : Fin m) : Fin m → ℤ := Pi.single i 1
  let Φ : (Fin m → ZMod (p ^ n)) →+ ModPowQuotient p K n :=
    { toFun v := ∑ i : Fin m, v i • modPowMk p K n (g (basisVec i))
      map_zero' := by simp
      map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib] }
  refine Finite.of_surjective Φ fun q ↦ ?_
  obtain ⟨x, rfl⟩ := modPowMk_surjective p K n q
  obtain ⟨w, rfl⟩ := hg x
  refine ⟨fun i ↦ (w i : ZMod (p ^ n)), ?_⟩
  have hw : w = ∑ i : Fin m, w i • basisVec i := by
    ext j
    simp [basisVec, Pi.single_apply]
  conv_rhs => rw [hw]
  dsimp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul g, map_zsmul (modPowMk p K n), Int.cast_smul_eq_zsmul]

/-- **Bijectivity of `ℤ_[p] ⊗[ℤ] K → ProPCompletion p K` for finitely generated abelian groups**:
when `AddGroup.FG K`, `tensorToProPCompletion p K` is bijective. -/
theorem tensorToProPCompletion_bijective_of_fg (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] [AddGroup.FG K] :
    Function.Bijective (tensorToProPCompletion p K) := by
  obtain ⟨r, T, _, _, ⟨eK⟩⟩ := exists_linearEquiv_fin_int_prod_finite K
  exact (tensorToProPCompletion_bijective_congr eK).mpr
    (tensorToProPCompletion_prod_bijective (tensorToProPCompletion_fin_int_bijective p r)
      (tensorToProPCompletion_bijective_of_finite p T))

/-- **Explicit `ℤ_[p]`-linear isomorphism `ℤ_[p] ⊗[ℤ] K ≃ₗ[ℤ_[p]] ProPCompletion p K`** for a
finitely generated abelian group `K`. -/
@[expose]
noncomputable def tensorToProPCompletionEquiv (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] [AddGroup.FG K] :
    (ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProPCompletion p K :=
  LinearEquiv.ofBijective (tensorToProPCompletion p K)
    (tensorToProPCompletion_bijective_of_fg p K)

@[simp]
theorem tensorToProPCompletionEquiv_apply (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] [AddGroup.FG K] (t : ℤ_[p] ⊗[ℤ] K) :
    tensorToProPCompletionEquiv p K t = tensorToProPCompletion p K t := (rfl)

/-- **Surjectivity of `proPChernMap` for finitely generated `K`** under levelwise surjectivity of
`modPowChernMap p c n`. -/
theorem proPChernMap_surjective_of_fg (p : ℕ) [Fact p.Prime] {K : Type u} {H : ℕ → Type u}
    [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hsurj : ∀ n, Function.Surjective (modPowChernMap p c n)) :
    Function.Surjective (proPChernMap p c hc) := by
  have _ : ∀ n, Finite (ModPowQuotient p K n) := finite_modPowQuotient_of_fg p K
  have _ : ∀ n, Finite (modPowChernMap p c n).toAddMonoidHom.ker := fun _ ↦ Subtype.finite
  exact proPChernMap_surjective_of_finite_ker p c hc hsurj

/-- **Surjectivity of `padicChernMap` for finitely generated `K`** under levelwise surjectivity of
`modPowChernMap p c n`. -/
theorem padicChernMap_surjective_of_fg (p : ℕ) [Fact p.Prime] {K : Type u} {H : ℕ → Type u}
    [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hsurj : ∀ n, Function.Surjective (modPowChernMap p c n)) :
    Function.Surjective (padicChernMap p c hc) := by
  rw [padicChernMap_eq_proPChernMap_comp, LinearMap.coe_comp]
  exact (proPChernMap_surjective_of_fg p c hc hsurj).comp
    (tensorToProPCompletion_bijective_of_fg p K).surjective

end FGCompletionIsomorphism

/-! ### 3. Inverse-Limit Étale Chern Isomorphism, Torsion Identification, and Soulé Tower -/

section BijectivityTorsionAndTower

universe u v w

/-- **Bijectivity of `padicChernMap` for finitely generated `K`** (Soulé 1979 Theorem 1; Tate 1976
Theorem 6.2). -/
theorem padicChernMap_bijective_of_fg (p : ℕ) [Fact p.Prime] {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) :
    Function.Bijective (padicChernMap p c hc) := by
  rw [padicChernMap_eq_proPChernMap_comp, LinearMap.coe_comp]
  exact (proPChernMap_bijective p c hc hbij).comp (tensorToProPCompletion_bijective_of_fg p K)

/-- **`ℤ_[p]`-linear inverse-limit étale Chern isomorphism** `(ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProjLim H r`
when `AddGroup.FG K` and every `modPowChernMap p c n` is bijective. -/
@[expose]
noncomputable def padicChernEquiv (p : ℕ) [Fact p.Prime] {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) :
    (ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProjLim H r :=
  LinearEquiv.ofBijective (padicChernMap p c hc) (padicChernMap_bijective_of_fg p c hc hbij)

@[simp]
theorem padicChernEquiv_apply (p : ℕ) [Fact p.Prime] {K : Type u} {H : ℕ → Type v}
    [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) (t : ℤ_[p] ⊗[ℤ] K) :
    padicChernEquiv p c hc hbij t = padicChernMap p c hc t := (rfl)

/-- **Rank-zero finiteness criterion**: if `K` is finitely generated and `ℤ_[p] ⊗[ℤ] K` is finite,
then `K ⧸ AddCommGroup.torsion K` is trivial (`Subsingleton`), `K` is `ℤ`-torsion, and `K` itself
is finite. -/
theorem finite_and_torsion_of_finite_padicTensor (p : ℕ) [Fact p.Prime] (K : Type u)
    [AddCommGroup K] [AddGroup.FG K] [Finite (ℤ_[p] ⊗[ℤ] K)] :
    Subsingleton (K ⧸ AddCommGroup.torsion K) ∧ Module.IsTorsion ℤ K ∧ Finite K := by
  obtain ⟨r, T, _, hfinT, ⟨eK⟩⟩ := exists_linearEquiv_fin_int_prod_finite K
  let eTensor : (ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]]
      (ℤ_[p] ⊗[ℤ] (Fin r → ℤ)) × (ℤ_[p] ⊗[ℤ] T) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℤ_[p] ℤ_[p]) eK).trans
      (TensorProduct.prodRight ℤ ℤ_[p] ℤ_[p] (Fin r → ℤ) T)
  have _ : Finite ((ℤ_[p] ⊗[ℤ] (Fin r → ℤ)) × (ℤ_[p] ⊗[ℤ] T)) :=
    Finite.of_equiv (ℤ_[p] ⊗[ℤ] K) eTensor.toEquiv
  have hr0 : r = 0 := by
    by_contra hr
    let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    let eval₀ : (ℤ_[p] ⊗[ℤ] (Fin r → ℤ)) →ₗ[ℤ_[p]] ℤ_[p] :=
      (TensorProduct.AlgebraTensorModule.rid ℤ ℤ_[p] ℤ_[p]).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.proj i₀))
    have heval_surj : Function.Surjective eval₀ := fun z ↦
      ⟨z ⊗ₜ[ℤ] Pi.single (M := fun _ : Fin r ↦ ℤ) i₀ 1, by simp [eval₀]⟩
    let _ : Finite (ℤ_[p] ⊗[ℤ] (Fin r → ℤ)) :=
      Finite.of_injective (fun a ↦ (a, (0 : ℤ_[p] ⊗[ℤ] T))) fun _ _ h ↦ (Prod.mk.inj h).1
    have _ : Finite ℤ_[p] := Finite.of_surjective eval₀ heval_surj
    have _ : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
    exact not_finite ℤ_[p]
  subst hr0
  have hfinK : Finite K := by
    have _ : Unique (Fin 0 → ℤ) :=
      ⟨⟨fun i ↦ Fin.elim0 i⟩, fun f ↦ funext fun i ↦ Fin.elim0 i⟩
    exact Finite.of_equiv ((Fin 0 → ℤ) × T) eK.symm.toEquiv
  have hsub_quot : Subsingleton (K ⧸ AddCommGroup.torsion K) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    have hx : (x : K ⧸ AddCommGroup.torsion K) = 0 :=
      (QuotientAddGroup.eq_zero_iff x).mpr (isOfFinAddOrder_of_finite x)
    have hy : (y : K ⧸ AddCommGroup.torsion K) = 0 :=
      (QuotientAddGroup.eq_zero_iff y).mpr (isOfFinAddOrder_of_finite y)
    exact hx.trans hy.symm
  have htors : Module.IsTorsion ℤ K := by
    intro x
    obtain ⟨m, hm_pos, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite x)
    refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm_pos.ne')⟩, ?_⟩
    simpa [Submonoid.mk_smul, natCast_zsmul] using hmx
  exact ⟨hsub_quot, htors, hfinK⟩

/-- **Canonical additive isomorphism `K[p^∞] ≃+ ProjLim H r`** when `AddGroup.FG K`, every
`modPowChernMap p c n` is bijective, and `ProjLim H r` is finite. -/
@[expose]
noncomputable def primaryComponentChernAddEquiv (p : ℕ) [Fact p.Prime] {K : Type u}
    {H : ℕ → Type v} [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) [Finite (ProjLim H r)] :
    AddCommGroup.primaryComponent K p ≃+ ProjLim H r :=
  have _ : Finite (ℤ_[p] ⊗[ℤ] K) :=
    Finite.of_equiv (ProjLim H r) (padicChernEquiv p c hc hbij).symm.toEquiv
  have _ : Finite K := (finite_and_torsion_of_finite_padicTensor p K).2.2
  (TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor p K
    AddMonoid.ExponentExists.of_finite).trans (padicChernEquiv p c hc hbij).toAddEquiv

@[simp]
theorem primaryComponentChernAddEquiv_apply (p : ℕ) [Fact p.Prime] {K : Type u}
    {H : ℕ → Type v} [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) [Finite (ProjLim H r)]
    (x : AddCommGroup.primaryComponent K p) :
    primaryComponentChernAddEquiv p c hc hbij x = ProjLim.lift H r c hc x.1 := by
  simp [primaryComponentChernAddEquiv]

/-- **Finiteness, exact cardinality, and `p`-primary torsion identification** when `AddGroup.FG K`,
every `modPowChernMap p c n` is bijective, and `ProjLim H r` is finite. -/
theorem finite_and_natCard_and_torsion_of_bijective (p : ℕ) [Fact p.Prime] {K : Type u}
    {H : ℕ → Type v} [AddCommGroup K] [AddGroup.FG K] [∀ n, AddCommGroup (H n)]
    [∀ n, Module (ZMod (p ^ n)) (H n)] {r : ∀ n, H (n + 1) →+ H n}
    (c : ∀ n, K →+ H n) (hc : ∀ n, (r n).comp (c (n + 1)) = c n)
    (hbij : ∀ n, Function.Bijective (modPowChernMap p c n)) [Finite (ProjLim H r)] :
    Finite (ℤ_[p] ⊗[ℤ] K) ∧
      Nat.card (ℤ_[p] ⊗[ℤ] K) = Nat.card (ProjLim H r) ∧
      Subsingleton (K ⧸ AddCommGroup.torsion K) ∧
      Finite K ∧
      Nat.card (AddCommGroup.primaryComponent K p) = Nat.card (ProjLim H r) := by
  let eChern := padicChernEquiv p c hc hbij
  have _ : Finite (ℤ_[p] ⊗[ℤ] K) := Finite.of_equiv (ProjLim H r) eChern.symm.toEquiv
  obtain ⟨hsub, _, hfinK⟩ := finite_and_torsion_of_finite_padicTensor p K
  exact ⟨‹_›, Nat.card_congr eChern.toEquiv, hsub, hfinK,
    Nat.card_congr (primaryComponentChernAddEquiv p c hc hbij).toEquiv⟩

/-- **Inverse-tower assembly of Soulé's cyclotomic twisting descent**: if `K` is finitely generated
and at every level `n` Soulé's cyclotomic twisting and corestriction surjectivity hold, then
`padicChernMap p c_base hc_base : ℤ_[p] ⊗[ℤ] K →ₗ[ℤ_[p]] ProjLim H_base r_base` is surjective. -/
theorem soule_padicChernMap_surjective_of_tower_twisting (p : ℕ) [Fact p.Prime]
    {M Mu : ℕ → Type w} {K_layer : ℕ → Type v} {K : Type u}
    {H_top : ℕ → ℕ → Type w} {H_base : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod (p ^ n)) (M n)]
    [∀ n, AddCommGroup (Mu n)] [∀ n, Module (ZMod (p ^ n)) (Mu n)]
    [∀ n, AddCommGroup (K_layer n)] [AddCommGroup K] [AddGroup.FG K]
    [∀ n k, AddCommGroup (H_top n k)] [∀ n k, Module (ZMod (p ^ k)) (H_top n k)]
    [∀ n, AddCommGroup (H_base n)] [∀ n, Module (ZMod (p ^ n)) (H_base n)]
    {r_base : ∀ n, H_base (n + 1) →+ H_base n}
    (τ : ∀ n, M n ⊗[ZMod (p ^ n)] Mu n →ₗ[ZMod (p ^ n)] ModPowQuotient p (K_layer n) n)
    (normMap : ∀ n, K_layer n →+ K)
    (c_top : ∀ n k, K_layer n →+ H_top n k)
    (c_base : ∀ n, K →+ H_base n) (hc_base : ∀ n, (r_base n).comp (c_base (n + 1)) = c_base n)
    (cor : ∀ n, H_top n n →ₗ[ZMod (p ^ n)] H_base n)
    (hproj : ∀ n, (cor n).toAddMonoidHom.comp (c_top n n) = (c_base n).comp (normMap n))
    (htwist_surj : ∀ n, Function.Surjective ((modPowChernMap p (c_top n) n).comp (τ n)))
    (hcor_surj : ∀ n, Function.Surjective (cor n)) :
    Function.Surjective (padicChernMap p c_base hc_base) :=
  padicChernMap_surjective_of_fg p c_base hc_base fun n ↦
    soule_modPowChernMap_surjective_of_surjective p n (τ n) (normMap n) (c_top n) c_base (cor n)
      (hproj n) (htwist_surj n) (hcor_surj n)

/-- **Soulé's `ℤ_[p]`-linear étale Chern isomorphism along a cyclotomic twisting tower**: when
levelwise twisting and corestriction surjectivity are paired with levelwise injectivity of
`modPowChernMap p c_base n`, `padicChernMap p c_base hc_base` upgrades to a `ℤ_[p]`-linear
isomorphism `(ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProjLim H_base r_base`. -/
@[expose]
noncomputable def soulePadicChernEquiv (p : ℕ) [Fact p.Prime]
    {M Mu : ℕ → Type w} {K_layer : ℕ → Type v} {K : Type u}
    {H_top : ℕ → ℕ → Type w} {H_base : ℕ → Type u}
    [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod (p ^ n)) (M n)]
    [∀ n, AddCommGroup (Mu n)] [∀ n, Module (ZMod (p ^ n)) (Mu n)]
    [∀ n, AddCommGroup (K_layer n)] [AddCommGroup K] [AddGroup.FG K]
    [∀ n k, AddCommGroup (H_top n k)] [∀ n k, Module (ZMod (p ^ k)) (H_top n k)]
    [∀ n, AddCommGroup (H_base n)] [∀ n, Module (ZMod (p ^ n)) (H_base n)]
    {r_base : ∀ n, H_base (n + 1) →+ H_base n}
    (τ : ∀ n, M n ⊗[ZMod (p ^ n)] Mu n →ₗ[ZMod (p ^ n)] ModPowQuotient p (K_layer n) n)
    (normMap : ∀ n, K_layer n →+ K)
    (c_top : ∀ n k, K_layer n →+ H_top n k)
    (c_base : ∀ n, K →+ H_base n) (hc_base : ∀ n, (r_base n).comp (c_base (n + 1)) = c_base n)
    (cor : ∀ n, H_top n n →ₗ[ZMod (p ^ n)] H_base n)
    (hproj : ∀ n, (cor n).toAddMonoidHom.comp (c_top n n) = (c_base n).comp (normMap n))
    (htwist_surj : ∀ n, Function.Surjective ((modPowChernMap p (c_top n) n).comp (τ n)))
    (hcor_surj : ∀ n, Function.Surjective (cor n))
    (hinj : ∀ n, Function.Injective (modPowChernMap p c_base n)) :
    (ℤ_[p] ⊗[ℤ] K) ≃ₗ[ℤ_[p]] ProjLim H_base r_base :=
  padicChernEquiv p c_base hc_base fun n ↦
    ⟨hinj n, soule_modPowChernMap_surjective_of_surjective p n (τ n) (normMap n) (c_top n) c_base
      (cor n) (hproj n) (htwist_surj n) (hcor_surj n)⟩

end BijectivityTorsionAndTower

/-! ### 4. Concrete Two-Prime Non-Vacuity Witness -/

section TwoPrimeWitness

/-- Level-`n` target `ZMod (p ^ min 2 n)` of the two-prime torsion witness tower. -/
abbrev twoPrimeTowerObj (p : ℕ) (n : ℕ) : Type := ZMod (p ^ min 2 n)

/-- Canonical `ZMod (p ^ n)`-module structure on `ZMod (p ^ min 2 n)` via modular reduction. -/
@[instance_reducible, expose]
def twoPrimeZModModule (p n : ℕ) : Module (ZMod (p ^ n)) (twoPrimeTowerObj p n) :=
  Module.compHom (ZMod (p ^ min 2 n))
    (ZMod.castHom (pow_dvd_pow p (Nat.min_le_right 2 n)) (ZMod (p ^ min 2 n)))

attribute [local instance] twoPrimeZModModule

/-- Transition map `ZMod (p ^ min 2 (n + 1)) →+ ZMod (p ^ min 2 n)` by modular reduction. -/
@[expose]
def twoPrimeTowerMap (p : ℕ) (n : ℕ) : twoPrimeTowerObj p (n + 1) →+ twoPrimeTowerObj p n :=
  (ZMod.castHom (pow_dvd_pow p (min_le_min le_rfl n.le_succ))
    (ZMod (p ^ min 2 n))).toAddMonoidHom

@[simp]
theorem twoPrimeTowerMap_apply (p n : ℕ) (a : twoPrimeTowerObj p (n + 1)) :
    twoPrimeTowerMap p n a = (ZMod.cast a : ZMod (p ^ min 2 n)) := (rfl)

/-- Compatible Chern projection `(a, b) ↦ ZMod.cast a` on `ZMod (p ^ 2) × ZMod q`. -/
@[expose]
def twoPrimeChernMap (p q : ℕ) (n : ℕ) : ZMod (p ^ 2) × ZMod q →+ twoPrimeTowerObj p n :=
  ((ZMod.castHom (pow_dvd_pow p (Nat.min_le_left 2 n))
    (ZMod (p ^ min 2 n))).toAddMonoidHom).comp (AddMonoidHom.fst (ZMod (p ^ 2)) (ZMod q))

@[simp]
theorem twoPrimeChernMap_apply (p q n : ℕ) (x : ZMod (p ^ 2) × ZMod q) :
    twoPrimeChernMap p q n x = (ZMod.cast x.1 : ZMod (p ^ min 2 n)) := (rfl)

theorem twoPrimeChernMap_compat (p q : ℕ) (n : ℕ) :
    (twoPrimeTowerMap p n).comp (twoPrimeChernMap p q (n + 1)) = twoPrimeChernMap p q n := by
  apply AddMonoidHom.ext
  rintro ⟨a, _⟩
  simp only [AddMonoidHom.comp_apply, twoPrimeChernMap_apply, twoPrimeTowerMap_apply]
  exact zmod_cast_cast_of_dvd (pow_dvd_pow p (min_le_min le_rfl n.le_succ))
    (pow_dvd_pow p (Nat.min_le_left 2 (n + 1))) a

/-- Every level-`n` mod-`p^n` Chern map on `ZMod (p ^ 2) × ZMod q` is bijective when `p ≠ q` are
primes. -/
theorem twoPrimeModPowChernMap_bijective {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : q ≠ p) (n : ℕ) :
    Function.Bijective (modPowChernMap p (twoPrimeChernMap p q) n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, b⟩, rfl⟩ := modPowMk_surjective p (ZMod (p ^ 2) × ZMod q) n x
    rw [modPowChernMap_mk, twoPrimeChernMap_apply] at hx
    rw [modPowMk_eq_zero_iff]
    have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
    have ha_val : p ^ min 2 n ∣ a.val := by
      have hcast : (a.val : ZMod (p ^ min 2 n)) = 0 := by
        have ha_eq : (a : ZMod (p ^ 2)) = (a.val : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val a).symm
        rw [ha_eq, ZMod.cast_natCast (pow_dvd_pow p (Nat.min_le_left 2 n))] at hx
        exact hx
      exact (ZMod.natCast_eq_zero_iff a.val (p ^ min 2 n)).mp hcast
    have ha_pown : ∃ a₀ : ZMod (p ^ 2), (p ^ n) • a₀ = a := by
      by_cases h2n : 2 ≤ n
      · refine ⟨0, ?_⟩
        rw [nsmul_zero]
        rw [Nat.min_eq_left h2n] at ha_val
        have hzero : (a.val : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff a.val (p ^ 2)).mpr ha_val
        rw [ZMod.natCast_zmod_val] at hzero
        exact hzero.symm
      · rw [Nat.min_eq_right (by omega : n ≤ 2)] at ha_val
        obtain ⟨c, hc⟩ := ha_val
        refine ⟨(c : ZMod (p ^ 2)), ?_⟩
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]
    have hb_pown : ∃ b₀ : ZMod q, (p ^ n) • b₀ = b := by
      have hcop : Nat.Coprime (p ^ n) q :=
        ((Nat.coprime_primes hp.out hq.out).mpr hpq.symm).pow_left n
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (p ^ n) q).mpr hcop
      refine ⟨(↑u⁻¹ : ZMod q) * b, ?_⟩
      rw [nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    obtain ⟨a₀, ha₀⟩ := ha_pown
    obtain ⟨b₀, hb₀⟩ := hb_pown
    exact ⟨(a₀, b₀), Prod.ext ha₀ hb₀⟩
  · intro y
    have _ : NeZero (p ^ min 2 n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    refine ⟨modPowMk p (ZMod (p ^ 2) × ZMod q) n ((y.val : ZMod (p ^ 2)), 0), ?_⟩
    rw [modPowChernMap_mk, twoPrimeChernMap_apply,
      ZMod.cast_natCast (pow_dvd_pow p (Nat.min_le_left 2 n)), ZMod.natCast_zmod_val]

/-- Evaluation at level `2` identifies `ProjLim (twoPrimeTowerObj p) (twoPrimeTowerMap p)` with
`ZMod (p ^ 2)`. -/
@[expose]
def twoPrimeProjLimAddEquiv (p : ℕ) :
    ProjLim (twoPrimeTowerObj p) (twoPrimeTowerMap p) ≃+ ZMod (p ^ 2) where
  toFun x := x.1 2
  invFun a := ⟨fun n ↦ (ZMod.cast a : ZMod (p ^ min 2 n)), fun n ↦ by
    rw [twoPrimeTowerMap_apply]
    exact zmod_cast_cast_of_dvd (pow_dvd_pow p (min_le_min le_rfl n.le_succ))
      (pow_dvd_pow p (Nat.min_le_left 2 (n + 1))) a⟩
  left_inv x := ProjLim.ext fun n ↦ by
    change (ZMod.cast (x.1 2) : ZMod (p ^ min 2 n)) = x.1 n
    by_cases hn : n ≤ 2
    · interval_cases n
      · have h0 := x.2 0
        have h1 := x.2 1
        rw [twoPrimeTowerMap_apply] at h0 h1
        rw [← h0, ← h1]
        exact (zmod_cast_cast_of_dvd (pow_dvd_pow p (by decide : min 2 0 ≤ min 2 1))
          (pow_dvd_pow p (by decide : min 2 1 ≤ 2)) (x.1 2)).symm
      · have h1 := x.2 1
        rw [twoPrimeTowerMap_apply] at h1
        exact h1
      · exact ZMod.cast_id _ _
    · have h2n : 2 ≤ n := by omega
      clear hn
      induction n, h2n using Nat.le_induction with
      | base => exact ZMod.cast_id _ _
      | succ k h2k ih =>
        have hk := x.2 k
        rw [twoPrimeTowerMap_apply] at hk
        have hstep := congrArg (fun u : ZMod (p ^ min 2 k) ↦
          (ZMod.cast u : ZMod (p ^ min 2 (k + 1)))) (ih.trans hk.symm)
        have hlhs : (ZMod.cast (ZMod.cast (x.1 2) : ZMod (p ^ min 2 k)) :
            ZMod (p ^ min 2 (k + 1))) = (ZMod.cast (x.1 2) : ZMod (p ^ min 2 (k + 1))) :=
          zmod_cast_cast_of_dvd (pow_dvd_pow p (by omega : min 2 (k + 1) ≤ min 2 k))
            (pow_dvd_pow p (Nat.min_le_left 2 k)) (x.1 2)
        have hrhs : (ZMod.cast (ZMod.cast (x.1 (k + 1)) : ZMod (p ^ min 2 k)) :
            ZMod (p ^ min 2 (k + 1))) = x.1 (k + 1) := by
          rw [zmod_cast_cast_of_dvd (pow_dvd_pow p (by omega : min 2 (k + 1) ≤ min 2 k))
            (pow_dvd_pow p (by omega : min 2 k ≤ min 2 (k + 1))) (x.1 (k + 1))]
          exact ZMod.cast_id _ _
        exact hlhs.symm.trans (hstep.trans hrhs)
  right_inv a := ZMod.cast_id _ a
  map_add' _ _ := rfl

/-- Canonical `ℤ_[p]`-module structure on `ZMod (p ^ 2)` via `PadicInt.toZModPow 2`. -/
@[instance_reducible, expose]
noncomputable def padicIntZModSqModule (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p] (ZMod (p ^ 2)) :=
  Module.compHom (ZMod (p ^ 2)) (PadicInt.toZModPow 2)

attribute [local instance] padicIntZModSqModule

/-- Explicit `ℤ_[p]`-linear isomorphism
`ℤ_[p] ⊗[ℤ] (ZMod (p ^ 2) × ZMod q) ≃ₗ[ℤ_[p]] ZMod (p ^ 2)` for distinct primes `p, q`. -/
@[expose]
noncomputable def twoPrimePadicTensorEquiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : q ≠ p) :
    (ℤ_[p] ⊗[ℤ] (ZMod (p ^ 2) × ZMod q)) ≃ₗ[ℤ_[p]] ZMod (p ^ 2) :=
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have _ : AddGroup.FG (ZMod (p ^ 2) × ZMod q) :=
    Module.Finite.iff_addGroup_fg.mp Module.Finite.of_finite
  (padicChernEquiv p (twoPrimeChernMap p q) (twoPrimeChernMap_compat p q)
    (twoPrimeModPowChernMap_bijective hpq)).trans
    { twoPrimeProjLimAddEquiv p with
      map_smul' := fun z x ↦ by
        let b : ZMod (p ^ 2) := twoPrimeProjLimAddEquiv p x
        have hz : PadicInt.toZModPow 2 z = (z.appr 2 : ZMod (p ^ 2)) :=
          PadicInt.toZModPow_eq_natCast_appr z 2
        have hlhs : twoPrimeProjLimAddEquiv p (z • x) = (z.appr 2) • b := by
          change PadicInt.toZModPow 2 z • x.1 2 = (z.appr 2) • b
          rw [hz, Nat.cast_smul_eq_nsmul]
          rfl
        have hrhs : z • b = (z.appr 2) • b := by
          change PadicInt.toZModPow 2 z * b = (z.appr 2) • b
          rw [hz, nsmul_eq_mul]
        exact hlhs.trans hrhs.symm }

/-- **Two-prime non-vacuity witness**: for an odd prime `p` and a prime `q ≠ p`,
`K = ZMod (p ^ 2) × ZMod q` is finitely generated of cardinality `p ^ 2 * q`, its `p`-adic Chern
completion map onto `ProjLim (twoPrimeTowerObj p) (twoPrimeTowerMap p) ≃ ZMod (p ^ 2)` is
bijective, and both `ℤ_[p] ⊗[ℤ] K` and `K[p^∞]` have exact cardinality `p ^ 2`. -/
private theorem twoPrime_witness {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (_hp_odd : Odd p) (hpq : q ≠ p) :
    AddGroup.FG (ZMod (p ^ 2) × ZMod q) ∧
      Function.Bijective
        (padicChernMap p (twoPrimeChernMap p q) (twoPrimeChernMap_compat p q)) ∧
      Nat.card (ℤ_[p] ⊗[ℤ] (ZMod (p ^ 2) × ZMod q)) = p ^ 2 ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (p ^ 2) × ZMod q) p) = p ^ 2 ∧
      Nat.card (ZMod (p ^ 2) × ZMod q) = p ^ 2 * q := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ : NeZero q := ⟨hq.out.ne_zero⟩
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have hfg : AddGroup.FG (ZMod (p ^ 2) × ZMod q) :=
    Module.Finite.iff_addGroup_fg.mp Module.Finite.of_finite
  have _ : Finite (ProjLim (twoPrimeTowerObj p) (twoPrimeTowerMap p)) :=
    Finite.of_equiv (ZMod (p ^ 2)) (twoPrimeProjLimAddEquiv p).symm.toEquiv
  have hcard_lim : Nat.card (ProjLim (twoPrimeTowerObj p) (twoPrimeTowerMap p)) = p ^ 2 := by
    rw [Nat.card_congr (twoPrimeProjLimAddEquiv p).toEquiv, Nat.card_zmod]
  obtain ⟨_, hcard_tens, _, _, hcard_prim⟩ :=
    finite_and_natCard_and_torsion_of_bijective p (twoPrimeChernMap p q)
      (twoPrimeChernMap_compat p q) (twoPrimeModPowChernMap_bijective hpq)
  refine ⟨hfg, padicChernMap_bijective_of_fg p (twoPrimeChernMap p q)
    (twoPrimeChernMap_compat p q) (twoPrimeModPowChernMap_bijective hpq),
    hcard_tens.trans hcard_lim, hcard_prim.trans hcard_lim, ?_⟩
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

/-- Concrete specialization of `twoPrime_witness` to `(p, q) = (3, 5)`. -/
private theorem twoPrime_three_five_witness :
    AddGroup.FG (ZMod (3 ^ 2) × ZMod 5) ∧
      Nat.card (ℤ_[3] ⊗[ℤ] (ZMod (3 ^ 2) × ZMod 5)) = 9 ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (3 ^ 2) × ZMod 5) 3) = 9 ∧
      Nat.card (ZMod (3 ^ 2) × ZMod 5) = 45 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hfg, _, hct, hcp, hck⟩ :=
    twoPrime_witness (p := 3) (q := 5) ⟨1, by decide⟩ (by decide)
  have h9 : 3 ^ 2 = 9 := by norm_num
  have h45 : 3 ^ 2 * 5 = 45 := by norm_num
  exact ⟨hfg, hct.trans h9, hcp.trans h9, hck.trans h45⟩

end TwoPrimeWitness

end PaperLib.NumberTheory.Iwasawa.EtaleChernIsomorphism
