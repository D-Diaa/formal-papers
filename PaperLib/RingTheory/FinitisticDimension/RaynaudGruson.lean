module

public import PaperLib.RingTheory.FinitisticDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Basic

import PaperLib.RingTheory.FinitisticDimension.BassProjective
import PaperLib.RingTheory.FinitisticDimension.NilpotentLift
import PaperLib.RingTheory.FinitisticDimension.Noetherian
import PaperLib.RingTheory.FinitisticDimension.RaynaudGrusonDevissage
import PaperLib.RingTheory.MatlisDuality.InjectiveStructure
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.LocalizedModule.Basic

/-!
# The Raynaud–Gruson Big Finitistic Projective Dimension Theorem for Noetherian Rings

This module establishes the Raynaud–Gruson / Gruson–Raynaud upper bound
`Ring.finitisticProjectiveDimension.{v} T ≤ ringKrullDim T` and, combined with Bass's lower bound
from `PaperLib.RingTheory.FinitisticDimension.BassProjective`, the full equality
`Ring.finitisticProjectiveDimension.{v} T = ringKrullDim T` for commutative Noetherian rings.

The proof combines:
1. **Artinian flat ⇒ projective**: over a commutative Artinian ring `A`, `Ring.jacobson A` is
   nilpotent and `A ⧸ Ring.jacobson A` is semisimple (`IsSemiprimaryRing`), so every flat
   `A`-module is projective by `Module.projective_of_flat_of_projective_quotient_of_isNilpotent`.
2. **Auslander–Buchsbaum / Chouinard–Foxby local flat-dimension bound**
   (`PaperLib.RingTheory.FinitisticDimension.Noetherian`), certifying `fd_T M ≤ ringKrullDim T`
   and hence flatness of the `d`-th syzygy `K` and of the localized `(d + 1)`-st quotient `C_p` at
   non-maximal primes `p`.
3. **Noetherian countable Eklof dévissage and the Mittag–Leffler projectivity criterion**
   (`PaperLib.RingTheory.FinitisticDimension.RaynaudGrusonDevissage`, Stacks Project Tags 059E
   and 059K), reducing `pd_T M ≤ d + 1 → pd_T M ≤ d` to injectivity of
   `Module.tensorPiMap K Q : K ⊗[T] (∀ m : ℕ, Q m) →ₗ[T] (∀ m : ℕ, K ⊗[T] Q m)` for
   the `d`-th syzygy `K` of a countably generated free resolution of length `d + 1`.
4. **Injective Artinian-torsion quotient and Matlis decomposition**: embedding `∏ m, Q m` into a
   product `X = ∀ m, E m` of injectives, the zero-dimensional torsion submodule `Γ ≤ X` is
   injective by Baer's criterion and Artin–Rees; `X ⧸ Γ` is injective and decomposes via
   Matlis's structure theorem (`PaperLib.RingTheory.MatlisDuality.InjectiveStructure`) into prime
   envelopes `E(T ⧸ p)` over non-maximal primes `p`, on which `ι : K ↪ F` stays injective after
   tensoring by flatness of `C_p`. Any remaining kernel class drops into `Γ` and is annihilated by
   a single zero-dimensional ideal `J`, where `T ⧸ J` is Artinian and `K ⊗[T] (T ⧸ J)` is
   projective.

## Main declarations

* `Ring.finitisticProjectiveDimension_le_ringKrullDim`: Raynaud–Gruson upper bound
  `Ring.finitisticProjectiveDimension.{v} T ≤ ringKrullDim T` for `v`-small commutative Noetherian
  rings `T`.
* `Ring.finitisticProjectiveDimension_eq_ringKrullDim`: Bass–Raynaud–Gruson equality
  `Ring.finitisticProjectiveDimension.{v} T = ringKrullDim T` for `v`-small commutative Noetherian
  rings `T`.
* `Ring.finitisticProjectiveDimension_rat_eq_zero`,
  `Ring.finitisticProjectiveDimension_zmod_four_eq_zero`,
  `Ring.finitisticProjectiveDimension_int_eq_one`: concrete non-vacuity witnesses.

## Source correspondence

* Laurent Gruson and Michel Raynaud, *Critères de platitude et de projectivité*, Invent. Math. 13
  (1971), Seconde partie, Corollaire 3.2.7.
-/

@[expose] public section

universe u v

open CategoryTheory TensorProduct LinearMap Submodule
open scoped DirectSum

/-! ### 1. Artinian flat modules are projective & local flat-dimension bound -/

section ArtinianAndFlatBound

/-- Over any commutative Artinian ring `A`, every flat `A`-module `P : Type v` is projective. -/
private lemma projective_of_flat_of_isArtinianRing {A : Type u} [CommRing A] [IsArtinianRing A]
    {P : Type v} [AddCommGroup P] [Module A P] [Module.Flat A P] :
    Module.Projective A P := by
  have hnil : IsNilpotent (Ring.jacobson A) := IsArtinianRing.isNilpotent_jacobson A
  have _ : Module.Projective (A ⧸ Ring.jacobson A)
      (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) :=
    Module.projective_of_isSemisimpleRing (A ⧸ Ring.jacobson A) _
  exact Module.projective_of_flat_of_projective_quotient_of_isNilpotent hnil

/-- Over a commutative Noetherian ring `R : Type v` of Krull dimension at most `k : ℕ`, every
`R`-module `N : Type v` of finite flat dimension has `Module.HasFlatDimensionLE R N k`. -/
private lemma hasFlatDimensionLE_of_ringKrullDim_le {R : Type v} [CommRing R] [IsNoetherianRing R]
    {k : ℕ} (hdim : ringKrullDim R ≤ (k : WithBot ℕ∞))
    {N : Type v} [AddCommGroup N] [Module R N] {m : ℕ}
    (hN : Module.HasFlatDimensionLE R N m) :
    Module.HasFlatDimensionLE R N k := by
  rw [← Module.flatDimension_le_iff]
  have hfin : Module.flatDimension R N ≠ ⊤ :=
    Module.flatDimension_ne_top_iff.mpr ⟨m, hN⟩
  refine (Module.flatDimension_le_iSup_depth_localization N hfin).trans ?_
  refine iSup_le fun p ↦ ?_
  have hp_depth :
      (IsLocalRing.depth
        (ModuleCat.of (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)) :
          WithBot ℕ∞) ≤
        ringKrullDim (Localization.AtPrime p.asIdeal) := by
    rw [← Module.supportDim_self_eq_ringKrullDim]
    exact IsLocalRing.depth_le_supportDim
  have hp_ht : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
      (Localization.AtPrime p.asIdeal)]
    exact p.asIdeal.height_le_ringKrullDim_of_isPrime
  exact hp_depth.trans (hp_ht.trans hdim)

end ArtinianAndFlatBound

/-! ### 2. Kernel functor `H(W) = ker (ι.rTensor W)` and exactness lemmas -/

section KernelFunctor

variable {T : Type v} [CommRing T]

/-- Naturality of `lTensor` against `rTensor` on elements. -/
private lemma lTensor_rTensor_apply {K F W₁ W₂ : Type v}
    [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    [AddCommGroup W₁] [Module T W₁] [AddCommGroup W₂] [Module T W₂]
    (ι : K →ₗ[T] F) (α : W₁ →ₗ[T] W₂) (z : K ⊗[T] W₁) :
    (ι.rTensor W₂) ((α.lTensor K) z) = (α.lTensor F) ((ι.rTensor W₁) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul k w => rfl
  | add x y hx hy => simp [map_add, hx, hy]

/-- Natural map `ker (ι.rTensor W₁) →ₗ[T] ker (ι.rTensor W₂)` induced by
`α : W₁ →ₗ[T] W₂`. -/
private noncomputable def kerRTensorMap {K F W₁ W₂ : Type v}
    [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    [AddCommGroup W₁] [Module T W₁] [AddCommGroup W₂] [Module T W₂]
    (ι : K →ₗ[T] F) (α : W₁ →ₗ[T] W₂) :
    LinearMap.ker (ι.rTensor W₁) →ₗ[T] LinearMap.ker (ι.rTensor W₂) :=
  (α.lTensor K).restrict
    (p := LinearMap.ker (ι.rTensor W₁)) (q := LinearMap.ker (ι.rTensor W₂)) fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [lTensor_rTensor_apply, hz, map_zero]

/-- If `0 → W₁ →^α W₂ →^β W₃ → 0` is exact, `F` is flat, and
`ker (ι.rTensor W₃) = ⊥`, then `kerRTensorMap ι α` is surjective. -/
private lemma surjective_kerRTensorMap_of_exact_of_ker_eq_bot {K F W₁ W₂ W₃ : Type v}
    [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    [AddCommGroup W₁] [Module T W₁] [AddCommGroup W₂] [Module T W₂]
    [AddCommGroup W₃] [Module T W₃]
    [Module.Flat T F] (ι : K →ₗ[T] F)
    {α : W₁ →ₗ[T] W₂} {β : W₂ →ₗ[T] W₃}
    (hα : Function.Injective α) (hex : Function.Exact α β) (hβ : Function.Surjective β)
    (hW₃ : LinearMap.ker (ι.rTensor W₃) = ⊥) :
    Function.Surjective (kerRTensorMap ι α) := by
  rintro ⟨z₂, hz₂⟩
  have hz₂' : (ι.rTensor W₂) z₂ = 0 := LinearMap.mem_ker.mp hz₂
  have hβz₂_ker : (β.lTensor K) z₂ ∈ LinearMap.ker (ι.rTensor W₃) := by
    rw [LinearMap.mem_ker, lTensor_rTensor_apply, hz₂', map_zero]
  rw [hW₃, Submodule.mem_bot] at hβz₂_ker
  obtain ⟨z₁, hz₁⟩ := (_root_.lTensor_exact K hex hβ z₂).mp hβz₂_ker
  have hz₁_ker : z₁ ∈ LinearMap.ker (ι.rTensor W₁) := by
    rw [LinearMap.mem_ker]
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := F) α hα
    rw [← lTensor_rTensor_apply, hz₁, hz₂', map_zero]
  exact ⟨⟨z₁, hz₁_ker⟩, Subtype.ext hz₁⟩

/-- Commutation of `ι.rTensor` with `TensorProduct.directSumRight`: if
`ker (ι.rTensor (W i)) = ⊥` for every `i`, then `ker (ι.rTensor (⨁ i, W i)) = ⊥`. -/
private lemma ker_rTensor_directSum_eq_bot {K F : Type v}
    [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    (ι : K →ₗ[T] F) {κ : Type v} (W : κ → Type v)
    [∀ i, AddCommGroup (W i)] [∀ i, Module T (W i)]
    (hW : ∀ i, LinearMap.ker (ι.rTensor (W i)) = ⊥) :
    LinearMap.ker (ι.rTensor (⨁ i, W i)) = ⊥ := by
  classical
  rw [LinearMap.ker_eq_bot]
  intro x y hxy
  have hcomp := congrArg (TensorProduct.directSumRight T T F W) hxy
  have hL : TensorProduct.directSumRight T T F W ((ι.rTensor (⨁ i, W i)) x) =
      DirectSum.lmap (fun i ↦ ι.rTensor (W i)) (TensorProduct.directSumRight T T K W x) :=
    LinearMap.congr_fun (TensorProduct.directSumRight_comp_rTensor T (M₁ := W) ι) x
  have hR : TensorProduct.directSumRight T T F W ((ι.rTensor (⨁ i, W i)) y) =
      DirectSum.lmap (fun i ↦ ι.rTensor (W i)) (TensorProduct.directSumRight T T K W y) :=
    LinearMap.congr_fun (TensorProduct.directSumRight_comp_rTensor T (M₁ := W) ι) y
  rw [hL, hR] at hcomp
  have hinj : Function.Injective (DirectSum.lmap (fun i ↦ ι.rTensor (W i))) :=
    (DirectSum.lmap_injective _).mpr fun i ↦ LinearMap.ker_eq_bot.mp (hW i)
  exact (TensorProduct.directSumRight T T K W).injective (hinj hcomp)

end KernelFunctor

/-! ### 3. Zero-dimensional ideals and Artinian-torsion submodule of an injective module -/

section ArtinianTorsion

variable {T : Type v} [CommRing T]

/-- An ideal `J` of `T` is zero-dimensional if every prime ideal containing `J` is maximal
(equivalently, `T ⧸ J` has Krull dimension `≤ 0`). -/
private def IsZeroDimIdeal (J : Ideal T) : Prop :=
  ∀ p : Ideal T, p.IsPrime → J ≤ p → p.IsMaximal

private lemma isZeroDimIdeal_top : IsZeroDimIdeal (⊤ : Ideal T) :=
  fun _ hp htop ↦ absurd (top_le_iff.mp htop) hp.ne_top

private lemma isZeroDimIdeal_mul {J₁ J₂ : Ideal T}
    (h₁ : IsZeroDimIdeal J₁) (h₂ : IsZeroDimIdeal J₂) :
    IsZeroDimIdeal (J₁ * J₂) := fun p hp hmul ↦ by
  rcases hp.mul_le.mp hmul with h | h
  · exact h₁ p hp h
  · exact h₂ p hp h

private lemma isZeroDimIdeal_pow {J : Ideal T} (hJ : IsZeroDimIdeal J) {k : ℕ} (hk : k ≠ 0) :
    IsZeroDimIdeal (J ^ k) := fun p hp hpow ↦
  hJ p hp ((Ideal.IsPrime.pow_le_iff hk).mp hpow)

private lemma isZeroDimIdeal_finset_prod {ι : Type*} (s : Finset ι) (J : ι → Ideal T)
    (hJ : ∀ i ∈ s, IsZeroDimIdeal (J i)) :
    IsZeroDimIdeal (∏ i ∈ s, J i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact isZeroDimIdeal_top
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact isZeroDimIdeal_mul (hJ a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi))

private lemma krullDimLE_zero_quotient_of_isZeroDimIdeal {J : Ideal T} (hJ : IsZeroDimIdeal J) :
    Ring.KrullDimLE 0 (T ⧸ J) := by
  rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro p hp
  exact hJ p hp.1.1 hp.1.2

/-- The submodule of elements of `X` annihilated by some zero-dimensional ideal `J` of `T`. -/
private def artinianTorsionSubmodule (X : Type v)
    [AddCommGroup X] [Module T X] : Submodule T X where
  carrier := {x : X | ∃ J : Ideal T, IsZeroDimIdeal J ∧ ∀ a ∈ J, a • x = 0}
  zero_mem' := ⟨⊤, isZeroDimIdeal_top, fun _ _ ↦ smul_zero _⟩
  add_mem' := by
    rintro x y ⟨J₁, hJ₁, hx⟩ ⟨J₂, hJ₂, hy⟩
    refine ⟨J₁ * J₂, isZeroDimIdeal_mul hJ₁ hJ₂, fun a ha ↦ ?_⟩
    refine Submodule.mul_induction_on ha (fun r hr s hs ↦ ?_) (fun u v hu hv ↦ ?_)
    · have h1 : (r * s) • x = 0 := by
        rw [mul_comm r s, mul_smul, hx r hr, smul_zero]
      have h2 : (r * s) • y = 0 := by
        rw [mul_smul, hy s hs, smul_zero]
      rw [smul_add, h1, h2, add_zero]
    · rw [add_smul, hu, hv, zero_add]
  smul_mem' := by
    rintro r x ⟨J, hJ, hx⟩
    exact ⟨J, hJ, fun a ha ↦ by rw [smul_comm, hx a ha, smul_zero]⟩

/-- Over a commutative Noetherian ring `T`, if `X` is an injective `T`-module, then its
zero-dimensional torsion submodule `Γ = artinianTorsionSubmodule (T := T) X` is also injective. -/
private lemma injective_artinianTorsionSubmodule [IsNoetherianRing T] (X : Type v)
    [AddCommGroup X] [Module T X] [Module.Injective T X] :
    Module.Injective T (artinianTorsionSubmodule (T := T) X) := by
  let Γ := artinianTorsionSubmodule (T := T) X
  refine Module.Baer.injective fun L g ↦ ?_
  let g' : L →ₗ[T] X := Γ.subtype ∘ₗ g
  obtain ⟨s, hs⟩ := Submodule.fg_def.mp ((IsNoetherian.noetherian (⊤ : Submodule T L)).map g')
  have hs' : ∀ x : X, x ∈ s →
      ∃ J : Ideal T, IsZeroDimIdeal J ∧ ∀ a ∈ J, a • x = 0 := by
    intro x hx
    have hx_range : x ∈ Submodule.map g' ⊤ := hs.2 ▸ Submodule.subset_span hx
    obtain ⟨y, _, rfl⟩ := hx_range
    exact (g y).2
  classical
  let fJ : X → Ideal T := fun x ↦
    if hx : x ∈ s then (hs' x hx).choose else ⊤
  have hfJ_dim : ∀ x ∈ s, IsZeroDimIdeal (fJ x) := fun x hx ↦ by
    simp only [fJ, hx, ↓reduceDIte]
    exact (hs' x hx).choose_spec.1
  have hfJ_ann : ∀ x ∈ s, ∀ a ∈ fJ x, a • x = 0 := fun x hx ↦ by
    simp only [fJ, hx, ↓reduceDIte]
    exact (hs' x hx).choose_spec.2
  let J₀ : Ideal T := ∏ x ∈ hs.1.toFinset, fJ x
  have hJ₀_dim : IsZeroDimIdeal J₀ :=
    isZeroDimIdeal_finset_prod hs.1.toFinset fJ fun x hx ↦ hfJ_dim x (hs.1.mem_toFinset.mp hx)
  have hJ₀_ann : ∀ y : L, ∀ a ∈ J₀, a • g' y = 0 := by
    have hmem_s : ∀ w ∈ Submodule.span T (s : Set X), ∀ a ∈ J₀, a • w = 0 := by
      intro w hw
      refine Submodule.span_induction (fun z hz a ha ↦ ?_)
        (fun a _ ↦ smul_zero a)
        (fun u v _ _ hu hv a ha ↦ by rw [smul_add, hu a ha, hv a ha, add_zero])
        (fun r u _ hu a ha ↦ by rw [smul_comm, hu a ha, smul_zero]) hw
      have hle : J₀ ≤ fJ z := by
        have hmem_fin : z ∈ hs.1.toFinset := hs.1.mem_toFinset.mpr hz
        dsimp only [J₀]
        rw [← Finset.mul_prod_erase hs.1.toFinset fJ hmem_fin]
        exact Ideal.mul_le_left (I := fJ z) (J := ∏ x ∈ hs.1.toFinset.erase z, fJ x)
      exact hfJ_ann z hz a (hle ha)
    intro y a ha
    have hy_mem : g' y ∈ Submodule.span T (s : Set X) := by
      rw [hs.2]
      exact ⟨y, trivial, rfl⟩
    exact hmem_s (g' y) hy_mem a ha
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul J₀ (L : Submodule T T)
  have hvanish : ∀ y : L, (y : T) ∈ J₀ ^ (k + 1) → g' y = 0 := by
    intro y hy
    have hmem : (y : T) ∈ J₀ • (L : Submodule T T) := by
      have h := hk (k + 1) (Nat.le_add_right k 1)
      rw [show k + 1 - k = 1 by omega, pow_one] at h
      have hy' : (y : T) ∈ J₀ ^ (k + 1) • (⊤ : Submodule T T) ⊓ L := by
        refine ⟨?_, y.2⟩
        rwa [Ideal.smul_eq_mul, Ideal.mul_top]
      rw [h] at hy'
      exact Submodule.smul_mono le_rfl inf_le_right hy'
    have key : ∀ z ∈ J₀ • (L : Submodule T T), ∀ hz : z ∈ L, g' ⟨z, hz⟩ = 0 := by
      intro z hz
      induction hz using Submodule.smul_induction_on' with
      | smul a ha w hw =>
        intro _
        have hsmul : g' ⟨a • w, L.smul_mem a hw⟩ = a • g' ⟨w, hw⟩ := by
          rw [← map_smul]; rfl
        rw [hsmul]
        exact hJ₀_ann ⟨w, hw⟩ a ha
      | add z₁ hz₁ z₂ hz₂ ih₁ ih₂ =>
        intro hz
        have hz₁' : z₁ ∈ L := Submodule.smul_le_right hz₁
        have hz₂' : z₂ ∈ L := Submodule.smul_le_right hz₂
        have hadd : g' ⟨z₁ + z₂, hz⟩ = g' ⟨z₁, hz₁'⟩ + g' ⟨z₂, hz₂'⟩ := by
          rw [← map_add]; rfl
        rw [hadd, ih₁ hz₁', ih₂ hz₂', add_zero]
    exact key y hmem y.2
  let φ : T →ₗ.[T] X := ⟨L, g'⟩
  let ψ : T →ₗ.[T] X := ⟨J₀ ^ (k + 1), 0⟩
  have H : ∀ (x : φ.domain) (y : ψ.domain), (x : T) = y → φ x = ψ y := fun x y hxy ↦
    (hvanish x (hxy ▸ y.2)).trans (LinearMap.zero_apply _).symm
  obtain ⟨h, hh⟩ := Module.Baer.of_injective (R := T) (Q := X) inferInstance
    (L ⊔ J₀ ^ (k + 1)) (φ.sup ψ H).toFun
  have hh₀ : ∀ a ∈ J₀ ^ (k + 1), h a = 0 := fun a ha ↦ by
    rw [hh a (Submodule.mem_sup_right ha)]
    exact (LinearPMap.sup_apply H 0 ⟨a, ha⟩ _ (zero_add a)).trans (by simp [φ, ψ])
  have h1_mem : h 1 ∈ Γ := by
    refine ⟨J₀ ^ (k + 1), isZeroDimIdeal_pow hJ₀_dim (Nat.succ_ne_zero k), fun a ha ↦ ?_⟩
    rw [← map_smul, smul_eq_mul, mul_one]
    exact hh₀ a ha
  refine ⟨LinearMap.toSpanSingleton T Γ ⟨h 1, h1_mem⟩, fun x hx ↦ Subtype.ext ?_⟩
  simp only [LinearMap.toSpanSingleton_apply, Submodule.coe_smul, ← map_smul, smul_eq_mul,
    mul_one]
  rw [hh x (Submodule.mem_sup_left hx)]
  exact (LinearPMap.sup_apply H ⟨x, hx⟩ 0 _ (add_zero x)).trans (by simp [φ, ψ, g'])

/-- If `X` is injective over a commutative Noetherian ring `T`, then
`X ⧸ artinianTorsionSubmodule (T := T) X` is also injective. -/
private lemma injective_quotient_artinianTorsionSubmodule [IsNoetherianRing T] (X : Type v)
    [AddCommGroup X] [Module T X] [Module.Injective T X] :
    Module.Injective T (X ⧸ artinianTorsionSubmodule (T := T) X) := by
  let Γ := artinianTorsionSubmodule (T := T) X
  have hΓ_inj : Module.Injective T Γ := injective_artinianTorsionSubmodule X
  obtain ⟨r, hr⟩ := hΓ_inj.out Γ.subtype Γ.injective_subtype LinearMap.id
  let i : (X ⧸ Γ) →ₗ[T] X :=
    Γ.liftQ (LinearMap.id - Γ.subtype ∘ₗ r) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      change x - Γ.subtype (r (Γ.subtype ⟨x, hx⟩)) = 0
      rw [hr ⟨x, hx⟩]
      simp
  have hri : Γ.mkQ.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Γ.mkQ_surjective y
    change Γ.mkQ (x - Γ.subtype (r x)) = Γ.mkQ x
    rw [map_sub]
    have hzero : Γ.mkQ (Γ.subtype (r x)) = 0 :=
      (Submodule.Quotient.mk_eq_zero Γ).mpr (r x).2
    rw [hzero, sub_zero]
  exact Module.Injective.of_leftInverse inferInstance i Γ.mkQ (LinearMap.congr_fun hri)

private lemma eq_zero_of_isZeroDimIdeal_smul_mem_quotient [IsNoetherianRing T]
    (X : Type v) [AddCommGroup X] [Module T X]
    {y : X ⧸ artinianTorsionSubmodule (T := T) X} {J : Ideal T} (hJ : IsZeroDimIdeal J)
    (hy : ∀ a ∈ J, a • y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := (artinianTorsionSubmodule (T := T) X).mkQ_surjective y
  have hx : ∀ a ∈ J, a • x ∈ artinianTorsionSubmodule (T := T) X := fun a ha ↦
    (Submodule.Quotient.mk_eq_zero _).mp (by simpa using hy a ha)
  obtain ⟨s, hs⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian J)
  classical
  have hs' : ∀ a : T, a ∈ s →
      ∃ Jₐ : Ideal T, IsZeroDimIdeal Jₐ ∧ ∀ b ∈ Jₐ, b • (a • x) = 0 :=
    fun a ha ↦ hx a (hs.2 ▸ Submodule.subset_span ha)
  let fJ : T → Ideal T := fun a ↦
    if ha : a ∈ s then (hs' a ha).choose else ⊤
  have hfJ_dim : ∀ a ∈ s, IsZeroDimIdeal (fJ a) := fun a ha ↦ by
    simp only [fJ, ha, ↓reduceDIte]
    exact (hs' a ha).choose_spec.1
  have hfJ_ann : ∀ a ∈ s, ∀ b ∈ fJ a, b • (a • x) = 0 := fun a ha ↦ by
    simp only [fJ, ha, ↓reduceDIte]
    exact (hs' a ha).choose_spec.2
  let J₁ : Ideal T := ∏ a ∈ hs.1.toFinset, fJ a
  have hJ₁_dim : IsZeroDimIdeal J₁ :=
    isZeroDimIdeal_finset_prod hs.1.toFinset fJ fun a ha ↦ hfJ_dim a (hs.1.mem_toFinset.mp ha)
  have hx_mem : x ∈ artinianTorsionSubmodule (T := T) X := by
    refine ⟨J₁ * J, isZeroDimIdeal_mul hJ₁_dim hJ, fun c hc ↦ ?_⟩
    refine Submodule.mul_induction_on hc (fun b hb a ha ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hmem_J : a ∈ Submodule.span T (s : Set T) := hs.2 ▸ ha
      have hkey : ∀ d ∈ Submodule.span T (s : Set T), b • (d • x) = 0 := fun d hd ↦ by
        refine Submodule.span_induction (fun z hz ↦ ?_)
          (by rw [zero_smul, smul_zero])
          (fun u v _ _ hu hv ↦ by rw [add_smul, smul_add, hu, hv, add_zero])
          (fun r u _ hu ↦ by rw [smul_eq_mul, mul_smul, smul_comm b r, hu, smul_zero]) hd
        have hle : J₁ ≤ fJ z := by
          have hmem_fin : z ∈ hs.1.toFinset := hs.1.mem_toFinset.mpr hz
          dsimp only [J₁]
          rw [← Finset.mul_prod_erase hs.1.toFinset fJ hmem_fin]
          exact Ideal.mul_le_left (I := fJ z) (J := ∏ a ∈ hs.1.toFinset.erase z, fJ a)
        exact hfJ_ann z hz b (hle hb)
      rw [mul_smul]
      exact hkey a hmem_J
    · rw [add_smul, hu, hv, add_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx_mem

end ArtinianTorsion

/-! ### 4. Localization & Artinian quotient bridges for `ker (ι.rTensor -)` -/

section Bridges

variable {T : Type v} [CommRing T]

/-- For any `T`-algebra `S` and `S`-module `W`, `(S ⊗[T] M) ⊗[S] W ≃ₗ[T] M ⊗[T] W`. -/
private noncomputable def tensorBaseChangeEquiv (S : Type v) [CommRing S] [Algebra T S]
    (M W : Type v) [AddCommGroup M] [Module T M]
    [AddCommGroup W] [Module T W] [Module S W] [IsScalarTower T S W] :
    ((S ⊗[T] M) ⊗[S] W) ≃ₗ[T] (M ⊗[T] W) :=
  let e1 : ((S ⊗[T] M) ⊗[S] W) ≃ₗ[S] (W ⊗[S] (S ⊗[T] M)) :=
    TensorProduct.comm S (S ⊗[T] M) W
  let e2 : (W ⊗[S] (S ⊗[T] M)) ≃ₗ[S] (W ⊗[T] M) :=
    AlgebraTensorModule.cancelBaseChange T S S W M
  let e3 : (W ⊗[T] M) ≃ₗ[T] (M ⊗[T] W) := TensorProduct.comm T W M
  (e1.restrictScalars T).trans ((e2.restrictScalars T).trans e3)

private lemma tensorBaseChangeEquiv_natural (S : Type v) [CommRing S] [Algebra T S]
    {K F : Type v} [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    (ι : K →ₗ[T] F) (W : Type v)
    [AddCommGroup W] [Module T W] [Module S W] [IsScalarTower T S W]
    (z : (S ⊗[T] K) ⊗[S] W) :
    (ι.rTensor W) (tensorBaseChangeEquiv S K W z) =
      tensorBaseChangeEquiv S F W (((LinearMap.baseChange S ι).rTensor W) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul sk w =>
    induction sk using TensorProduct.inductionOn with
    | tmul s k =>
      change ι.rTensor W (k ⊗ₜ[T] (s • w)) = ι k ⊗ₜ[T] (s • w)
      rfl
    | add x y hx hy =>
      simp only [add_tmul, map_add] at hx hy ⊢
      rw [hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `K ↪ F` has quotient `C := F ⧸ range ι` and `S` is a flat `T`-algebra such that
`S ⊗[T] C` is flat over `S`, then `ι.rTensor W` is injective for every `S`-module `W`. -/
private lemma ker_rTensor_eq_bot_of_flat_baseChange (S : Type v) [CommRing S] [Algebra T S]
    [Module.Flat T S]
    {K F : Type v} [AddCommGroup K] [Module T K] [AddCommGroup F] [Module T F]
    (ι : K →ₗ[T] F) (hι : Function.Injective ι)
    [Module.Flat S (S ⊗[T] (F ⧸ LinearMap.range ι))]
    (W : Type v) [AddCommGroup W] [Module T W] [Module S W] [IsScalarTower T S W] :
    LinearMap.ker (ι.rTensor W) = ⊥ := by
  rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  intro z hz
  let C := F ⧸ LinearMap.range ι
  let π : F →ₗ[T] C := (LinearMap.range ι).mkQ
  have hπ : Function.Surjective π := (LinearMap.range ι).mkQ_surjective
  have hex : Function.Exact ι π := fun x ↦ by
    change π x = 0 ↔ x ∈ LinearMap.range ι
    exact Submodule.Quotient.mk_eq_zero (LinearMap.range ι)
  let ιS : (S ⊗[T] K) →ₗ[S] (S ⊗[T] F) := ι.baseChange S
  let πS : (S ⊗[T] F) →ₗ[S] (S ⊗[T] C) := π.baseChange S
  have hιS : Function.Injective ιS :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hι
  have hπS : Function.Surjective πS := LinearMap.lTensor_surjective S hπ
  have hexS : Function.Exact ιS πS := fun y ↦ _root_.lTensor_exact S hex hπ y
  have hinj_l : Function.Injective (ιS.lTensor W) :=
    LinearMap.lTensor_injective_of_exact_of_flat πS hπS ιS hιS hexS W
  have hinj_r : Function.Injective (ιS.rTensor W) := by
    have hcomm_lr (x : (S ⊗[T] K) ⊗[S] W) :
        (ιS.lTensor W) ((TensorProduct.comm S (S ⊗[T] K) W) x) =
          (TensorProduct.comm S (S ⊗[T] F) W) ((ιS.rTensor W) x) := by
      induction x using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    intro a b hab
    apply (TensorProduct.comm S (S ⊗[T] K) W).injective
    apply hinj_l
    rw [hcomm_lr a, hcomm_lr b, hab]
  let w := (tensorBaseChangeEquiv S K W).symm z
  have hw0 : (ιS.rTensor W) w = 0 := by
    apply (tensorBaseChangeEquiv S F W).injective
    rw [← tensorBaseChangeEquiv_natural S ι W w, LinearEquiv.apply_symm_apply, hz, map_zero]
  have hwz : w = 0 := (injective_iff_map_eq_zero _).mp hinj_r w hw0
  rw [← (tensorBaseChangeEquiv S K W).apply_symm_apply z]
  change tensorBaseChangeEquiv S K W w = 0
  rw [hwz, map_zero]

/-- If `K ⊗[T] (T ⧸ J)` is projective over `T ⧸ J`, then `Module.tensorPiMap K Q` is injective
for any sequence `Q` of `(T ⧸ J)`-modules. -/
private lemma tensorPiMap_injective_of_projective_quotient {J : Ideal T}
    (K : Type v) [AddCommGroup K] [Module T K]
    [Module.Projective (T ⧸ J) ((T ⧸ J) ⊗[T] K)]
    (Q : ℕ → Type v) [∀ m, AddCommGroup (Q m)] [∀ m, Module T (Q m)]
    [∀ m, Module (T ⧸ J) (Q m)] [∀ m, IsScalarTower T (T ⧸ J) (Q m)] :
    Function.Injective (Module.tensorPiMap (R := T) K Q) := by
  let A := T ⧸ J
  let P := A ⊗[T] K
  let eL : (P ⊗[A] (∀ m, Q m)) ≃ₗ[T] (K ⊗[T] (∀ m, Q m)) :=
    tensorBaseChangeEquiv A K (∀ m, Q m)
  let eR (m : ℕ) : (P ⊗[A] Q m) ≃ₗ[T] (K ⊗[T] Q m) :=
    tensorBaseChangeEquiv A K (Q m)
  have hP_inj : Function.Injective (Module.tensorPiMap (R := A) P Q) := by
    let π : (P →₀ A) →ₗ[A] P := Finsupp.linearCombination A _root_.id
    have hπ : Function.Surjective π :=
      Finsupp.linearCombination_surjective A Function.surjective_id
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
    intro x y hxy
    have hsx : s.rTensor (∀ m, Q m) x = s.rTensor (∀ m, Q m) y := by
      apply Module.tensorPiMap_injective_of_finsupp (R := A) Q
      ext m
      rw [Module.tensorPiMap_rTensor, Module.tensorPiMap_rTensor, hxy]
    have hcomp := congrArg (π.rTensor (∀ m, Q m)) hsx
    simpa [← LinearMap.rTensor_comp_apply, hs] using hcomp
  have hcomp : ∀ (w : P ⊗[A] (∀ m, Q m)) (m : ℕ),
      eR m (Module.tensorPiMap (R := A) P Q w m) =
        Module.tensorPiMap (R := T) K Q (eL w) m := fun w m ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul ak q =>
      induction ak using TensorProduct.inductionOn with
      | tmul a k => rfl
      | add x y hx hy =>
        simp only [add_tmul, map_add, Module.tensorPiMap_tmul, Pi.add_apply] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  intro z₁ z₂ hz
  apply eL.symm.injective
  apply hP_inj
  ext m
  apply (eR m).injective
  rw [hcomp, hcomp, eL.apply_symm_apply, eL.apply_symm_apply, hz]

end Bridges

/-! ### 5. Inductive step & Main Theorems (`FPD(T) ≤ ringKrullDim T` and equality) -/

section MainProof

/-- Given `T : Type v` Noetherian with `ringKrullDim T ≤ d` (`d : ℕ`), every `T`-module
`M : Type v` with `HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1)` has
`HasProjectiveDimensionLE (ModuleCat.of T M) d`. -/
private lemma hasProjectiveDimensionLE_of_succ_of_ringKrullDim_le (d : ℕ)
    {T : Type v} [CommRing T] [IsNoetherianRing T]
    (hdim : ringKrullDim T ≤ (d : WithBot ℕ∞)) :
    ∀ (M : Type v) [AddCommGroup M] [Module T M],
      HasProjectiveDimensionLE (ModuleCat.of T M) (d + 1) →
      HasProjectiveDimensionLE (ModuleCat.of T M) d := by
  cases d with
  | zero =>
    intro M _ _ hM1
    have hle0 : Ring.KrullDimLE 0 T := Ring.krullDimLE_iff.mpr (by simpa using hdim)
    have hArt : IsArtinianRing T := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have hfd1 : Module.HasFlatDimensionLE T M 1 :=
      Module.HasFlatDimensionLE.of_hasProjectiveDimensionLE
    have hflat : Module.Flat T M :=
      hasFlatDimensionLE_of_ringKrullDim_le (k := 0) (by simpa using hdim) hfd1
    have hproj : Module.Projective T M := projective_of_flat_of_isArtinianRing
    have _ : CategoryTheory.Projective (ModuleCat.of T M) :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of T M)
    exact (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | succ e =>
    refine ModuleCat.hasProjectiveDimensionLE_of_countable_free_resolution (T := T) (d := e + 1)
      fun N _ _ I hIcount dMap ε hEmpty hε hEx0 hEx ↦ ?_
    have hproj_next : Module.Projective T (LinearMap.range (dMap (e + 1))) := by
      have hSub : Subsingleton (I (e + 1 + 2 + 0) →₀ T) :=
        @Finsupp.instSubsingleton _ _ _ (hEmpty 0)
      have hker0 : LinearMap.ker (dMap (e + 1)) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        obtain ⟨y, rfl⟩ := (hEx (e + 1) x).mp hx
        have hy0 : y = 0 := @Subsingleton.elim _ hSub y 0
        rw [hy0, map_zero]
      have hinj : Function.Injective (dMap (e + 1)) := LinearMap.ker_eq_bot.mp hker0
      exact Module.Projective.of_equiv (LinearEquiv.ofInjective (dMap (e + 1)) hinj)
    have hpd_next : HasProjectiveDimensionLE (ModuleCat.of T N) (e + 2) :=
      (TauCeti.projective_range_iff_hasProjectiveDimensionLE (F := fun j ↦ I j →₀ T)
        (e + 1) hε hEx0 hEx).mp hproj_next
    have hfd_next : Module.HasFlatDimensionLE T N (e + 2) :=
      Module.HasFlatDimensionLE.of_hasProjectiveDimensionLE
    have hfd_N : Module.HasFlatDimensionLE T N (e + 1) :=
      hasFlatDimensionLE_of_ringKrullDim_le (k := e + 1) (by exact_mod_cast hdim) hfd_next
    have hfd_range : ∀ j : ℕ, j ≤ e →
        Module.HasFlatDimensionLE T (LinearMap.range (dMap j)) (e - j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hker : Module.HasFlatDimensionLE T (LinearMap.ker ε) e :=
          (Module.hasFlatDimensionLE_succ_iff_ker ε hε e).mp hfd_N
        exact (Module.hasFlatDimensionLE_congr
          (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hEx0).symm) e).mpr hker
      | succ j ih =>
        intro hj
        have hj' : j ≤ e := Nat.le_of_succ_le hj
        have hprev := ih hj'
        have heq_sub : e - j = (e - (j + 1)) + 1 := by omega
        rw [heq_sub] at hprev
        have hker : Module.HasFlatDimensionLE T
            (LinearMap.ker (dMap j).rangeRestrict) (e - (j + 1)) :=
          (Module.hasFlatDimensionLE_succ_iff_ker (dMap j).rangeRestrict
            (LinearMap.surjective_rangeRestrict _) (e - (j + 1))).mp hprev
        have hker_eq : LinearMap.ker (dMap j).rangeRestrict = LinearMap.range (dMap (j + 1)) := by
          ext x
          rw [LinearMap.mem_ker, Subtype.ext_iff]
          exact hEx j x
        exact (Module.hasFlatDimensionLE_congr
          (LinearEquiv.ofEq _ _ hker_eq) (e - (j + 1))).mp hker
    let K := LinearMap.range (dMap e)
    let F := I e →₀ T
    let C := F ⧸ K
    let ι : K →ₗ[T] F := K.subtype
    have hK_flat : Module.Flat T K := by simpa using hfd_range e le_rfl
    have hK_count : ∃ s : Set K, s.Countable ∧ Submodule.span T s = ⊤ := by
      refine ⟨Set.range (fun i : I (e + 1) ↦
        ⟨dMap e (Finsupp.single i 1), ⟨Finsupp.single i 1, rfl⟩⟩),
        Set.countable_range _, eq_top_iff.mpr fun ⟨x, y, hy⟩ _ ↦ ?_⟩
      have hspan_F : Submodule.span T (Set.range fun i : I (e + 1) ↦
          (Finsupp.single i (1 : T) : I (e + 1) →₀ T)) = ⊤ := by
        rw [eq_top_iff]
        intro w hw
        clear hw
        induction w using Finsupp.induction_linear with
        | zero => exact zero_mem _
        | add a b ha hb => exact add_mem ha hb
        | single i r =>
          rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
          exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
      have hy_mem : y ∈ Submodule.span T (Set.range fun i : I (e + 1) ↦
          (Finsupp.single i (1 : T) : I (e + 1) →₀ T)) := hspan_F ▸ Submodule.mem_top
      have hmap := Submodule.apply_mem_span_image_of_mem_span (dMap e).rangeRestrict hy_mem
      have himage : (dMap e).rangeRestrict '' (Set.range fun i : I (e + 1) ↦
          (Finsupp.single i (1 : T) : I (e + 1) →₀ T)) =
          Set.range (fun i : I (e + 1) ↦
            (⟨dMap e (Finsupp.single i 1), ⟨Finsupp.single i 1, rfl⟩⟩ : K)) := by
        ext ⟨z, hz⟩
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hzi⟩
          exact ⟨i, hzi⟩
        · rintro ⟨i, hzi⟩
          exact ⟨Finsupp.single i 1, ⟨i, rfl⟩, hzi⟩
      rw [himage] at hmap
      have hyeq : (dMap e).rangeRestrict y = ⟨x, ⟨y, hy⟩⟩ := Subtype.ext hy
      rwa [hyeq] at hmap
    suffices hK_proj : Module.Projective T K from
      (TauCeti.projective_range_iff_hasProjectiveDimensionLE (F := fun j ↦ I j →₀ T)
        e hε hEx0 hEx).mp hK_proj
    refine Module.projective_of_countable_flat_of_tensorPiMap_injective
      (T := T) (K := K) hK_count fun Q _ _ ↦ ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz_ker : z ∈ LinearMap.ker (ι.rTensor (∀ m, Q m)) := by
      rw [LinearMap.mem_ker]
      apply Module.tensorPiMap_injective_of_free (R := T) (F := F) Q
      ext m
      rw [Module.tensorPiMap_rTensor, congrFun hz m]
      simp
    have hinj_E : ∀ m : ℕ, ∃ (E : Type v) (_ : AddCommGroup E) (_ : Module T E)
        (_ : Module.Injective T E) (f : Q m →ₗ[T] E), Function.Injective f := fun m ↦ by
      obtain ⟨p⟩ := EnoughInjectives.presentation (ModuleCat.of T (Q m))
      have : CategoryTheory.Injective p.J := p.injective
      have hEinj : Module.Injective T p.J := Module.injective_module_of_injective_object T p.J
      have hf : Function.Injective p.f.hom := (ModuleCat.mono_iff_injective p.f).mp p.mono
      exact ⟨p.J, inferInstance, inferInstance, hEinj, p.f.hom, hf⟩
    choose E hE_ag hE_mod hE_inj fQ hfQ using hinj_E
    let X := ∀ m : ℕ, E m
    have hX_inj : Module.Injective T X := Module.Injective.pi T E
    let α : (∀ m, Q m) →ₗ[T] X :=
      { toFun := fun q m ↦ fQ m (q m)
        map_add' := fun _ _ ↦ funext fun m ↦ map_add (fQ m) _ _
        map_smul' := fun r q ↦ funext fun m ↦ map_smul (fQ m) r (q m) }
    have hα_inj : Function.Injective α :=
      fun q₁ q₂ hq ↦ funext fun m ↦ hfQ m (congrFun hq m)
    let Γ := artinianTorsionSubmodule (T := T) X
    have hQuot_inj : Module.Injective T (X ⧸ Γ) := injective_quotient_artinianTorsionSubmodule X
    have hQuot_ker_eq_bot : LinearMap.ker (ι.rTensor (X ⧸ Γ)) = ⊥ := by
      obtain ⟨κ, p, hp, W, _, _, fW, hfW, ⟨eW⟩⟩ :=
        Module.Injective.exists_family_isInjectiveEnvelope_directSum_linearEquiv
          (R := T) (I := X ⧸ Γ)
      have hW_ker : ∀ i : κ, LinearMap.ker (ι.rTensor (W i)) = ⊥ := fun i ↦ by
        have hp_notmax : ¬ (p i).IsMaximal := by
          intro hpmax
          have hnonzero : fW i (Ideal.Quotient.mk (p i) 1) ≠ 0 := by
            intro h0
            have : (Ideal.Quotient.mk (p i) 1 : T ⧸ p i) = 0 :=
              (hfW i).injective (h0.trans (map_zero _).symm)
            exact one_ne_zero this
          have hmem_zero :
              ∀ a ∈ p i, a • (fW i (Ideal.Quotient.mk (p i) 1)) = 0 := fun a ha ↦ by
            rw [← map_smul]
            have ha0 : a • (Ideal.Quotient.mk (p i) 1 : T ⧸ p i) = 0 := by
              change Ideal.Quotient.mk (p i) (a * 1) = 0
              simpa using Ideal.Quotient.eq_zero_iff_mem.mpr ha
            rw [ha0, map_zero]
          have hp_dim : IsZeroDimIdeal (p i) := fun q _ hpq ↦
            (hpmax.eq_of_le (‹q.IsPrime›.ne_top) hpq) ▸ hpmax
          classical
          let y₀ : X ⧸ Γ := eW (DirectSum.lof T κ W i (fW i (Ideal.Quotient.mk (p i) 1)))
          have hy₀_ann : ∀ a ∈ p i, a • y₀ = 0 := fun a ha ↦ by
            dsimp only [y₀]
            rw [← map_smul, ← map_smul, hmem_zero a ha, map_zero, map_zero]
          have hy₀_eq0 : y₀ = 0 :=
            eq_zero_of_isZeroDimIdeal_smul_mem_quotient X hp_dim hy₀_ann
          have h1_0 : DirectSum.lof T κ W i (fW i (Ideal.Quotient.mk (p i) 1)) = 0 :=
            eW.injective (hy₀_eq0.trans (map_zero eW).symm)
          have hcoord := congrArg (fun v : DirectSum κ W ↦ v i) h1_0
          simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at hcoord
          exact hnonzero hcoord
        have hpi_ht_le : (p i).height ≤ (e : ℕ∞) := by
          obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal (p i) (hp i).ne_top
          have hlt : p i < m := lt_of_le_of_ne hpm fun heq ↦ hp_notmax (heq ▸ hm_max)
          have h1 : (p i).height < m.height := Ideal.height_strict_mono_of_isPrime hlt
          have h2 : (m.height : WithBot ℕ∞) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) :=
            m.height_le_ringKrullDim_of_isPrime.trans hdim
          have h2' : m.height ≤ (e + 1 : ℕ∞) := WithBot.coe_le_coe.mp h2
          have hm_ne_top : m.height ≠ ⊤ := Ideal.height_ne_top hm_max.ne_top
          obtain ⟨hm_nat, hhm⟩ := ENat.ne_top_iff_exists.mp hm_ne_top
          rw [← hhm] at h1 h2'
          have hp_ne_top : (p i).height ≠ ⊤ := Ideal.height_ne_top (hp i).ne_top
          obtain ⟨hp_nat, hhp⟩ := ENat.ne_top_iff_exists.mp hp_ne_top
          rw [← hhp] at h1 ⊢
          exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp
            ((Nat.cast_lt.mp h1).trans_le (Nat.cast_le.mp h2')))
        let Tp := Localization.AtPrime (p i)
        have hTp_dim : ringKrullDim Tp ≤ (e : WithBot ℕ∞) := by
          rw [IsLocalization.AtPrime.ringKrullDim_eq_height (p i) Tp]
          exact WithBot.coe_le_coe.mpr hpi_ht_le
        have hTp_noeth : IsNoetherianRing Tp :=
          IsLocalization.isNoetherianRing (p i).primeCompl Tp inferInstance
        have hTp_flat_ring : Module.Flat T Tp := IsLocalization.flat Tp (p i).primeCompl
        have hC_flat_loc : Module.Flat Tp (Tp ⊗[T] C) := by
          have hN_fd_loc : Module.HasFlatDimensionLE Tp (Tp ⊗[T] N) e :=
            hasFlatDimensionLE_of_ringKrullDim_le (k := e) hTp_dim hfd_next.baseChange
          have hbase_shift : ∀ {B D : Type v} [AddCommGroup B] [Module T B]
              [AddCommGroup D] [Module T D] (g : B →ₗ[T] D) (hg : Function.Surjective g)
              {A : Type v} [AddCommGroup A] [Module T A] (f : A →ₗ[T] B)
              (hfg : Function.Exact f g) (n : ℕ),
              Module.Flat T B →
              Module.HasFlatDimensionLE Tp (Tp ⊗[T] D) (n + 1) →
              Module.HasFlatDimensionLE Tp (Tp ⊗[T] LinearMap.range f) n := by
            intro B D _ _ _ _ g hg A _ _ f hfg n hBflat hD
            have hB_loc : Module.Flat Tp (Tp ⊗[T] B) := Module.Flat.baseChange T Tp B
            let gS : (Tp ⊗[T] B) →ₗ[Tp] (Tp ⊗[T] D) := g.baseChange Tp
            have hgS : Function.Surjective gS := LinearMap.lTensor_surjective Tp hg
            have hker_gS : Module.HasFlatDimensionLE Tp (LinearMap.ker gS) n :=
              (Module.hasFlatDimensionLE_succ_iff_ker gS hgS n).mp hD
            have hfg' : Function.Exact (LinearMap.range f).subtype g := fun x ↦
              (hfg x).trans ⟨fun ⟨a, ha⟩ ↦ ⟨⟨x, a, ha⟩, rfl⟩,
                fun ⟨⟨_, a, ha⟩, hx⟩ ↦ ⟨a, ha.trans hx⟩⟩
            let ιS : (Tp ⊗[T] LinearMap.range f) →ₗ[Tp] (Tp ⊗[T] B) :=
              (LinearMap.range f).subtype.baseChange Tp
            have hιS_inj : Function.Injective ιS :=
              Module.Flat.lTensor_preserves_injective_linearMap _
                (LinearMap.range f).injective_subtype
            have hιS_ex : Function.Exact ιS gS := fun y ↦ _root_.lTensor_exact Tp hfg' hg y
            let eKer : (Tp ⊗[T] LinearMap.range f) ≃ₗ[Tp] LinearMap.ker gS :=
              (LinearEquiv.ofInjective ιS hιS_inj).trans
                (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hιS_ex).symm)
            exact (Module.hasFlatDimensionLE_congr eKer n).mpr hker_gS
          cases e with
          | zero =>
            let eC_N : C ≃ₗ[T] N :=
              (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp hEx0).symm).trans
                (ε.quotKerEquivOfSurjective hε)
            let eCp : (Tp ⊗[T] C) ≃ₗ[Tp] (Tp ⊗[T] N) := eC_N.baseChange T Tp C N
            exact (Module.hasFlatDimensionLE_congr eCp 0).mpr hN_fd_loc
          | succ e' =>
            have hfd_loc_range : ∀ j : ℕ, j ≤ e' →
                Module.HasFlatDimensionLE Tp (Tp ⊗[T] LinearMap.range (dMap j)) (e' - j) := by
              intro j
              induction j with
              | zero =>
                intro _
                exact hbase_shift ε hε (dMap 0) hEx0 e' inferInstance hN_fd_loc
              | succ j ihj =>
                intro hj
                have hprev := ihj (Nat.le_of_succ_le hj)
                have heq_sub : e' - j = (e' - (j + 1)) + 1 := by omega
                rw [heq_sub] at hprev
                exact hbase_shift (dMap j).rangeRestrict (LinearMap.surjective_rangeRestrict _)
                  (dMap (j + 1)) (fun x ↦ by
                    rw [Subtype.ext_iff]
                    exact hEx j x)
                  (e' - (j + 1)) inferInstance hprev
            have hC_fd : Module.HasFlatDimensionLE Tp (Tp ⊗[T] LinearMap.range (dMap e')) 0 := by
              simpa using hfd_loc_range e' le_rfl
            let eC_rng : C ≃ₗ[T] LinearMap.range (dMap e') :=
              (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (hEx e')).symm).trans
                (dMap e').quotKerEquivRange
            let eCp : (Tp ⊗[T] C) ≃ₗ[Tp] (Tp ⊗[T] LinearMap.range (dMap e')) :=
              eC_rng.baseChange T Tp C _
            exact (Module.hasFlatDimensionLE_congr eCp 0).mpr hC_fd
        have hC_flat_loc' : Module.Flat Tp (Tp ⊗[T] (F ⧸ LinearMap.range ι)) := by
          have hrng : LinearMap.range ι = K := Submodule.range_subtype K
          rw [hrng]
          exact hC_flat_loc
        let instIsLocW : IsLocalizedModule (p i).primeCompl (LinearMap.id : W i →ₗ[T] W i) :=
          TauCeti.isLocalizedModule_id_of_bijective_smul fun s hs ↦
            (hfW i).bijective_toLinearMap_smul_of_notMem hs
        let instModTp : Module Tp (W i) := IsLocalizedModule.module (p i).primeCompl LinearMap.id
        let instTowTp : IsScalarTower T Tp (W i) :=
          IsLocalizedModule.isScalarTower_module (p i).primeCompl LinearMap.id
        exact @ker_rTensor_eq_bot_of_flat_baseChange T _ Tp _ _ hTp_flat_ring K F _ _ _ _ ι
          K.injective_subtype hC_flat_loc' (W i) _ _ instModTp instTowTp
      have hDS_ker : LinearMap.ker (ι.rTensor (⨁ i, W i)) = ⊥ :=
        ker_rTensor_directSum_eq_bot ι W hW_ker
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have hcomm_e (x : K ⊗[T] (X ⧸ Γ)) :
          (ι.rTensor (⨁ i, W i)) ((LinearEquiv.lTensor K eW.symm) x) =
            (LinearEquiv.lTensor F eW.symm) ((ι.rTensor (X ⧸ Γ)) x) := by
        induction x using TensorProduct.inductionOn with
        | tmul k w => rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      apply (LinearEquiv.lTensor K eW.symm).injective
      apply LinearMap.ker_eq_bot.mp hDS_ker
      rw [hcomm_e a, hcomm_e b, hab]
    have hαz_ker : (α.lTensor K) z ∈ LinearMap.ker (ι.rTensor X) := by
      rw [LinearMap.mem_ker, lTensor_rTensor_apply, LinearMap.mem_ker.mp hz_ker, map_zero]
    have hΓ_ex : Function.Exact Γ.subtype Γ.mkQ := LinearMap.exact_subtype_mkQ Γ
    obtain ⟨⟨z_Γ, hz_Γ⟩, hz_eq⟩ :=
      surjective_kerRTensorMap_of_exact_of_ker_eq_bot ι Γ.injective_subtype hΓ_ex
        Γ.mkQ_surjective hQuot_ker_eq_bot ⟨(α.lTensor K) z, hαz_ker⟩
    have hz_Γ_eq : (Γ.subtype.lTensor K) z_Γ = (α.lTensor K) z := congrArg Subtype.val hz_eq
    obtain ⟨r, k_vec, x_vec, hx_vec_eq⟩ := TensorProduct.exists_sum_tmul_eq z_Γ
    have hJ_each : ∀ i : Fin r,
        ∃ J : Ideal T, IsZeroDimIdeal J ∧ ∀ a ∈ J, a • (x_vec i : X) = 0 :=
      fun i ↦ (x_vec i).2
    classical
    choose J_i hJ_i_dim hJ_i_ann using hJ_each
    let J : Ideal T := ∏ i : Fin r, J_i i
    have hJ_dim : IsZeroDimIdeal J :=
      isZeroDimIdeal_finset_prod Finset.univ J_i fun i _ ↦ hJ_i_dim i
    let Nsub (m : ℕ) : Submodule T (E m) := Submodule.torsionBySet T (E m) (J : Set T)
    let N (m : ℕ) : Type v := Nsub m
    have h_in_N : ∀ (i : Fin r) (m : ℕ), (x_vec i : X) m ∈ Nsub m := by
      intro i m
      rw [Submodule.mem_torsionBySet_iff]
      intro ⟨a, ha⟩
      have hle : J ≤ J_i i := by
        dsimp only [J]
        rw [← Finset.mul_prod_erase Finset.univ J_i (Finset.mem_univ i)]
        exact Ideal.mul_le_left (I := J_i i) (J := ∏ j ∈ Finset.univ.erase i, J_i j)
      exact congrFun (hJ_i_ann i a (hle ha)) m
    let y_vec (i : Fin r) : ∀ m, N m := fun m ↦ ⟨(x_vec i : X) m, h_in_N i m⟩
    let z_N : K ⊗[T] (∀ m, N m) := ∑ i : Fin r, k_vec i ⊗ₜ[T] y_vec i
    let inclN : (∀ m, N m) →ₗ[T] X :=
      { toFun := fun q m ↦ (q m).1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinclN_z : (inclN.lTensor K) z_N = (α.lTensor K) z := by
      rw [← hz_Γ_eq, hx_vec_eq]
      dsimp only [z_N]
      simp only [map_sum, LinearMap.lTensor_tmul]
      rfl
    let A := T ⧸ J
    have _ : Ring.KrullDimLE 0 A := krullDimLE_zero_quotient_of_isZeroDimIdeal hJ_dim
    have _ : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing J
    have _ : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have _ : Module.Flat A (A ⊗[T] K) := Module.Flat.baseChange T A K
    have _ : Module.Projective A (A ⊗[T] K) := projective_of_flat_of_isArtinianRing
    have hPi_N : Function.Injective (Module.tensorPiMap (R := T) K N) :=
      tensorPiMap_injective_of_projective_quotient (J := J) K N
    have hz_N0 : z_N = 0 := by
      rw [injective_iff_map_eq_zero] at hPi_N
      refine hPi_N z_N (funext fun m ↦ ?_)
      change Module.tensorPiMap (R := T) K N z_N m = 0
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := K)
        (Nsub m).subtype (Nsub m).injective_subtype
      have hcomm1 : ∀ w : K ⊗[T] (∀ m, N m),
          (Nsub m).subtype.lTensor K (Module.tensorPiMap (R := T) K N w m) =
            Module.tensorPiMap (R := T) K E ((inclN.lTensor K) w) m := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul k q => rfl
        | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      have hcomm2 : ∀ w : K ⊗[T] (∀ m, Q m),
          (fQ m).lTensor K (Module.tensorPiMap (R := T) K Q w m) =
            Module.tensorPiMap (R := T) K E ((α.lTensor K) w) m := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul k q => rfl
        | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      have hzm : Module.tensorPiMap (R := T) K Q z m = 0 := congrFun hz m
      rw [hcomm1 z_N, hinclN_z, ← hcomm2 z, hzm, map_zero, map_zero]
    have hαz0 : (α.lTensor K) z = 0 := by
      rw [← hinclN_z, hz_N0, map_zero]
    exact (injective_iff_map_eq_zero _).mp
      (Module.Flat.lTensor_preserves_injective_linearMap α hα_inj) z hαz0

/-- **Raynaud–Gruson upper bound (`\eqref{classical}`, projective part)**: for every `v`-small
commutative Noetherian ring `T`,
`Ring.finitisticProjectiveDimension.{v} T ≤ ringKrullDim T`. -/
theorem Ring.finitisticProjectiveDimension_le_ringKrullDim (T : Type u) [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] :
    Ring.finitisticProjectiveDimension.{v} T ≤ ringKrullDim T := by
  by_cases hsub : Subsingleton T
  · rw [(Ring.finitisticProjectiveDimension_eq_bot_iff_subsingleton (R := T)).mpr hsub,
      ringKrullDim_eq_bot_iff_subsingleton.mpr hsub]
  have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hsub
  cases hdim : ringKrullDim T with
  | bot => exact absurd (ringKrullDim_eq_bot_iff_subsingleton.mp hdim) hsub
  | coe d =>
    cases d with
    | top => exact le_top
    | coe d =>
      let T' : Type v := Shrink.{v} T
      let eT : T' ≃+* T := Shrink.ringEquiv T
      have hNoeth' : IsNoetherianRing T' := isNoetherianRing_of_ringEquiv T eT.symm
      have hdim' : ringKrullDim T' = (d : WithBot ℕ∞) := (RingEquiv.ringKrullDim eT).trans hdim
      rw [← RingEquiv.finitisticProjectiveDimension_eq eT]
      change Ring.finitisticProjectiveDimension.{v} T' ≤ (d : WithBot ℕ∞)
      rw [Ring.finitisticProjectiveDimension_le_natCast_iff T' d]
      intro M m hMm
      obtain ⟨k, hk⟩ : ∃ k : ℕ, m ≤ d + k := ⟨m, Nat.le_add_left m d⟩
      have hMdk : HasProjectiveDimensionLE M (d + k) :=
        hasProjectiveDimensionLT_of_ge M (m + 1) (d + k + 1) (Nat.succ_le_succ hk)
      clear hk hMm
      induction k generalizing M with
      | zero => simpa using hMdk
      | succ k ih =>
        have hstep : HasProjectiveDimensionLE (ModuleCat.of T' M) (d + k) := by
          have : HasProjectiveDimensionLE (ModuleCat.of T' M) (d + k + 1) := hMdk
          exact hasProjectiveDimensionLE_of_succ_of_ringKrullDim_le (d + k)
            (hdim'.le.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_add_right d k))))
            M this
        exact ih M hstep

/-- **Bass–Raynaud–Gruson equality (`\eqref{classical}`, projective equality)**: for every
`v`-small commutative Noetherian ring `T`,
`Ring.finitisticProjectiveDimension.{v} T = ringKrullDim T`. -/
theorem Ring.finitisticProjectiveDimension_eq_ringKrullDim (T : Type u) [CommRing T]
    [IsNoetherianRing T] [Small.{v} T] :
    Ring.finitisticProjectiveDimension.{v} T = ringKrullDim T :=
  le_antisymm (Ring.finitisticProjectiveDimension_le_ringKrullDim.{u, v} T)
    (Ring.ringKrullDim_le_finitisticProjectiveDimension.{u, v} T)

end MainProof

/-! ### 6. Concrete non-vacuity witnesses -/

section NonVacuity

/-- Over `ℚ`, `Ring.finitisticProjectiveDimension.{0} ℚ = 0`. -/
theorem Ring.finitisticProjectiveDimension_rat_eq_zero :
    Ring.finitisticProjectiveDimension.{0} ℚ = 0 := by
  rw [Ring.finitisticProjectiveDimension_eq_ringKrullDim.{0, 0} ℚ, ringKrullDim_eq_zero_of_field]

/-- Over `ZMod 4` (a non-reduced Artinian local ring),
`Ring.finitisticProjectiveDimension.{0} (ZMod 4) = 0`. -/
theorem Ring.finitisticProjectiveDimension_zmod_four_eq_zero :
    Ring.finitisticProjectiveDimension.{0} (ZMod 4) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod (2 ^ 2)) := inferInstance
  have h0 : ringKrullDim (ZMod 4) = 0 := by
    simpa using ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (inferInstance : Ring.KrullDimLE 0 _)
  rw [Ring.finitisticProjectiveDimension_eq_ringKrullDim.{0, 0} (ZMod 4), h0]

/-- Over `ℤ`, `Ring.finitisticProjectiveDimension.{0} ℤ = 1`. -/
theorem Ring.finitisticProjectiveDimension_int_eq_one :
    Ring.finitisticProjectiveDimension.{0} ℤ = 1 := by
  rw [Ring.finitisticProjectiveDimension_eq_ringKrullDim.{0, 0} ℤ,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]

end NonVacuity

