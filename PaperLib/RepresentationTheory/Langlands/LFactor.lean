module

public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Weil–Deligne Unramified Monodromy Submodules and Inverse Local L-Polynomials

For a normal inertia subgroup $I \trianglelefteq W$, a $\chi$-monodromy pair $(\rho, N)$, and a
Frobenius lift $\Phi \in W$, the unramified monodromy-invariant submodule
$V^I_{N=0} = V^I \cap \ker(N)$ is $W$-invariant and carries the restricted Frobenius endomorphism
$\rho(\Phi)|_{V^I_{N=0}}$, depending only on the coset $\Phi I \in W / I$. When $V^I_{N=0}$ is
finitely generated and projective over $k$, its reversed characteristic polynomial defines the
Weil–Deligne inverse local $L$-polynomial $P_I(\rho, N, \Phi; T) \in k[T]$, which has constant
coefficient $1$ (hence is invertible in $k\llbracket T \rrbracket$), commutes with arbitrary
commutative base change, is invariant under Weil–Deligne equivalence, and is multiplicative on
direct sums with finite free unramified monodromy submodules.

## Main declarations

* `Representation.unramifiedMonodromySubmodule`, `Representation.frobeniusUnramifiedEndo`,
  `Representation.weilDeligneInvLFactor`: unramified monodromy-invariant submodule $V^I_{N=0}$,
  restricted Frobenius endomorphism, and inverse local $L$-polynomial.
* `Representation.isUnit_coe_powerSeries_weilDeligneInvLFactor`,
  `Representation.projectiveCharpolyRev_baseChange_frobeniusUnramifiedEndo`,
  `Representation.Equiv.unramifiedMonodromyLinearEquiv`,
  `Representation.Equiv.weilDeligneInvLFactor_eq`,
  `Representation.unramifiedMonodromyProdLinearEquiv`, `Representation.weilDeligneInvLFactor_prod`:
  formal power series invertibility, scalar extension, isomorphism invariance, and direct-sum
  multiplicativity.
* `Representation.steinbergUnramifiedLinearEquiv`,
  `Representation.weilDeligneInvLFactor_steinbergRep`,
  `Representation.natDegree_weilDeligneInvLFactor_steinbergRep`: degree-$1$ Steinberg inverse local
  $L$-polynomial evaluation $1 - 2 X \in \mathbb{Q}[X]$.
-/

public section

open Polynomial

namespace Representation

/-! ### Unramified monodromy-invariant submodules and inverse local L-polynomials -/

section LFactorSingle
variable {k W V : Type*} [CommRing k] [Group W] [AddCommGroup V] [Module k V]

/-- The unramified monodromy-invariant submodule $V^I_{N=0} = V^I \cap \ker(N)$. -/
noncomputable def unramifiedMonodromySubmodule (I : Subgroup W) (ρ : Representation k W V)
    (N : Module.End k V) : Submodule k V := invariants (ρ.comp I.subtype) ⊓ LinearMap.ker N

@[simp, grind =] theorem mem_unramifiedMonodromySubmodule_iff {I : Subgroup W}
    {ρ : Representation k W V} {N : Module.End k V} {v : V} :
    v ∈ unramifiedMonodromySubmodule I ρ N ↔ (∀ σ ∈ I, ρ σ v = v) ∧ N v = 0 := by
  rw [unramifiedMonodromySubmodule, Submodule.mem_inf, mem_invariants, LinearMap.mem_ker]
  exact and_congr_left' ⟨fun h σ hσ ↦ h ⟨σ, hσ⟩, fun h σ ↦ h σ.1 σ.2⟩

section NormalInertia
variable (I : Subgroup W) [I.Normal] {χ : W →* kˣ} {ρ : Representation k W V} {N : Module.End k V}

/-- When $I \trianglelefteq W$ is normal and $N$ is a $\chi$-monodromy operator, $V^I_{N=0}$ is
$W$-invariant. -/
theorem mem_unramifiedMonodromySubmodule_apply (hN : ρ.IsMonodromy χ N) (w : W) {v : V}
    (hv : v ∈ unramifiedMonodromySubmodule I ρ N) :
    ρ w v ∈ unramifiedMonodromySubmodule I ρ N := by
  rw [mem_unramifiedMonodromySubmodule_iff] at hv ⊢
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have hconj : w⁻¹ * σ * w ∈ I := Subgroup.Normal.conj_mem' ‹I.Normal› σ hσ w
    calc
      ρ σ (ρ w v) = ρ (σ * w) v := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (w * (w⁻¹ * σ * w)) v := by group
      _ = ρ w (ρ (w⁻¹ * σ * w) v) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ w v := by rw [hv.1 _ hconj]
  · have hker : v ∈ LinearMap.ker (N ^ 1) := by simpa [pow_one] using hv.2
    simpa [pow_one] using mem_ker_pow_apply_of_isMonodromy hN 1 w hker

/-- The restricted endomorphism $\rho(\Phi)|_{V^I_{N=0}}$ for a Frobenius lift $\Phi \in W$. -/
noncomputable def frobeniusUnramifiedEndo (hN : ρ.IsMonodromy χ N) (Φ : W) :
    Module.End k (unramifiedMonodromySubmodule I ρ N) :=
  (ρ Φ).restrict fun _ hv ↦ mem_unramifiedMonodromySubmodule_apply I hN Φ hv

@[simp, grind =] theorem coe_frobeniusUnramifiedEndo_apply (hN : ρ.IsMonodromy χ N) (Φ : W)
    (v : unramifiedMonodromySubmodule I ρ N) :
    (frobeniusUnramifiedEndo I hN Φ v : V) = ρ Φ v := by rfl

/-- Right multiplication of $\Phi$ by $\sigma \in I$ leaves `frobeniusUnramifiedEndo` unchanged. -/
theorem frobeniusUnramifiedEndo_mul_mem (hN : ρ.IsMonodromy χ N) (Φ : W) {σ : W} (hσ : σ ∈ I) :
    frobeniusUnramifiedEndo I hN (Φ * σ) = frobeniusUnramifiedEndo I hN Φ := by
  ext v; simp [(mem_unramifiedMonodromySubmodule_iff.mp v.2).1 σ hσ]

/-- The restricted Frobenius endomorphism depends only on the coset $\Phi I \in W / I$. -/
theorem frobeniusUnramifiedEndo_eq_of_quotient_eq (hN : ρ.IsMonodromy χ N) {Φ₁ Φ₂ : W}
    (hΦ : (Φ₁ : W ⧸ I) = (Φ₂ : W ⧸ I)) :
    frobeniusUnramifiedEndo I hN Φ₁ = frobeniusUnramifiedEndo I hN Φ₂ := by
  have hmul : Φ₂ = Φ₁ * (Φ₁⁻¹ * Φ₂) := by group
  rw [hmul, frobeniusUnramifiedEndo_mul_mem I hN Φ₁ (QuotientGroup.eq.mp hΦ)]

section ProjectiveLFactor
variable [Module.Finite k (unramifiedMonodromySubmodule I ρ N)]
  [Module.Projective k (unramifiedMonodromySubmodule I ρ N)]

/-- The Weil–Deligne inverse local $L$-polynomial
$P_I(\rho, N, \Phi; T) = \det(\mathrm{id}_{V^I_{N=0}} - T\,\rho(\Phi)|_{V^I_{N=0}}) \in k[T]$. -/
noncomputable def weilDeligneInvLFactor (hN : ρ.IsMonodromy χ N) (Φ : W) : k[X] :=
  LinearMap.projectiveCharpolyRev (frobeniusUnramifiedEndo I hN Φ)

theorem weilDeligneInvLFactor_def (hN : ρ.IsMonodromy χ N) (Φ : W) :
    weilDeligneInvLFactor I hN Φ =
      LinearMap.projectiveCharpolyRev (frobeniusUnramifiedEndo I hN Φ) := by rfl

/-- Right multiplication of $\Phi$ by $\sigma \in I$ leaves `weilDeligneInvLFactor` unchanged. -/
theorem weilDeligneInvLFactor_mul_mem (hN : ρ.IsMonodromy χ N) (Φ : W) {σ : W} (hσ : σ ∈ I) :
    weilDeligneInvLFactor I hN (Φ * σ) = weilDeligneInvLFactor I hN Φ := by
  rw [weilDeligneInvLFactor_def, weilDeligneInvLFactor_def,
    frobeniusUnramifiedEndo_mul_mem I hN Φ hσ]

/-- The constant coefficient of the Weil–Deligne inverse local $L$-polynomial is $1$. -/
@[simp] theorem coeff_weilDeligneInvLFactor_zero (hN : ρ.IsMonodromy χ N) (Φ : W) :
    (weilDeligneInvLFactor I hN Φ).coeff 0 = 1 :=
  LinearMap.coeff_projectiveCharpolyRev_zero (frobeniusUnramifiedEndo I hN Φ)

@[simp] theorem eval_zero_weilDeligneInvLFactor (hN : ρ.IsMonodromy χ N) (Φ : W) :
    (weilDeligneInvLFactor I hN Φ).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_weilDeligneInvLFactor_zero]

/-- Viewed in $k\llbracket T \rrbracket$, `weilDeligneInvLFactor I hN Φ` is a unit. -/
theorem isUnit_coe_powerSeries_weilDeligneInvLFactor (hN : ρ.IsMonodromy χ N) (Φ : W) :
    IsUnit ((weilDeligneInvLFactor I hN Φ : k[X]) : PowerSeries k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_weilDeligneInvLFactor_zero]; exact isUnit_one

/-- **Base-Change Compatibility of Inverse Local $L$-Polynomials.** For every commutative
$k$-algebra $A$, $\det(\mathrm{id} - T(F_\Phi \otimes_k \mathrm{id}_A))$ equals the image of
`weilDeligneInvLFactor I hN Φ` in $A[T]$. -/
theorem projectiveCharpolyRev_baseChange_frobeniusUnramifiedEndo (A : Type*) [CommRing A]
    [Algebra k A] (hN : ρ.IsMonodromy χ N) (Φ : W) :
    LinearMap.projectiveCharpolyRev ((frobeniusUnramifiedEndo I hN Φ).baseChange A) =
      (weilDeligneInvLFactor I hN Φ).map (algebraMap k A) :=
  LinearMap.projectiveCharpolyRev_baseChange A (frobeniusUnramifiedEndo I hN Φ)
end ProjectiveLFactor
end NormalInertia
end LFactorSingle

section LFactorPair
variable {k W V₁ V₂ : Type*} [CommRing k] [Group W]
  [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]

section EquivLFactor
variable {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂} (e : ρ₁.Equiv ρ₂)
  (I : Subgroup W) {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}

/-- A Weil–Deligne isomorphism restricts to $(V_1)^I_{N_1=0} \simeq_k (V_2)^I_{N_2=0}$. -/
noncomputable def Equiv.unramifiedMonodromyLinearEquiv
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) :
    unramifiedMonodromySubmodule I ρ₁ N₁ ≃ₗ[k] unramifiedMonodromySubmodule I ρ₂ N₂ where
  toFun v := ⟨e v.1, mem_unramifiedMonodromySubmodule_iff.mpr
    ⟨fun σ hσ ↦ by simpa only [Equiv.coe_toIntertwiningMap,
      (mem_unramifiedMonodromySubmodule_iff.mp v.2).1 σ hσ] using
      (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap σ v.1).symm,
     by have hker := he.apply v.1
        rw [Equiv.coe_toIntertwiningMap, (mem_unramifiedMonodromySubmodule_iff.mp v.2).2,
          map_zero] at hker; exact hker.symm⟩⟩
  invFun w := ⟨e.symm w.1, mem_unramifiedMonodromySubmodule_iff.mpr
    ⟨fun σ hσ ↦ by simpa only [Equiv.coe_toIntertwiningMap,
      (mem_unramifiedMonodromySubmodule_iff.mp w.2).1 σ hσ] using
      (IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap σ w.1).symm,
     by have hker := (e.symm_isWeilDeligneHom he).apply w.1
        rw [Equiv.coe_toIntertwiningMap, (mem_unramifiedMonodromySubmodule_iff.mp w.2).2,
          map_zero] at hker; exact hker.symm⟩⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

@[simp, grind =] theorem Equiv.coe_unramifiedMonodromyLinearEquiv_apply
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂)
    (v : unramifiedMonodromySubmodule I ρ₁ N₁) :
    (e.unramifiedMonodromyLinearEquiv I he v : V₂) = e v.1 := by rfl

@[simp, grind =] theorem Equiv.coe_unramifiedMonodromyLinearEquiv_symm_apply
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂)
    (w : unramifiedMonodromySubmodule I ρ₂ N₂) :
    ((e.unramifiedMonodromyLinearEquiv I he).symm w : V₁) = e.symm w.1 := by rfl

/-- `Equiv.unramifiedMonodromyLinearEquiv` intertwines the restricted Frobenius endomorphisms. -/
theorem Equiv.frobeniusUnramifiedEndo_unramifiedMonodromyLinearEquiv [I.Normal] {χ : W →* kˣ}
    (hN₁ : ρ₁.IsMonodromy χ N₁) (hN₂ : ρ₂.IsMonodromy χ N₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (Φ : W)
    (v : unramifiedMonodromySubmodule I ρ₁ N₁) :
    frobeniusUnramifiedEndo I hN₂ Φ (e.unramifiedMonodromyLinearEquiv I he v) =
      e.unramifiedMonodromyLinearEquiv I he (frobeniusUnramifiedEndo I hN₁ Φ v) := by
  apply Subtype.ext
  simpa only [coe_frobeniusUnramifiedEndo_apply, Equiv.coe_unramifiedMonodromyLinearEquiv_apply,
    Equiv.coe_toIntertwiningMap] using
    (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap Φ v.1).symm

/-- **Equivalence Invariance of Inverse Local $L$-Polynomials.** Any Weil–Deligne isomorphism
preserves `weilDeligneInvLFactor`. -/
theorem Equiv.weilDeligneInvLFactor_eq [I.Normal] {χ : W →* kˣ}
    (hN₁ : ρ₁.IsMonodromy χ N₁) (hN₂ : ρ₂.IsMonodromy χ N₂)
    (he : e.toIntertwiningMap.IsWeilDeligneHom N₁ N₂) (Φ : W)
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Projective k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₂ N₂)]
    [Module.Projective k (unramifiedMonodromySubmodule I ρ₂ N₂)] :
    weilDeligneInvLFactor I hN₁ Φ = weilDeligneInvLFactor I hN₂ Φ := by
  simpa only [weilDeligneInvLFactor_def, Polynomial.map_id] using
    (LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id k) (θ' := RingHom.id k) (e.unramifiedMonodromyLinearEquiv I he)
      (f := frobeniusUnramifiedEndo I hN₁ Φ) (g := frobeniusUnramifiedEndo I hN₂ Φ)
      (e.frobeniusUnramifiedEndo_unramifiedMonodromyLinearEquiv I hN₁ hN₂ he Φ)).symm
end EquivLFactor

section ProdLFactor
variable (I : Subgroup W) (ρ₁ : Representation k W V₁) (ρ₂ : Representation k W V₂)
  (N₁ : Module.End k V₁) (N₂ : Module.End k V₂)

/-- Canonical $k$-linear splitting $(V_1 \oplus V_2)^I_{N_1 \oplus N_2 = 0} \simeq_k
(V_1)^I_{N_1=0} \oplus (V_2)^I_{N_2=0}$. -/
noncomputable def unramifiedMonodromyProdLinearEquiv :
    unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂) ≃ₗ[k]
      unramifiedMonodromySubmodule I ρ₁ N₁ × unramifiedMonodromySubmodule I ρ₂ N₂ where
  toFun x :=
    (⟨x.1.1, mem_unramifiedMonodromySubmodule_iff.mpr
      ⟨fun σ hσ ↦ congrArg Prod.fst ((mem_unramifiedMonodromySubmodule_iff.mp x.2).1 σ hσ),
       congrArg Prod.fst (mem_unramifiedMonodromySubmodule_iff.mp x.2).2⟩⟩,
     ⟨x.1.2, mem_unramifiedMonodromySubmodule_iff.mpr
      ⟨fun σ hσ ↦ congrArg Prod.snd ((mem_unramifiedMonodromySubmodule_iff.mp x.2).1 σ hσ),
       congrArg Prod.snd (mem_unramifiedMonodromySubmodule_iff.mp x.2).2⟩⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1), mem_unramifiedMonodromySubmodule_iff.mpr
      ⟨fun σ hσ ↦ Prod.ext ((mem_unramifiedMonodromySubmodule_iff.mp y.1.2).1 σ hσ)
        ((mem_unramifiedMonodromySubmodule_iff.mp y.2.2).1 σ hσ),
       Prod.ext (mem_unramifiedMonodromySubmodule_iff.mp y.1.2).2
        (mem_unramifiedMonodromySubmodule_iff.mp y.2.2).2⟩⟩
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

@[simp, grind =] theorem fst_unramifiedMonodromyProdLinearEquiv_apply
    (x : unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂)) :
    ((unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂ x).1 : V₁) = x.1.1 := by rfl

@[simp, grind =] theorem snd_unramifiedMonodromyProdLinearEquiv_apply
    (x : unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂)) :
    ((unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂ x).2 : V₂) = x.1.2 := by rfl

@[simp, grind =] theorem coe_unramifiedMonodromyProdLinearEquiv_symm_apply
    (y : unramifiedMonodromySubmodule I ρ₁ N₁ × unramifiedMonodromySubmodule I ρ₂ N₂) :
    ((unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂).symm y : V₁ × V₂) =
      (y.1.1, y.2.1) := by rfl

/-- Finite generation of unramified monodromy-invariant submodules transfers to direct sums. -/
instance instModuleFiniteUnramifiedMonodromySubmoduleProd
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₂ N₂)] :
    Module.Finite k (unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂)) :=
  Module.Finite.equiv (unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂).symm

/-- Projectivity of unramified monodromy-invariant submodules transfers to direct sums. -/
instance instModuleProjectiveUnramifiedMonodromySubmoduleProd
    [Module.Projective k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Projective k (unramifiedMonodromySubmodule I ρ₂ N₂)] :
    Module.Projective k (unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂)) :=
  Module.Projective.of_equiv (unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂).symm

/-- Freeness of unramified monodromy-invariant submodules transfers to direct sums. -/
instance instModuleFreeUnramifiedMonodromySubmoduleProd
    [Module.Free k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Free k (unramifiedMonodromySubmodule I ρ₂ N₂)] :
    Module.Free k (unramifiedMonodromySubmodule I (ρ₁.prod ρ₂) (N₁.prodMap N₂)) :=
  Module.Free.of_equiv (unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂).symm
end ProdLFactor

private theorem projectiveCharpolyRev_prodMap {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module k M₁] [Module.Finite k M₁] [Module.Free k M₁]
    [AddCommGroup M₂] [Module k M₂] [Module.Finite k M₂] [Module.Free k M₂]
    (f₁ : Module.End k M₁) (f₂ : Module.End k M₂) :
    LinearMap.projectiveCharpolyRev (f₁.prodMap f₂) =
      LinearMap.projectiveCharpolyRev f₁ * LinearMap.projectiveCharpolyRev f₂ := by
  classical
  let b₁ := Module.Free.chooseBasis k M₁; let b₂ := Module.Free.chooseBasis k M₂
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (b₁.prod b₂),
    LinearMap.projectiveCharpolyRev_eq_charpolyRev b₁,
    LinearMap.projectiveCharpolyRev_eq_charpolyRev b₂,
    LinearMap.toMatrix_prodMap, Matrix.charpolyRev_fromBlocks_zero₂₁]

/-- **Direct-Sum Multiplicativity of Inverse Local $L$-Polynomials.** When both unramified
monodromy-invariant submodules are finite free over $k$,
$P_I(\rho_1 \oplus \rho_2, N_1 \oplus N_2, \Phi; T) = P_I(\rho_1, N_1, \Phi; T)\,
P_I(\rho_2, N_2, \Phi; T)$. -/
theorem weilDeligneInvLFactor_prod (I : Subgroup W) [I.Normal] {χ : W →* kˣ}
    {ρ₁ : Representation k W V₁} {ρ₂ : Representation k W V₂}
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : ρ₁.IsMonodromy χ N₁) (hN₂ : ρ₂.IsMonodromy χ N₂) (Φ : W)
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Free k (unramifiedMonodromySubmodule I ρ₁ N₁)]
    [Module.Finite k (unramifiedMonodromySubmodule I ρ₂ N₂)]
    [Module.Free k (unramifiedMonodromySubmodule I ρ₂ N₂)] :
    weilDeligneInvLFactor I (isMonodromy_prod_iff.mpr ⟨hN₁, hN₂⟩) Φ =
      weilDeligneInvLFactor I hN₁ Φ * weilDeligneInvLFactor I hN₂ Φ := by
  let e := unramifiedMonodromyProdLinearEquiv I ρ₁ ρ₂ N₁ N₂
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id k) (θ' := RingHom.id k) e
    (f := frobeniusUnramifiedEndo I (isMonodromy_prod_iff.mpr ⟨hN₁, hN₂⟩) Φ)
    (g := (frobeniusUnramifiedEndo I hN₁ Φ).prodMap (frobeniusUnramifiedEndo I hN₂ Φ))
    (fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  rw [Polynomial.map_id] at hmap
  rw [weilDeligneInvLFactor_def, ← hmap, projectiveCharpolyRev_prodMap,
    ← weilDeligneInvLFactor_def, ← weilDeligneInvLFactor_def]
end LFactorPair

/-! ### Steinberg inverse local L-factor evaluation -/

section SteinbergLFactor

/-- Explicit $1$-dimensional identification $\mathbb{Q} \simeq_{\mathbb{Q}}
(\mathrm{Fin}\,2 \to \mathbb{Q})^{\bot}_{N=0}$ of the Steinberg monodromy kernel. -/
noncomputable def steinbergUnramifiedLinearEquiv :
    ℚ ≃ₗ[ℚ] unramifiedMonodromySubmodule ⊥ steinbergRep steinbergMonodromy where
  toFun c := ⟨fun i ↦ if i = 0 then c else 0, mem_unramifiedMonodromySubmodule_iff.mpr
    ⟨fun σ hσ ↦ by rw [Subgroup.mem_bot.mp hσ, map_one, one_apply_eq_self],
     funext fun i ↦ by fin_cases i <;> simp⟩⟩
  invFun v := v.1 0
  map_add' a b := Subtype.ext <| funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  map_smul' c a := Subtype.ext <| funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  left_inv c := by simp
  right_inv v := Subtype.ext <| funext fun i ↦ by
    have hv : v.1 1 = 0 := by simpa using congrFun (mem_unramifiedMonodromySubmodule_iff.mp v.2).2 0
    fin_cases i <;> simp [hv]

@[simp, grind =] theorem coe_steinbergUnramifiedLinearEquiv_apply (c : ℚ) (i : Fin 2) :
    (steinbergUnramifiedLinearEquiv c : Fin 2 → ℚ) i = if i = 0 then c else 0 := by rfl

@[simp, grind =] theorem steinbergUnramifiedLinearEquiv_symm_apply
    (v : unramifiedMonodromySubmodule ⊥ steinbergRep steinbergMonodromy) :
    steinbergUnramifiedLinearEquiv.symm v = v.1 0 := by rfl

/-- **Special Steinberg Inverse Local $L$-Factor.** The nonzero monodromy operator cuts down the
$2$-dimensional space to a $1$-dimensional kernel where $\Phi = \mathrm{ofAdd}(1)$ acts by $2$,
giving the degree-$1$ inverse local $L$-polynomial $1 - 2 X \in \mathbb{Q}[X]$. -/
theorem weilDeligneInvLFactor_steinbergRep :
    weilDeligneInvLFactor ⊥ isMonodromy_steinbergRep (Multiplicative.ofAdd (1 : ℤ)) =
      1 - C (2 : ℚ) * X := by
  have hcomp : ∀ c : ℚ,
      frobeniusUnramifiedEndo ⊥ isMonodromy_steinbergRep (Multiplicative.ofAdd (1 : ℤ))
        (steinbergUnramifiedLinearEquiv c) =
      steinbergUnramifiedLinearEquiv (((2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ)) c) :=
    fun c ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [smul_eq_mul]
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id ℚ) (θ' := RingHom.id ℚ) steinbergUnramifiedLinearEquiv
    (f := (2 : ℚ) • (LinearMap.id : Module.End ℚ ℚ))
    (g := frobeniusUnramifiedEndo ⊥ isMonodromy_steinbergRep (Multiplicative.ofAdd (1 : ℤ))) hcomp
  rw [Polynomial.map_id] at hmap
  rw [weilDeligneInvLFactor_def, hmap, LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    (Module.Basis.singleton Unit ℚ).reverse_charpoly_of_apply _ (fun _ ↦ 2) (fun _ ↦ rfl),
    Finset.univ_unique, Finset.prod_singleton]

/-- The Steinberg inverse local $L$-polynomial $1 - 2 X$ has degree $1$. -/
theorem natDegree_weilDeligneInvLFactor_steinbergRep :
    (weilDeligneInvLFactor ⊥ isMonodromy_steinbergRep (Multiplicative.ofAdd (1 : ℤ))).natDegree =
      1 := by rw [weilDeligneInvLFactor_steinbergRep]; compute_degree!
end SteinbergLFactor

end Representation
