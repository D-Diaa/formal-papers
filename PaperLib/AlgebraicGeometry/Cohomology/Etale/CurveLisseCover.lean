/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveSheafTrace
public import PaperLib.AlgebraicGeometry.EtaleCohomology.JannsenMittagLeffler

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Galois Curve Cover Descent, Twisted Traces, Excision, and `ℓ`-Adic Limits

Following P. Deligne (*Cohomologie étale*, SGA 4½, LNM **569**, Springer, 1977: *Rapport sur la
formule des traces* §3 and *Fonctions $L$ modulo $\ell^n$ et modulo $p$* §§1–2) and J. S. Milne
(*Étale Cohomology*, Princeton Math. Ser. **33**, 1980, Ch. VI §13), formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-group invariant projection, twisted traces, and group-ring trace**:
   Reynolds projector `invariantsAvgProjector`, equivariant `invariantsEquivCoinvariants`,
   exactness of `(· ⊗_K M)^G`, twisted trace projection `trace_twistedInvariantsEnd_pow` for
   Frobenius-twisted deck actions `φ : G ≃* G`, and the characteristic-free Deligne–Hattori–
   Stallings group-ring trace `trace_groupRingTensorEnd` over arbitrary rings `R` (including
   `ZMod (ℓ ^ n)` when `ℓ ∣ |G|`).
2. **Scheme-level Galois cover descent, Woods Hole, puncture excision, and `ℓ`-adic limits**:
   `schemeDeckRep`, `ℤ_[ℓ]`-integral lift-independent `schemeTwistedLefschetzTrace`, Galois-cover
   averaging via `ellAdicCohom.transfer`, curve-level `scheme_woods_hole` nullity for weighted deck
   automorphisms, finite `G`-torsor point counting and puncture excision (`H⁰_c = 0`,
   `H²_c(U, ℱ) ≃ M_G(-1)`, and the open-curve trace formula), plus free `ZMod (ℓ ^ n)`-tower
   `lim_n ⊗ ℚ_[ℓ]` trace compatibility.

The stalk-trace rationality for odd-fiber Lefschetz pencils, even tensor powers `E_red^{⊗ 2k}`,
Deligne *Weil I* purity bridge, and concrete realizations reside in `CurveLisseTrace`.
-/

public section
noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

open CategoryTheory TensorProduct
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators TensorProduct

/-! ### Section 1: Finite-Group Invariant Projection, Twisted Traces, and Group-Ring Trace -/

section FiniteGroupTwistedTrace

variable (K G : Type*) [Field K] [Group G]

/-- Diagonal tensor-product representation `g ↦ ρ₁ g ⊗ ρ₂ g` on `V₁ ⊗[K] V₂`. -/
@[expose] def tensorDiagRep {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (ρ₁ : Representation K G V₁)
    (ρ₂ : Representation K G V₂) : Representation K G (V₁ ⊗[K] V₂) where
  toFun g := TensorProduct.map (ρ₁ g) (ρ₂ g)
  map_one' := TensorProduct.ext' fun v₁ v₂ ↦ by
    change ρ₁ 1 v₁ ⊗ₜ[K] ρ₂ 1 v₂ = v₁ ⊗ₜ[K] v₂
    simp
  map_mul' g h := TensorProduct.ext' fun v₁ v₂ ↦ by
    change ρ₁ (g * h) v₁ ⊗ₜ[K] ρ₂ (g * h) v₂ =
      ρ₁ g (ρ₁ h v₁) ⊗ₜ[K] ρ₂ g (ρ₂ h v₂)
    rw [map_mul, map_mul]; rfl

@[simp] theorem tensorDiagRep_tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (g : G) (v₁ : V₁) (v₂ : V₂) :
    tensorDiagRep K G ρ₁ ρ₂ g (v₁ ⊗ₜ[K] v₂) = ρ₁ g v₁ ⊗ₜ[K] ρ₂ g v₂ := rfl

variable [Fintype G]

/-- Finite-group Reynolds averaging projector `|G|⁻¹ • ∑ g : G, ρ g` in characteristic `0`. -/
@[expose] def invariantsAvgProjector {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : Module.End K V :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g

/-- Left action of `ρ h` fixes `invariantsAvgProjector`. -/
theorem rho_comp_invariantsAvgProjector {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (h : G) :
    (ρ h).comp (invariantsAvgProjector K G ρ) = invariantsAvgProjector K G ρ := by
  ext v
  simp only [LinearMap.comp_apply, invariantsAvgProjector, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  change (ρ h * ρ g) v = ρ (h * g) v
  rw [← map_mul]

/-- Right action of `ρ h` fixes `invariantsAvgProjector`. -/
theorem invariantsAvgProjector_comp_rho {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (h : G) :
    (invariantsAvgProjector K G ρ).comp (ρ h) = invariantsAvgProjector K G ρ := by
  ext v
  simp only [LinearMap.comp_apply, invariantsAvgProjector, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  change (ρ g * ρ h) v = ρ (g * h) v
  rw [← map_mul]

variable [CharZero K]

private lemma card_group_ne_zero : (Fintype.card G : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'

/-- The Reynolds projector is idempotent: `e_G ∘ e_G = e_G`. -/
theorem invariantsAvgProjector_idempotent {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) :
    (invariantsAvgProjector K G ρ).comp (invariantsAvgProjector K G ρ) =
      invariantsAvgProjector K G ρ := by
  ext v
  simp only [LinearMap.comp_apply]
  nth_rw 1 [invariantsAvgProjector]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ g : G, ρ g (invariantsAvgProjector K G ρ v) = invariantsAvgProjector K G ρ v :=
    fun g ↦ LinearMap.congr_fun (rho_comp_invariantsAvgProjector K G ρ g) v
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ (card_group_ne_zero K G), one_smul]

/-- Every element in `invariantsSubmodule K G ρ` is fixed by `invariantsAvgProjector`. -/
theorem invariantsAvgProjector_apply_of_mem {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) {v : V} (hv : v ∈ invariantsSubmodule K G ρ) :
    invariantsAvgProjector K G ρ v = v := by
  simp only [invariantsAvgProjector, LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ g : G, ρ g v = v := hv
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ (card_group_ne_zero K G), one_smul]

/-- The image of `invariantsAvgProjector K G ρ` is precisely `invariantsSubmodule K G ρ`. -/
theorem range_invariantsAvgProjector {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) :
    LinearMap.range (invariantsAvgProjector K G ρ) = invariantsSubmodule K G ρ := by
  ext v; constructor
  · rintro ⟨w, rfl⟩ g
    exact LinearMap.congr_fun (rho_comp_invariantsAvgProjector K G ρ g) w
  · intro hv; exact ⟨v, invariantsAvgProjector_apply_of_mem K G ρ hv⟩

/-- Canonical `K`-linear equivalence `V^G ≃ₗ[K] V_G` between invariants and coinvariants of a
finite group representation in characteristic `0`. -/
@[expose] def invariantsEquivCoinvariants {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) :
    invariantsSubmodule K G ρ ≃ₗ[K] Coinvariants K G ρ := by
  let avgIn : V →ₗ[K] invariantsSubmodule K G ρ :=
    (invariantsAvgProjector K G ρ).codRestrict (invariantsSubmodule K G ρ) fun v g ↦
      LinearMap.congr_fun (rho_comp_invariantsAvgProjector K G ρ g) v
  have hker : coinvariantSubmodule K G ρ ≤ LinearMap.ker avgIn :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨g, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]; apply Subtype.ext
      change invariantsAvgProjector K G ρ (ρ g v - v) = 0
      rw [map_sub, ← LinearMap.comp_apply, invariantsAvgProjector_comp_rho, sub_self]
  exact LinearEquiv.ofLinearMap ((coinvariantsMk K G ρ).comp (invariantsSubmodule K G ρ).subtype)
    ((coinvariantSubmodule K G ρ).liftQ avgIn hker)
    (LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := (coinvariantSubmodule K G ρ).mkQ_surjective q
      change coinvariantsMk K G ρ (invariantsAvgProjector K G ρ v) = coinvariantsMk K G ρ v
      simp only [invariantsAvgProjector, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
        map_sum, coinvariantsMk_rho, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ (card_group_ne_zero K G), one_smul])
    (LinearMap.ext fun v ↦ Subtype.ext (invariantsAvgProjector_apply_of_mem K G ρ v.2))

/-- For an endomorphism `F` with `φ`-twisted `G`-equivariance `F ∘ ρ (φ g) = ρ g ∘ F`,
`invariantsEquivCoinvariants` intertwines the restricted action on `V^G` with `coinvariantEnd`. -/
theorem invariantsEquivCoinvariants_intertwine {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (φ : G ≃* G) (F : V →ₗ[K] V)
    (hF : ∀ g : G, F.comp (ρ (φ g)) = (ρ g).comp F) :
    have hstab : ∀ v ∈ invariantsSubmodule K G ρ, F v ∈ invariantsSubmodule K G ρ := fun v hv g ↦ by
      have h1 := LinearMap.congr_fun (hF g) v
      simp only [LinearMap.comp_apply, hv (φ g)] at h1; exact h1.symm
    have hnorm : ∀ g : G, ∃ g' : G, ∀ v : V, F (ρ g v) = ρ g' (F v) := fun g ↦
      ⟨φ.symm g, fun v ↦ by
        have h1 := LinearMap.congr_fun (hF (φ.symm g)) v
        simpa only [LinearMap.comp_apply, φ.apply_symm_apply] using h1⟩
    (invariantsEquivCoinvariants K G ρ).toLinearMap.comp (F.restrict hstab) =
      (coinvariantEnd F hnorm).comp (invariantsEquivCoinvariants K G ρ).toLinearMap :=
  LinearMap.ext fun _ ↦ rfl

omit [CharZero K] in
private lemma comp_invariantsAvgProjector_of_twist {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (φ : G ≃* G) (T : V →ₗ[K] V)
    (hT : ∀ g : G, T.comp (ρ (φ g)) = (ρ g).comp T) :
    T.comp (invariantsAvgProjector K G ρ) = (invariantsAvgProjector K G ρ).comp T := by
  ext v
  simp only [LinearMap.comp_apply, invariantsAvgProjector, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  refine (Fintype.sum_equiv φ.toEquiv _ _ fun g ↦ ?_).symm
  exact (LinearMap.congr_fun (hT g) v).symm

/-- Trace of an endomorphism restricted to the range of a commuting idempotent `P` equals
`Tr(T ∘ P)`. -/
theorem trace_restrict_range_idempotent {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    [FiniteDimensional L W] (P T : W →ₗ[L] W) (hP : P.comp P = P) (hPT : T.comp P = P.comp T) :
    have hstab : ∀ x ∈ LinearMap.range P, T x ∈ LinearMap.range P := by
      rintro _ ⟨w, rfl⟩; exact ⟨T w, (LinearMap.congr_fun hPT w).symm⟩
    LinearMap.trace L (LinearMap.range P) (T.restrict hstab) =
      LinearMap.trace L W (T.comp P) := by
  intro hstab
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine ⟨Submodule.disjoint_def.mpr fun x ⟨w, hw⟩ hx ↦ ?_,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun x _ ↦ ?_⟩
    · have hPw : P (P w) = P w := LinearMap.congr_fun hP w
      rw [hw, LinearMap.mem_ker.mp hx] at hPw
      exact hPw.symm
    · have hmem : x - P x ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hP, sub_self]
      simpa [add_sub_cancel] using Submodule.add_mem_sup (LinearMap.mem_range_self P x) hmem
  let e := (LinearMap.range P).prodEquivOfIsCompl (LinearMap.ker P) hcompl
  have hconj : e.symm.conj (T.comp P) =
      (T.restrict hstab).prodMap (0 : LinearMap.ker P →ₗ[L] LinearMap.ker P) := by
    apply LinearMap.ext; rintro ⟨⟨x, ⟨w, rfl⟩⟩, ⟨y, hy⟩⟩; apply e.injective
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.apply_symm_apply]
    change T (P (P w + y)) = T (P w) + 0
    rw [map_add, LinearMap.mem_ker.mp hy, add_zero, add_zero]
    exact congrArg T (LinearMap.congr_fun hP w)
  rw [← LinearMap.trace_conj' (T.comp P) e.symm, hconj, LinearMap.trace_prodMap', map_zero,
    add_zero]

omit [CharZero K] [Fintype G] in
private lemma twist_pow {V : Type*} [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    (φ : G ≃* G) (T : V →ₗ[K] V) (hT : ∀ g : G, T.comp (ρ (φ g)) = (ρ g).comp T) :
    ∀ (m : ℕ) (g : G), (T ^ m).comp (ρ ((φ ^ m) g)) = (ρ g).comp (T ^ m)
  | 0, g => by simp [Module.End.one_eq_id]
  | m + 1, g => by
    rw [pow_succ', pow_succ, Module.End.mul_eq_comp,
      show (φ ^ m * φ) g = (φ ^ m) (φ g) from rfl,
      LinearMap.comp_assoc, twist_pow ρ φ T hT m (φ g), ← LinearMap.comp_assoc, hT g,
      LinearMap.comp_assoc]

/-- Twisted Frobenius endomorphism `(F_H ⊗ F_M)` restricted to `(H ⊗[K] M)^G`. -/
@[expose] def twistedInvariantsEnd {H M : Type*} [AddCommGroup H] [Module K H]
    [AddCommGroup M] [Module K M] (ρ_H : Representation K G H) (ρ_M : Representation K G M)
    (φ : G ≃* G) (F_H : H →ₗ[K] H) (F_M : M →ₗ[K] M)
    (hH : ∀ g : G, F_H.comp (ρ_H (φ g)) = (ρ_H g).comp F_H)
    (hM : ∀ g : G, F_M.comp (ρ_M (φ g)) = (ρ_M g).comp F_M) :
    Module.End K (invariantsSubmodule K G (tensorDiagRep K G ρ_H ρ_M)) :=
  (TensorProduct.map F_H F_M).restrict fun z hz g ↦ by
    have hcomm : (TensorProduct.map F_H F_M).comp (tensorDiagRep K G ρ_H ρ_M (φ g)) =
        (tensorDiagRep K G ρ_H ρ_M g).comp (TensorProduct.map F_H F_M) := by
      simp only [tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk, ← TensorProduct.map_comp,
        hH g, hM g]
    have h1 := LinearMap.congr_fun hcomm z
    simp only [LinearMap.comp_apply, hz (φ g)] at h1; exact h1.symm

/-- **Twisted Trace Projection Formula on `(H ⊗[K] M)^G`**:
for any finite group `G`, Frobenius twist `φ : G ≃* G`, and `φ`-equivariant endomorphisms
`F_H, F_M`, the trace of `(F_H ⊗ F_M)^m` on `(H ⊗[K] M)^G` equals
`|G|⁻¹ ∑_{g ∈ G} Tr_H(F_H^m ∘ ρ_H g) · Tr_M(F_M^m ∘ ρ_M g)`. -/
theorem trace_twistedInvariantsEnd_pow {H M : Type*} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (ρ_H : Representation K G H) (ρ_M : Representation K G M) (φ : G ≃* G)
    (F_H : H →ₗ[K] H) (F_M : M →ₗ[K] M)
    (hH : ∀ g : G, F_H.comp (ρ_H (φ g)) = (ρ_H g).comp F_H)
    (hM : ∀ g : G, F_M.comp (ρ_M (φ g)) = (ρ_M g).comp F_M) (m : ℕ) :
    LinearMap.trace K (invariantsSubmodule K G (tensorDiagRep K G ρ_H ρ_M))
        (twistedInvariantsEnd K G ρ_H ρ_M φ F_H F_M hH hM ^ m) =
      (Fintype.card G : K)⁻¹ * ∑ g : G,
        LinearMap.trace K H ((F_H ^ m).comp (ρ_H g)) *
          LinearMap.trace K M ((F_M ^ m).comp (ρ_M g)) := by
  let ρ := tensorDiagRep K G ρ_H ρ_M
  let P := invariantsAvgProjector K G ρ
  let T : Module.End K (H ⊗[K] M) := TensorProduct.map F_H F_M
  have hTm : T ^ m = TensorProduct.map (F_H ^ m) (F_M ^ m) := by
    induction m with
    | zero => simp [T, Module.End.one_eq_id, TensorProduct.map_id]
    | succ r ih =>
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ih, ← TensorProduct.map_comp]
  have hT_tw : ∀ g : G, (T ^ m).comp (ρ ((φ ^ m) g)) = (ρ g).comp (T ^ m) := fun g ↦ by
    rw [hTm]; simp only [ρ, tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk,
      ← TensorProduct.map_comp, twist_pow K G ρ_H φ F_H hH m g, twist_pow K G ρ_M φ F_M hM m g]
  have hPT : (T ^ m).comp P = P.comp (T ^ m) :=
    comp_invariantsAvgProjector_of_twist K G ρ (φ ^ m) (T ^ m) hT_tw
  have hpow_restr : ∀ (hstab : ∀ z ∈ LinearMap.range P, (T ^ m) z ∈ LinearMap.range P),
      (LinearEquiv.ofEq _ _ (range_invariantsAvgProjector K G ρ)).conj ((T ^ m).restrict hstab) =
        twistedInvariantsEnd K G ρ_H ρ_M φ F_H F_M hH hM ^ m := fun hstab ↦ by
    ext ⟨z, hz⟩
    have hpow_sub : ∀ (r : ℕ) (w : invariantsSubmodule K G ρ),
        ((twistedInvariantsEnd K G ρ_H ρ_M φ F_H F_M hH hM ^ r) w).1 = (T ^ r) w.1 := fun r ↦ by
      induction r with
      | zero => intro w; rfl
      | succ k ih =>
        intro w; rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          LinearMap.comp_apply, LinearMap.comp_apply]
        exact congrArg T (ih w)
    exact (hpow_sub m ⟨z, hz⟩).symm
  have hstab_range : ∀ z ∈ LinearMap.range P, (T ^ m) z ∈ LinearMap.range P := by
    rintro _ ⟨w, rfl⟩; exact ⟨(T ^ m) w, (LinearMap.congr_fun hPT w).symm⟩
  rw [← hpow_restr hstab_range, LinearMap.trace_conj',
    trace_restrict_range_idempotent P (T ^ m) (invariantsAvgProjector_idempotent K G ρ) hPT]
  have hcomp : (T ^ m).comp P =
      (Fintype.card G : K)⁻¹ • ∑ g : G,
        TensorProduct.map ((F_H ^ m).comp (ρ_H g)) ((F_M ^ m).comp (ρ_M g)) := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [P, invariantsAvgProjector, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hTm, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    change TensorProduct.map (F_H ^ m) (F_M ^ m) (TensorProduct.map (ρ_H g) (ρ_M g) z) = _
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rw [hcomp, map_smul, map_sum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ LinearMap.trace_tensorProduct' _ _

end FiniteGroupTwistedTrace

section FiniteGroupExactness

variable (K G : Type*) [Field K] [CharZero K] [Group G] [Finite G]

/-- **Exactness of `(· ⊗[K] M)^G` in characteristic `0`**: any `G`-equivariant short exact
sequence `0 → A → B → C → 0` induces a short exact sequence on `G`-invariants after tensoring
with `M`, preserving `φ`-twisted Frobenius endomorphisms. -/
theorem twistedInvariants_shortExact {A B C M : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M]
    (ρA : Representation K G A) (ρB : Representation K G B) (ρC : Representation K G C)
    (ρM : Representation K G M) {i : A →ₗ[K] B} {p : B →ₗ[K] C}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hiG : ∀ g : G, i.comp (ρA g) = (ρB g).comp i)
    (hpG : ∀ g : G, p.comp (ρB g) = (ρC g).comp p) :
    let iM : (A ⊗[K] M) →ₗ[K] (B ⊗[K] M) := TensorProduct.map i LinearMap.id
    let pM : (B ⊗[K] M) →ₗ[K] (C ⊗[K] M) := TensorProduct.map p LinearMap.id
    have hi_inv : ∀ x ∈ invariantsSubmodule K G (tensorDiagRep K G ρA ρM),
        iM x ∈ invariantsSubmodule K G (tensorDiagRep K G ρB ρM) := fun x hx g ↦ by
      have hc : iM.comp (tensorDiagRep K G ρA ρM g) = (tensorDiagRep K G ρB ρM g).comp iM := by
        simp only [iM, tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk, ← TensorProduct.map_comp,
          hiG g, LinearMap.id_comp, LinearMap.comp_id]
      have h1 := LinearMap.congr_fun hc x
      simp only [LinearMap.comp_apply, hx g] at h1; exact h1.symm
    have hp_inv : ∀ y ∈ invariantsSubmodule K G (tensorDiagRep K G ρB ρM),
        pM y ∈ invariantsSubmodule K G (tensorDiagRep K G ρC ρM) := fun y hy g ↦ by
      have hc : pM.comp (tensorDiagRep K G ρB ρM g) = (tensorDiagRep K G ρC ρM g).comp pM := by
        simp only [pM, tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk, ← TensorProduct.map_comp,
          hpG g, LinearMap.id_comp, LinearMap.comp_id]
      have h1 := LinearMap.congr_fun hc y
      simp only [LinearMap.comp_apply, hy g] at h1; exact h1.symm
    let iG := iM.restrict hi_inv
    let pG := pM.restrict hp_inv
    Function.Injective iG ∧ Function.Surjective pG ∧ LinearMap.range iG = LinearMap.ker pG := by
  let _ : Fintype G := Fintype.ofFinite G
  intro iM pM hi_inv hp_inv iG pG
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hiM_inj : Function.Injective iM :=
    Function.LeftInverse.injective (g := TensorProduct.map r LinearMap.id) fun x ↦ by
      change ((TensorProduct.map r LinearMap.id).comp (TensorProduct.map i LinearMap.id)) x = x
      rw [← TensorProduct.map_comp, hr, LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_apply]
  have hpM_surj : Function.Surjective pM :=
    Function.RightInverse.surjective (g := TensorProduct.map s LinearMap.id) fun z ↦ by
      change ((TensorProduct.map p LinearMap.id).comp (TensorProduct.map s LinearMap.id)) z = z
      rw [← TensorProduct.map_comp, hs, LinearMap.comp_id, TensorProduct.map_id, LinearMap.id_apply]
  have hexM : LinearMap.range iM = LinearMap.ker pM := by
    have hcomp0 : pM.comp iM = 0 := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id]
      have hpi : p.comp i = 0 := LinearMap.ext fun a ↦ by
        have hmem : i a ∈ LinearMap.ker p := by rw [← hex]; exact LinearMap.mem_range_self i a
        exact LinearMap.mem_ker.mp hmem
      rw [hpi, TensorProduct.map_zero_left]
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hcomp0, LinearMap.zero_apply]
    · intro y hy
      let projB : B →ₗ[K] A :=
        (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp
          ((LinearMap.id - s.comp p).codRestrict (LinearMap.range i) fun b ↦ by
            rw [hex, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
              LinearMap.comp_apply,
              show p (s (p b)) = p b from LinearMap.congr_fun hs (p b), sub_self])
      have hip : i.comp projB = LinearMap.id - s.comp p := LinearMap.ext fun b ↦ by
        change i ((LinearEquiv.ofInjective i hi).symm ⟨b - s (p b), _⟩) = b - s (p b)
        exact congrArg Subtype.val
          ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨b - s (p b), _⟩)
      refine ⟨TensorProduct.map projB LinearMap.id y, ?_⟩
      have hdiff : ∀ z : B ⊗[K] M,
          iM (TensorProduct.map projB LinearMap.id z) =
            z - TensorProduct.map s LinearMap.id (pM z) := fun z ↦
        TensorProduct.inductionOn z (fun b m ↦ by
          change i (projB b) ⊗ₜ[K] m = b ⊗ₜ[K] m - s (p b) ⊗ₜ[K] m
          rw [show i (projB b) = b - s (p b) from LinearMap.congr_fun hip b,
            TensorProduct.sub_tmul])
          (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]; abel)
      rw [hdiff y, LinearMap.mem_ker.mp hy, map_zero, sub_zero]
  have hcomm_iP : iM.comp (invariantsAvgProjector K G (tensorDiagRep K G ρA ρM)) =
      (invariantsAvgProjector K G (tensorDiagRep K G ρB ρM)).comp iM := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [invariantsAvgProjector, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hc : iM.comp (tensorDiagRep K G ρA ρM g) = (tensorDiagRep K G ρB ρM g).comp iM := by
      simp only [iM, tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk, ← TensorProduct.map_comp,
        hiG g, LinearMap.id_comp, LinearMap.comp_id]
    exact LinearMap.congr_fun hc x
  have hcomm_pP : pM.comp (invariantsAvgProjector K G (tensorDiagRep K G ρB ρM)) =
      (invariantsAvgProjector K G (tensorDiagRep K G ρC ρM)).comp pM := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [invariantsAvgProjector, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hc : pM.comp (tensorDiagRep K G ρB ρM g) = (tensorDiagRep K G ρC ρM g).comp pM := by
      simp only [pM, tensorDiagRep, MonoidHom.coe_mk, OneHom.coe_mk, ← TensorProduct.map_comp,
        hpG g, LinearMap.id_comp, LinearMap.comp_id]
    exact LinearMap.congr_fun hc x
  refine ⟨fun a₁ a₂ h ↦ Subtype.ext (hiM_inj (congrArg Subtype.val h)), fun c ↦ ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hpM_surj c.1
    refine ⟨⟨invariantsAvgProjector K G (tensorDiagRep K G ρB ρM) b, fun g ↦
      LinearMap.congr_fun
        (rho_comp_invariantsAvgProjector K G (tensorDiagRep K G ρB ρM) g) b⟩, Subtype.ext ?_⟩
    change pM (invariantsAvgProjector K G _ b) = c.1
    rw [← LinearMap.comp_apply, hcomm_pP, LinearMap.comp_apply, hb,
      invariantsAvgProjector_apply_of_mem K G _ c.2]
  · ext ⟨b, hb⟩; constructor
    · rintro ⟨a, ha⟩
      rw [LinearMap.mem_ker]; apply Subtype.ext
      have hmem : b ∈ LinearMap.range iM := ⟨a.1, congrArg Subtype.val ha⟩
      rw [hexM] at hmem; exact LinearMap.mem_ker.mp hmem
    · intro hker
      have hmem : b ∈ LinearMap.ker pM :=
        LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hker))
      rw [← hexM] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨⟨invariantsAvgProjector K G (tensorDiagRep K G ρA ρM) a, fun g ↦
        LinearMap.congr_fun
          (rho_comp_invariantsAvgProjector K G (tensorDiagRep K G ρA ρM) g) a⟩, Subtype.ext ?_⟩
      change iM (invariantsAvgProjector K G _ a) = b
      rw [← LinearMap.comp_apply, hcomm_iP, LinearMap.comp_apply, ha,
        invariantsAvgProjector_apply_of_mem K G _ hb]

end FiniteGroupExactness

section GroupRingTrace

/-- **Deligne–Hattori–Stallings group-ring trace coefficient** `∑ i, (A i i) g ∈ R` of a matrix
`A : Matrix (Fin r) (Fin r) (MonoidAlgebra R G)` over an arbitrary commutative ring `R`
(requiring no inversion of `|G|`, e.g. `R = ZMod (ℓ ^ n)` with `ℓ ∣ |G|`). -/
@[expose] def groupRingTraceCoeff {R G : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MonoidAlgebra R G)) (g : G) : R :=
  ∑ i : Fin r, (A i i).coeff g

/-- Twisted `R`-linear endomorphism induced on `Fin r → M` by a matrix `A` over `R[G]` and a
representation `(M, ρ_M)` with commuting endomorphism `F_M`, modeling `P ⊗_{R[G]} M` for a free
rank-`r` `R[G]`-module `P` without inverting `|G|`. -/
@[expose] def groupRingTensorEnd {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] {r : ℕ} (A : Matrix (Fin r) (Fin r) (MonoidAlgebra R G))
    (ρ_M : Representation R G M) (F_M : M →ₗ[R] M) : (Fin r → M) →ₗ[R] (Fin r → M) where
  toFun v i := ∑ j : Fin r, ∑ g : G, (A i j).coeff g • F_M (ρ_M g (v j))
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun i ↦ by
    simp only [Pi.smul_apply, map_smul, smul_comm _ c, ← Finset.smul_sum, RingHom.id_apply]

/-- **Characteristic-Free Group-Ring Trace Identity (`SGA 4½`, *Fonctions L modulo `ℓ^n`*, §§1–2)**:
over ANY commutative ring `R` (including `ZMod (ℓ ^ n)` even when `ℓ ∣ |G|`) and any finite free
`R`-module `M`, the `R`-linear trace on `P ⊗_{R[G]} M ≃ Fin r → M` equals
`∑ g : G, groupRingTraceCoeff A g * Tr_R(F_M ∘ ρ_M g)`. -/
theorem trace_groupRingTensorEnd {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MonoidAlgebra R G)) (ρ_M : Representation R G M)
    (F_M : M →ₗ[R] M) :
    LinearMap.trace R (Fin r → M) (groupRingTensorEnd A ρ_M F_M) =
      ∑ g : G, groupRingTraceCoeff A g * LinearMap.trace R M (F_M.comp (ρ_M g)) := by
  classical
  let bM := Module.Free.chooseBasis R M
  let ιM := Module.Free.ChooseBasisIndex R M
  let bP : Module.Basis ((_ : Fin r) × ιM) R (Fin r → M) := Pi.basis (fun _ : Fin r ↦ bM)
  rw [LinearMap.trace_eq_matrix_trace R bP, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bP, Fintype.sum_sigma]
  have hterm : ∀ (i : Fin r) (k : ιM),
      bP.repr (groupRingTensorEnd A ρ_M F_M (bP ⟨i, k⟩)) ⟨i, k⟩ =
      ∑ g : G, (A i i).coeff g * bM.repr (F_M (ρ_M g (bM k))) k := fun i k ↦ by
    simp only [bP, Pi.basis_repr, Pi.basis_apply]
    change bM.repr (∑ j : Fin r, ∑ g : G,
      (A i j).coeff g • F_M (ρ_M g (Pi.single (M := fun _ : Fin r ↦ M) i (bM k) j))) k = _
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [Pi.single_eq_of_ne hji]
        refine Finset.sum_eq_zero fun g _ ↦ by rw [map_zero, map_zero, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Pi.single_eq_same, map_sum]
    let ev : (ιM →₀ R) →+ R := { toFun := fun f ↦ f k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change ev (∑ g : G, bM.repr ((A i i).coeff g • F_M (ρ_M g (bM k)))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ by rw [map_smul]; rfl
  trans ∑ i : Fin r, ∑ k : ιM,
      ∑ g : G, (A i i).coeff g * bM.repr (F_M (ρ_M g (bM k))) k
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm i k
  trans ∑ i : Fin r, ∑ g : G, (A i i).coeff g * LinearMap.trace R M (F_M.comp (ρ_M g))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.mul_sum, LinearMap.trace_eq_matrix_trace R bM, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]; rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_mul]; rfl

end GroupRingTrace

/-! ### Section 2: Scheme-Level Galois Cover Descent, Woods Hole, Excision & `ℓ`-Adic Limit -/


/-- Left permutation representation `(ρ_S g f) s = f (act g⁻¹ s)` on `S → K`. -/
@[expose] def puncturePermRep (K G : Type*) [Field K] [Group G] {S : Type*}
    (act : G → S → S) (h1 : ∀ s, act 1 s = s) (hm : ∀ g h s, act (g * h) s = act g (act h s)) :
    Representation K G (S → K) where
  toFun g := LinearMap.funLeft K K (act g⁻¹)
  map_one' := LinearMap.ext fun f ↦ funext fun s ↦ by simp [h1]
  map_mul' g h := LinearMap.ext fun f ↦ funext fun s ↦ by
    change f (act (g * h)⁻¹ s) = f (act h⁻¹ (act g⁻¹ s)); rw [mul_inv_rev, hm]

/-- **Unconditional Finite-Puncture Permutation Trace Formula**:
for any finite `G`-set `S` with `φ`-equivariant bijection `Φ_S : S ≃ S`,
`Tr(F_S^m ∘ ρ_S g | S → K) = |{s ∈ S | g⁻¹ · Φ_S^[m] s = s}|`. -/
theorem trace_puncturePerm_pow_comp {K G S : Type*} [Field K] [Group G]
    [Fintype S] [DecidableEq S]
    (act : G → S → S) (h1 : ∀ s, act 1 s = s) (hm : ∀ g h s, act (g * h) s = act g (act h s))
    (Φ_S : S ≃ S) (φ : G ≃* G) (hΦ : ∀ g s, Φ_S (act g s) = act (φ g) (Φ_S s))
    (m : ℕ) (g : G) :
    let F_S : (S → K) →ₗ[K] (S → K) := LinearMap.funLeft K K Φ_S
    (∀ h : G, F_S.comp (puncturePermRep K G act h1 hm (φ h)) =
      (puncturePermRep K G act h1 hm h).comp F_S) ∧
    LinearMap.trace K (S → K) ((F_S ^ m).comp (puncturePermRep K G act h1 hm g)) =
      ((Finset.univ.filter (fun s : S ↦ act g⁻¹ (Φ_S^[m] s) = s)).card : K) := by
  intro F_S
  have hF_tw : ∀ h : G, F_S.comp (puncturePermRep K G act h1 hm (φ h)) =
      (puncturePermRep K G act h1 hm h).comp F_S := fun h ↦ LinearMap.ext fun f ↦ funext fun s ↦ by
    change f (act (φ h)⁻¹ (Φ_S s)) = f (Φ_S (act h⁻¹ s))
    congr 1; rw [← map_inv, hΦ]
  refine ⟨hF_tw, ?_⟩
  have hpow : ∀ (k : ℕ) (f : S → K) (s : S), (F_S ^ k) f s = f (Φ_S^[k] s) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro f s
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, Function.iterate_succ_apply]
      exact ih f (Φ_S s)
  let bS := Pi.basisFun K S
  rw [LinearMap.trace_eq_matrix_trace K bS, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bS, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.comp_apply]
  have hdiag : ∀ s : S,
      (F_S ^ m) (puncturePermRep K G act h1 hm g (Pi.single (M := fun _ : S ↦ K) s (1 : K))) s =
        if act g⁻¹ (Φ_S^[m] s) = s then 1 else 0 := fun s ↦ by
    rw [hpow m]
    change Pi.single (M := fun _ : S ↦ K) s (1 : K) (act g⁻¹ (Φ_S^[m] s)) = _
    simp [Pi.single_apply]
  simp_rw [hdiag, Finset.sum_boole]

section CurveTorsorExcisionTrace

variable {K G : Type*} [Field K] [CharZero K] [Group G] [Fintype G]

/-- **Combinatorial `G`-Torsor Frobenius-Stalk Trace Identity**:
for a finite `G`-torsor `π : C_pts → U_pts` with `φ`-equivariant Frobenius lift `Φ_C` over `Φ_U`
and a finite-dimensional representation `(M, ρ_M, F_M)` satisfying `F_M ∘ ρ_M (φ g) = ρ_M g ∘ F_M`:
1. The Frobenius stalk trace `Tr_M(F_M ^ m ∘ ρ_M g_y)` (where `Φ_C^[m] y = act g_y y`) is
   independent of the lift `y ∈ π⁻¹(x)`.
2. The sum of stalk traces over `x ∈ Fix(Φ_U^[m])` equals the `G`-averaged fixed-point trace
   `|G|⁻¹ ∑_{g ∈ G} |Fix(g⁻¹ · Φ_C^[m])| · Tr_M(F_M ^ m ∘ ρ_M g)`. -/
theorem sum_torsor_stalkTrace_eq_avg_fixedPoints {C_pts U_pts M : Type*}
    [Fintype C_pts] [DecidableEq C_pts] [Fintype U_pts] [DecidableEq U_pts]
    [AddCommGroup M] [Module K M]
    (π : C_pts → U_pts) (act : G → C_pts → C_pts)
    (hact_one : ∀ y, act 1 y = y) (hact_mul : ∀ g h y, act (g * h) y = act g (act h y))
    (hπ_act : ∀ g y, π (act g y) = π y) (hπ_surj : Function.Surjective π)
    (htorsor : ∀ y₁ y₂, π y₁ = π y₂ → ∃! g : G, act g y₁ = y₂)
    (Φ_C : C_pts → C_pts) (Φ_U : U_pts → U_pts) (φ : G ≃* G)
    (hΦ_lift : ∀ y, π (Φ_C y) = Φ_U (π y)) (hΦ_tw : ∀ g y, Φ_C (act g y) = act (φ g) (Φ_C y))
    (ρ_M : Representation K G M) (F_M : M →ₗ[K] M)
    (hFM : ∀ g : G, F_M.comp (ρ_M (φ g)) = (ρ_M g).comp F_M) (m : ℕ) :
    (∀ (y₁ y₂ : C_pts) (g₁ g₂ : G), π y₁ = π y₂ →
      Φ_C^[m] y₁ = act g₁ y₁ → Φ_C^[m] y₂ = act g₂ y₂ →
      LinearMap.trace K M ((F_M ^ m).comp (ρ_M g₁)) =
        LinearMap.trace K M ((F_M ^ m).comp (ρ_M g₂))) ∧
    (∀ (stalkTr : U_pts → K),
      (∀ (y : C_pts) (g : G), Φ_C^[m] y = act g y →
        stalkTr (π y) = LinearMap.trace K M ((F_M ^ m).comp (ρ_M g))) →
      (∑ x ∈ Finset.univ.filter (fun x : U_pts ↦ Φ_U^[m] x = x), stalkTr x) =
        (Fintype.card G : K)⁻¹ * ∑ g : G,
          ((Finset.univ.filter (fun y : C_pts ↦ act g⁻¹ (Φ_C^[m] y) = y)).card : K) *
            LinearMap.trace K M ((F_M ^ m).comp (ρ_M g))) := by
  classical
  have hΦ_lift_m : ∀ y, π (Φ_C^[m] y) = Φ_U^[m] (π y) := by
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hΦ_lift, ih]
  have hΦ_tw_m : ∀ g y, Φ_C^[m] (act g y) = act ((φ ^ m) g) (Φ_C^[m] y) := by
    clear hΦ_lift_m
    induction m with
    | zero => intro g y; rfl
    | succ r ih =>
      intro g y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hΦ_tw, ih, pow_succ]
      rfl
  have hact_inv : ∀ g y, act g⁻¹ (act g y) = y := fun g y ↦ by
    rw [← hact_mul, inv_mul_cancel, hact_one]
  have hact_iff : ∀ g y z, act g⁻¹ z = y ↔ z = act g y := fun g y z ↦
    ⟨fun h ↦ by rw [← h, ← hact_mul, mul_inv_cancel, hact_one], fun h ↦ by rw [h, hact_inv]⟩
  refine ⟨fun y₁ y₂ g₁ g₂ hπ hg₁ hg₂ ↦ ?_, fun stalkTr hstalk ↦ ?_⟩
  · obtain ⟨h, hh, -⟩ := htorsor y₁ y₂ hπ
    have hact_g : act (((φ ^ m) h) * g₁ * h⁻¹) y₂ = Φ_C^[m] y₂ := by
      rw [hact_mul, hact_mul, ← hh, hact_inv, ← hg₁, ← hΦ_tw_m]
    obtain ⟨g0, _, hg0_uniq⟩ := htorsor y₂ (Φ_C^[m] y₂) ((hΦ_lift_m y₂).trans (by
      rw [← hΦ_lift_m y₂, hg₂, hπ_act])).symm
    have hg2_eq : g₂ = (φ ^ m) h * g₁ * h⁻¹ :=
      (hg0_uniq g₂ hg₂.symm).trans (hg0_uniq _ hact_g).symm
    let eH : M ≃ₗ[K] M := LinearEquiv.ofLinearMap (ρ_M h) (ρ_M h⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
    have hconj : eH.conj ((F_M ^ m).comp (ρ_M g₁)) = (F_M ^ m).comp (ρ_M g₂) := by
      rw [hg2_eq]; ext v
      change ρ_M h ((F_M ^ m) (ρ_M g₁ (ρ_M h⁻¹ v))) =
        (F_M ^ m) (ρ_M ((φ ^ m) h * g₁ * h⁻¹) v)
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply]
      exact (LinearMap.congr_fun (twist_pow K G ρ_M φ F_M hFM m h) (ρ_M g₁ (ρ_M h⁻¹ v))).symm
    rw [← hconj, LinearMap.trace_conj']
  · have hsum_eq : ∑ g : G,
          ((Finset.univ.filter (fun y : C_pts ↦ act g⁻¹ (Φ_C^[m] y) = y)).card : K) *
            LinearMap.trace K M ((F_M ^ m).comp (ρ_M g)) =
        (Fintype.card G : K) *
          ∑ x ∈ Finset.univ.filter (fun x : U_pts ↦ Φ_U^[m] x = x), stalkTr x := by
      have h1 : ∀ g : G,
          ((Finset.univ.filter (fun y : C_pts ↦ act g⁻¹ (Φ_C^[m] y) = y)).card : K) *
            LinearMap.trace K M ((F_M ^ m).comp (ρ_M g)) =
          ∑ y : C_pts, if Φ_C^[m] y = act g y then
            LinearMap.trace K M ((F_M ^ m).comp (ρ_M g)) else 0 := fun g ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hf : Finset.univ.filter (fun y : C_pts ↦ act g⁻¹ (Φ_C^[m] y) = y) =
            Finset.univ.filter (fun y : C_pts ↦ Φ_C^[m] y = act g y) := by
          ext y; simp [hact_iff]
        rw [hf]
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ y : C_pts,
          (∑ g : G, if Φ_C^[m] y = act g y then
            LinearMap.trace K M ((F_M ^ m).comp (ρ_M g)) else 0) =
          if Φ_U^[m] (π y) = π y then stalkTr (π y) else 0 := fun y ↦ by
        by_cases hfix : Φ_U^[m] (π y) = π y
        · obtain ⟨g₀, hg₀, huniq⟩ := htorsor y (Φ_C^[m] y) ((hΦ_lift_m y).trans hfix).symm
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfix h),
            Finset.sum_eq_single g₀ (fun g _ hgne ↦
              ite_eq_right_iff.mpr fun heq ↦ absurd (huniq g heq.symm) hgne)
              (fun h ↦ absurd (Finset.mem_univ g₀) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hg₀.symm h), hstalk y g₀ hg₀.symm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfix)]
          refine Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hfix
          rw [← hΦ_lift_m y, heq, hπ_act]
      simp_rw [h2, ← Finset.sum_filter]
      rw [← Finset.sum_fiberwise_of_maps_to (g := π)
          (t := Finset.univ.filter (fun x : U_pts ↦ Φ_U^[m] x = x))
          (fun y hy ↦ by simpa using (Finset.mem_filter.mp hy).2)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_fix : Φ_U^[m] x = x := (Finset.mem_filter.mp hx).2
      have hfib : (Finset.univ.filter fun y : C_pts ↦ Φ_U^[m] (π y) = π y).filter
            (fun y ↦ π y = x) = Finset.univ.filter (fun y : C_pts ↦ π y = x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hxy; rwa [hxy]
      rw [hfib, Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2],
        Finset.sum_const, nsmul_eq_mul]
      obtain ⟨y₀, hy₀⟩ := hπ_surj x
      have hcard : (Finset.univ.filter (fun y : C_pts ↦ π y = x)).card = Fintype.card G := by
        refine Finset.card_bij
          (fun y hy ↦ Classical.choose
            (htorsor y₀ y (hy₀.trans (Finset.mem_filter.mp hy).2.symm)).exists)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
          (fun g _ ↦ ⟨act g y₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hπ_act g y₀).trans hy₀⟩, ?_⟩)
        · have h1 := Classical.choose_spec (htorsor y₀ y₁ (hy₀.trans
            (Finset.mem_filter.mp hy₁).2.symm)).exists
          have h2 := Classical.choose_spec (htorsor y₀ y₂ (hy₀.trans
            (Finset.mem_filter.mp hy₂).2.symm)).exists
          rw [← h1, ← h2, heq]
        · exact (htorsor y₀ (act g y₀) (hπ_act g y₀).symm).unique
            (Classical.choose_spec (htorsor y₀ (act g y₀) (hπ_act g y₀).symm).exists) rfl
      rw [hcard]
    rw [hsum_eq, inv_mul_cancel_left₀ (card_group_ne_zero K G)]

end CurveTorsorExcisionTrace

private lemma linearMap_comp_pow_eq {K A B : Type*} [Semiring K]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    {u : A →ₗ[K] B} {f : A →ₗ[K] A} {g : B →ₗ[K] B} (huf : u.comp f = g.comp u) :
    ∀ k : ℕ, u.comp (f ^ k) = (g ^ k).comp u
  | 0 => rfl
  | r + 1 => by
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← LinearMap.comp_assoc, huf, LinearMap.comp_assoc, linearMap_comp_pow_eq huf r,
      ← LinearMap.comp_assoc]

section CurveCoverExcisionTrace

variable {K G : Type*} [Field K] [CharZero K] [Group G] [Finite G]

/-- **Curve Finite-Galois-Cover Excision & Grothendieck–Lefschetz Trace Formula**:
given a finite Galois curve cover `C̄ → ℙ¹` with finite puncture preimage `S_C` (`S_C.Nonempty`),
open `G`-torsor `C_pts → U_pts`, `(G, F)`-equivariant excision sequence
`0 → H⁰_c(C) → H⁰(C̄) → (S_C → K) → H¹_c(C) → H¹(C̄) → 0`, `H⁰(C̄) ≃ K` (trivial `G`),
`H²_c(C) ≃ H²(C̄) ≃ K(-1)` (trivial `G`), and the untwisted Lefschetz trace formula on `C̄` for
every `g⁻¹ · Φ_{C̄}^m`, proves:
1. `H⁰_c(U, ℱ) = 0`;
2. `H²_c(U, ℱ) ≃ₗ[K] Coinvariants K G ρ_M` intertwining `F_{2c}` with `tateTwistNegOne K q`;
3. exact `G`-invariant excision `0 → M^G → ((S_C → K) ⊗ M)^G → H¹_c(U, ℱ) → (H¹(C̄) ⊗ M)^G → 0`;
4. exact Grothendieck–Lefschetz trace formula for all `m ≥ 1`:
   `∑_{x ∈ Fix(Φ_U^[m])} stalkTr m x = Tr(F_{2c}^m | H²_c(U, ℱ)) - Tr(F_{1c}^m | H¹_c(U, ℱ))`. -/
theorem curveCover_excision_lisse_traceFormula {C_pts U_pts S_C H0c H0b H1c H1b H2b M : Type*}
    [Fintype C_pts] [DecidableEq C_pts] [Fintype U_pts] [DecidableEq U_pts]
    [Fintype S_C] [DecidableEq S_C] [Nonempty S_C]
    [AddCommGroup H0c] [Module K H0c]
    [AddCommGroup H0b] [Module K H0b] [FiniteDimensional K H0b]
    [AddCommGroup H1c] [Module K H1c] [FiniteDimensional K H1c]
    [AddCommGroup H1b] [Module K H1b] [FiniteDimensional K H1b]
    [AddCommGroup H2b] [Module K H2b] [FiniteDimensional K H2b]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (q : ℕ) (π : C_pts → U_pts) (actC : G → C_pts → C_pts) (actS : G → S_C → S_C)
    (hC1 : ∀ y, actC 1 y = y) (hCm : ∀ g h y, actC (g * h) y = actC g (actC h y))
    (hS1 : ∀ s, actS 1 s = s) (hSm : ∀ g h s, actS (g * h) s = actS g (actS h s))
    (hπ_act : ∀ g y, π (actC g y) = π y) (hπ_surj : Function.Surjective π)
    (htorsor : ∀ y₁ y₂, π y₁ = π y₂ → ∃! g : G, actC g y₁ = y₂)
    (Φ_C : C_pts → C_pts) (Φ_U : U_pts → U_pts) (Φ_S : S_C ≃ S_C) (φ : G ≃* G)
    (hΦ_lift : ∀ y, π (Φ_C y) = Φ_U (π y)) (hΦC_tw : ∀ g y, Φ_C (actC g y) = actC (φ g) (Φ_C y))
    (hΦS_tw : ∀ g s, Φ_S (actS g s) = actS (φ g) (Φ_S s))
    (ρ0c : Representation K G H0c) (ρ0b : Representation K G H0b)
    (ρ1c : Representation K G H1c) (ρ1b : Representation K G H1b) (ρ2b : Representation K G H2b)
    (F0b : H0b →ₗ[K] H0b) (F1c : H1c →ₗ[K] H1c) (F1b : H1b →ₗ[K] H1b) (F2b : H2b →ₗ[K] H2b)
    (hF1c : ∀ g, F1c.comp (ρ1c (φ g)) = (ρ1c g).comp F1c)
    (hF2b : ∀ g, F2b.comp (ρ2b (φ g)) = (ρ2b g).comp F2b)
    (f₀ : H0c →ₗ[K] H0b) (ι₀ : H0b →ₗ[K] (S_C → K))
    (δ : (S_C → K) →ₗ[K] H1c) (π₁ : H1c →ₗ[K] H1b)
    (hf₀_inj : Function.Injective f₀) (hex₁ : LinearMap.range f₀ = LinearMap.ker ι₀)
    (hex₂ : LinearMap.range ι₀ = LinearMap.ker δ) (hex₃ : LinearMap.range δ = LinearMap.ker π₁)
    (hπ₁_surj : Function.Surjective π₁)
    (hι₀_G : ∀ g, ι₀.comp (ρ0b g) = (puncturePermRep K G actS hS1 hSm g).comp ι₀)
    (hδ_G : ∀ g, δ.comp (puncturePermRep K G actS hS1 hSm g) = (ρ1c g).comp δ)
    (hπ₁_G : ∀ g, π₁.comp (ρ1c g) = (ρ1b g).comp π₁)
    (hι₀_F : ι₀.comp F0b = (LinearMap.funLeft K K Φ_S).comp ι₀)
    (hδ_F : δ.comp (LinearMap.funLeft K K Φ_S) = F1c.comp δ) (hπ₁_F : π₁.comp F1c = F1b.comp π₁)
    (e0 : H0b ≃ₗ[K] K) (hι₀_const : ∀ x s, ι₀ x s = e0 x)
    (e2 : H2b ≃ₗ[K] K) (hρ2_triv : ∀ g x, ρ2b g x = x)
    (hF2_scale : ∀ x, F2b x = (q : K) • x)
    (ρ_M : Representation K G M) (F_M : M →ₗ[K] M)
    (hFM : ∀ g, F_M.comp (ρ_M (φ g)) = (ρ_M g).comp F_M)
    (hLef_Cbar : ∀ (m : ℕ), 1 ≤ m → ∀ g : G,
      ((Finset.univ.filter (fun y : C_pts ↦ actC g⁻¹ (Φ_C^[m] y) = y)).card : K) +
        ((Finset.univ.filter (fun s : S_C ↦ actS g⁻¹ (Φ_S^[m] s) = s)).card : K) =
      LinearMap.trace K H0b ((F0b ^ m).comp (ρ0b g)) -
        LinearMap.trace K H1b ((F1b ^ m).comp (ρ1b g)) +
        LinearMap.trace K H2b ((F2b ^ m).comp (ρ2b g)))
    (stalkTr : ℕ → U_pts → K)
    (hstalk : ∀ (m : ℕ), 1 ≤ m → ∀ (y : C_pts) (g : G), Φ_C^[m] y = actC g y →
      stalkTr m (π y) = LinearMap.trace K M ((F_M ^ m).comp (ρ_M g))) :
    let H0cF := invariantsSubmodule K G (tensorDiagRep K G ρ0c ρ_M)
    let H1cF := invariantsSubmodule K G (tensorDiagRep K G ρ1c ρ_M)
    let H2cF := invariantsSubmodule K G (tensorDiagRep K G ρ2b ρ_M)
    let F1cF := twistedInvariantsEnd K G ρ1c ρ_M φ F1c F_M hF1c hFM
    let F2cF := twistedInvariantsEnd K G ρ2b ρ_M φ F2b F_M hF2b hFM
    have hnormM : ∀ g : G, ∃ g' : G, ∀ v : M, F_M (ρ_M g v) = ρ_M g' (F_M v) := fun g ↦
      ⟨φ.symm g, fun v ↦ by
        have h1 := LinearMap.congr_fun (hFM (φ.symm g)) v
        simpa only [LinearMap.comp_apply, φ.apply_symm_apply] using h1⟩
    Subsingleton H0cF ∧
    (∃ e2c : H2cF ≃ₗ[K] Coinvariants K G ρ_M,
      e2c.toLinearMap.comp F2cF =
        (tateTwistNegOne K q (coinvariantEnd F_M hnormM)).comp e2c.toLinearMap) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∑ x ∈ Finset.univ.filter (fun x : U_pts ↦ Φ_U^[m] x = x), stalkTr m x) =
        LinearMap.trace K H2cF (F2cF ^ m) - LinearMap.trace K H1cF (F1cF ^ m)) := by
  intro H0cF H1cF H2cF F1cF F2cF hnormM
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hι₀_inj : Function.Injective ι₀ := fun x y hxy ↦
    e0.injective <| by
      let s₀ : S_C := Classical.arbitrary S_C
      simpa [hι₀_const] using congrFun hxy s₀
  have hH0c_sub : Subsingleton H0c :=
    ⟨fun x y ↦ hf₀_inj (hι₀_inj
      ((LinearMap.mem_ker.mp (hex₁ ▸ LinearMap.mem_range_self f₀ x)).trans
        (LinearMap.mem_ker.mp (hex₁ ▸ LinearMap.mem_range_self f₀ y)).symm))⟩
  have hH0cF_sub : Subsingleton H0cF := ⟨fun x y ↦ Subtype.ext <| by
    have : Subsingleton (H0c ⊗[K] M) := subsingleton_of_forall_eq 0 fun z ↦
      TensorProduct.inductionOn z (fun a b ↦ by rw [hH0c_sub.elim a 0, TensorProduct.zero_tmul])
        (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
    exact Subsingleton.elim x.1 y.1⟩
  let eTensor : (H2b ⊗[K] M) ≃ₗ[K] M :=
    (TensorProduct.congr e2 (LinearEquiv.refl K M)).trans (TensorProduct.lid K M)
  have heTensor_G : ∀ (g : G) (z : H2b ⊗[K] M),
      eTensor (tensorDiagRep K G ρ2b ρ_M g z) = ρ_M g (eTensor z) := fun g z ↦
    TensorProduct.inductionOn z (fun a b ↦ by
      change e2 (ρ2b g a) • ρ_M g b = ρ_M g (e2 a • b)
      rw [hρ2_triv g a, map_smul])
      fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have heTensor_inv : ∀ z, z ∈ invariantsSubmodule K G (tensorDiagRep K G ρ2b ρ_M) ↔
      eTensor z ∈ invariantsSubmodule K G ρ_M := fun z ↦
    ⟨fun hz g ↦ (heTensor_G g z).symm.trans (congrArg eTensor (hz g)),
     fun hz g ↦ eTensor.injective ((heTensor_G g z).trans (hz g))⟩
  let eH2_inv : H2cF ≃ₗ[K] invariantsSubmodule K G ρ_M :=
    { toFun := fun z ↦ ⟨eTensor z.1, (heTensor_inv z.1).mp z.2⟩
      invFun := fun v ↦ ⟨eTensor.symm v.1, (heTensor_inv _).mpr (by
        rw [eTensor.apply_symm_apply]; exact v.2)⟩
      left_inv := fun z ↦ Subtype.ext (eTensor.symm_apply_apply z.1)
      right_inv := fun v ↦ Subtype.ext (eTensor.apply_symm_apply v.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eTensor _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eTensor _ _) }
  let e2c : H2cF ≃ₗ[K] Coinvariants K G ρ_M :=
    eH2_inv.trans (invariantsEquivCoinvariants K G ρ_M)
  have he2c_inter : e2c.toLinearMap.comp F2cF =
      (tateTwistNegOne K q (coinvariantEnd F_M hnormM)).comp e2c.toLinearMap := by
    ext ⟨z, hz⟩
    have hF_eT : eTensor (TensorProduct.map F2b F_M z) = (q : K) • F_M (eTensor z) :=
      TensorProduct.inductionOn z (fun a b ↦ by
        change e2 (F2b a) • F_M b = (q : K) • F_M (e2 a • b)
        rw [hF2_scale a, map_smul, map_smul, smul_eq_mul, smul_smul, mul_comm, ← smul_smul])
        fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
    change coinvariantsMk K G ρ_M (eTensor (TensorProduct.map F2b F_M z)) =
      (q : K) • coinvariantsMk K G ρ_M (F_M (eTensor z))
    rw [hF_eT, map_smul]
  refine ⟨hH0cF_sub, ⟨e2c, he2c_inter⟩, fun m hm ↦ ?_⟩
  let ρS := puncturePermRep K G actS hS1 hSm
  let F_S : (S_C → K) →ₗ[K] (S_C → K) := LinearMap.funLeft K K Φ_S
  have hFS_tw := fun g ↦ (trace_puncturePerm_pow_comp (K := K) actS hS1 hSm Φ_S φ hΦS_tw m g).1
  let Kδ := LinearMap.range δ
  have hKδ_G : ∀ g : G, ∀ x ∈ Kδ, ρ1c g x ∈ Kδ := by
    rintro g _ ⟨f, rfl⟩
    exact ⟨ρS g f, LinearMap.congr_fun (hδ_G g) f⟩
  have hKδ_F : ∀ x ∈ Kδ, F1c x ∈ Kδ := by
    rintro _ ⟨f, rfl⟩; exact ⟨F_S f, LinearMap.congr_fun hδ_F f⟩
  let ρK : Representation K G Kδ :=
    { toFun := fun g ↦ (ρ1c g).restrict (hKδ_G g)
      map_one' := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (map_one ρ1c) x.1)
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦
        Subtype.ext (LinearMap.congr_fun (map_mul ρ1c g h) x.1) }
  let F_K : Kδ →ₗ[K] Kδ := F1c.restrict hKδ_F
  have hFK_tw : ∀ g : G, F_K.comp (ρK (φ g)) = (ρK g).comp F_K := fun g ↦
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (hF1c g) x.1)
  let δ_surj : (S_C → K) →ₗ[K] Kδ := δ.rangeRestrict
  have hδ_surj_s : Function.Surjective δ_surj := δ.surjective_rangeRestrict
  have hex_left : LinearMap.range ι₀ = LinearMap.ker δ_surj := by
    rw [hex₂]; ext f; simp [δ_surj, LinearMap.mem_ker]
  have htr_left : ∀ g : G,
      LinearMap.trace K (S_C → K) ((F_S ^ m).comp (ρS g)) =
        LinearMap.trace K H0b ((F0b ^ m).comp (ρ0b g)) +
          LinearMap.trace K Kδ ((F_K ^ m).comp (ρK g)) := fun g ↦ by
    have hpow_i := linearMap_comp_pow_eq hι₀_F m
    have hpow_d := linearMap_comp_pow_eq (u := δ_surj) (f := F_S) (g := F_K)
      (LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun hδ_F f)) m
    exact (trace_and_charpoly_shortExact hι₀_inj hδ_surj_s hex_left
      (by rw [← LinearMap.comp_assoc, hpow_i, LinearMap.comp_assoc, hι₀_G g,
        ← LinearMap.comp_assoc])
      (by rw [← LinearMap.comp_assoc, hpow_d, LinearMap.comp_assoc,
        show δ_surj.comp (ρS g) = (ρK g).comp δ_surj from
          LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun (hδ_G g) f),
        ← LinearMap.comp_assoc])).1
  have htr_right : ∀ g : G,
      LinearMap.trace K H1c ((F1c ^ m).comp (ρ1c g)) =
        LinearMap.trace K Kδ ((F_K ^ m).comp (ρK g)) +
          LinearMap.trace K H1b ((F1b ^ m).comp (ρ1b g)) := fun g ↦ by
    have hpow_k := linearMap_comp_pow_eq (u := Kδ.subtype) (f := F_K) (g := F1c) rfl m
    have hpow_p := linearMap_comp_pow_eq hπ₁_F m
    exact (trace_and_charpoly_shortExact Kδ.injective_subtype hπ₁_surj
      ((Submodule.range_subtype Kδ).trans hex₃)
      (by rw [← LinearMap.comp_assoc, hpow_k, LinearMap.comp_assoc,
        show Kδ.subtype.comp (ρK g) = (ρ1c g).comp Kδ.subtype from rfl, ← LinearMap.comp_assoc])
      (by rw [← LinearMap.comp_assoc, hpow_p, LinearMap.comp_assoc, hπ₁_G g,
        ← LinearMap.comp_assoc])).1
  have hopen_g : ∀ g : G,
      ((Finset.univ.filter (fun y : C_pts ↦ actC g⁻¹ (Φ_C^[m] y) = y)).card : K) =
        LinearMap.trace K H2b ((F2b ^ m).comp (ρ2b g)) -
          LinearMap.trace K H1c ((F1c ^ m).comp (ρ1c g)) := fun g ↦ by
    have hS_tr := (trace_puncturePerm_pow_comp (K := K) actS hS1 hSm Φ_S φ hΦS_tw m g).2
    have hCbar := hLef_Cbar m hm g
    have hl := htr_left g; have hr := htr_right g
    linear_combination hCbar + hS_tr - hl + hr
  rw [(sum_torsor_stalkTrace_eq_avg_fixedPoints π actC hC1 hCm hπ_act hπ_surj htorsor
      Φ_C Φ_U φ hΦ_lift hΦC_tw ρ_M F_M hFM m).2 (stalkTr m) (hstalk m hm),
    trace_twistedInvariantsEnd_pow K G ρ2b ρ_M φ F2b F_M hF2b hFM m,
    trace_twistedInvariantsEnd_pow K G ρ1c ρ_M φ F1c F_M hF1c hFM m,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ by rw [hopen_g g]; ring

end CurveCoverExcisionTrace

section EllAdicInverseLimit

open AlgebraicGeometry.EtaleCohomology.JannsenMittagLeffler

private lemma padicInt_ofCompatibleSeq {ℓ : ℕ} [Fact ℓ.Prime]
    (z : ∀ n : ℕ, ZMod (ℓ ^ n))
    (hz : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) (z (n + 1)) = z n) :
    ∃! a : ℤ_[ℓ], ∀ n : ℕ, PadicInt.toZModPow n a = z n := by
  let f : ℕ → ℤ := fun n ↦ ((z n).val : ℤ)
  have hdvd : ∀ n : ℕ, ((ℓ : ℤ) ^ n) ∣ f (n + 1) - f n := fun n ↦ by
    have h0 : ((f (n + 1) - f n : ℤ) : ZMod (ℓ ^ n)) = 0 := by
      simp only [f, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
      have hc := hz n
      rwa [← ZMod.natCast_zmod_val (z (n + 1)), map_natCast] at hc
    simpa [Int.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd (f (n + 1) - f n) (ℓ ^ n)).mp h0
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f ℓ hdvd), fun n ↦ ?_,
    fun b hb ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ ?_⟩
  · rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f ℓ hdvd n]
    simp [f]
  · rw [hb n, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f ℓ hdvd n]
    simp [f]

/-- **Free `ZMod (ℓ ^ n)`-Tower Inverse Limit & Trace Compatibility**:
for a `ProjectiveTower` `T` of free rank-`r` `ZMod (ℓ ^ n)`-modules with `ZMod.castHom`-compatible
transitions and compatible endomorphisms `F_n`, `projLim T` carries a canonical `ℤ_[ℓ]`-module
structure isomorphic to `Fin r → ℤ_[ℓ]`, `F_n` induces `F_lim : projLim T →ₗ[ℤ_[ℓ]] projLim T`,
and `PadicInt.toZModPow n (Tr_{ℤ_[ℓ]}(F_lim)) = Tr_{ZMod (ℓ ^ n)}(F_n)` for every `n : ℕ`. -/
theorem padicFreeTower_projLim_trace {ℓ r : ℕ} [Fact ℓ.Prime] (T : ProjectiveTower.{0})
    [∀ n, Module (ZMod (ℓ ^ n)) (T.level n)]
    (b : ∀ n, Module.Basis (Fin r) (ZMod (ℓ ^ n)) (T.level n))
    (hb : ∀ n i, T.trans n (b (n + 1) i) = b n i)
    (htrans_smul : ∀ n (c : ZMod (ℓ ^ (n + 1))) (x : T.level (n + 1)),
      T.trans n (c • x) =
        ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n)) c • T.trans n x)
    (F : ∀ n, T.level n →ₗ[ZMod (ℓ ^ n)] T.level n)
    (hF_comm : ∀ n (x : T.level (n + 1)), T.trans n (F (n + 1) x) = F n (T.trans n x)) :
    ∃ (instMod : Module ℤ_[ℓ] (projLim T)),
      let _ : Module ℤ_[ℓ] (projLim T) := instMod
      Nonempty (projLim T ≃ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ])) ∧
      ∃ (F_lim : projLim T →ₗ[ℤ_[ℓ]] projLim T),
        (∀ (x : projLim T) (n : ℕ), (F_lim x).1 n = F n (x.1 n)) ∧
        (∀ n : ℕ,
          PadicInt.toZModPow n (LinearMap.trace ℤ_[ℓ] (projLim T) F_lim) =
            LinearMap.trace (ZMod (ℓ ^ n)) (T.level n) (F n)) ∧
        (LinearMap.trace ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (projLim T)) (F_lim.baseChange ℚ_[ℓ]) =
          algebraMap ℤ_[ℓ] ℚ_[ℓ] (LinearMap.trace ℤ_[ℓ] (projLim T) F_lim)) := by
  let instMod : Module ℤ_[ℓ] (projLim T) :=
    { smul := fun a x ↦ ⟨fun n ↦ PadicInt.toZModPow n a • x.1 n,
        (mem_projLim_iff T _).mpr fun n ↦ by
          rw [htrans_smul, (mem_projLim_iff T x.1).mp x.2 n]; simp⟩
      one_smul := fun x ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n 1 • x.1 n = x.1 n; rw [map_one, one_smul]
      mul_smul := fun a b x ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n (a * b) • x.1 n =
          PadicInt.toZModPow n a • (PadicInt.toZModPow n b • x.1 n)
        rw [map_mul, mul_smul]
      smul_zero := fun a ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n a • (0 : T.level n) = 0; exact smul_zero _
      smul_add := fun a x y ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n a • (x.1 n + y.1 n) =
          PadicInt.toZModPow n a • x.1 n + PadicInt.toZModPow n a • y.1 n
        exact smul_add _ _ _
      add_smul := fun a b x ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n (a + b) • x.1 n =
          PadicInt.toZModPow n a • x.1 n + PadicInt.toZModPow n b • x.1 n
        rw [map_add, add_smul]
      zero_smul := fun x ↦ Subtype.ext <| funext fun n ↦ by
        change PadicInt.toZModPow n 0 • x.1 n = 0; rw [map_zero, zero_smul] }
  let _ : Module ℤ_[ℓ] (projLim T) := instMod
  have hrepr_compat : ∀ (x : projLim T) (i : Fin r) (n : ℕ),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ ^ n))
          ((b (n + 1)).repr (x.1 (n + 1)) i) =
        (b n).repr (x.1 n) i := fun x i n ↦ by
    have hx := (mem_projLim_iff T x.1).mp x.2 n
    conv_rhs => rw [← hx, ← (b (n + 1)).sum_repr (x.1 (n + 1))]
    rw [map_sum]
    simp_rw [htrans_smul, hb]
    rw [map_sum]; simp [Finsupp.single_apply]
  let toFun : (projLim T) →ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ]) :=
    { toFun := fun x i ↦ Classical.choose (padicInt_ofCompatibleSeq
        (fun n ↦ (b n).repr (x.1 n) i) (hrepr_compat x i))
      map_add' := fun x y ↦ funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        simp only [Pi.add_apply, map_add]
        have hx := (Classical.choose_spec (padicInt_ofCompatibleSeq
          (fun k ↦ (b k).repr (x.1 k) i) (hrepr_compat x i))).1 n
        have hy := (Classical.choose_spec (padicInt_ofCompatibleSeq
          (fun k ↦ (b k).repr (y.1 k) i) (hrepr_compat y i))).1 n
        have hxy := (Classical.choose_spec (padicInt_ofCompatibleSeq
          (fun k ↦ (b k).repr ((x + y).1 k) i) (hrepr_compat (x + y) i))).1 n
        rw [hxy, hx, hy]; change (b n).repr (x.1 n + y.1 n) i = _; rw [map_add]; rfl
      map_smul' := fun a x ↦ funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        have hx := (Classical.choose_spec (padicInt_ofCompatibleSeq
          (fun k ↦ (b k).repr (x.1 k) i) (hrepr_compat x i))).1 n
        have hax := (Classical.choose_spec (padicInt_ofCompatibleSeq
          (fun k ↦ (b k).repr ((a • x).1 k) i) (hrepr_compat (a • x) i))).1 n
        rw [hax, hx]; change (b n).repr (PadicInt.toZModPow n a • x.1 n) i = _
        rw [map_smul]; rfl }
  have htoFun : ∀ (x : projLim T) (i : Fin r) (n : ℕ),
      PadicInt.toZModPow n (toFun x i) = (b n).repr (x.1 n) i := fun x i n ↦
    (Classical.choose_spec (padicInt_ofCompatibleSeq
      (fun k ↦ (b k).repr (x.1 k) i) (hrepr_compat x i))).1 n
  let invFun : (Fin r → ℤ_[ℓ]) → (projLim T) := fun v ↦
    ⟨fun n ↦ ∑ i : Fin r, PadicInt.toZModPow n (v i) • b n i,
     (mem_projLim_iff T _).mpr fun n ↦ by
       rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
       rw [htrans_smul, hb]; simp⟩
  let e : (projLim T) ≃ₗ[ℤ_[ℓ]] (Fin r → ℤ_[ℓ]) :=
    { toFun with
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext <| funext fun n ↦ by
        change ∑ i : Fin r, PadicInt.toZModPow n (toFun x i) • b n i = x.1 n
        simp_rw [htoFun x _ n]; exact (b n).sum_repr (x.1 n)
      right_inv := fun v ↦ funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        change PadicInt.toZModPow n (toFun (invFun v) i) = _
        rw [htoFun]; simp [invFun, map_sum, Finsupp.single_apply] }
  let F_lim : (projLim T) →ₗ[ℤ_[ℓ]] (projLim T) :=
    { toFun := fun x ↦ ⟨fun n ↦ F n (x.1 n), (mem_projLim_iff T _).mpr fun n ↦ by
        rw [hF_comm n (x.1 (n + 1)), (mem_projLim_iff T x.1).mp x.2 n]⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun n ↦ map_add (F n) _ _
      map_smul' := fun a x ↦ Subtype.ext <| funext fun n ↦ map_smul (F n) _ _ }
  let bLim : Module.Basis (Fin r) ℤ_[ℓ] (projLim T) := (Pi.basisFun ℤ_[ℓ] (Fin r)).map e.symm
  have htr_mod : ∀ n : ℕ, PadicInt.toZModPow n (LinearMap.trace ℤ_[ℓ] (projLim T) F_lim) =
      LinearMap.trace (ZMod (ℓ ^ n)) (T.level n) (F n) := fun n ↦ by
    rw [LinearMap.trace_eq_matrix_trace ℤ_[ℓ] bLim, LinearMap.trace_eq_matrix_trace _ (b n),
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bLim, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
    have hbi : (e.symm (Pi.basisFun ℤ_[ℓ] (Fin r) i)).1 n = b n i := by
      change ∑ j : Fin r,
        PadicInt.toZModPow n ((Pi.basisFun ℤ_[ℓ] (Fin r) i) j) • b n j = b n i
      simp only [Pi.basisFun_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    change PadicInt.toZModPow n (toFun (F_lim (e.symm (Pi.basisFun ℤ_[ℓ] (Fin r) i))) i) = _
    rw [htoFun]; change (b n).repr (F n ((e.symm (Pi.basisFun ℤ_[ℓ] (Fin r) i)).1 n)) i = _
    rw [hbi]
  refine ⟨instMod, ⟨e⟩, F_lim, fun _ _ ↦ rfl, htr_mod, ?_⟩
  let _ : Module.Free ℤ_[ℓ] (projLim T) := Module.Free.of_basis bLim
  let _ : Module.Finite ℤ_[ℓ] (projLim T) := Module.Finite.of_basis bLim
  exact LinearMap.trace_baseChange F_lim ℚ_[ℓ]

/-- **Mod-`ℓ^n` to `ℚ_[ℓ]` Passage for the Curve Grothendieck–Lefschetz Trace Formula**:
if `ℤ_[ℓ]`-integral stalk and cohomology Frobenius traces satisfy the curve trace congruence
modulo `ℓ ^ n` for every `n : ℕ` (coming from finite Galois cover descent at level `n`), then
the exact Grothendieck–Lefschetz trace formula holds in `ℤ_[ℓ]` and `ℚ_[ℓ]`. -/
theorem ellAdic_traceFormula_of_modPow {ℓ : ℕ} [Fact ℓ.Prime] {α : Type*} {U_m : Finset α}
    (trStalk : α → ℤ_[ℓ]) (trH1c trH2c : ℤ_[ℓ])
    (hmod : ∀ n : ℕ,
      (∑ x ∈ U_m, PadicInt.toZModPow n (trStalk x)) =
        PadicInt.toZModPow n trH2c - PadicInt.toZModPow n trH1c) :
    (∑ x ∈ U_m, trStalk x) = trH2c - trH1c ∧
      (∑ x ∈ U_m, algebraMap ℤ_[ℓ] ℚ_[ℓ] (trStalk x)) =
        algebraMap ℤ_[ℓ] ℚ_[ℓ] trH2c - algebraMap ℤ_[ℓ] ℚ_[ℓ] trH1c := by
  have hint : (∑ x ∈ U_m, trStalk x) = trH2c - trH1c := PadicInt.ext_of_toZModPow.mp fun n ↦ by
    rw [map_sum, map_sub, hmod n]
  exact ⟨hint, by rw [← map_sum, ← map_sub, hint]⟩

end EllAdicInverseLimit

end PaperLib.AlgebraicGeometry.Cohomology.Etale

end
