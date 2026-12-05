/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.TorusSplit

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.CharacterSeparation
import TauCeti.Analysis.Fourier.Pontryagin.Torus
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Splitting of Closed Connected Subgroups of a Torus

This module proves that every closed connected subgroup `K` of a finite-dimensional unit additive
torus `UnitAddTorus (Fin n)` splits as a topological direct factor via a unimodular integer-matrix
automorphism, and deduces the corresponding splitting for compact connected subgroups of an
elementary abelian Lie group `ElemAbelianModel m n r F` together with the induced Fréchet
isomorphism on `ElemAbelianSchwartz m n r F`.

## Main declarations

- `ElemAbelianSchwartz.intEquivTranspose`, `ElemAbelianSchwartz.realEquivOfIntEquiv`,
  `ElemAbelianSchwartz.torusEquivOfIntEquiv`, `ElemAbelianSchwartz.torusEquivOfIntEquiv_coe`,
  `ElemAbelianSchwartz.sum_zsmul_torusEquivOfIntEquiv`: unimodular `ℤ`-linear equivalences,
  their transposes, their real continuous linear extensions, their induced topological torus
  isomorphisms, lift commutation, and the dual pairing identity.
- `ElemAbelianSchwartz.modelEquivOfIntEquiv`, `ElemAbelianSchwartz.elemSchwartzEquivOfIntEquiv`,
  `ElemAbelianSchwartz.elemSchwartzEquivOfIntEquiv_translateCLM`: induced topological group
  isomorphism on `ElemAbelianModel` and Fréchet pullback isomorphism on `ElemAbelianSchwartz`.
- `ElemAbelianSchwartz.torusInclusion`, `ElemAbelianSchwartz.eq_zero_fst_and_int_of_isCompact`,
  `ElemAbelianSchwartz.eq_zero_int_and_finite_of_isConnected`,
  `ElemAbelianSchwartz.mem_maximalTorus_of_isCompact_isConnected`,
  `ElemAbelianSchwartz.exists_torusSubgroup_of_isCompact_isConnected`: containment of every compact
  connected subgroup of `ElemAbelianModel m n r F` in the maximal torus `UnitAddTorus (Fin n)`.
- `ElemAbelianSchwartz.torusAnnihilator`,
  `ElemAbelianSchwartz.noZeroSMulDivisors_quotient_torusAnnihilator`,
  `ElemAbelianSchwartz.exists_intEquiv_annihilator_splitting`,
  `ElemAbelianSchwartz.mem_iff_forall_mem_torusAnnihilator`: the integer annihilator of a torus
  subgroup, torsion-freeness of its quotient when `K` is connected, unimodular coordinate
  splitting of the annihilator via the PID structure theorem, and the bipolar theorem via
  character separation on `UnitAddTorus (Fin n) ⧸ K`.
- `ElemAbelianSchwartz.torusSubgroupEquivOfSplitting`,
  `ElemAbelianSchwartz.exists_intEquiv_torus_splitting`,
  `ElemAbelianSchwartz.exists_continuousAddEquiv_torus`,
  `ElemAbelianSchwartz.exists_elemAbelianModel_torus_splitting`,
  `ElemAbelianSchwartz.exists_elemAbelian_torus_splitting`: main unimodular direct-factor
  splitting theorems for closed connected torus subgroups and compact connected subgroups of
  elementary abelian Lie groups.
- `ElemAbelianSchwartz.diagTorusSubgroup`, `ElemAbelianSchwartz.isClosed_diagTorusSubgroup`,
  `ElemAbelianSchwartz.isConnected_diagTorusSubgroup`, `ElemAbelianSchwartz.diagTorusShearEquiv`,
  `ElemAbelianSchwartz.diagTorusSubgroup_splitting_witness`: concrete nontrivial splitting witness
  for the diagonal subgroup of `UnitAddTorus (Fin 2)`.

## Source correspondence

- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France 89 (1961), 43–75;
  M. S. Osborne, *On the Schwartz–Bruhat space and the Paley–Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49.
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal

namespace SchwartzBruhat

namespace ElemAbelianSchwartz

/-! ### Integer-matrix automorphisms, lifts, and Fréchet pullbacks -/

section IntMatrixEquivs

private lemma intLinear_eval {n₁ n₂ : ℕ} (L : (Fin n₁ → ℤ) →ₗ[ℤ] (Fin n₂ → ℤ))
    (u : Fin n₁ → ℤ) (j : Fin n₂) :
    L u j = ∑ i : Fin n₁, u i * L (Pi.single i 1) j := by
  have hu : u = ∑ i : Fin n₁, u i • Pi.single i (1 : ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]; simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.map_smul, Pi.smul_apply, smul_eq_mul]

private lemma intLinear_comp_single {n₁ n₂ n₃ : ℕ}
    (L₁ : (Fin n₁ → ℤ) →ₗ[ℤ] (Fin n₂ → ℤ)) (L₂ : (Fin n₂ → ℤ) →ₗ[ℤ] (Fin n₃ → ℤ))
    (i : Fin n₁) (k : Fin n₃) :
    ∑ j : Fin n₂, L₂ (Pi.single j 1) k * L₁ (Pi.single i 1) j =
      (L₂.comp L₁) (Pi.single i 1) k := by
  change ∑ j : Fin n₂, L₂ (Pi.single j 1) k * L₁ (Pi.single i 1) j =
    L₂ (L₁ (Pi.single i 1)) k
  rw [intLinear_eval L₂]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_zsmul_intLinear_comp {G : Type*} [AddCommGroup G] {n₁ n₂ n₃ : ℕ}
    (L₁ : (Fin n₁ → ℤ) →ₗ[ℤ] (Fin n₂ → ℤ)) (L₂ : (Fin n₂ → ℤ) →ₗ[ℤ] (Fin n₃ → ℤ))
    (θ : Fin n₁ → G) (k : Fin n₃) :
    ∑ j : Fin n₂, L₂ (Pi.single j 1) k • (∑ i : Fin n₁, L₁ (Pi.single i 1) j • θ i) =
      ∑ i : Fin n₁, (L₂.comp L₁) (Pi.single i 1) k • θ i := by
  simp_rw [Finset.smul_sum, ← mul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul, intLinear_comp_single]

private lemma sum_zsmul_intEquiv_symm_left {G : Type*} [AddCommGroup G] {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (θ : Fin n₁ → G) (k : Fin n₁) :
    ∑ j : Fin n₂, M.symm (Pi.single j 1) k • (∑ i : Fin n₁, M (Pi.single i 1) j • θ i) = θ k := by
  have h := sum_zsmul_intLinear_comp M.toLinearMap M.symm.toLinearMap θ k
  have hcomp : M.symm.toLinearMap.comp M.toLinearMap = LinearMap.id :=
    LinearMap.ext fun u ↦ M.symm_apply_apply u
  rw [hcomp] at h; simpa [Pi.single_apply] using h

private lemma intEquivTranspose_left_inv {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ))
    (w : Fin n₂ → ℤ) :
    (fun k : Fin n₂ ↦ ∑ i : Fin n₁, (∑ j : Fin n₂, w j * M (Pi.single i 1) j) *
      M.symm (Pi.single k 1) i) = w := by
  funext k; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  have hterm (j : Fin n₂) :
      ∑ i : Fin n₁, w j * (M (Pi.single i 1) j * M.symm (Pi.single k 1) i) =
        w j * M (M.symm (Pi.single k 1)) j := by
    rw [← Finset.mul_sum]; congr 1
    change ∑ i : Fin n₁, M.toLinearMap (Pi.single i 1) j * M.symm (Pi.single k 1) i =
      M.toLinearMap (M.symm (Pi.single k 1)) j
    rw [intLinear_eval M.toLinearMap]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hterm, M.apply_symm_apply, Pi.single_apply]; simp

/-- The transpose of a `ℤ`-linear equivalence `M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)` with respect
to the standard dot pairing on `Fin n → ℤ`. -/
def intEquivTranspose {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (Fin n₂ → ℤ) ≃ₗ[ℤ] (Fin n₁ → ℤ) where
  toFun w i := ∑ j : Fin n₂, w j * M (Pi.single i 1) j
  invFun u j := ∑ i : Fin n₁, u i * M.symm (Pi.single j 1) i
  map_add' w₁ w₂ := funext fun i ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c w := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]
  left_inv := intEquivTranspose_left_inv M
  right_inv u := by simpa only [LinearEquiv.symm_symm] using intEquivTranspose_left_inv M.symm u

@[simp, grind =] theorem intEquivTranspose_apply {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (w : Fin n₂ → ℤ) (i : Fin n₁) :
    intEquivTranspose M w i = ∑ j : Fin n₂, w j * M (Pi.single i 1) j := (rfl)

@[simp] theorem intEquivTranspose_symm {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (intEquivTranspose M).symm = intEquivTranspose M.symm := (rfl)

@[simp] theorem intEquivTranspose_intEquivTranspose {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    intEquivTranspose (intEquivTranspose M) = M := by
  ext u j; rw [intEquivTranspose_apply]
  change ∑ i : Fin n₁, u i * intEquivTranspose M (Pi.single j 1) i = M.toLinearMap u j
  rw [intLinear_eval M.toLinearMap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; simp [intEquivTranspose_apply, Pi.single_apply]

/-- The real continuous linear equivalence `(Fin n₁ → ℝ) ≃L[ℝ] (Fin n₂ → ℝ)` obtained by
extending a `ℤ`-linear equivalence `M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)` linearly to `ℝ`. -/
def realEquivOfIntEquiv {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (Fin n₁ → ℝ) ≃L[ℝ] (Fin n₂ → ℝ) where
  toFun x j := ∑ i : Fin n₁, (M (Pi.single i 1) j : ℝ) * x i
  invFun y i := ∑ j : Fin n₂, (M.symm (Pi.single j 1) i : ℝ) * y j
  map_add' x₁ x₂ := funext fun j ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv x := funext fun k ↦ by
    simpa only [zsmul_eq_mul] using sum_zsmul_intEquiv_symm_left M x k
  right_inv y := funext fun k ↦ by
    simpa only [LinearEquiv.symm_symm, zsmul_eq_mul] using sum_zsmul_intEquiv_symm_left M.symm y k
  continuous_toFun := continuous_pi fun j ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

@[simp, grind =] theorem realEquivOfIntEquiv_apply {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (x : Fin n₁ → ℝ) (j : Fin n₂) :
    realEquivOfIntEquiv M x j = ∑ i : Fin n₁, (M (Pi.single i 1) j : ℝ) * x i := (rfl)

@[simp] theorem realEquivOfIntEquiv_symm {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (realEquivOfIntEquiv M).symm = realEquivOfIntEquiv M.symm := (rfl)

@[simp] theorem realEquivOfIntEquiv_refl (n : ℕ) :
    realEquivOfIntEquiv (LinearEquiv.refl ℤ (Fin n → ℤ)) = ContinuousLinearEquiv.refl ℝ _ := by
  ext x j; simp [realEquivOfIntEquiv_apply, Pi.single_apply]

@[simp] theorem realEquivOfIntEquiv_trans {n₁ n₂ n₃ : ℕ}
    (M₁ : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (M₂ : (Fin n₂ → ℤ) ≃ₗ[ℤ] (Fin n₃ → ℤ)) :
    realEquivOfIntEquiv (M₁.trans M₂) =
      (realEquivOfIntEquiv M₁).trans (realEquivOfIntEquiv M₂) := by
  ext x k
  have h := sum_zsmul_intLinear_comp M₁.toLinearMap M₂.toLinearMap x k
  simp only [zsmul_eq_mul] at h; exact h.symm

/-- The topological additive group isomorphism `UnitAddTorus (Fin n₁) ≃ₜ+ UnitAddTorus (Fin n₂)`
induced by a `ℤ`-linear equivalence `M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)`. -/
def torusEquivOfIntEquiv {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    UnitAddTorus (Fin n₁) ≃ₜ+ UnitAddTorus (Fin n₂) where
  toFun θ j := ∑ i : Fin n₁, M (Pi.single i 1) j • θ i
  invFun η i := ∑ j : Fin n₂, M.symm (Pi.single j 1) i • η j
  left_inv θ := funext fun k ↦ sum_zsmul_intEquiv_symm_left M θ k
  right_inv η := funext fun k ↦ by
    simpa only [LinearEquiv.symm_symm] using sum_zsmul_intEquiv_symm_left M.symm η k
  map_add' θ₁ θ₂ := funext fun j ↦ by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  continuous_toFun := continuous_pi fun j ↦
    continuous_finsetSum _ fun i _ ↦ (continuous_zsmul _).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦
    continuous_finsetSum _ fun j _ ↦ (continuous_zsmul _).comp (continuous_apply j)

@[simp, grind =] theorem torusEquivOfIntEquiv_apply {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (θ : UnitAddTorus (Fin n₁)) (j : Fin n₂) :
    torusEquivOfIntEquiv M θ j = ∑ i : Fin n₁, M (Pi.single i 1) j • θ i := (rfl)

@[simp] theorem torusEquivOfIntEquiv_symm {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (torusEquivOfIntEquiv M).symm = torusEquivOfIntEquiv M.symm := (rfl)

@[simp] theorem torusEquivOfIntEquiv_refl (n : ℕ) :
    torusEquivOfIntEquiv (LinearEquiv.refl ℤ (Fin n → ℤ)) = ContinuousAddEquiv.refl _ := by
  ext θ j; simp [torusEquivOfIntEquiv_apply, Pi.single_apply]

@[simp] theorem torusEquivOfIntEquiv_trans {n₁ n₂ n₃ : ℕ}
    (M₁ : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (M₂ : (Fin n₂ → ℤ) ≃ₗ[ℤ] (Fin n₃ → ℤ)) :
    torusEquivOfIntEquiv (M₁.trans M₂) =
      (torusEquivOfIntEquiv M₁).trans (torusEquivOfIntEquiv M₂) := by
  ext θ k; exact (sum_zsmul_intLinear_comp M₁.toLinearMap M₂.toLinearMap θ k).symm

/-- Exact lift commutation: `torusEquivOfIntEquiv M` lifts to `realEquivOfIntEquiv M` under the
coordinatewise quotient map `(Fin n → ℝ) → UnitAddTorus (Fin n)`. -/
theorem torusEquivOfIntEquiv_coe {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ))
    (x : Fin n₁ → ℝ) :
    torusEquivOfIntEquiv M (fun i ↦ (x i : UnitAddCircle)) =
      fun j ↦ (realEquivOfIntEquiv M x j : UnitAddCircle) := by
  ext j; rw [torusEquivOfIntEquiv_apply, realEquivOfIntEquiv_apply]
  change ∑ i : Fin n₁, M (Pi.single i 1) j • QuotientAddGroup.mk (x i) =
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      (∑ i : Fin n₁, (M (Pi.single i 1) j : ℝ) * x i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← zsmul_eq_mul, map_zsmul]; rfl

/-- Dual pairing identity for `torusEquivOfIntEquiv M`: evaluating the character weight `w` on
`torusEquivOfIntEquiv M θ` equals evaluating the transposed weight `intEquivTranspose M w` on `θ`.
-/
theorem sum_zsmul_torusEquivOfIntEquiv {n₁ n₂ : ℕ} (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ))
    (w : Fin n₂ → ℤ) (θ : UnitAddTorus (Fin n₁)) :
    ∑ j : Fin n₂, w j • torusEquivOfIntEquiv M θ j =
      ∑ i : Fin n₁, (∑ j : Fin n₂, w j * M (Pi.single i 1) j) • θ i := by
  simp_rw [torusEquivOfIntEquiv_apply, Finset.smul_sum, ← mul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul]

/-- Topological additive group isomorphism on `ElemAbelianModel` induced by a unimodular torus
automorphism `M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)`. -/
def modelEquivOfIntEquiv (m r : ℕ) {n₁ n₂ : ℕ} (F : Type*) [Add F] [TopologicalSpace F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    ElemAbelianModel m n₁ r F ≃ₜ+ ElemAbelianModel m n₂ r F where
  toFun p := (p.1, torusEquivOfIntEquiv M p.2.1, p.2.2.1, p.2.2.2)
  invFun q := (q.1, torusEquivOfIntEquiv M.symm q.2.1, q.2.2.1, q.2.2.2)
  left_inv p := by rcases p with ⟨x, θ, ν, a⟩; simp [← torusEquivOfIntEquiv_symm]
  right_inv q := by rcases q with ⟨x, θ, ν, a⟩; simp [← torusEquivOfIntEquiv_symm]
  map_add' p₁ p₂ := by
    rcases p₁ with ⟨x₁, θ₁, ν₁, a₁⟩; rcases p₂ with ⟨x₂, θ₂, ν₂, a₂⟩
    simp only [Prod.mk_add_mk, map_add]
  continuous_toFun := continuous_fst.prodMk <|
    ((torusEquivOfIntEquiv M).continuous.comp (continuous_fst.comp continuous_snd)).prodMk <|
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk <|
    ((torusEquivOfIntEquiv M.symm).continuous.comp (continuous_fst.comp continuous_snd)).prodMk <|
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))

@[simp, grind =] theorem modelEquivOfIntEquiv_apply (m r : ℕ) {n₁ n₂ : ℕ} {F : Type*} [Add F]
    [TopologicalSpace F] (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (x : Fin m → ℝ)
    (θ : UnitAddTorus (Fin n₁)) (ν : Fin r → ℤ) (a : F) :
    modelEquivOfIntEquiv m r F M (x, θ, ν, a) = (x, torusEquivOfIntEquiv M θ, ν, a) := (rfl)

@[simp] theorem modelEquivOfIntEquiv_symm (m r : ℕ) {n₁ n₂ : ℕ} {F : Type*} [Add F]
    [TopologicalSpace F] (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (modelEquivOfIntEquiv m r F M).symm = modelEquivOfIntEquiv m r F M.symm := (rfl)

private noncomputable def liftMapOfIntEquiv (m : ℕ) {n₁ n₂ : ℕ}
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    ((Fin m → ℝ) × (Fin n₁ → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin n₂ → ℝ)) :=
  (ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap (realEquivOfIntEquiv M).toContinuousLinearMap

private lemma liftFun_pullbackOfIntEquiv {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (f : ElemAbelianSchwartz m n₂ r F)
    (ν : Fin r → ℤ) (a : F) :
    liftFun (fun p : ElemAbelianModel m n₁ r F ↦
        f (p.1, torusEquivOfIntEquiv M p.2.1, p.2.2.1, p.2.2.2)) ν a =
      f.lift ν a ∘ liftMapOfIntEquiv m M := by
  funext ⟨x, y⟩
  change f (x, torusEquivOfIntEquiv M (fun i ↦ (y i : UnitAddCircle)), ν, a) =
    f (x, (fun j ↦ (realEquivOfIntEquiv M y j : UnitAddCircle)), ν, a)
  rw [torusEquivOfIntEquiv_coe]

private lemma decayBound_pullbackOfIntEquiv {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (f : ElemAbelianSchwartz m n₂ r F) (k N : ℕ) :
    DecayBound k N ((max 1 ‖liftMapOfIntEquiv m M‖) ^ N * seminorm k N f)
      (fun p : ElemAbelianModel m n₁ r F ↦
        f (p.1, torusEquivOfIntEquiv M p.2.1, p.2.2.1, p.2.2.2)) := by
  let L := liftMapOfIntEquiv m M
  set C : ℝ := max 1 ‖L‖
  have hC1 : 1 ≤ C := le_max_left 1 ‖L‖; have hCL : ‖L‖ ≤ C := le_max_right 1 ‖L‖
  rw [decayBound_iff]
  refine ⟨mul_nonneg (pow_nonneg (zero_le_one.trans hC1) N) (apply_nonneg _ _),
    fun x y ν a j hj ↦ ?_⟩
  rw [liftFun_pullbackOfIntEquiv M f ν a,
    L.iteratedFDeriv_comp_right (f.contDiff_lift ν a) (x, y) (mod_cast le_top)]
  have hnorm :
      ‖(iteratedFDeriv ℝ j (f.lift ν a) (L (x, y))).compContinuousLinearMap (fun _ : Fin j ↦ L)‖ ≤
        C ^ N * ‖iteratedFDeriv ℝ j (f.lift ν a) (x, realEquivOfIntEquiv M y)‖ := by
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (f.lift ν a) (L (x, y))) (fun _ : Fin j ↦ L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have hpow : ‖L‖ ^ j ≤ C ^ N :=
      (pow_le_pow_left₀ (norm_nonneg L) hCL j).trans (pow_le_pow_right₀ hC1 hj)
    have hLxy : L (x, y) = (x, realEquivOfIntEquiv M y) := rfl
    rw [hLxy] at h1
    exact h1.trans <| by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  calc
    (weight x ν) ^ k *
        ‖(iteratedFDeriv ℝ j (f.lift ν a) (L (x, y))).compContinuousLinearMap
          (fun _ : Fin j ↦ L)‖
      ≤ (weight x ν) ^ k *
          (C ^ N * ‖iteratedFDeriv ℝ j (f.lift ν a) (x, realEquivOfIntEquiv M y)‖) :=
        mul_le_mul_of_nonneg_left hnorm (pow_nonneg (weight_nonneg x ν) k)
    _ = C ^ N *
          ((weight x ν) ^ k * ‖iteratedFDeriv ℝ j (f.lift ν a) (x, realEquivOfIntEquiv M y)‖) := by
        ring
    _ ≤ C ^ N * seminorm k N f :=
        mul_le_mul_of_nonneg_left
          (weight_pow_mul_norm_iteratedFDeriv_le_seminorm k N j hj f x
            (realEquivOfIntEquiv M y) ν a)
          (pow_nonneg (zero_le_one.trans hC1) N)

private noncomputable def pullbackLMOfIntEquiv {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    ElemAbelianSchwartz m n₂ r F →ₗ[ℂ] ElemAbelianSchwartz m n₁ r F where
  toFun f :=
    ⟨fun p ↦ f (p.1, torusEquivOfIntEquiv M p.2.1, p.2.2.1, p.2.2.2),
      fun ν a ↦ by
        rw [liftFun_pullbackOfIntEquiv M f ν a]
        exact (f.contDiff_lift ν a).comp (liftMapOfIntEquiv m M).contDiff,
      fun k N ↦ ⟨_, fun x y ν a _ hj ↦
        (decayBound_pullbackOfIntEquiv M f k N).bound x y ν a hj⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_pullbackLMOfIntEquiv {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    Continuous (pullbackLMOfIntEquiv (m := m) (r := r) (F := F) M) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _ fun ⟨k, N⟩ ↦
    ⟨{(k, N)},
      ⟨(max 1 ‖liftMapOfIntEquiv m M‖) ^ N, pow_nonneg (zero_le_one.trans (le_max_left 1 _)) N⟩,
      fun f ↦ by
        rw [Finset.sup_singleton, Seminorm.comp_apply, seminormFamily_apply]
        change seminorm k N (pullbackLMOfIntEquiv M f) ≤
          (max 1 ‖liftMapOfIntEquiv m M‖) ^ N * seminormFamily (k, N) f
        rw [seminormFamily_apply]
        exact seminorm_le_iff.2 (decayBound_pullbackOfIntEquiv M f k N)⟩

/-- Fréchet isomorphism `ElemAbelianSchwartz m n₂ r F ≃L[ℂ] ElemAbelianSchwartz m n₁ r F`
induced by pullback along the unimodular torus isomorphism `torusEquivOfIntEquiv M`. -/
noncomputable def elemSchwartzEquivOfIntEquiv {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    ElemAbelianSchwartz m n₂ r F ≃L[ℂ] ElemAbelianSchwartz m n₁ r F where
  toLinearMap := pullbackLMOfIntEquiv M
  invFun := pullbackLMOfIntEquiv M.symm
  left_inv f := by
    ext ⟨x, θ, ν, a⟩
    change f (x, torusEquivOfIntEquiv M (torusEquivOfIntEquiv M.symm θ), ν, a) = f (x, θ, ν, a)
    rw [← torusEquivOfIntEquiv_symm, ContinuousAddEquiv.apply_symm_apply]
  right_inv g := by
    ext ⟨x, θ, ν, a⟩
    change g (x, torusEquivOfIntEquiv M.symm (torusEquivOfIntEquiv M θ), ν, a) = g (x, θ, ν, a)
    rw [← torusEquivOfIntEquiv_symm, ContinuousAddEquiv.symm_apply_apply]
  continuous_toFun := continuous_pullbackLMOfIntEquiv M
  continuous_invFun := continuous_pullbackLMOfIntEquiv M.symm

@[simp, grind =] theorem elemSchwartzEquivOfIntEquiv_apply {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) (f : ElemAbelianSchwartz m n₂ r F)
    (p : ElemAbelianModel m n₁ r F) :
    elemSchwartzEquivOfIntEquiv M f p =
      f (p.1, torusEquivOfIntEquiv M p.2.1, p.2.2.1, p.2.2.2) := (rfl)

@[simp] theorem elemSchwartzEquivOfIntEquiv_symm {m n₁ n₂ r : ℕ} {F : Type*} [Fintype F]
    (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ)) :
    (elemSchwartzEquivOfIntEquiv (m := m) (r := r) (F := F) M).symm =
      elemSchwartzEquivOfIntEquiv M.symm := (rfl)

/-- Translation equivariance of `elemSchwartzEquivOfIntEquiv M`. -/
theorem elemSchwartzEquivOfIntEquiv_translateCLM {m n₁ n₂ r : ℕ} {F : Type*}
    [Fintype F] [AddCommGroup F] (M : (Fin n₁ → ℤ) ≃ₗ[ℤ] (Fin n₂ → ℤ))
    (g : ElemAbelianModel m n₁ r F) (f : ElemAbelianSchwartz m n₂ r F) :
    translateCLM g (elemSchwartzEquivOfIntEquiv M f) =
      elemSchwartzEquivOfIntEquiv M
        (translateCLM (g.1, torusEquivOfIntEquiv M g.2.1, g.2.2.1, g.2.2.2) f) := by
  rcases g with ⟨x₀, θ₀, ν₀, a₀⟩; ext ⟨x, θ, ν, a⟩
  simp only [translateCLM_apply, elemSchwartzEquivOfIntEquiv_apply, Prod.mk_add_mk, map_add]

end IntMatrixEquivs

/-! ### Maximal torus containment in elementary abelian Lie groups -/

section MaximalTorus

/-- The canonical continuous inclusion of the maximal torus `UnitAddTorus (Fin n)` into
`ElemAbelianModel m n r F`. -/
def torusInclusion (m n r : ℕ) (F : Type*) [AddCommGroup F] [TopologicalSpace F] :
    UnitAddTorus (Fin n) →ₜ+ ElemAbelianModel m n r F where
  toFun θ := (0, θ, 0, 0)
  map_zero' := rfl
  map_add' _ _ := by simp only [Prod.mk_add_mk, add_zero]
  continuous_toFun := continuous_const.prodMk
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))

@[simp, grind =] theorem torusInclusion_apply (m n r : ℕ) {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] (θ : UnitAddTorus (Fin n)) :
    torusInclusion m n r F θ = (0, θ, 0, 0) := (rfl)

private lemma eq_zero_of_compact_addSubgroup_real_proj {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] (K : AddSubgroup A) (hK : IsCompact (K : Set A))
    (φ : A →+ ℝ) (hφ : Continuous φ) {p : A} (hp : p ∈ K) : φ p = 0 := by
  by_contra hne
  obtain ⟨R, hR⟩ := (hK.image hφ).isBounded.subset_closedBall 0
  have habs_pos : 0 < |φ p| := abs_pos.mpr hne
  obtain ⟨k, hk⟩ := exists_nat_gt (R / |φ p|)
  have hk_le : |φ (k • p)| ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨k • p, K.nsmul_mem hp k, rfl⟩
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hk_le
  linarith [(div_lt_iff₀ habs_pos).mp hk]

/-- Every compact additive subgroup of `ElemAbelianModel m n r F` has vanishing `ℝ^m` and `ℤ^r`
coordinates. -/
theorem eq_zero_fst_and_int_of_isCompact {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK : IsCompact (K : Set (ElemAbelianModel m n r F)))
    {p : ElemAbelianModel m n r F} (hp : p ∈ K) : p.1 = 0 ∧ p.2.2.1 = 0 := by
  refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
  · exact eq_zero_of_compact_addSubgroup_real_proj K hK
      ⟨⟨fun q ↦ q.1 i, rfl⟩, fun _ _ ↦ rfl⟩ ((continuous_apply i).comp continuous_fst) hp
  · have hcast : Continuous (fun z : ℤ ↦ (z : ℝ)) := continuous_of_discreteTopology
    have hψ : Continuous (fun q : ElemAbelianModel m n r F ↦ (q.2.2.1 j : ℝ)) :=
      hcast.comp
        ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact Int.cast_eq_zero.mp <| eq_zero_of_compact_addSubgroup_real_proj K hK
      ⟨⟨fun q ↦ (q.2.2.1 j : ℝ), by simp⟩, fun _ _ ↦ by simp⟩ hψ hp

private lemma eq_zero_of_connected_addSubgroup_discrete_proj {A B : Type*} [AddCommGroup A]
    [TopologicalSpace A] [Zero B] [TopologicalSpace B] [DiscreteTopology B]
    (K : AddSubgroup A) (hK : IsConnected (K : Set A)) (f : A → B) (hf : Continuous f)
    (hf0 : f 0 = 0) {p : A} (hp : p ∈ K) : f p = 0 := by
  have himg : IsConnected (f '' (K : Set A)) := hK.image f hf.continuousOn
  have hclopen : IsClopen ({0} : Set B) := isClopen_discrete {0}
  have hsub : f '' (K : Set A) ⊆ ({0} : Set B) :=
    himg.isPreconnected.subset_left_of_subset_union hclopen.isOpen hclopen.isClosed.isOpen_compl
      disjoint_compl_right (by simp) ⟨0, ⟨0, K.zero_mem, hf0⟩, rfl⟩
  exact Set.mem_singleton_iff.mp (hsub ⟨p, hp, rfl⟩)

/-- Every connected additive subgroup of `ElemAbelianModel m n r F` (with `F` discrete) has
vanishing `ℤ^r` and `F` coordinates. -/
theorem eq_zero_int_and_finite_of_isConnected {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK : IsConnected (K : Set (ElemAbelianModel m n r F)))
    {p : ElemAbelianModel m n r F} (hp : p ∈ K) : p.2.2.1 = 0 ∧ p.2.2.2 = 0 :=
  ⟨funext fun j ↦ eq_zero_of_connected_addSubgroup_discrete_proj K hK (fun q ↦ q.2.2.1 j)
      ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) rfl hp,
    eq_zero_of_connected_addSubgroup_discrete_proj K hK (fun q ↦ q.2.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_snd)) rfl hp⟩

/-- Every compact connected additive subgroup of `ElemAbelianModel m n r F` lies inside the
maximal torus `{p | p.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0}`. -/
theorem mem_maximalTorus_of_isCompact_isConnected {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK_comp : IsCompact (K : Set (ElemAbelianModel m n r F)))
    (hK_conn : IsConnected (K : Set (ElemAbelianModel m n r F)))
    {p : ElemAbelianModel m n r F} (hp : p ∈ K) : p.1 = 0 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 0 :=
  ⟨(eq_zero_fst_and_int_of_isCompact hK_comp hp).1,
    eq_zero_int_and_finite_of_isConnected hK_conn hp⟩

/-- Every compact connected additive subgroup of `ElemAbelianModel m n r F` is the image under
`torusInclusion` of a closed connected subgroup of `UnitAddTorus (Fin n)`. -/
theorem exists_torusSubgroup_of_isCompact_isConnected {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK_comp : IsCompact (K : Set (ElemAbelianModel m n r F)))
    (hK_conn : IsConnected (K : Set (ElemAbelianModel m n r F))) :
    ∃ K_T : AddSubgroup (UnitAddTorus (Fin n)),
      IsClosed (K_T : Set (UnitAddTorus (Fin n))) ∧
      IsConnected (K_T : Set (UnitAddTorus (Fin n))) ∧
      (K : Set (ElemAbelianModel m n r F)) =
        torusInclusion m n r F '' (K_T : Set (UnitAddTorus (Fin n))) := by
  let K_T : AddSubgroup (UnitAddTorus (Fin n)) := K.comap (torusInclusion m n r F).toAddMonoidHom
  have hclosed : IsClosed (K_T : Set (UnitAddTorus (Fin n))) :=
    hK_comp.isClosed.preimage (torusInclusion m n r F).continuous
  have hproj : (K_T : Set (UnitAddTorus (Fin n))) =
      (fun p : ElemAbelianModel m n r F ↦ p.2.1) '' (K : Set (ElemAbelianModel m n r F)) := by
    ext θ; constructor
    · intro hθ; exact ⟨(0, θ, 0, 0), hθ, rfl⟩
    · rintro ⟨⟨x, θ', ν, a⟩, hp, rfl⟩
      obtain ⟨hx, hν, ha⟩ := mem_maximalTorus_of_isCompact_isConnected hK_comp hK_conn hp
      change (0, θ', 0, 0) ∈ K; rwa [← hx, ← hν, ← ha]
  have hconn : IsConnected (K_T : Set (UnitAddTorus (Fin n))) :=
    hproj ▸ hK_conn.image _ (continuous_fst.comp continuous_snd).continuousOn
  have himg : (K : Set (ElemAbelianModel m n r F)) =
      torusInclusion m n r F '' (K_T : Set (UnitAddTorus (Fin n))) := by
    ext ⟨x, θ, ν, a⟩; constructor
    · intro hp
      obtain ⟨hx, hν, ha⟩ := mem_maximalTorus_of_isCompact_isConnected hK_comp hK_conn hp
      refine ⟨θ, ?_, Prod.ext hx.symm (Prod.ext rfl (Prod.ext hν.symm ha.symm))⟩
      change (0, θ, 0, 0) ∈ K; rwa [← hx, ← hν, ← ha]
    · rintro ⟨θ', hθ', hEq⟩; rw [← hEq]; exact hθ'
  exact ⟨K_T, hclosed, hconn, himg⟩

end MaximalTorus

/-! ### Annihilator, torsion-freeness, bipolar theorem, and unimodular splitting -/

section TorusSplitting

/-- The integer character annihilator of an additive subgroup `K` of `UnitAddTorus (Fin n)`. -/
def torusAnnihilator {n : ℕ} (K : AddSubgroup (UnitAddTorus (Fin n))) :
    Submodule ℤ (Fin n → ℤ) where
  carrier := {w : Fin n → ℤ | ∀ k ∈ K, ∑ i : Fin n, w i • k i = (0 : UnitAddCircle)}
  zero_mem' _ _ := by simp
  add_mem' hw₁ hw₂ k hk := by
    simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, hw₁ k hk, hw₂ k hk, add_zero]
  smul_mem' c {w} hw k hk := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hw k hk, smul_zero]

@[simp, grind =] theorem mem_torusAnnihilator_iff {n : ℕ} (K : AddSubgroup (UnitAddTorus (Fin n)))
    (w : Fin n → ℤ) :
    w ∈ torusAnnihilator K ↔ ∀ k ∈ K, ∑ i : Fin n, w i • k i = (0 : UnitAddCircle) := Iff.rfl

private lemma finite_zsmul_eq_zero_unitAddCircle {d : ℤ} (hd : d ≠ 0) :
    ({y : UnitAddCircle | d • y = (0 : UnitAddCircle)} : Set UnitAddCircle).Finite := by
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine ((Set.finite_Icc (-|d|) |d|).image
    fun m : ℤ ↦ (((m : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle)).subset ?_
  intro y hy; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  let t : ℝ := Int.fract r
  have ht_eq : (t : UnitAddCircle) = (r : UnitAddCircle) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊r⌋, by simp only [zsmul_eq_mul, mul_one, t, Int.fract]; ring⟩
  have hd_coe : (((d : ℝ) * t : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := by
    have hmk : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((d : ℝ) * t) =
        d • (t : UnitAddCircle) := by rw [← zsmul_eq_mul, map_zsmul]; rfl
    exact hmk.trans (ht_eq.symm ▸ hy)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_zero_iff ((d : ℝ) * t)).mp hd_coe)
  simp only [zsmul_eq_mul, mul_one] at hm
  have hm_abs : |(m : ℝ)| ≤ |(d : ℝ)| := by
    rw [hm, abs_mul, abs_of_nonneg (Int.fract_nonneg r)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one r).le
  have hm_int : |m| ≤ |d| := by
    exact_mod_cast (by simpa only [Int.cast_abs] using hm_abs : ((|m| : ℤ) : ℝ) ≤ ((|d| : ℤ) : ℝ))
  refine ⟨m, abs_le.mp hm_int, ?_⟩; dsimp only; rw [← ht_eq, hm, mul_div_cancel_left₀ t hdR]

private lemma subsingleton_of_isPreconnected_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hs_conn : IsPreconnected s) (hs_fin : s.Finite) : s.Subsingleton := by
  intro x hx y hy; by_contra hne
  have hsub : s ⊆ {x} ∪ (s \ {x}) := fun z hz ↦ by
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ⟨hz, hzx⟩
  obtain ⟨z, _, hzx, _, hznx⟩ := (isPreconnected_closed_iff.mp hs_conn) {x} (s \ {x})
    isClosed_singleton (hs_fin.subset Set.sdiff_subset).isClosed hsub
    ⟨x, hx, rfl⟩ ⟨y, hy, hy, fun hyx ↦ hne hyx.symm⟩
  exact hznx hzx

/-- If `K` is a connected additive subgroup of `UnitAddTorus (Fin n)`, then the quotient lattice
`(Fin n → ℤ) ⧸ torusAnnihilator K` is torsion-free (`NoZeroSMulDivisors ℤ`). -/
theorem noZeroSMulDivisors_quotient_torusAnnihilator {n : ℕ}
    {K : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_conn : IsConnected (K : Set (UnitAddTorus (Fin n)))) :
    NoZeroSMulDivisors ℤ ((Fin n → ℤ) ⧸ torusAnnihilator K) := by
  refine ⟨fun {d x} hdx ↦ ?_⟩
  by_cases hd : d = 0
  · exact Or.inl hd
  · right
    induction x using Submodule.Quotient.induction_on with
    | H w =>
      rw [Submodule.Quotient.mk_eq_zero, mem_torusAnnihilator_iff]
      have hdw : d • w ∈ torusAnnihilator K := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; exact hdx
      let φ : UnitAddTorus (Fin n) → UnitAddCircle := fun k ↦ ∑ i : Fin n, w i • k i
      have hφ_cont : Continuous φ :=
        continuous_finsetSum _ fun i _ ↦ (continuous_zsmul _).comp (continuous_apply i)
      have himg_sub : φ '' (K : Set (UnitAddTorus (Fin n))) ⊆
          {y : UnitAddCircle | d • y = (0 : UnitAddCircle)} := by
        rintro _ ⟨k, hk, rfl⟩
        change d • (∑ i : Fin n, w i • k i) = (0 : UnitAddCircle)
        rw [Finset.smul_sum]
        have hsum : ∑ i : Fin n, d • (w i • k i) = ∑ i : Fin n, (d • w) i • k i :=
          Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [hsum]; exact hdw k hk
      have hsubsing := subsingleton_of_isPreconnected_finite
        (hK_conn.image φ hφ_cont.continuousOn).isPreconnected
        ((finite_zsmul_eq_zero_unitAddCircle hd).subset himg_sub)
      intro k hk; exact hsubsing ⟨k, hk, rfl⟩ ⟨0, K.zero_mem, by simp [φ]⟩

private def splitIntEquiv (a b : ℕ) :
    ((Fin a → ℤ) × (Fin b → ℤ)) ≃ₗ[ℤ] (Fin (a + b) → ℤ) where
  toFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  invFun u := (fun i ↦ u (Fin.castAdd b i), fun j ↦ u (Fin.natAdd a j))
  left_inv p := by ext i <;> simp
  right_inv u := by
    ext k; rcases h : finSumFinEquiv.symm k with i | j
    · have hk : k = Fin.castAdd b i := by
        simpa [finSumFinEquiv_apply_left] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
    · have hk : k = Fin.natAdd a j := by
        simpa [finSumFinEquiv_apply_right] using
          (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv h)
      simp [hk]
  map_add' p q := funext fun k ↦ by
    change Sum.elim (p.1 + q.1) (p.2 + q.2) (finSumFinEquiv.symm k) =
      Sum.elim p.1 p.2 (finSumFinEquiv.symm k) + Sum.elim q.1 q.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl
  map_smul' c p := funext fun k ↦ by
    change Sum.elim (c • p.1) (c • p.2) (finSumFinEquiv.symm k) =
      c • Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
    rcases finSumFinEquiv.symm k with i | j <;> rfl

/-- Unimodular annihilator splitting: for every connected subgroup `K` of `UnitAddTorus (Fin n)`,
there exist `a b : ℕ` with `a + b = n` and a `ℤ`-linear equivalence
`M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)` whose transpose maps `torusAnnihilator K` onto
`{u : Fin (a + b) → ℤ | ∀ j : Fin b, u (Fin.natAdd a j) = 0}`. -/
theorem exists_intEquiv_annihilator_splitting {n : ℕ} {K : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_conn : IsConnected (K : Set (UnitAddTorus (Fin n)))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
        intEquivTranspose M '' (torusAnnihilator K : Set (Fin n → ℤ)) =
          {u : Fin (a + b) → ℤ | ∀ j : Fin b, u (Fin.natAdd a j) = 0} := by
  let N : Submodule ℤ (Fin n → ℤ) := torusAnnihilator K
  let Q := (Fin n → ℤ) ⧸ N
  have _ : Module.Finite ℤ Q := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  have _ : NoZeroSMulDivisors ℤ Q := noZeroSMulDivisors_quotient_torusAnnihilator hK_conn
  obtain ⟨b, bQ⟩ : Σ b : ℕ, Module.Basis (Fin b) ℤ Q := Module.basisOfFiniteTypeTorsionFree'
  obtain ⟨a, bN⟩ : Σ a : ℕ, Module.Basis (Fin a) ℤ N :=
    Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N
  choose v hv using fun j : Fin b ↦ N.mkQ_surjective (bQ j)
  let s : Q →ₗ[ℤ] (Fin n → ℤ) := bQ.constr ℤ v
  have hmkQ_s : ∀ q : Q, N.mkQ (s q) = q :=
    LinearMap.congr_fun (f := N.mkQ.comp s) (g := LinearMap.id) (bQ.ext fun j ↦ by simp [s, hv j])
  let Φ : (N × Q) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun p ↦ (p.1 : Fin n → ℤ) + s p.2
      invFun := fun w ↦
        (⟨w - s (N.mkQ w), (Submodule.Quotient.mk_eq_zero N).mp <| by
            change N.mkQ (w - s (N.mkQ w)) = 0; rw [map_sub, hmkQ_s, sub_self]⟩, N.mkQ w)
      left_inv := fun ⟨u, q⟩ ↦ by
        have hq : N.mkQ ((u : Fin n → ℤ) + s q) = q := by
          rw [map_add, N.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr u.2, zero_add, hmkQ_s]
        exact Prod.ext (Subtype.ext (by simp [hq])) hq
      right_inv := fun w ↦ by simp
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, smul_add,
          RingHom.id_apply] }
  let T : (Fin n → ℤ) ≃ₗ[ℤ] (Fin (a + b) → ℤ) :=
    Φ.symm.trans ((bN.equivFun.prodCongr bQ.equivFun).trans (splitIntEquiv a b))
  have hdim : a + b = n := by
    have h := T.finrank_eq
    rw [Module.finrank_fin_fun ℤ, Module.finrank_fin_fun ℤ] at h; exact h.symm
  let M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := intEquivTranspose T
  have hT_mem (w : Fin n → ℤ) : w ∈ N ↔ ∀ j : Fin b, T w (Fin.natAdd a j) = 0 := by
    have hcoord (j : Fin b) : T w (Fin.natAdd a j) = bQ.equivFun (N.mkQ w) j := by
      simp [T, Φ, splitIntEquiv]
    simp_rw [hcoord]; constructor
    · intro hw j; simp [(Submodule.Quotient.mk_eq_zero N).mpr hw]
    · intro hj
      exact (Submodule.Quotient.mk_eq_zero N).mp
        (bQ.equivFun.injective ((funext hj).trans (map_zero _).symm))
  refine ⟨a, b, hdim, M, ?_⟩
  rw [show intEquivTranspose M = T from intEquivTranspose_intEquivTranspose T]
  ext u; constructor
  · rintro ⟨w, hw, rfl⟩; exact (hT_mem w).mp hw
  · intro hu
    refine ⟨T.symm u, (hT_mem (T.symm u)).mpr fun j ↦ ?_, T.apply_symm_apply u⟩
    simpa only [T.apply_symm_apply] using hu j

private lemma toCircle_sum {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    AddCircle.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, AddCircle.toCircle (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, ih]

/-- **Bipolar theorem on the torus**: a point `θ` belongs to a closed additive subgroup `K` of
`UnitAddTorus (Fin n)` if and only if every integer weight in `torusAnnihilator K` annihilates `θ`.
-/
theorem mem_iff_forall_mem_torusAnnihilator {n : ℕ} {K : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_closed : IsClosed (K : Set (UnitAddTorus (Fin n)))) (θ : UnitAddTorus (Fin n)) :
    θ ∈ K ↔ ∀ w ∈ torusAnnihilator K, ∑ i : Fin n, w i • θ i = (0 : UnitAddCircle) := by
  refine ⟨fun hθ w hw ↦ hw θ hθ, fun hall ↦ ?_⟩
  by_contra hnot
  let e : UnitAddTorus (Fin n) ≃ₜ+ Additive (Fin n → Circle) := TauCeti.unitAddTorusEquivPiCircle
  let H : Subgroup (Fin n → Circle) :=
    { carrier := {z : Fin n → Circle | e.symm (Additive.ofMul z) ∈ K}
      one_mem' := by
        change e.symm (0 : Additive (Fin n → Circle)) ∈ K; rw [map_zero]; exact K.zero_mem
      mul_mem' := fun hz₁ hz₂ ↦ by
        change e.symm (Additive.ofMul _) ∈ K; rw [ofMul_mul, map_add]; exact K.add_mem hz₁ hz₂
      inv_mem' := fun hz ↦ by
        change e.symm (Additive.ofMul _) ∈ K; rw [ofMul_inv, map_neg]; exact K.neg_mem hz }
  have _ : T1Space ((Fin n → Circle) ⧸ H) :=
    QuotientGroup.t1Space_iff.mpr (hK_closed.preimage (e.symm.continuous.comp continuous_ofMul))
  let z : Fin n → Circle := (e θ).toMul
  have hz_not : z ∉ H := fun hz ↦ hnot <| by
    have hmem : e.symm (Additive.ofMul z) ∈ K := hz
    simpa only [z, ofMul_toMul, ContinuousAddEquiv.symm_apply_apply] using hmem
  obtain ⟨χQ, hχQ⟩ := PontryaginDual.exists_character_ne_one
    (g := (QuotientGroup.mk z : (Fin n → Circle) ⧸ H))
    fun h1 ↦ hz_not ((QuotientGroup.eq_one_iff z).mp h1)
  let qHom : (Fin n → Circle) →ₜ* ((Fin n → Circle) ⧸ H) :=
    { toFun := QuotientGroup.mk, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := QuotientGroup.continuous_mk }
  let χ : PontryaginDual (Fin n → Circle) := χQ.comp qHom
  obtain ⟨w, hw⟩ := TauCeti.circleProductCharacter_surjective χ
  have hpair (φ : UnitAddTorus (Fin n)) :
      AddCircle.toCircle (∑ i : Fin n, w i • φ i) = χ ((e φ).toMul) := by
    rw [toCircle_sum, ← hw, TauCeti.circleProductCharacter_apply]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [AddCircle.toCircle_zsmul, TauCeti.toMul_unitAddTorusEquivPiCircle_apply]
  have hw_ann : w ∈ torusAnnihilator K := fun k hk ↦ by
    have hkH : (e k).toMul ∈ H := by
      change e.symm (Additive.ofMul (e k).toMul) ∈ K
      simpa only [ofMul_toMul, ContinuousAddEquiv.symm_apply_apply] using hk
    have hχk : χ ((e k).toMul) = 1 := by
      change χQ (QuotientGroup.mk (e k).toMul) = 1
      rw [(QuotientGroup.eq_one_iff ((e k).toMul)).mpr hkH, map_one]
    exact AddCircle.injective_toCircle one_ne_zero
      ((hpair k).trans (hχk.trans AddCircle.toCircle_zero.symm))
  have hχz : χ z = 1 := by simpa [hall w hw_ann, z] using (hpair θ).symm
  exact hχQ hχz

/-- Given a topological direct-factor splitting
`e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n)` identifying `K` with
`{θ | (e.symm θ).1 = 0}`, construct the induced isomorphism `K ≃ₜ+ UnitAddTorus (Fin b)`. -/
def torusSubgroupEquivOfSplitting {n a b : ℕ} {K : AddSubgroup (UnitAddTorus (Fin n))}
    (e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n))
    (hK : ∀ θ : UnitAddTorus (Fin n), θ ∈ K ↔ (e.symm θ).1 = 0) :
    K ≃ₜ+ UnitAddTorus (Fin b) where
  toFun k := (e.symm k.1).2
  invFun θ₂ := ⟨e (0, θ₂), (hK (e (0, θ₂))).mpr (by simp)⟩
  left_inv k := Subtype.ext <| by
    have h1 : (e.symm k.1).1 = 0 := (hK k.1).mp k.2
    calc e (0, (e.symm k.1).2) = e ((e.symm k.1).1, (e.symm k.1).2) := by rw [h1]
      _ = k.1 := e.apply_symm_apply k.1
  right_inv θ₂ := by simp
  map_add' k₁ k₂ := by
    change (e.symm (k₁.1 + k₂.1)).2 = (e.symm k₁.1).2 + (e.symm k₂.1).2
    rw [map_add, Prod.snd_add]
  continuous_toFun := continuous_snd.comp (e.symm.continuous.comp continuous_subtype_val)
  continuous_invFun := (e.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

@[simp, grind =] theorem torusSubgroupEquivOfSplitting_apply {n a b : ℕ}
    {K : AddSubgroup (UnitAddTorus (Fin n))}
    (e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n))
    (hK : ∀ θ : UnitAddTorus (Fin n), θ ∈ K ↔ (e.symm θ).1 = 0) (k : K) :
    torusSubgroupEquivOfSplitting e hK k = (e.symm k.1).2 := (rfl)

@[simp, grind =] theorem torusSubgroupEquivOfSplitting_symm_apply {n a b : ℕ}
    {K : AddSubgroup (UnitAddTorus (Fin n))}
    (e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n))
    (hK : ∀ θ : UnitAddTorus (Fin n), θ ∈ K ↔ (e.symm θ).1 = 0) (θ₂ : UnitAddTorus (Fin b)) :
    ((torusSubgroupEquivOfSplitting e hK).symm θ₂ : UnitAddTorus (Fin n)) = e (0, θ₂) := (rfl)

private lemma range_snd_eq_of_mem_iff_fst_eq_zero {A B C : Type*} [AddGroup A] [AddGroup B]
    [AddGroup C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {K : AddSubgroup C} (Φ : A × B ≃ₜ+ C) (hmem : ∀ p : C, p ∈ K ↔ (Φ.symm p).1 = 0) :
    Set.range (fun b : B ↦ Φ (0, b)) = (K : Set C) := by
  ext p; constructor
  · rintro ⟨b, rfl⟩; exact (hmem (Φ (0, b))).mpr (by simp)
  · intro hp; refine ⟨(Φ.symm p).2, ?_⟩
    have h1 : (Φ.symm p).1 = 0 := (hmem p).mp hp
    calc Φ (0, (Φ.symm p).2) = Φ ((Φ.symm p).1, (Φ.symm p).2) := by rw [h1]
      _ = p := Φ.apply_symm_apply p

/-- **Main torus splitting theorem**: every closed connected additive subgroup `K` of
`UnitAddTorus (Fin n)` splits as a topological direct factor under a unimodular integer-matrix
automorphism `M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)` with `a + b = n`. -/
theorem exists_intEquiv_torus_splitting {n : ℕ} {K : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_closed : IsClosed (K : Set (UnitAddTorus (Fin n))))
    (hK_conn : IsConnected (K : Set (UnitAddTorus (Fin n)))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
        let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
          (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
        (∀ θ : UnitAddTorus (Fin n), θ ∈ K ↔ (e.symm θ).1 = 0) ∧
          Set.range (fun θ₂ : UnitAddTorus (Fin b) ↦ e (0, θ₂)) =
            (K : Set (UnitAddTorus (Fin n))) := by
  obtain ⟨a, b, hab, M, hM⟩ := exists_intEquiv_annihilator_splitting hK_conn
  refine ⟨a, b, hab, M, ?_⟩
  let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
    (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
  have hmem : ∀ θ : UnitAddTorus (Fin n), θ ∈ K ↔ (e.symm θ).1 = 0 := by
    intro θ
    let θ' : UnitAddTorus (Fin (a + b)) := (torusEquivOfIntEquiv M).symm θ
    have hθ_eq : torusEquivOfIntEquiv M θ' = θ := (torusEquivOfIntEquiv M).apply_symm_apply θ
    have he_symm_fst : (e.symm θ).1 = ((splitTorusEquiv a b).symm θ').1 := rfl
    rw [mem_iff_forall_mem_torusAnnihilator hK_closed θ, he_symm_fst]
    have hpair (w : Fin n → ℤ) :
        ∑ j : Fin n, w j • θ j = ∑ i : Fin (a + b), intEquivTranspose M w i • θ' i := by
      rw [← hθ_eq, sum_zsmul_torusEquivOfIntEquiv]; rfl
    simp_rw [hpair]; constructor
    · intro hall; ext i₀
      have hu_mem : Pi.single (Fin.castAdd b i₀) (1 : ℤ) ∈
          intEquivTranspose M '' (torusAnnihilator K : Set (Fin n → ℤ)) := by
        rw [hM]; intro j
        have hne : Fin.natAdd a j ≠ Fin.castAdd b i₀ := fun hEq ↦ by
          have hval := congrArg Fin.val hEq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega
        simp [hne]
      obtain ⟨w, hw, hwu⟩ := hu_mem
      have h0 := hall w hw; rw [hwu] at h0
      simpa [Pi.single_apply, splitTorusEquiv_symm_fst] using h0
    · intro hfst w hw
      have hwu : ∀ j : Fin b, intEquivTranspose M w (Fin.natAdd a j) = 0 := by
        have hmem_img : intEquivTranspose M w ∈
            intEquivTranspose M '' (torusAnnihilator K : Set (Fin n → ℤ)) := ⟨w, hw, rfl⟩
        rw [hM] at hmem_img; exact hmem_img
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hk : finSumFinEquiv.symm k with i | j
      · have hk_eq : k = Fin.castAdd b i := by
          simpa [finSumFinEquiv_apply_left] using
            (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv hk)
        have hθ'0 : θ' (Fin.castAdd b i) = 0 := by
          simpa [splitTorusEquiv_symm_fst] using congr_fun hfst i
        rw [hk_eq, hθ'0, smul_zero]
      · have hk_eq : k = Fin.natAdd a j := by
          simpa [finSumFinEquiv_apply_right] using
            (finSumFinEquiv.apply_symm_apply k).symm.trans (congrArg finSumFinEquiv hk)
        rw [hk_eq, hwu j, zero_zsmul]
  exact ⟨hmem, range_snd_eq_of_mem_iff_fst_eq_zero e hmem⟩

/-- Every closed connected subgroup `K` of `UnitAddTorus (Fin n)` is isomorphic as a topological
additive group to `UnitAddTorus (Fin b)` for some `b ≤ n`. -/
theorem exists_continuousAddEquiv_torus {n : ℕ} {K : AddSubgroup (UnitAddTorus (Fin n))}
    (hK_closed : IsClosed (K : Set (UnitAddTorus (Fin n))))
    (hK_conn : IsConnected (K : Set (UnitAddTorus (Fin n)))) :
    ∃ b : ℕ, b ≤ n ∧ Nonempty (K ≃ₜ+ UnitAddTorus (Fin b)) := by
  obtain ⟨a, b, hab, M, hmem, _⟩ := exists_intEquiv_torus_splitting hK_closed hK_conn
  exact ⟨b, by omega, ⟨torusSubgroupEquivOfSplitting _ hmem⟩⟩

/-- Topological group splitting of a compact connected subgroup `K` of `ElemAbelianModel m n r F`
as a torus direct factor
`ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F`. -/
theorem exists_elemAbelianModel_torus_splitting {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK_comp : IsCompact (K : Set (ElemAbelianModel m n r F)))
    (hK_conn : IsConnected (K : Set (ElemAbelianModel m n r F))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
        let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
          (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
        (∀ p : ElemAbelianModel m n r F, p ∈ K ↔ (Φ.symm p).1 = 0) ∧
          Set.range (fun θ₂ : UnitAddTorus (Fin b) ↦ Φ (0, θ₂)) =
            (K : Set (ElemAbelianModel m n r F)) := by
  obtain ⟨K_T, hKT_closed, hKT_conn, hK_img⟩ :=
    exists_torusSubgroup_of_isCompact_isConnected hK_comp hK_conn
  obtain ⟨a, b, hab, M, hKT_mem, _⟩ := exists_intEquiv_torus_splitting hKT_closed hKT_conn
  refine ⟨a, b, hab, M, ?_⟩
  let e : UnitAddTorus (Fin a) × UnitAddTorus (Fin b) ≃ₜ+ UnitAddTorus (Fin n) :=
    (splitTorusEquiv a b).trans (torusEquivOfIntEquiv M)
  let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
    (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
  have hmem : ∀ p : ElemAbelianModel m n r F, p ∈ K ↔ (Φ.symm p).1 = 0 := by
    intro ⟨x, θ, ν, a₀⟩
    have hΦ_symm : (Φ.symm (x, θ, ν, a₀)).1 = (x, (e.symm θ).1, ν, a₀) := by
      simp [Φ, e, splitModelEquiv_symm_apply]
    rw [hΦ_symm]; constructor
    · intro hp
      have hp_img : (x, θ, ν, a₀) ∈ torusInclusion m n r F '' (K_T : Set (UnitAddTorus (Fin n))) :=
        hK_img ▸ hp
      rcases hp_img with ⟨θ', hθ', hEq⟩
      simp only [torusInclusion_apply, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      have h1 : (e.symm θ').1 = 0 := (hKT_mem θ').mp hθ'
      simp [h1]
    · intro h0; simp only [Prod.mk_eq_zero] at h0; rcases h0 with ⟨rfl, hθ, rfl, rfl⟩
      change (0, θ, 0, 0) ∈ (K : Set (ElemAbelianModel m n r F))
      rw [hK_img]; exact ⟨θ, (hKT_mem θ).mpr hθ, rfl⟩
  exact ⟨hmem, range_snd_eq_of_mem_iff_fst_eq_zero Φ hmem⟩

/-- **Main elementary abelian group splitting theorem**: every compact connected additive subgroup
`K` of `ElemAbelianModel m n r F` splits off as a torus direct factor
`Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F` via a unimodular
`ℤ`-linear equivalence `M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)`, and the induced Fréchet
isomorphism `elemSchwartzEquivOfIntEquiv M` identifies `K`-invariance with
`UnitAddTorus (Fin b)`-invariance. -/
theorem exists_elemAbelian_torus_splitting {m n r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    [TopologicalSpace F] [DiscreteTopology F] {K : AddSubgroup (ElemAbelianModel m n r F)}
    (hK_comp : IsCompact (K : Set (ElemAbelianModel m n r F)))
    (hK_conn : IsConnected (K : Set (ElemAbelianModel m n r F))) :
    ∃ a b : ℕ, a + b = n ∧
      ∃ M : (Fin (a + b) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
        let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
          (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
        (∀ p : ElemAbelianModel m n r F, p ∈ K ↔ (Φ.symm p).1 = 0) ∧
          Set.range (fun θ₂ : UnitAddTorus (Fin b) ↦ Φ (0, θ₂)) =
            (K : Set (ElemAbelianModel m n r F)) ∧
          (∀ f : ElemAbelianSchwartz m n r F,
            (∀ k ∈ K, translateCLM k f = f) ↔
              ∀ θ₂ : UnitAddTorus (Fin b),
                translateCLM (0, splitTorusEquiv a b (0, θ₂), 0, 0)
                  (elemSchwartzEquivOfIntEquiv M f) =
                  elemSchwartzEquivOfIntEquiv M f) := by
  obtain ⟨a, b, hab, M, hmem, hrange⟩ :=
    exists_elemAbelianModel_torus_splitting hK_comp hK_conn
  refine ⟨a, b, hab, M, hmem, hrange, fun f ↦ ?_⟩
  let Φ : ElemAbelianModel m a r F × UnitAddTorus (Fin b) ≃ₜ+ ElemAbelianModel m n r F :=
    (splitModelEquiv m a b r F).trans (modelEquivOfIntEquiv m r F M)
  have hΦ0 (θ₂ : UnitAddTorus (Fin b)) :
      Φ (0, θ₂) = (0, torusEquivOfIntEquiv M (splitTorusEquiv a b (0, θ₂)), 0, 0) := by
    change modelEquivOfIntEquiv m r F M (splitModelEquiv m a b r F ((0, 0, 0, 0), θ₂)) = _
    rw [splitModelEquiv_apply, modelEquivOfIntEquiv_apply]
  constructor
  · intro hinv θ₂
    have hk_mem : Φ (0, θ₂) ∈ K := by
      change Φ (0, θ₂) ∈ (K : Set (ElemAbelianModel m n r F))
      rw [← hrange]; exact ⟨θ₂, rfl⟩
    rw [elemSchwartzEquivOfIntEquiv_translateCLM, ← hΦ0 θ₂, hinv _ hk_mem]
  · intro hinv k hk
    rcases (hrange.symm ▸ hk : k ∈ Set.range (fun θ₂ : UnitAddTorus (Fin b) ↦ Φ (0, θ₂))) with
      ⟨θ₂, rfl⟩
    apply (elemSchwartzEquivOfIntEquiv M).injective; dsimp only
    rw [hΦ0 θ₂, ← elemSchwartzEquivOfIntEquiv_translateCLM M (0, splitTorusEquiv a b (0, θ₂), 0, 0)]
    exact hinv θ₂

end TorusSplitting

/-! ### Concrete nontrivial witness on `UnitAddTorus (Fin 2)` -/

section DiagonalWitness

/-- The diagonal subgroup `{θ | θ 0 = θ 1}` of `UnitAddTorus (Fin 2)`. -/
def diagTorusSubgroup : AddSubgroup (UnitAddTorus (Fin 2)) where
  carrier := {θ : UnitAddTorus (Fin 2) | θ 0 = θ 1}
  zero_mem' := rfl
  add_mem' {θ₁ θ₂} h₁ h₂ := by change θ₁ 0 + θ₂ 0 = θ₁ 1 + θ₂ 1; rw [h₁, h₂]
  neg_mem' {θ} h := by change -θ 0 = -θ 1; rw [h]

@[simp, grind =] theorem mem_diagTorusSubgroup_iff (θ : UnitAddTorus (Fin 2)) :
    θ ∈ diagTorusSubgroup ↔ θ 0 = θ 1 := Iff.rfl

/-- The diagonal subgroup `diagTorusSubgroup` is closed in `UnitAddTorus (Fin 2)`. -/
theorem isClosed_diagTorusSubgroup :
    IsClosed (diagTorusSubgroup : Set (UnitAddTorus (Fin 2))) :=
  isClosed_eq (continuous_apply 0) (continuous_apply 1)

/-- The diagonal subgroup `diagTorusSubgroup` is connected in `UnitAddTorus (Fin 2)`. -/
theorem isConnected_diagTorusSubgroup :
    IsConnected (diagTorusSubgroup : Set (UnitAddTorus (Fin 2))) := by
  have hcircle_conn : IsConnected (Set.univ : Set UnitAddCircle) := by
    have himg : (QuotientAddGroup.mk : ℝ → UnitAddCircle) '' Set.univ = Set.univ :=
      Set.image_univ.trans QuotientAddGroup.mk_surjective.range_eq
    exact himg ▸ isConnected_univ.image _ QuotientAddGroup.continuous_mk.continuousOn
  have hdiag_eq : (diagTorusSubgroup : Set (UnitAddTorus (Fin 2))) =
      (fun t : UnitAddCircle ↦ fun _ : Fin 2 ↦ t) '' Set.univ := by
    ext θ; constructor
    · intro hθ
      refine ⟨θ 0, Set.mem_univ _, ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact hθ
    · rintro ⟨t, -, rfl⟩; rfl
  exact hdiag_eq ▸ hcircle_conn.image _ (continuous_pi fun _ ↦ continuous_id).continuousOn

/-- Explicit unimodular shear equivalence `(Fin (1 + 1) → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ)` mapping
`(u 0, u 1)` to `(u 0 + u 1, u 1)`, which splits `diagTorusSubgroup` as the second factor. -/
def diagTorusShearEquiv : (Fin (1 + 1) → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun u j := if j = 0 then u 0 + u 1 else u 1
  invFun v i := if i = 0 then v 0 - v 1 else v 1
  left_inv u := funext fun i ↦ by fin_cases i <;> simp
  right_inv v := funext fun j ↦ by fin_cases j <;> simp
  map_add' u₁ u₂ := funext fun j ↦ by fin_cases j <;> simp; abel
  map_smul' c u := funext fun j ↦ by fin_cases j <;> simp [mul_add]

/-- Concrete splitting witness: `diagTorusSubgroup` in `UnitAddTorus (Fin 2)` splits explicitly
with `a = 1`, `b = 1` via `diagTorusShearEquiv`, and satisfies the hypotheses of
`exists_intEquiv_torus_splitting`. -/
theorem diagTorusSubgroup_splitting_witness :
    let e : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ≃ₜ+ UnitAddTorus (Fin 2) :=
      (splitTorusEquiv 1 1).trans (torusEquivOfIntEquiv diagTorusShearEquiv)
    (∀ θ : UnitAddTorus (Fin 2), θ ∈ diagTorusSubgroup ↔ (e.symm θ).1 = 0) ∧
      Set.range (fun θ₂ : UnitAddTorus (Fin 1) ↦ e (0, θ₂)) =
        (diagTorusSubgroup : Set (UnitAddTorus (Fin 2))) := by
  let e : UnitAddTorus (Fin 1) × UnitAddTorus (Fin 1) ≃ₜ+ UnitAddTorus (Fin 2) :=
    (splitTorusEquiv 1 1).trans (torusEquivOfIntEquiv diagTorusShearEquiv)
  have hmem : ∀ θ : UnitAddTorus (Fin 2), θ ∈ diagTorusSubgroup ↔ (e.symm θ).1 = 0 := by
    intro θ
    have hfst0 : (e.symm θ).1 0 = θ 0 - θ 1 := by
      change ((splitTorusEquiv 1 1).symm
        ((torusEquivOfIntEquiv diagTorusShearEquiv).symm θ)).1 0 = θ 0 - θ 1
      rw [splitTorusEquiv_symm_fst, torusEquivOfIntEquiv_symm, torusEquivOfIntEquiv_apply,
        Fin.sum_univ_two]
      simp [diagTorusShearEquiv, sub_eq_add_neg]
    rw [mem_diagTorusSubgroup_iff]; constructor
    · intro h; ext i; fin_cases i; change (e.symm θ).1 0 = 0; rw [hfst0, h, sub_self]
    · intro h; exact sub_eq_zero.mp (hfst0 ▸ congr_fun h 0)
  exact ⟨hmem, range_snd_eq_of_mem_iff_fst_eq_zero e hmem⟩

end DiagonalWitness

end ElemAbelianSchwartz

end SchwartzBruhat
