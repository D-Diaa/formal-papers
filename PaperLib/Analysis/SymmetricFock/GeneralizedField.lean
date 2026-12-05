/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import PaperLib.Analysis.SymmetricFock.WeylConjugation

import Mathlib.Data.Fintype.Perm

/-!
# Generalized Bosonic Field Operators, Higher Number Domains, and Vacuum Wick's Theorem

Doubled-space formalism for generalized bosonic field operators $A_J^\star(F), A_J(F)$ on
`SymmetricFock.SymFock H` over a complex inner product space `H` with antiunitary
`J : H ≃ₗᵢ⋆[ℂ] H`: doubled-space maps (`qMap`, `swapConj`, `symplecticSign`), higher number
domains `numberOpPowDomain k` ($\mathcal{D}(\mathcal{N}^{k/2})$), generalized CCR, exact Weyl
shifts, iterated products `genAnnihilProd`, pairings `Pairings`, and Vacuum Wick's theorem.

## Main declarations
* `SymmetricFock.qMap`, `SymmetricFock.swapConj`, `SymmetricFock.symplecticSign`,
  `SymmetricFock.numberOpPowDomain`, `SymmetricFock.annihilOp_mem_numberOpPowDomain`,
  `SymmetricFock.createOp_mem_numberOpPowDomain`,
  `SymmetricFock.dGammaBounded_mem_numberOpPowDomain`
* `SymmetricFock.genCreateOp`, `SymmetricFock.genAnnihilOp`,
  `SymmetricFock.genAnnihilOp_genCreateOp_sub`, `SymmetricFock.genAnnihilOp_comm_sub`,
  `SymmetricFock.weylShift`, `SymmetricFock.weylOp_symm_numberOp_weylOp`,
  `SymmetricFock.weylOp_mem_numberOpPowDomain`,
  `SymmetricFock.weylShift_genAnnihilOp_weylShift_symm`,
  `SymmetricFock.weylShift_genCreateOp_weylShift_symm`
* `SymmetricFock.genAnnihilProd`, `SymmetricFock.vacuumPair`, `SymmetricFock.Pairings`,
  `SymmetricFock.inner_vacuum_genAnnihilProd_odd`,
  `SymmetricFock.inner_vacuum_genAnnihilProd_even`
-/
public section
noncomputable section
open Complex Filter InnerProductSpace Set Submodule
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology
namespace SymmetricFock

open PaperLib.SymmetricFock
universe u

/-! ### 1. Doubled Hilbert Space Helpers -/
section SymplecticSign
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The block-diagonal symplectic sign operator `diag(1, -1)` on `WithLp 2 (H × H)`. -/
def symplecticSign : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp 1 0 0 (-1)
end SymplecticSign
section DoubledSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The real-linear diagonal embedding `f ↦ (f, J f)` into `WithLp 2 (H × H)`. -/
def qMap (J : H ≃ₗᵢ⋆[ℂ] H) : H →ₗ[ℝ] WithLp 2 (H × H) where
  toFun f := WithLp.toLp 2 (f, J f)
  map_add' f g := WithLp.ofLp_injective 2 <| Prod.ext rfl (map_add J f g)
  map_smul' r f := WithLp.ofLp_injective 2 <| Prod.ext rfl (by
    change J ((r : ℂ) • f) = (r : ℂ) • J f; rw [map_smulₛₗ, Complex.conj_ofReal])

theorem qMap_def (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) : qMap J f = WithLp.toLp 2 (f, J f) := by rfl

@[simp, grind =] theorem qMap_apply (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) :
    qMap J f = WithLp.toLp 2 (f, J f) := by rfl

/-- Norm formula `‖qMap J f‖ = Real.sqrt 2 * ‖f‖`. -/
theorem norm_qMap (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) : ‖qMap J f‖ = Real.sqrt 2 * ‖f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [qMap_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]; simp; ring

/-- Inner product of two diagonal vectors: `⟪qMap J x, qMap J y⟫_ℂ = 2 * Re ⟪x, y⟫_ℂ`. -/
theorem inner_qMap_qMap (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪qMap J x, qMap J y⟫_ℂ = ((2 * (⟪x, y⟫_ℂ).re : ℝ) : ℂ) := by
  rw [qMap_apply, qMap_apply, WithLp.prod_inner_apply]
  simp only [inner_conjLinearIsometryEquiv]; rw [← inner_conj_symm y x, Complex.add_conj]

/-- Swapped antiunitary equivalence `(f, g) ↦ (J g, J f)` on `WithLp 2 (H × H)`. -/
def swapConj (J : H ≃ₗᵢ⋆[ℂ] H) : WithLp 2 (H × H) ≃ₗᵢ⋆[ℂ] WithLp 2 (H × H) where
  toFun F := WithLp.toLp 2 (J F.snd, J F.fst)
  invFun F := WithLp.toLp 2 (J.symm F.snd, J.symm F.fst)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 <|
    Prod.ext (by simp [map_smulₛₗ]) (by simp [map_smulₛₗ])
  left_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  right_inv _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  norm_map' F := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp; ring

theorem swapConj_def (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    swapConj J F = WithLp.toLp 2 (J F.snd, J F.fst) := by rfl

@[simp, grind =] theorem swapConj_apply (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    swapConj J F = WithLp.toLp 2 (J F.snd, J F.fst) := by rfl

/-- `swapConj J` is an antiunitary conjugation whenever `J` is a conjugation. -/
theorem isConjugation_swapConj {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) :
    IsConjugation (swapConj J) := fun _ ↦
  WithLp.ofLp_injective 2 <| Prod.ext (by simp [hJ.apply_apply]) (by simp [hJ.apply_apply])

/-- Diagonal vectors `qMap J f` are fixed by `swapConj J` when `J` is a conjugation. -/
theorem swapConj_qMap {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (f : H) :
    swapConj J (qMap J f) = qMap J f :=
  WithLp.ofLp_injective 2 <| Prod.ext (by simp [hJ.apply_apply]) (by simp)

/-- Inner product identity `⟪qMap J η, swapConj J F⟫_ℂ = conj ⟪qMap J η, F⟫_ℂ`. -/
theorem inner_qMap_swapConj {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (η : H)
    (F : WithLp 2 (H × H)) : ⟪qMap J η, swapConj J F⟫_ℂ = starRingEnd ℂ ⟪qMap J η, F⟫_ℂ := by
  conv_lhs => rw [← swapConj_qMap hJ η]
  rw [inner_conjLinearIsometryEquiv, inner_conj_symm]

theorem symplecticSign_def :
    symplecticSign H = ContinuousLinearMap.blockOp (1 : H →L[ℂ] H) 0 0 (-1) := by rfl

@[simp, grind =] theorem symplecticSign_apply (F : WithLp 2 (H × H)) :
    symplecticSign H F = WithLp.toLp 2 (F.fst, -F.snd) := by
  rw [symplecticSign_def, ContinuousLinearMap.blockOp_apply]; simp

/-- `symplecticSign H` is self-adjoint on a complete Hilbert space `H`. -/
theorem isSelfAdjoint_symplecticSign [CompleteSpace H] : IsSelfAdjoint (symplecticSign H) :=
  (ContinuousLinearMap.isSelfAdjoint_blockOp_iff ..).mpr
    ⟨IsSelfAdjoint.one _, (IsSelfAdjoint.one _).neg, by simp⟩

/-- `symplecticSign H` squares to the identity operator. -/
theorem symplecticSign_sq : symplecticSign H ∘L symplecticSign H = 1 := by
  rw [symplecticSign_def, ContinuousLinearMap.blockOp_comp_blockOp]
  ext F; exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

theorem inner_symplecticSign_apply (F₁ F₂ : WithLp 2 (H × H)) :
    ⟪F₁, symplecticSign H F₂⟫_ℂ = ⟪F₁.fst, F₂.fst⟫_ℂ - ⟪F₁.snd, F₂.snd⟫_ℂ := by
  rw [symplecticSign_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_right, sub_eq_add_neg]
end DoubledSpace

/-! ### 2. Higher Number-Operator Domains $\mathcal{D}(\mathcal{N}^{k/2})$ -/

section NumberOpPowDomain
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $k$-th half-power number-operator domain $\mathcal{D}(\mathcal{N}^{k/2})$. -/
def numberOpPowDomain (k : ℕ) : Submodule ℂ (SymFock H) :=
  fockWeightDomain (fun n : ℕ ↦ (((Real.sqrt (n : ℝ)) ^ k : ℝ) : ℂ))

theorem numberOpPowDomain_def (k : ℕ) : numberOpPowDomain (H := H) k =
    fockWeightDomain (fun n : ℕ ↦ (((Real.sqrt (n : ℝ)) ^ k : ℝ) : ℂ)) := by rfl

private lemma mem_powDom_cast {k m : ℕ} (h : k = m) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : Ψ ∈ numberOpPowDomain m := h ▸ hΨ

private lemma lp_norm_sq_summable (Ψ : SymFock H) : Summable (fun n : ℕ ↦ ‖Ψ n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp Ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

@[simp, grind =] theorem mem_numberOpPowDomain_iff (k : ℕ) (Ψ : SymFock H) :
    Ψ ∈ numberOpPowDomain k ↔ Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖Ψ n‖ ^ 2) := by
  rw [numberOpPowDomain_def, mem_fockWeightDomain_iff_summable]; refine summable_congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) k),
    ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]

@[simp] theorem numberOpPowDomain_zero_eq_top : numberOpPowDomain (H := H) 0 = ⊤ := by
  ext Ψ; simp only [mem_numberOpPowDomain_iff, pow_zero, one_mul, Submodule.mem_top, iff_true]
  exact lp_norm_sq_summable Ψ

@[simp] theorem numberOpPowDomain_one_eq_numberOpSqrt :
    numberOpPowDomain (H := H) 1 = (numberOpSqrt (H := H)).domain := by
  ext Ψ; simp [mem_numberOpSqrt_domain_iff]

@[simp] theorem numberOpPowDomain_two_eq_numberOp :
    numberOpPowDomain (H := H) 2 = (numberOp (H := H)).domain := by
  ext Ψ; simp [mem_numberOp_domain_iff]

/-- The domains `numberOpPowDomain k` form an antitone filtration in `k : ℕ`. -/
theorem numberOpPowDomain_antitone {k m : ℕ} (hkm : k ≤ m) :
    numberOpPowDomain (H := H) m ≤ numberOpPowDomain (H := H) k := fun Ψ hΨ ↦ by
  rw [mem_numberOpPowDomain_iff] at hΨ ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hΨ.add (lp_norm_sq_summable Ψ))
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases k.eq_zero_or_pos with rfl | hk
    · simp only [Nat.cast_zero, pow_zero, one_mul, le_add_iff_nonneg_left]; positivity
    · simp only [Nat.cast_zero, zero_pow hk.ne', zero_mul]; positivity
  · nlinarith [mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) hkm) (sq_nonneg ‖Ψ n‖), sq_nonneg ‖Ψ n‖]

theorem numberOpPowDomain_le_numberOpSqrt {k : ℕ} (hk : 1 ≤ k) :
    numberOpPowDomain (H := H) k ≤ (numberOpSqrt (H := H)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ numberOpPowDomain_antitone hk

theorem numberOpPowDomain_le_numberOp {k : ℕ} (hk : 2 ≤ k) :
    numberOpPowDomain (H := H) k ≤ (numberOp (H := H)).domain :=
  numberOpPowDomain_two_eq_numberOp (H := H) ▸ numberOpPowDomain_antitone hk

/-- Every coherent vector `expVec f` belongs to `numberOpPowDomain k` for all `k : ℕ`. -/
theorem expVec_mem_numberOpPowDomain (k : ℕ) (f : H) : expVec f ∈ numberOpPowDomain k := by
  rw [numberOpPowDomain_def]
  refine expVec_mem_fockWeightDomain_of_exp_bound (C := 1) (R := (2 : ℝ) ^ k) (fun n ↦ ?_) f
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) k),
    ← pow_mul, mul_comm k n, pow_mul]
  have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := le_of_sq_le_sq
    (by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (by positivity)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (h1.trans (by exact_mod_cast Nat.lt_two_pow_self (n := n))) k

/-- The Fock vacuum belongs to `numberOpPowDomain k` for every `k : ℕ`. -/
theorem vacuum_mem_numberOpPowDomain (k : ℕ) : (vacuum : SymFock H) ∈ numberOpPowDomain k :=
  expVec_zero_vec (H := H) ▸ expVec_mem_numberOpPowDomain k 0

/-- Every finite-particle vector belongs to `numberOpPowDomain k` for every `k : ℕ`. -/
theorem finiteParticleSubmodule_le_numberOpPowDomain (k : ℕ) :
    FiniteParticleSubmodule H ≤ numberOpPowDomain (H := H) k := fun Ψ hΨ ↦
  (mem_numberOpPowDomain_iff k Ψ).mpr <|
    summable_of_ne_finset_zero (s := (mem_finiteParticleSubmodule_iff.mp hΨ).toFinset) fun n hn ↦
      by simp [of_not_not fun hne ↦ hn ((Set.Finite.mem_toFinset _).mpr hne)]

private lemma mem_numberOpPowDomain_add_two_iff (k : ℕ) (Ψ : SymFock H) :
    Ψ ∈ numberOpPowDomain (k + 2) ↔
      ∃ hΨ : Ψ ∈ (numberOp (H := H)).domain, numberOp ⟨Ψ, hΨ⟩ ∈ numberOpPowDomain k := by
  have heq : ∀ (hΨ : Ψ ∈ (numberOp (H := H)).domain) (n : ℕ),
      (n : ℝ) ^ k * ‖numberOp ⟨Ψ, hΨ⟩ n‖ ^ 2 = (n : ℝ) ^ (k + 2) * ‖Ψ n‖ ^ 2 := fun _ n ↦ by
    rw [numberOp_apply, norm_smul, Complex.norm_natCast, mul_pow, pow_add]; ring
  exact ⟨fun h ↦ ⟨numberOpPowDomain_le_numberOp (by omega) h, (mem_numberOpPowDomain_iff k _).mpr
      (((mem_numberOpPowDomain_iff (k + 2) Ψ).mp h).congr fun n ↦ (heq _ n).symm)⟩,
    fun ⟨hΨ, hk⟩ ↦ (mem_numberOpPowDomain_iff _ _).mpr
      (((mem_numberOpPowDomain_iff k _).mp hk).congr (heq hΨ))⟩

/-- `annihilOp f` maps `numberOpPowDomain (k + 1)` into `numberOpPowDomain k`. -/
theorem annihilOp_mem_numberOpPowDomain (k : ℕ) (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    annihilOp f ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ ∈
      numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff 1).mpr ((mem_numberOpPowDomain_iff (k + 1) Ψ).mp hΨ)).mul_left
      (‖f‖ ^ 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (((annihilSector n f).le_opNorm (Ψ (n + 1))).trans
    (mul_le_mul_of_nonneg_right (norm_annihilSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hpow : (n : ℝ) ^ k * ((n : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; gcongr; linarith
  change (n : ℝ) ^ k * ‖annihilSector n f (Ψ (n + 1))‖ ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k),
    mul_le_mul_of_nonneg_right hpow (mul_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖Ψ (n + 1)‖))]

/-- `createOp f` maps `numberOpPowDomain (k + 1)` into `numberOpPowDomain k`. -/
theorem createOp_mem_numberOpPowDomain (k : ℕ) (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    createOp f ⟨Ψ, numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ ∈
      numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff, ← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff (k + 1) Ψ).mp hΨ).add (lp_norm_sq_summable Ψ)).mul_left
      ((2 : ℝ) ^ (k + 1) * ‖f‖ ^ 2))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (((createSector n f).le_opNorm (Ψ n)).trans
    (mul_le_mul_of_nonneg_right (norm_createSector_le n f) (norm_nonneg _))) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have hpow : ((n : ℝ) + 1) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k + 1) + 1) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, zero_add, one_pow, zero_pow (Nat.succ_ne_zero k), mul_one]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    · have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
      exact (pow_le_pow_left₀ (by positivity) hle (k + 1)).trans <|
        (mul_pow 2 (n : ℝ) (k + 1)).le.trans (by gcongr; linarith)
  change ((n + 1 : ℕ) : ℝ) ^ k * ‖createSector n f (Ψ n)‖ ^ 2 ≤ _; push_cast
  rw [pow_succ ((n : ℝ) + 1) k] at hpow
  nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity : (0 : ℝ) ≤ n + 1) k),
    mul_le_mul_of_nonneg_right hpow (mul_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖Ψ n‖))]

/-- `dGammaBounded A` maps `numberOpPowDomain (k + 2)` into `numberOpPowDomain k`. -/
theorem dGammaBounded_mem_numberOpPowDomain (k : ℕ) (A : H →L[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain (k + 2)) :
    dGammaBounded A ⟨Ψ, numberOp_domain_le_dGammaBounded_domain A
      (numberOpPowDomain_le_numberOp (by omega) hΨ)⟩ ∈ numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((mem_numberOpPowDomain_iff (k + 2) Ψ).mp hΨ).mul_left (‖A‖ ^ 2))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (((dGammaSector n A).le_opNorm (Ψ n)).trans
    (mul_le_mul_of_nonneg_right (norm_dGammaSector_le n A) (norm_nonneg _))) 2
  rw [dGammaBounded_apply]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by rw [pow_add]; ring)
end NumberOpPowDomain

/-! ### 3. Generalized Creation & Annihilation Operators and CCR -/

section GeneralizedFieldOps
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma annihilOp_add_vec (f₁ f₂ : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    annihilOp (f₁ + f₂) Ψ = annihilOp f₁ Ψ + annihilOp f₂ Ψ := lp.ext <| funext fun n ↦ by
  change annihilSector n (f₁ + f₂) _ = annihilSector n f₁ _ + annihilSector n f₂ _
  rw [annihilSector_add_vec, add_apply]

private lemma annihilOp_smul_vec (c : ℂ) (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    annihilOp (c • f) Ψ = starRingEnd ℂ c • annihilOp f Ψ := lp.ext <| funext fun n ↦ by
  change annihilSector n (c • f) _ = starRingEnd ℂ c • annihilSector n f _
  rw [annihilSector_smul_vec, smul_apply]

private lemma createOp_add_vec (f₁ f₂ : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    createOp (f₁ + f₂) Ψ = createOp f₁ Ψ + createOp f₂ Ψ := lp.ext <| funext fun n ↦ by
  rcases n with _ | m
  · simp [createOp_apply_zero]
  · rw [lp.coeFn_add, Pi.add_apply, createOp_apply_succ, createOp_apply_succ,
      createOp_apply_succ, createSector_add_vec, add_apply]

private lemma createOp_smul_vec (c : ℂ) (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    createOp (c • f) Ψ = c • createOp f Ψ := lp.ext <| funext fun n ↦ by
  rcases n with _ | m
  · simp [createOp_apply_zero]
  · rw [lp.coeFn_smul, Pi.smul_apply, createOp_apply_succ, createOp_apply_succ,
      createSector_smul_vec, smul_apply]

/-- Generalized bosonic creation operator $A_J^\star(F) = a^*(F_1) + a(J F_2)$. -/
@[expose] def genCreateOp (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    SymFock H →ₗ.[ℂ] SymFock H :=
  ⟨(numberOpSqrt (H := H)).domain, createOpLinear F.fst + annihilOpLinear (J F.snd)⟩

/-- Generalized bosonic annihilation operator $A_J(F) = a(F_1) + a^*(J F_2)$. -/
@[expose] def genAnnihilOp (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    SymFock H →ₗ.[ℂ] SymFock H :=
  ⟨(numberOpSqrt (H := H)).domain, annihilOpLinear F.fst + createOpLinear (J F.snd)⟩

theorem genCreateOp_def (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    genCreateOp J F = ⟨(numberOpSqrt (H := H)).domain,
      createOpLinear F.fst + annihilOpLinear (J F.snd)⟩ := by rfl

theorem genAnnihilOp_def (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    genAnnihilOp J F = ⟨(numberOpSqrt (H := H)).domain,
      annihilOpLinear F.fst + createOpLinear (J F.snd)⟩ := by rfl

@[simp, grind =] theorem genCreateOp_domain (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    (genCreateOp J F).domain = (numberOpSqrt (H := H)).domain := by rfl

@[simp, grind =] theorem genAnnihilOp_domain (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    (genAnnihilOp J F).domain = (numberOpSqrt (H := H)).domain := by rfl

@[simp, grind =] theorem genCreateOp_apply (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genCreateOp J F Ψ = createOp F.fst Ψ + annihilOp (J F.snd) Ψ := by rfl

@[simp, grind =] theorem genAnnihilOp_apply (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genAnnihilOp J F Ψ = annihilOp F.fst Ψ + createOp (J F.snd) Ψ := by rfl

private lemma genAnnihilOp_congr_val (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ Φ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain)
    (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain) (h : Ψ = Φ) :
    genAnnihilOp J F ⟨Ψ, hΨ⟩ = genAnnihilOp J F ⟨Φ, hΦ⟩ := by subst h; rfl

private lemma annihilOp_congr_val (f : H) {Ψ Φ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) (hΦ : Φ ∈ (numberOpSqrt (H := H)).domain)
    (h : Ψ = Φ) : annihilOp f ⟨Ψ, hΨ⟩ = annihilOp f ⟨Φ, hΦ⟩ := by subst h; rfl

theorem genCreateOp_add (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genCreateOp J (F₁ + F₂) Ψ = genCreateOp J F₁ Ψ + genCreateOp J F₂ Ψ := by
  rw [genCreateOp_apply, genCreateOp_apply, genCreateOp_apply, WithLp.add_fst, WithLp.add_snd,
    map_add J, createOp_add_vec, annihilOp_add_vec]; abel

theorem genCreateOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genCreateOp J (c • F) Ψ = c • genCreateOp J F Ψ := by
  rw [genCreateOp_apply, genCreateOp_apply, WithLp.smul_fst, WithLp.smul_snd, map_smulₛₗ J,
    createOp_smul_vec, annihilOp_smul_vec, Complex.conj_conj, smul_add]

theorem genAnnihilOp_add (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genAnnihilOp J (F₁ + F₂) Ψ = genAnnihilOp J F₁ Ψ + genAnnihilOp J F₂ Ψ := by
  rw [genAnnihilOp_apply, genAnnihilOp_apply, genAnnihilOp_apply, WithLp.add_fst, WithLp.add_snd,
    map_add J, annihilOp_add_vec, createOp_add_vec]; abel

theorem genAnnihilOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    genAnnihilOp J (c • F) Ψ = starRingEnd ℂ c • genAnnihilOp J F Ψ := by
  rw [genAnnihilOp_apply, genAnnihilOp_apply, WithLp.smul_fst, WithLp.smul_snd, map_smulₛₗ J,
    annihilOp_smul_vec, createOp_smul_vec, smul_add]

private lemma genAnnihilOp_apply_eq_genCreateOp_swapConj {J : H ≃ₗᵢ⋆[ℂ] H}
    (hJ : IsConjugation J) (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    genAnnihilOp J F Ψ = genCreateOp J (swapConj J F) Ψ := by
  change annihilOp F.fst Ψ + createOp (J F.snd) Ψ =
    createOp (J F.snd) Ψ + annihilOp (J (J F.fst)) Ψ
  rw [hJ.apply_apply, add_comm]

/-- Symmetry relation $A_J(F) = A_J^\star(\mathcal{J} F)$ when `J` is a conjugation. -/
theorem genAnnihilOp_eq_genCreateOp_swapConj {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (F : WithLp 2 (H × H)) : genAnnihilOp J F = genCreateOp J (swapConj J F) :=
  LinearPMap.ext rfl fun Ψ h₁ _ ↦ genAnnihilOp_apply_eq_genCreateOp_swapConj hJ F ⟨Ψ, h₁⟩

/-- On diagonal vectors `qMap J f`, `genCreateOp J` reduces to `fieldOp f`. -/
theorem genCreateOp_qMap {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (f : H) :
    genCreateOp J (qMap J f) = fieldOp f := LinearPMap.ext rfl fun Ψ h₁ _ ↦ by
  change createOp f ⟨Ψ, h₁⟩ + annihilOp (J (J f)) ⟨Ψ, h₁⟩ =
    createOp f ⟨Ψ, h₁⟩ + annihilOp f ⟨Ψ, h₁⟩; rw [hJ.apply_apply]

/-- On diagonal vectors `qMap J f`, `genAnnihilOp J` reduces to `fieldOp f`. -/
theorem genAnnihilOp_qMap {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (f : H) :
    genAnnihilOp J (qMap J f) = fieldOp f := by
  rw [genAnnihilOp_eq_genCreateOp_swapConj hJ, swapConj_qMap hJ, genCreateOp_qMap hJ]

/-- Formal adjointness identity `⟪genAnnihilOp J F Ψ, Φ⟫_ℂ = ⟪Ψ, genCreateOp J F Φ⟫_ℂ`. -/
theorem inner_genAnnihilOp_eq_inner_genCreateOp (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ Φ : (numberOpSqrt (H := H)).domain) :
    ⟪genAnnihilOp J F Ψ, (Φ : SymFock H)⟫_ℂ = ⟪(Ψ : SymFock H), genCreateOp J F Φ⟫_ℂ := by
  rw [genAnnihilOp_apply, genCreateOp_apply, inner_add_left, inner_add_right,
    inner_annihilOp_eq_inner_createOp F.fst Ψ Φ,
    ← inner_conj_symm (Ψ : SymFock H) (annihilOp (J F.snd) Φ),
    inner_annihilOp_eq_inner_createOp (J F.snd) Φ Ψ, inner_conj_symm]

omit [InnerProductSpace ℂ H] in
private lemma norm_fst_add_norm_snd_le (F : WithLp 2 (H × H)) :
    ‖F.fst‖ + ‖F.snd‖ ≤ Real.sqrt 2 * ‖F‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg (‖F.fst‖ - ‖F.snd‖)]

/-- Relative bound `‖genCreateOp J F Ψ‖ ≤ √2 * ‖F‖ * ‖(N + 1)^{1/2} Ψ‖`. -/
theorem norm_genCreateOp_le (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖genCreateOp J F Ψ‖ ≤ Real.sqrt 2 * ‖F‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [genCreateOp_apply]; have h1 := norm_createOp_le F.fst Ψ
  have h2 := norm_annihilOp_le_shiftSqrt (J F.snd) Ψ; rw [J.norm_map] at h2
  exact ((norm_add_le _ _).trans (by linarith)).trans
    (mul_le_mul_of_nonneg_right (norm_fst_add_norm_snd_le F) (norm_nonneg _))

/-- Relative bound `‖genAnnihilOp J F Ψ‖ ≤ √2 * ‖F‖ * ‖(N + 1)^{1/2} Ψ‖`. -/
theorem norm_genAnnihilOp_le (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖genAnnihilOp J F Ψ‖ ≤ Real.sqrt 2 * ‖F‖ * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  rw [genAnnihilOp_apply]; have h1 := norm_annihilOp_le_shiftSqrt F.fst Ψ
  have h2 := norm_createOp_le (J F.snd) Ψ; rw [J.norm_map] at h2
  exact ((norm_add_le _ _).trans (by linarith)).trans
    (mul_le_mul_of_nonneg_right (norm_fst_add_norm_snd_le F) (norm_nonneg _))

/-- `genAnnihilOp J F` maps `numberOpPowDomain (k + 1)` into `numberOpPowDomain k`. -/
theorem genAnnihilOp_mem_numberOpPowDomain (k : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    genAnnihilOp J F ⟨Ψ, numberOpPowDomain_le_numberOpSqrt
      (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ ∈ numberOpPowDomain k :=
  (numberOpPowDomain k).add_mem
    (annihilOp_mem_numberOpPowDomain k F.fst hΨ) (createOp_mem_numberOpPowDomain k (J F.snd) hΨ)

/-- `genCreateOp J F` maps `numberOpPowDomain (k + 1)` into `numberOpPowDomain k`. -/
theorem genCreateOp_mem_numberOpPowDomain (k : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 1)) :
    genCreateOp J F ⟨Ψ, numberOpPowDomain_le_numberOpSqrt
      (Nat.succ_le_succ (Nat.zero_le k)) hΨ⟩ ∈ numberOpPowDomain k :=
  (numberOpPowDomain k).add_mem
    (createOp_mem_numberOpPowDomain k F.fst hΨ) (annihilOp_mem_numberOpPowDomain k (J F.snd) hΨ)

theorem genAnnihilOp_mem_numberOpSqrt_domain (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    genAnnihilOp J F ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain :=
  (numberOpSqrt (H := H)).domain.add_mem
    (annihilOp_mem_numberOpSqrt_domain F.fst hΨ) (createOp_mem_numberOpSqrt_domain (J F.snd) hΨ)

theorem genCreateOp_mem_numberOpSqrt_domain (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    genCreateOp J F ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain :=
  (numberOpSqrt (H := H)).domain.add_mem
    (createOp_mem_numberOpSqrt_domain F.fst hΨ) (annihilOp_mem_numberOpSqrt_domain (J F.snd) hΨ)

/-- **Generalized bosonic CCR**: `[A_J(F₁), A_J^*(F₂)] Ψ = ⟪F₁, S F₂⟫_ℂ • Ψ`. -/
theorem genAnnihilOp_genCreateOp_sub (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    genAnnihilOp J F₁ ⟨genCreateOp J F₂ ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        genCreateOp_mem_numberOpSqrt_domain J F₂ hΨ⟩ -
      genCreateOp J F₂ ⟨genAnnihilOp J F₁ ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F₁ hΨ⟩ =
      ⟪F₁, symplecticSign H F₂⟫_ℂ • Ψ := by
  let D := (numberOpSqrt (H := H)).domain
  let Ψs : D := ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
  let c2 : D := ⟨createOp F₂.fst Ψs, createOp_mem_numberOpSqrt_domain F₂.fst hΨ⟩
  let a2 : D := ⟨annihilOp (J F₂.snd) Ψs, annihilOp_mem_numberOpSqrt_domain (J F₂.snd) hΨ⟩
  let a1 : D := ⟨annihilOp F₁.fst Ψs, annihilOp_mem_numberOpSqrt_domain F₁.fst hΨ⟩
  let c1 : D := ⟨createOp (J F₁.snd) Ψs, createOp_mem_numberOpSqrt_domain (J F₁.snd) hΨ⟩
  have hA : genAnnihilOp J F₁ ⟨genCreateOp J F₂ Ψs,
      genCreateOp_mem_numberOpSqrt_domain J F₂ hΨ⟩ = _ := congrArg₂ HAdd.hAdd
    ((annihilOpLinear F₁.fst).map_add c2 a2) ((createOpLinear (J F₁.snd)).map_add c2 a2)
  have hB : genCreateOp J F₂ ⟨genAnnihilOp J F₁ Ψs,
      genAnnihilOp_mem_numberOpSqrt_domain J F₁ hΨ⟩ = _ := congrArg₂ HAdd.hAdd
    ((createOpLinear F₂.fst).map_add a1 c1) ((annihilOpLinear (J F₂.snd)).map_add a1 c1)
  have hccr1 : annihilOpLinear F₁.fst c2 - createOpLinear F₂.fst a1 = ⟪F₁.fst, F₂.fst⟫_ℂ • Ψ :=
    annihilOp_createOp_sub_createOp_annihilOp F₁.fst F₂.fst hΨ
  have hccr2 : annihilOpLinear (J F₂.snd) c1 - createOpLinear (J F₁.snd) a2 =
      ⟪F₁.snd, F₂.snd⟫_ℂ • Ψ := by
    have h := annihilOp_createOp_sub_createOp_annihilOp (J F₂.snd) (J F₁.snd) hΨ
    rwa [inner_conjLinearIsometryEquiv] at h
  have hca : annihilOpLinear F₁.fst a2 = annihilOpLinear (J F₂.snd) a1 :=
    annihilOp_comm_on_numberOp_domain F₁.fst (J F₂.snd) hΨ
  have hcc : createOpLinear (J F₁.snd) c2 = createOpLinear F₂.fst c1 :=
    createOp_comm_on_numberOp_domain (J F₁.snd) F₂.fst hΨ
  exact (congrArg₂ HSub.hSub hA hB).trans <| by
    rw [inner_symplecticSign_apply, sub_smul, ← hccr1, ← hccr2, hca, hcc]; abel

/-- Commutator $[A_J(F_1), A_J(F_2)]\Psi = \langle F_1, S \mathcal{J} F_2\rangle \Psi$. -/
theorem genAnnihilOp_comm_sub {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    (F₁ F₂ : WithLp 2 (H × H)) {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F₂ hΨ⟩ -
      genAnnihilOp J F₂ ⟨genAnnihilOp J F₁ ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F₁ hΨ⟩ =
      ⟪F₁, symplecticSign H (swapConj J F₂)⟫_ℂ • Ψ :=
  (congrArg₂ HSub.hSub
    (genAnnihilOp_congr_val J F₁ _ (genCreateOp_mem_numberOpSqrt_domain J (swapConj J F₂) hΨ)
      (genAnnihilOp_apply_eq_genCreateOp_swapConj hJ F₂ _))
    (genAnnihilOp_apply_eq_genCreateOp_swapConj hJ F₂ _)).trans
    (genAnnihilOp_genCreateOp_sub J F₁ (swapConj J F₂) hΨ)
end GeneralizedFieldOps

/-! ### 4. Weyl Shifts on Higher Domains and Generalized Field Operators -/

section WeylShifts
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Weyl shift operator `weylShift η = (weylOp η).symm`. -/
def weylShift (η : H) : SymFock H ≃ₗᵢ[ℂ] SymFock H := (weylOp η).symm

theorem weylShift_def (η : H) : weylShift η = (weylOp η).symm := by rfl

@[simp, grind =] theorem weylShift_apply (η : H) (Ψ : SymFock H) :
    weylShift η Ψ = (weylOp η).symm Ψ := by rfl

@[simp] theorem weylShift_symm (η : H) : (weylShift η).symm = weylOp η := by rfl

theorem weylShift_symm_mem_numberOpSqrt_domain (η : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    (weylShift η).symm Ψ ∈ (numberOpSqrt (H := H)).domain := by
  rw [weylShift_symm]; exact weylOp_mem_numberOpSqrt_domain η hΨ

private theorem eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha : Summable (fun k : ℕ ↦ ‖a k‖))
    (hs : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htail : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha).congr fun j ↦ congrArg (fun k ↦ ‖a k‖) (by omega)
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * ∑' j : ℕ, ‖a (j + 1 + m)‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const
        (∑' j : ℕ, ‖a (j + 1 + m)‖)
    refine norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_
    let t : ℝ := ((k : ℝ) + 1)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hsp := (hasSum_nat_add_iff' m).mpr (hs t)
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
      sub_zero] at hsp
    have h0 : ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 :=
      (((hsp.mul_right (((t : ℂ) ^ m)⁻¹)).congr_fun fun j ↦ by
        rw [pow_add, mul_assoc, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht0.ne')), mul_one]).tsum_eq)
        |>.trans (zero_mul _)
    have hpow : ∀ j : ℕ, ‖(t : ℂ) ^ j‖ ≤ 1 := fun j ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact pow_le_one₀ ht0.le ht1
    have hsj : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
      Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha) fun j ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hpow j)
    rw [hsj.tsum_eq_zero_add] at h0; simp only [Nat.zero_add, pow_zero, mul_one] at h0
    have hbd : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ := fun j ↦ by
      rw [pow_succ', ← mul_assoc, mul_right_comm, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, mul_comm _ t]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (norm_nonneg (a (j + 1 + m))) (hpow j)) ht0.le
    have hss := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd (htail.mul_left t)
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hss).trans (Summable.tsum_le_tsum hbd hss (htail.mul_left t))

private lemma weylOp_expVec_mem_numberOp_domain (f g : H) :
    weylOp f (expVec g) ∈ (numberOp (H := H)).domain := by
  rw [weylOp_expVec]; exact (numberOp (H := H)).domain.smul_mem _ (expVec_mem_numberOp_domain _)

private def weylShiftNumberRHS (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) : SymFock H :=
  numberOp ⟨Ψ, hΨ⟩ + fieldOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ +
    ((‖f‖ ^ 2 : ℝ) : ℂ) • Ψ

private lemma weylOp_symm_numberOp_weylOp_expVec (f g : H) :
    (weylOp f).symm (numberOp ⟨weylOp f (expVec g), weylOp_expVec_mem_numberOp_domain f g⟩) =
      weylShiftNumberRHS f (expVec_mem_numberOp_domain g) := by
  let e : (numberOpSqrt (H := H)).domain := ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩
  have hwe : weylOp f (expVec g) = weylScalar f g • expVec (g + f) := by
    rw [weylOp_expVec, ← weylScalar_def]
  have hNw : numberOp ⟨weylOp f (expVec g), weylOp_expVec_mem_numberOp_domain f g⟩ =
      createOp (g + f) ⟨weylOp f (e : SymFock H), weylOp_mem_numberOpSqrt_domain f e.2⟩ := by
    rw [show (⟨weylOp f (expVec g), weylOp_expVec_mem_numberOp_domain f g⟩ :
        (numberOp (H := H)).domain) = weylScalar f g •
        ⟨expVec (g + f), expVec_mem_numberOp_domain (g + f)⟩ from Subtype.ext hwe,
      show (⟨weylOp f (e : SymFock H), weylOp_mem_numberOpSqrt_domain f e.2⟩ :
        (createOp (g + f)).domain) = weylScalar f g •
        ⟨expVec (g + f), expVec_mem_numberOpSqrt_domain (g + f)⟩ from Subtype.ext hwe,
      (numberOp (H := H)).map_smul, (createOp (g + f)).map_smul,
      numberOp_expVec_eq_createOp_expVec]
  rw [hNw, weylOp_symm_createOp_weylOp f (g + f) e, createOp_add_vec g f e,
    show createOp g e = numberOp ⟨expVec g, expVec_mem_numberOp_domain g⟩ from
      (numberOp_expVec_eq_createOp_expVec g).symm,
    inner_add_right, add_smul, (annihilOp_expVec f g).symm, inner_self_eq_norm_sq_to_K]
  change _ = _ + (createOp f e + annihilOp f e) + _; push_cast; abel

private theorem weylOp_numberOp_sector_eq (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) (n : ℕ) :
    (n : ℂ) • (weylOp f Ψ) n = (weylOp f (weylShiftNumberRHS f hΨ)) n := by
  let Ξ : SymFock H := weylOp f (weylShiftNumberRHS f hΨ)
  have hinner : ∀ g : H,
      ⟪weylOp f Ψ, numberOp ⟨expVec g, expVec_mem_numberOp_domain g⟩⟫_ℂ = ⟪Ξ, expVec g⟫_ℂ := by
    intro g; let u : H := g - f
    have hsc : weylScalar f u ≠ 0 := by rw [weylScalar_def]; exact Complex.exp_ne_zero _
    have hexp : expVec g = (weylScalar f u)⁻¹ • weylOp f (expVec u) := by
      rw [weylOp_expVec, sub_add_cancel, ← weylScalar_def, smul_smul, inv_mul_cancel₀ hsc,
        one_smul]
    have hNeq : numberOp ⟨expVec g, expVec_mem_numberOp_domain g⟩ = (weylScalar f u)⁻¹ •
        numberOp ⟨weylOp f (expVec u), weylOp_expVec_mem_numberOp_domain f u⟩ := by
      rw [show (⟨expVec g, _⟩ : (numberOp (H := H)).domain) = (weylScalar f u)⁻¹ •
        ⟨weylOp f (expVec u), weylOp_expVec_mem_numberOp_domain f u⟩ from Subtype.ext hexp,
        (numberOp (H := H)).map_smul]
    have hNs := ((isSelfAdjoint_numberOp (H := H)).isFormalAdjoint
      ⟨Ψ, hΨ⟩ ⟨expVec u, expVec_mem_numberOp_domain u⟩).symm
    have hFs := (fieldOp_isSymmetric f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
      ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩).symm
    rw [hNeq, inner_smul_right, ← (weylOp f).symm.inner_map_map, (weylOp f).symm_apply_apply,
      weylOp_symm_numberOp_weylOp_expVec]
    have hsym : ⟪Ψ, weylShiftNumberRHS f (expVec_mem_numberOp_domain u)⟫_ℂ =
        ⟪weylShiftNumberRHS f hΨ, expVec u⟫_ℂ := by
      unfold weylShiftNumberRHS
      simp only [inner_add_right, inner_add_left, hNs, hFs, inner_smul_right, inner_smul_left,
        Complex.conj_ofReal]
    rw [hsym, ← (weylOp f).inner_map_map, ← inner_smul_right, ← hexp]
  refine eq_of_inner_symPow_right fun g ↦ ?_
  let a : ℕ → ℂ := fun k ↦ (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
    ⟪(k : ℂ) • (weylOp f Ψ) k - Ξ k, symPow k g⟫_ℂ
  have hterm : ∀ (t : ℝ) (k : ℕ), a k * (t : ℂ) ^ k =
      ⟪(weylOp f Ψ) k, numberOp ⟨expVec ((t : ℂ) • g), expVec_mem_numberOp_domain _⟩ k⟫_ℂ -
        ⟪Ξ k, expVec ((t : ℂ) • g) k⟫_ℂ := fun t k ↦ by
    dsimp only [a]
    rw [numberOp_apply, expVec_apply, symPow_smul, inner_sub_left, inner_smul_left,
      Complex.conj_natCast, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right]; ring
  have hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0 := fun t ↦ by
    have hd := (lp.summable_inner (𝕜 := ℂ) (weylOp f Ψ)
      (numberOp ⟨expVec ((t : ℂ) • g), expVec_mem_numberOp_domain _⟩)).hasSum.sub
      (lp.summable_inner (𝕜 := ℂ) Ξ (expVec ((t : ℂ) • g))).hasSum
    rw [← lp.inner_eq_tsum, ← lp.inner_eq_tsum, hinner ((t : ℂ) • g), sub_self] at hd
    exact hd.congr_fun (hterm t)
  have ha_sum : Summable (fun k : ℕ ↦ ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have h1 := hterm 1 k; simp only [Complex.ofReal_one, one_pow, mul_one, one_smul] at h1
      rw [h1]; exact norm_sub_le _ _)
      ((lp.summable_inner (𝕜 := ℂ) (weylOp f Ψ)
        (numberOp ⟨expVec g, expVec_mem_numberOp_domain g⟩)).norm.add
        (lp.summable_inner (𝕜 := ℂ) Ξ (expVec g)).norm)
  have hne : (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  have h0 := (mul_eq_zero.mp
    (eq_zero_of_summable_norm_of_hasSum_real_pow ha_sum hsum n)).resolve_left hne
  rwa [inner_sub_left, sub_eq_zero] at h0

/-- `weylOp f` preserves `(numberOp (H := H)).domain`. -/
theorem weylOp_mem_numberOp_domain (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) : weylOp f Ψ ∈ (numberOp (H := H)).domain := by
  change Memℓp (fun n : ℕ ↦ (n : ℂ) • (weylOp f Ψ) n) 2
  rw [show (fun n : ℕ ↦ (n : ℂ) • (weylOp f Ψ) n) = ⇑(weylOp f (weylShiftNumberRHS f hΨ)) from
    funext (weylOp_numberOp_sector_eq f hΨ)]
  exact lp.memℓp _

/-- Exact Bogoliubov-Weyl conjugation `W(f)⁻¹ N W(f) Ψ = N Ψ + fieldOp f Ψ + ‖f‖² Ψ`. -/
theorem weylOp_symm_numberOp_weylOp (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    (weylOp f).symm (numberOp ⟨weylOp f Ψ, weylOp_mem_numberOp_domain f hΨ⟩) =
      numberOp ⟨Ψ, hΨ⟩ + fieldOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩ +
        ((‖f‖ ^ 2 : ℝ) : ℂ) • Ψ := by
  apply (weylOp f).injective; rw [(weylOp f).apply_symm_apply]
  exact lp.ext (funext (weylOp_numberOp_sector_eq f hΨ))

/-- Unitary Weyl operators `weylOp f` preserve `numberOpPowDomain k` for every `k : ℕ`. -/
theorem weylOp_mem_numberOpPowDomain (k : ℕ) (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : weylOp f Ψ ∈ numberOpPowDomain k := by
  induction k using Nat.strongRecOn generalizing Ψ with
  | ind k ih => match k with
    | 0 => rw [numberOpPowDomain_zero_eq_top]; exact Submodule.mem_top
    | 1 => rw [numberOpPowDomain_one_eq_numberOpSqrt] at hΨ ⊢
           exact weylOp_mem_numberOpSqrt_domain f hΨ
    | m + 2 =>
      rw [mem_numberOpPowDomain_add_two_iff] at hΨ ⊢; obtain ⟨h2, hm⟩ := hΨ
      refine ⟨weylOp_mem_numberOp_domain f h2, ?_⟩
      rw [show numberOp ⟨weylOp f Ψ, weylOp_mem_numberOp_domain f h2⟩ =
          weylOp f (weylShiftNumberRHS f h2) from
        lp.ext (funext (weylOp_numberOp_sector_eq f h2))]
      have hΨ_m2 := (mem_numberOpPowDomain_add_two_iff m Ψ).mpr ⟨h2, hm⟩
      have hfld : fieldOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain h2⟩ ∈
          numberOpPowDomain (m + 1) := (numberOpPowDomain (m + 1)).add_mem
        (createOp_mem_numberOpPowDomain (m + 1) f hΨ_m2)
        (annihilOp_mem_numberOpPowDomain (m + 1) f hΨ_m2)
      exact ih m (by omega) <| (numberOpPowDomain m).add_mem
        ((numberOpPowDomain m).add_mem hm (numberOpPowDomain_antitone (Nat.le_succ m) hfld))
        ((numberOpPowDomain m).smul_mem _ (numberOpPowDomain_antitone (by omega) hΨ_m2))

/-- `weylShift η` preserves `numberOpPowDomain k` for every `k : ℕ`. -/
theorem weylShift_mem_numberOpPowDomain (k : ℕ) (η : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ numberOpPowDomain k) : weylShift η Ψ ∈ numberOpPowDomain k := by
  rw [weylShift_apply, weylOp_symm]; exact weylOp_mem_numberOpPowDomain k (-η) hΨ

/-- **Weyl shift of the generalized creation operator**. -/
theorem weylShift_genCreateOp_weylShift_symm {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (η : H)
    (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    weylShift η (genCreateOp J F ⟨(weylShift η).symm (Ψ : SymFock H),
        weylShift_symm_mem_numberOpSqrt_domain η Ψ.2⟩) =
      genCreateOp J F Ψ + ⟪qMap J η, F⟫_ℂ • (Ψ : SymFock H) := by
  have hW : (⟨(weylShift η).symm (Ψ : SymFock H),
      weylShift_symm_mem_numberOpSqrt_domain η Ψ.2⟩ : (genCreateOp J F).domain) =
      ⟨weylOp η (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain η Ψ.2⟩ :=
    Subtype.ext (by dsimp only; rw [weylShift_symm])
  rw [weylShift_apply, hW]
  change (weylOp η).symm (createOp F.fst ⟨weylOp η (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain η Ψ.2⟩ + annihilOp (J F.snd) ⟨weylOp η (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain η Ψ.2⟩) = _
  rw [genCreateOp_apply, map_add, weylOp_symm_createOp_weylOp η F.fst Ψ,
    weylOp_symm_annihilOp_weylOp η (J F.snd) Ψ]
  have hinner : ⟪qMap J η, F⟫_ℂ = ⟪η, F.fst⟫_ℂ + ⟪J F.snd, η⟫_ℂ := by
    rw [qMap_apply, WithLp.prod_inner_apply]; simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
    rw [hJ.inner_left F.snd η]
  rw [hinner, add_smul]; abel

/-- **Weyl shift of the generalized annihilation operator**. -/
theorem weylShift_genAnnihilOp_weylShift_symm {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (η : H)
    (F : WithLp 2 (H × H)) (Ψ : (numberOpSqrt (H := H)).domain) :
    weylShift η (genAnnihilOp J F ⟨(weylShift η).symm (Ψ : SymFock H),
        weylShift_symm_mem_numberOpSqrt_domain η Ψ.2⟩) =
      genAnnihilOp J F Ψ + starRingEnd ℂ ⟪qMap J η, F⟫_ℂ • (Ψ : SymFock H) := by
  let WΨ : (numberOpSqrt (H := H)).domain :=
    ⟨(weylShift η).symm (Ψ : SymFock H), weylShift_symm_mem_numberOpSqrt_domain η Ψ.2⟩
  change weylShift η (genAnnihilOp J F WΨ) = _
  rw [genAnnihilOp_apply_eq_genCreateOp_swapConj hJ F WΨ,
    genAnnihilOp_apply_eq_genCreateOp_swapConj hJ F Ψ, ← inner_qMap_swapConj hJ η F]
  exact weylShift_genCreateOp_weylShift_symm hJ η (swapConj J F) Ψ
end WeylShifts

/-! ### 5. Iterated Generalized Annihilators and Vacuum Wick's Theorem -/

section VacuumWick
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def genAnnihilProdAux (J : H ≃ₗᵢ⋆[ℂ] H) :
    ∀ (n k : ℕ), (Fin n → WithLp 2 (H × H)) →
      numberOpPowDomain (H := H) (n + k) → numberOpPowDomain (H := H) k
  | 0, k, _, Ψ => ⟨(Ψ : SymFock H), mem_powDom_cast (Nat.zero_add k) Ψ.2⟩
  | n + 1, k, F, Ψ =>
    let Φ := genAnnihilProdAux J n (k + 1) (F ∘ Fin.succ)
      ⟨Ψ.1, mem_powDom_cast (Nat.succ_add n k) Ψ.2⟩
    ⟨genAnnihilOp J (F 0) ⟨Φ.1,
        numberOpPowDomain_le_numberOpSqrt (Nat.succ_le_succ (Nat.zero_le k)) Φ.2⟩,
      genAnnihilOp_mem_numberOpPowDomain k J (F 0) Φ.2⟩

private lemma genAnnihilProdAux_val_eq (J : H ≃ₗᵢ⋆[ℂ] H) :
    ∀ (n k₁ k₂ : ℕ) (F : Fin n → WithLp 2 (H × H)) {Ψ : SymFock H}
      (h₁ : Ψ ∈ numberOpPowDomain (n + k₁)) (h₂ : Ψ ∈ numberOpPowDomain (n + k₂)),
      (genAnnihilProdAux J n k₁ F ⟨Ψ, h₁⟩ : SymFock H) =
        (genAnnihilProdAux J n k₂ F ⟨Ψ, h₂⟩ : SymFock H)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, k₁, k₂, F, _, h₁, h₂ => genAnnihilOp_congr_val J (F 0) _ _ <|
      genAnnihilProdAux_val_eq J n (k₁ + 1) (k₂ + 1) (F ∘ Fin.succ)
        (mem_powDom_cast (Nat.succ_add n k₁) h₁) (mem_powDom_cast (Nat.succ_add n k₂) h₂)

/-- Iterated product $A_J(F_0) A_J(F_1) \cdots A_J(F_{n-1}) \Psi$ on `numberOpPowDomain n`. -/
def genAnnihilProd (J : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ) (F : Fin n → WithLp 2 (H × H))
    (Ψ : numberOpPowDomain (H := H) n) : SymFock H :=
  (genAnnihilProdAux J n 0 F Ψ : SymFock H)

@[simp, grind =] theorem genAnnihilProd_zero (J : H ≃ₗᵢ⋆[ℂ] H) (F : Fin 0 → WithLp 2 (H × H))
    (Ψ : numberOpPowDomain (H := H) 0) : genAnnihilProd J 0 F Ψ = (Ψ : SymFock H) := by rfl

/-- `genAnnihilProd J n F` maps `numberOpPowDomain (n + k)` into `numberOpPowDomain k`. -/
theorem genAnnihilProd_mem_numberOpPowDomain (J : H ≃ₗᵢ⋆[ℂ] H) (k n : ℕ)
    (F : Fin n → WithLp 2 (H × H)) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (n + k)) :
    genAnnihilProd J n F ⟨Ψ, numberOpPowDomain_antitone (Nat.le_add_right n k) hΨ⟩ ∈
      numberOpPowDomain k := by
  rw [show genAnnihilProd J n F ⟨Ψ, numberOpPowDomain_antitone (Nat.le_add_right n k) hΨ⟩ =
      (genAnnihilProdAux J n k F ⟨Ψ, hΨ⟩ : SymFock H) from
    genAnnihilProdAux_val_eq J n 0 k F _ hΨ]
  exact (genAnnihilProdAux J n k F ⟨Ψ, hΨ⟩).2

theorem genAnnihilProd_mem_numberOpSqrt_domain (J : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ)
    (F : Fin n → WithLp 2 (H × H)) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (n + 1)) :
    genAnnihilProd J n F ⟨Ψ, numberOpPowDomain_antitone (Nat.le_succ n) hΨ⟩ ∈
      (numberOpSqrt (H := H)).domain :=
  numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
    genAnnihilProd_mem_numberOpPowDomain J 1 n F hΨ

/-- Recursive step for `genAnnihilProd`: peeling off the leftmost factor `F 0`. -/
theorem genAnnihilProd_succ (J : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ) (F : Fin (n + 1) → WithLp 2 (H × H))
    (Ψ : numberOpPowDomain (H := H) (n + 1)) :
    genAnnihilProd J (n + 1) F Ψ = genAnnihilOp J (F 0)
      ⟨genAnnihilProd J n (F ∘ Fin.succ)
          ⟨(Ψ : SymFock H), numberOpPowDomain_antitone (Nat.le_succ n) Ψ.2⟩,
        genAnnihilProd_mem_numberOpSqrt_domain J n (F ∘ Fin.succ) Ψ.2⟩ :=
  genAnnihilOp_congr_val J (F 0) _ _ (genAnnihilProdAux_val_eq J n 1 0 (F ∘ Fin.succ)
    (mem_powDom_cast (Nat.succ_add n 0) Ψ.2) (numberOpPowDomain_antitone (Nat.le_succ n) Ψ.2))

@[simp] theorem genAnnihilProd_zero_vec (J : H ≃ₗᵢ⋆[ℂ] H) (n : ℕ)
    (F : Fin n → WithLp 2 (H × H)) : genAnnihilProd J n F 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [genAnnihilProd_succ]
    exact (genAnnihilOp_congr_val J (F 0) _ (0 : (numberOpSqrt (H := H)).domain).2
      (ih (F ∘ Fin.succ))).trans (genAnnihilOp J (F 0)).map_zero

/-- Vacuum contraction $\omega_J(F_1, F_2) = \langle F_{1,1}, J F_{2,2} \rangle$. -/
def vacuumPair (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H)) : ℂ := ⟪F₁.fst, J F₂.snd⟫_ℂ

theorem vacuumPair_def (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H)) :
    vacuumPair J F₁ F₂ = ⟪F₁.fst, J F₂.snd⟫_ℂ := by rfl

private lemma inner_vacuum_createOp (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ⟪(vacuum : SymFock H), createOp f Ψ⟫_ℂ = 0 := by
  rw [← inner_annihilOp_eq_inner_createOp f ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩ Ψ]
  exact (congrArg (⟪·, (Ψ : SymFock H)⟫_ℂ) (annihilOp_vacuum f)).trans (inner_zero_left _)

private lemma inner_vacuum_genAnnihilOp (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    ⟪(vacuum : SymFock H), genAnnihilOp J F ⟨Ψ, hΨ⟩⟫_ℂ =
      ⟪(vacuum : SymFock H), annihilOp F.fst ⟨Ψ, hΨ⟩⟫_ℂ :=
  ((inner_add_right _ _ _).trans
    (congrArg _ (inner_vacuum_createOp (J F.snd) ⟨Ψ, hΨ⟩))).trans (add_zero _)

private lemma annihilOp_genAnnihilOp_comm (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) (G : WithLp 2 (H × H))
    {Ψ : SymFock H} (hΨ : Ψ ∈ (numberOp (H := H)).domain) :
    annihilOp f ⟨genAnnihilOp J G ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J G hΨ⟩ =
      genAnnihilOp J G ⟨annihilOp f ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩,
        annihilOp_mem_numberOpSqrt_domain f hΨ⟩ + ⟪f, J G.snd⟫_ℂ • Ψ := by
  let Ψs : (numberOpSqrt (H := H)).domain := ⟨Ψ, numberOp_domain_le_numberOpSqrt_domain hΨ⟩
  have h1 : (⟨genAnnihilOp J G Ψs, genAnnihilOp_mem_numberOpSqrt_domain J G hΨ⟩ :
      (annihilOp f).domain) =
      ⟨annihilOp G.fst Ψs, annihilOp_mem_numberOpSqrt_domain G.fst hΨ⟩ +
        ⟨createOp (J G.snd) Ψs, createOp_mem_numberOpSqrt_domain (J G.snd) hΨ⟩ := Subtype.ext rfl
  have hcomm : annihilOp f ⟨annihilOp G.fst Ψs, annihilOp_mem_numberOpSqrt_domain G.fst hΨ⟩ =
      annihilOp G.fst ⟨annihilOp f Ψs, annihilOp_mem_numberOpSqrt_domain f hΨ⟩ :=
    annihilOp_comm_on_numberOp_domain f G.fst hΨ
  have hccr : annihilOp f ⟨createOp (J G.snd) Ψs, createOp_mem_numberOpSqrt_domain (J G.snd) hΨ⟩ -
      createOp (J G.snd) ⟨annihilOp f Ψs, annihilOp_mem_numberOpSqrt_domain f hΨ⟩ =
      ⟪f, J G.snd⟫_ℂ • Ψ := annihilOp_createOp_sub_createOp_annihilOp f (J G.snd) hΨ
  change annihilOp f ⟨genAnnihilOp J G Ψs, genAnnihilOp_mem_numberOpSqrt_domain J G hΨ⟩ =
    annihilOp G.fst ⟨annihilOp f Ψs, annihilOp_mem_numberOpSqrt_domain f hΨ⟩ +
      createOp (J G.snd) ⟨annihilOp f Ψs, annihilOp_mem_numberOpSqrt_domain f hΨ⟩ + _
  rw [h1, (annihilOp f).map_add, hcomm, sub_eq_iff_eq_add.mp hccr]; abel

private lemma annihilOp_genAnnihilProd (J : H ≃ₗᵢ⋆[ℂ] H) (f : H) :
    ∀ (m : ℕ) (G : Fin (m + 1) → WithLp 2 (H × H)) (Ψ : numberOpPowDomain (H := H) (m + 2)),
      annihilOp f ⟨genAnnihilProd J (m + 1) G
            ⟨Ψ.1, numberOpPowDomain_antitone (Nat.le_succ _) Ψ.2⟩,
          genAnnihilProd_mem_numberOpSqrt_domain J (m + 1) G Ψ.2⟩ =
        genAnnihilProd J (m + 1) G
          ⟨annihilOp f ⟨Ψ.1, numberOpPowDomain_le_numberOpSqrt (by omega) Ψ.2⟩,
            annihilOp_mem_numberOpPowDomain (m + 1) f Ψ.2⟩ +
        ∑ i : Fin (m + 1), ⟪f, J (G i).snd⟫_ℂ •
          genAnnihilProd J m (G ∘ i.succAbove) ⟨Ψ.1, numberOpPowDomain_antitone (by omega) Ψ.2⟩
  | 0, G, Ψ => by
    have hΨ2 : Ψ.1 ∈ (numberOp (H := H)).domain := numberOpPowDomain_le_numberOp (le_refl 2) Ψ.2
    rw [Fin.sum_univ_one, genAnnihilProd_zero]
    exact (annihilOp_congr_val f _ _ (by rw [genAnnihilProd_succ]; rfl)).trans <|
      (annihilOp_genAnnihilOp_comm J f (G 0) hΨ2).trans <|
        congrArg (· + _) (by rw [genAnnihilProd_succ]; rfl)
  | m + 1, G, Ψ => by
    let gF := G ∘ Fin.succ
    have hΨm1 : Ψ.1 ∈ numberOpPowDomain (m + 1) := numberOpPowDomain_antitone (by omega) Ψ.2
    have hΨm2 : Ψ.1 ∈ numberOpPowDomain (m + 2) := numberOpPowDomain_antitone (Nat.le_succ _) Ψ.2
    let Φ : SymFock H := genAnnihilProd J (m + 1) gF ⟨Ψ.1, hΨm1⟩
    have hΦ2 : Φ ∈ (numberOp (H := H)).domain := numberOpPowDomain_two_eq_numberOp (H := H) ▸
      genAnnihilProd_mem_numberOpPowDomain J 2 (m + 1) gF Ψ.2
    rw [annihilOp_congr_val f _ (genAnnihilOp_mem_numberOpSqrt_domain J (G 0) hΦ2)
        (by rw [genAnnihilProd_succ]), annihilOp_genAnnihilOp_comm J f (G 0) hΦ2]
    have hIH := annihilOp_genAnnihilProd J f m gF ⟨Ψ.1, hΨm2⟩
    have hsm : (∑ j : Fin (m + 1), ⟪f, J (G j.succ).snd⟫_ℂ •
        genAnnihilProd J m (gF ∘ j.succAbove) ⟨Ψ.1, numberOpPowDomain_antitone (by omega) Ψ.2⟩) ∈
        (numberOpSqrt (H := H)).domain := Submodule.sum_mem _ fun j _ ↦
      (numberOpSqrt (H := H)).domain.smul_mem _ <|
        genAnnihilProd_mem_numberOpSqrt_domain J m (gF ∘ j.succAbove) hΨm1
    have hhm : genAnnihilProd J (m + 1) gF ⟨annihilOp f ⟨Ψ.1, numberOpPowDomain_le_numberOpSqrt
        (by omega) Ψ.2⟩, annihilOp_mem_numberOpPowDomain (m + 1) f hΨm2⟩ ∈
        (numberOpSqrt (H := H)).domain :=
      genAnnihilProd_mem_numberOpSqrt_domain J (m + 1) gF
        (annihilOp_mem_numberOpPowDomain (m + 2) f Ψ.2)
    have hG0 : genAnnihilOp J (G 0) ⟨annihilOp f ⟨Φ, numberOp_domain_le_numberOpSqrt_domain hΦ2⟩,
        annihilOp_mem_numberOpSqrt_domain f hΦ2⟩ =
        genAnnihilOp J (G 0) ⟨_, hhm⟩ + genAnnihilOp J (G 0) ⟨_, hsm⟩ :=
      (genAnnihilOp_congr_val J (G 0) _
        ((numberOpSqrt (H := H)).domain.add_mem hhm hsm) hIH).trans
        ((genAnnihilOp J (G 0)).map_add ⟨_, hhm⟩ ⟨_, hsm⟩)
    have hhead : genAnnihilOp J (G 0) ⟨_, hhm⟩ = genAnnihilProd J (m + 2) G ⟨annihilOp f
        ⟨Ψ.1, numberOpPowDomain_le_numberOpSqrt (by omega) Ψ.2⟩,
        annihilOp_mem_numberOpPowDomain (m + 2) f Ψ.2⟩ := (genAnnihilProd_succ J (m + 1) G
      ⟨annihilOp f ⟨Ψ.1, numberOpPowDomain_le_numberOpSqrt (by omega) Ψ.2⟩,
        annihilOp_mem_numberOpPowDomain (m + 2) f Ψ.2⟩).symm
    have hsum : genAnnihilOp J (G 0) ⟨_, hsm⟩ = ∑ j : Fin (m + 1), ⟪f, J (G j.succ).snd⟫_ℂ •
        genAnnihilProd J (m + 1) (G ∘ j.succ.succAbove) ⟨Ψ.1, hΨm1⟩ := by
      have hds : (⟨_, hsm⟩ : (genAnnihilOp J (G 0)).domain) = ∑ j : Fin (m + 1),
          ⟪f, J (G j.succ).snd⟫_ℂ • ⟨genAnnihilProd J m (gF ∘ j.succAbove)
            ⟨Ψ.1, numberOpPowDomain_antitone (by omega) Ψ.2⟩,
            genAnnihilProd_mem_numberOpSqrt_domain J m (gF ∘ j.succAbove) hΨm1⟩ :=
        Subtype.ext (by rw [Submodule.coe_sum]; rfl)
      rw [hds]; change (genAnnihilOp J (G 0)).toFun _ = _
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul]; congr 1
      have hcomp : (G ∘ j.succ.succAbove) ∘ Fin.succ = gF ∘ j.succAbove :=
        funext fun r ↦ by simp [gF, Fin.succ_succAbove_succ]
      rw [genAnnihilProd_succ, show (G ∘ j.succ.succAbove) 0 = G 0 by simp]
      exact genAnnihilOp_congr_val J (G 0) _ _ (by simp only [hcomp])
    rw [hG0, hhead, hsum]; conv_rhs => rw [Fin.sum_univ_succ]
    rw [add_assoc, add_comm (∑ j : Fin (m + 1), _)]; rfl

private theorem wick_recurrence (J : H ≃ₗᵢ⋆[ℂ] H) (k : ℕ) (F : Fin (k + 2) → WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H),
        genAnnihilProd J (k + 2) F ⟨vacuum, vacuum_mem_numberOpPowDomain (k + 2)⟩⟫_ℂ =
      ∑ i : Fin (k + 1), vacuumPair J (F 0) (F i.succ) * ⟪(vacuum : SymFock H),
        genAnnihilProd J k (F ∘ Fin.succ ∘ i.succAbove)
          ⟨vacuum, vacuum_mem_numberOpPowDomain k⟩⟫_ℂ := by
  rw [genAnnihilProd_succ, inner_vacuum_genAnnihilOp,
    annihilOp_genAnnihilProd J (F 0).fst k (F ∘ Fin.succ)
      ⟨vacuum, vacuum_mem_numberOpPowDomain (k + 2)⟩,
    show (⟨annihilOp (F 0).fst ⟨vacuum, _⟩, _⟩ : numberOpPowDomain (H := H) (k + 1)) = 0 from
      Subtype.ext (annihilOp_vacuum (F 0).fst), genAnnihilProd_zero_vec, zero_add, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; rfl

/-- **Odd Vacuum Wick's Theorem**: the vacuum expectation of any odd-length product vanishes. -/
theorem inner_vacuum_genAnnihilProd_odd (J : H ≃ₗᵢ⋆[ℂ] H) :
    ∀ (m : ℕ) (F : Fin (2 * m + 1) → WithLp 2 (H × H)),
      ⟪(vacuum : SymFock H),
        genAnnihilProd J (2 * m + 1) F ⟨vacuum, vacuum_mem_numberOpPowDomain (2 * m + 1)⟩⟫_ℂ = 0
  | 0, F => by
    rw [genAnnihilProd_succ, inner_vacuum_genAnnihilOp]
    exact (congrArg (⟪(vacuum : SymFock H), ·⟫_ℂ)
      ((annihilOp_congr_val (F 0).fst _ vacuum_mem_numberOpSqrt_domain rfl).trans
        (annihilOp_vacuum (F 0).fst))).trans (inner_zero_right _)
  | m + 1, F => by
    let F' : Fin ((2 * m + 1) + 2) → WithLp 2 (H × H) := F ∘ Fin.cast (by omega)
    change ⟪(vacuum : SymFock H),
      genAnnihilProd J ((2 * m + 1) + 2) F' ⟨vacuum, vacuum_mem_numberOpPowDomain _⟩⟫_ℂ = 0
    rw [wick_recurrence]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [inner_vacuum_genAnnihilProd_odd J m (F' ∘ Fin.succ ∘ i.succAbove), mul_zero]

/-- The finite set of canonical ordered pairings $P_{2m}$ of $\{0, \dots, 2m - 1\}$. -/
def Pairings (m : ℕ) : Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter fun σ ↦
    (∀ j : Fin (m - 1), σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * (j.1 + 1), by omega⟩) ∧
    (∀ j : Fin m, σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * j.1 + 1, by omega⟩)

theorem pairings_def (m : ℕ) :
    Pairings m = Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * m)) ↦
      (∀ j : Fin (m - 1), σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * (j.1 + 1), by omega⟩) ∧
      (∀ j : Fin m, σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * j.1 + 1, by omega⟩) := by rfl

@[simp, grind =] theorem mem_pairings_iff {m : ℕ} {σ : Equiv.Perm (Fin (2 * m))} :
    σ ∈ Pairings m ↔
      (∀ j : Fin (m - 1), σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * (j.1 + 1), by omega⟩) ∧
      (∀ j : Fin m, σ ⟨2 * j.1, by omega⟩ < σ ⟨2 * j.1 + 1, by omega⟩) := by simp [Pairings]

private lemma pairing_apply_zero {m : ℕ} {σ : Equiv.Perm (Fin (2 * (m + 1)))}
    (hσ : σ ∈ Pairings (m + 1)) : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  rw [mem_pairings_iff] at hσ
  have heven : ∀ j : ℕ, (hj : j < m + 1) → σ ⟨0, by omega⟩ ≤ σ ⟨2 * j, by omega⟩ :=
    Nat.rec (fun _ ↦ le_rfl) (fun r ih hr ↦ (ih (by omega)).trans (hσ.1 ⟨r, by omega⟩).le)
  have hall : ∀ k : Fin (2 * (m + 1)), σ ⟨0, by omega⟩ ≤ σ k := fun k ↦ by
    by_cases hmod : k.1 % 2 = 0
    · rw [show k = ⟨2 * (k.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega)]
      exact heven _ (by omega)
    · rw [show k = ⟨2 * (k.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact (heven _ (by omega)).trans (hσ.2 ⟨k.1 / 2, by omega⟩).le
  have hle := hall (σ.symm ⟨0, by omega⟩); rw [Equiv.apply_symm_apply] at hle
  exact Fin.ext (Nat.eq_zero_of_le_zero hle)

private def consPairingNat (m : ℕ) (p : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    ∀ n : ℕ, n < 2 * (m + 1) → Fin (2 * (m + 1))
  | 0, _ => ⟨0, by omega⟩
  | 1, _ => p.succ.cast (by omega)
  | r + 2, _ => (p.succAbove (τ ⟨r, by omega⟩)).succ.cast (by omega)

private lemma consPairingNat_injective (m : ℕ) (p : Fin (2 * m + 1))
    (τ : Equiv.Perm (Fin (2 * m))) :
    Function.Injective (fun k : Fin (2 * (m + 1)) ↦ consPairingNat m p τ k.1 k.2) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; have hv := congrArg Fin.val hab
  match a, b with
  | 0, 0 | 1, 1 => rfl
  | 0, 1 | 1, 0 | 0, _ + 2 | _ + 2, 0 =>
    dsimp only [consPairingNat, Fin.val_cast, Fin.val_succ, Fin.val_mk] at hv; omega
  | 1, s + 2 => dsimp only [consPairingNat, Fin.val_cast, Fin.val_succ] at hv
                exact absurd (Fin.ext (by omega)) (p.succAbove_ne (τ ⟨s, by omega⟩)).symm
  | r + 2, 1 => dsimp only [consPairingNat, Fin.val_cast, Fin.val_succ] at hv
                exact absurd (Fin.ext (by omega)) (p.succAbove_ne (τ ⟨r, by omega⟩))
  | r + 2, s + 2 =>
    dsimp only [consPairingNat, Fin.val_cast, Fin.val_succ] at hv
    have hfin := congrArg Fin.val (τ.injective (Fin.succAbove_right_injective
      (Fin.ext (by omega) : p.succAbove (τ ⟨r, by omega⟩) = p.succAbove (τ ⟨s, by omega⟩))))
    exact Fin.ext (by dsimp only [Fin.val_mk] at hfin ⊢; omega)

private def consPairing (m : ℕ) (p : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.ofBijective (fun k ↦ consPairingNat m p τ k.1 k.2)
    (Finite.injective_iff_bijective.mp (consPairingNat_injective m p τ))

private lemma consPairing_one (m : ℕ) (p : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m))) :
    consPairing m p τ ⟨1, by omega⟩ = p.succ.cast (by omega) := rfl

private lemma consPairing_add_two (m : ℕ) (p : Fin (2 * m + 1)) (τ : Equiv.Perm (Fin (2 * m)))
    (k : Fin (2 * m)) :
    consPairing m p τ ⟨k.1 + 2, by omega⟩ = (p.succAbove (τ k)).succ.cast (by omega) := rfl

private lemma consPairing_mem {m : ℕ} {p : Fin (2 * m + 1)} {τ : Equiv.Perm (Fin (2 * m))}
    (hτ : τ ∈ Pairings m) : consPairing m p τ ∈ Pairings (m + 1) := by
  rw [mem_pairings_iff] at hτ ⊢; refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rcases r with _ | s
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (p.succAboveOrderEmb.strictMono (hτ.1 ⟨s, by omega⟩))
  · rcases r with _ | s
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (p.succAboveOrderEmb.strictMono (hτ.2 ⟨s, by omega⟩))

private def unSuccAbove {k : ℕ} (p y : Fin (k + 1)) (hy : y ≠ p) : Fin k :=
  if h : y.1 < p.1 then ⟨y.1, by omega⟩ else ⟨y.1 - 1, by omega⟩

private lemma succAbove_unSuccAbove {k : ℕ} (p y : Fin (k + 1)) (hy : y ≠ p) :
    p.succAbove (unSuccAbove p y hy) = y := by
  unfold unSuccAbove; split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · have hgt : p.1 < y.1 := lt_of_le_of_ne (Nat.le_of_not_lt h) (fun e ↦ hy (Fin.ext e.symm))
    rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_sub_one_of_lt hgt)]
    exact Fin.ext (by simp; omega)

private lemma consPairing_surj {m : ℕ} {σ : Equiv.Perm (Fin (2 * (m + 1)))}
    (hσ : σ ∈ Pairings (m + 1)) :
    ∃ p : Fin (2 * m + 1), ∃ τ ∈ Pairings m, consPairing m p τ = σ := by
  have hσ0 := pairing_apply_zero hσ
  have hne0 : ∀ (i : ℕ) (hi : i < 2 * (m + 1)), i ≠ 0 → (σ ⟨i, hi⟩).1 ≠ 0 := fun i hi hi0 h0 ↦
    hi0 (by simpa using congrArg Fin.val (σ.injective (hσ0.trans (Fin.ext h0).symm).symm))
  let p : Fin (2 * m + 1) := ⟨(σ ⟨1, by omega⟩).1 - 1, by omega⟩
  let y : Fin (2 * m) → Fin (2 * m + 1) := fun k ↦ ⟨(σ ⟨k.1 + 2, by omega⟩).1 - 1, by omega⟩
  have hy_ne : ∀ k : Fin (2 * m), y k ≠ p := fun k hyp ↦ by
    have h1 := congrArg Fin.val hyp; dsimp only [y, p, Fin.val_mk] at h1
    have := hne0 1 (by omega) one_ne_zero; have := hne0 (k.1 + 2) (by omega) (by omega)
    have h2 : k.1 + 2 = 1 := by
      simpa using congrArg Fin.val (σ.injective (Fin.ext (by omega :
        (σ ⟨k.1 + 2, by omega⟩).1 = (σ ⟨1, by omega⟩).1)))
    omega
  let f : Fin (2 * m) → Fin (2 * m) := fun k ↦ unSuccAbove p (y k) (hy_ne k)
  have hspec : ∀ k : Fin (2 * m), (p.succAbove (f k)).succ.cast (by omega) =
      σ ⟨k.1 + 2, by omega⟩ := fun k ↦ by
    rw [succAbove_unSuccAbove]; exact Fin.ext (by
      have := hne0 (k.1 + 2) (by omega) (by omega)
      dsimp only [y, Fin.val_cast, Fin.val_succ, Fin.val_mk]; omega)
  have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <| by
    have h := congrArg Fin.val (σ.injective ((hspec a).symm.trans (hab ▸ hspec b)))
    dsimp only [Fin.val_mk] at h; omega
  let τ : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hτ_mem : τ ∈ Pairings m := by
    rw [mem_pairings_iff] at hσ ⊢
    have hlt : ∀ a b : Fin (2 * m), τ a < τ b ↔
        σ ⟨a.1 + 2, by omega⟩ < σ ⟨b.1 + 2, by omega⟩ := fun a b ↦ by
      rw [← hspec a, ← hspec b]
      change τ a < τ b ↔ (p.succAbove (τ a)).1 + 1 < (p.succAbove (τ b)).1 + 1
      rw [Nat.add_lt_add_iff_right]; exact p.succAboveOrderEmb.strictMono.lt_iff_lt.symm
    exact ⟨fun j ↦ (hlt _ _).mpr (hσ.1 ⟨j.1 + 1, by omega⟩),
      fun j ↦ (hlt _ _).mpr (hσ.2 ⟨j.1 + 1, by omega⟩)⟩
  refine ⟨p, τ, hτ_mem, Equiv.ext fun ⟨k, hk⟩ ↦ ?_⟩
  match k with
  | 0 => exact hσ0.symm
  | 1 => rw [consPairing_one]; exact Fin.ext (by
      have := hne0 1 (by omega) one_ne_zero
      dsimp only [p, Fin.val_cast, Fin.val_succ, Fin.val_mk]; omega)
  | r + 2 => exact hspec ⟨r, by omega⟩

private theorem sum_pairings_succ (m : ℕ) (w : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) → ℂ) :
    ∑ σ ∈ Pairings (m + 1),
        ∏ j : Fin (m + 1), w (σ ⟨2 * j.1, by omega⟩) (σ ⟨2 * j.1 + 1, by omega⟩) =
      ∑ p : Fin (2 * m + 1), w ⟨0, by omega⟩ (p.succ.cast (by omega)) *
        ∑ τ ∈ Pairings m, ∏ r : Fin m,
          w ((p.succAbove (τ ⟨2 * r.1, by omega⟩)).succ.cast (by omega))
            ((p.succAbove (τ ⟨2 * r.1 + 1, by omega⟩)).succ.cast (by omega)) := by
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']; symm
  refine Finset.sum_nbij (fun x : Fin (2 * m + 1) × Equiv.Perm (Fin (2 * m)) ↦
      consPairing m x.1 x.2) (fun _ hx ↦ consPairing_mem (Finset.mem_product.mp hx).2)
    (fun x _ y _ hxy ↦ ?_) (fun σ hσ ↦ ?_) (fun x _ ↦ ?_)
  · have hv1 := congrArg Fin.val (Equiv.congr_fun hxy ⟨1, by omega⟩)
    rw [consPairing_one, consPairing_one] at hv1; dsimp only [Fin.val_cast, Fin.val_succ] at hv1
    have hp : x.1 = y.1 := Fin.ext (by omega)
    refine Prod.ext hp (Equiv.ext fun k ↦ ?_)
    have hvk := congrArg Fin.val (Equiv.congr_fun hxy ⟨k.1 + 2, by omega⟩)
    rw [consPairing_add_two, consPairing_add_two, hp] at hvk
    dsimp only [Fin.val_cast, Fin.val_succ] at hvk
    exact Fin.succAbove_right_injective (Fin.ext (by omega) :
      y.1.succAbove (x.2 k) = y.1.succAbove (y.2 k))
  · obtain ⟨p, τ, hτ, rfl⟩ := consPairing_surj hσ
    exact ⟨(p, τ), Finset.mem_product.mpr ⟨Finset.mem_univ p, hτ⟩, rfl⟩
  · rw [Fin.prod_univ_succ]
    exact congrArg (w ⟨0, by omega⟩ (x.1.succ.cast (by omega)) * ·)
      (Finset.prod_congr rfl fun _ _ ↦ rfl)

/-- **Even Vacuum Wick's Theorem**: sum over canonical pairings `Pairings m` of contractions. -/
theorem inner_vacuum_genAnnihilProd_even (J : H ≃ₗᵢ⋆[ℂ] H) :
    ∀ (m : ℕ) (F : Fin (2 * m) → WithLp 2 (H × H)),
      ⟪(vacuum : SymFock H),
        genAnnihilProd J (2 * m) F ⟨vacuum, vacuum_mem_numberOpPowDomain (2 * m)⟩⟫_ℂ =
      ∑ σ ∈ Pairings m, ∏ j : Fin m,
        vacuumPair J (F (σ ⟨2 * j.1, by omega⟩)) (F (σ ⟨2 * j.1 + 1, by omega⟩))
  | 0, F => by
    have hP0 : Pairings 0 = {1} := by
      ext σ; rw [mem_pairings_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ Equiv.ext fun x ↦ Fin.elim0 x,
        fun _ ↦ ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩⟩
    rw [genAnnihilProd_zero, inner_vacuum_self, hP0, Finset.sum_singleton]
    exact (Finset.prod_eq_one fun j _ ↦ Fin.elim0 j).symm
  | m + 1, F => by
    let F' : Fin (2 * m + 2) → WithLp 2 (H × H) := F ∘ Fin.cast (by omega)
    change ⟪(vacuum : SymFock H),
      genAnnihilProd J (2 * m + 2) F' ⟨vacuum, vacuum_mem_numberOpPowDomain (2 * m + 2)⟩⟫_ℂ = _
    rw [wick_recurrence J (2 * m) F', sum_pairings_succ m (fun a b ↦ vacuumPair J (F a) (F b))]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [inner_vacuum_genAnnihilProd_even J m (F' ∘ Fin.succ ∘ p.succAbove)]; rfl

private lemma inner_vacuum_genAnnihilProd_two (J : H ≃ₗᵢ⋆[ℂ] H) (G : Fin 2 → WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H), genAnnihilProd J 2 G ⟨vacuum, vacuum_mem_numberOpPowDomain 2⟩⟫_ℂ =
      vacuumPair J (G 0) (G 1) := by
  rw [wick_recurrence J 0 G, Fin.sum_univ_one, genAnnihilProd_zero, inner_vacuum_self, mul_one]
  rfl

/-- One-point vacuum expectation vanishes: `⟪vacuum, A_J(F) vacuum⟫_ℂ = 0`. -/
theorem inner_vacuum_genAnnihilOp_one (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H), genAnnihilOp J F ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩⟫_ℂ = 0 :=
  (inner_vacuum_genAnnihilOp J F vacuum_mem_numberOpSqrt_domain).trans <|
    (congrArg (⟪(vacuum : SymFock H), ·⟫_ℂ) (annihilOp_vacuum F.fst)).trans (inner_zero_right _)

/-- Two-point vacuum expectation: `⟪vacuum, A_J(F₁) A_J(F₂) vacuum⟫_ℂ = vacuumPair J F₁ F₂`. -/
theorem inner_vacuum_genAnnihilOp_two (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ : WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H),
      genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩,
        genAnnihilOp_mem_numberOpSqrt_domain J F₂ vacuum_mem_numberOp_domain⟩⟫_ℂ =
      vacuumPair J F₁ F₂ := by
  refine (congrArg (⟪(vacuum : SymFock H), ·⟫_ℂ) ?_).trans
    (inner_vacuum_genAnnihilProd_two J ![F₁, F₂])
  symm; rw [genAnnihilProd_succ]
  exact genAnnihilOp_congr_val J F₁ _ _ (by rw [genAnnihilProd_succ]; rfl)

/-- Three-point vacuum expectation vanishes: `⟪vacuum, A_J(F₁) A_J(F₂) A_J(F₃) vacuum⟫_ℂ = 0`. -/
theorem inner_vacuum_genAnnihilOp_three (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ F₃ : WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H), genAnnihilOp J F₁ ⟨genAnnihilOp J F₂
        ⟨genAnnihilOp J F₃ ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩,
          numberOpPowDomain_le_numberOpSqrt (by omega)
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃ (vacuum_mem_numberOpPowDomain 3))⟩,
        numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸
          genAnnihilOp_mem_numberOpPowDomain 1 J F₂
            (genAnnihilOp_mem_numberOpPowDomain 2 J F₃ (vacuum_mem_numberOpPowDomain 3))⟩⟫_ℂ =
      0 := by
  refine (congrArg (⟪(vacuum : SymFock H), ·⟫_ℂ) ?_).trans
    (inner_vacuum_genAnnihilProd_odd J 1 ![F₁, F₂, F₃])
  symm; rw [genAnnihilProd_succ]; apply genAnnihilOp_congr_val J F₁
  rw [genAnnihilProd_succ]; apply genAnnihilOp_congr_val J F₂; rw [genAnnihilProd_succ]; rfl

/-- Four-point Vacuum Wick identity. -/
theorem inner_vacuum_genAnnihilOp_four (J : H ≃ₗᵢ⋆[ℂ] H) (F₁ F₂ F₃ F₄ : WithLp 2 (H × H)) :
    ⟪(vacuum : SymFock H), genAnnihilOp J F₁ ⟨genAnnihilOp J F₂ ⟨genAnnihilOp J F₃
        ⟨genAnnihilOp J F₄ ⟨vacuum, vacuum_mem_numberOpSqrt_domain⟩,
          numberOpPowDomain_le_numberOpSqrt (by omega)
            (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ (vacuum_mem_numberOpPowDomain 4))⟩,
        numberOpPowDomain_le_numberOpSqrt (by omega) (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
          (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ (vacuum_mem_numberOpPowDomain 4)))⟩,
      numberOpPowDomain_one_eq_numberOpSqrt (H := H) ▸ genAnnihilOp_mem_numberOpPowDomain 1 J F₂
        (genAnnihilOp_mem_numberOpPowDomain 2 J F₃
          (genAnnihilOp_mem_numberOpPowDomain 3 J F₄ (vacuum_mem_numberOpPowDomain 4)))⟩⟫_ℂ =
      vacuumPair J F₁ F₂ * vacuumPair J F₃ F₄ + vacuumPair J F₁ F₃ * vacuumPair J F₂ F₄ +
        vacuumPair J F₁ F₄ * vacuumPair J F₂ F₃ := by
  refine (congrArg (⟪(vacuum : SymFock H), ·⟫_ℂ) ?_).trans (by
    rw [wick_recurrence J 2 ![F₁, F₂, F₃, F₄], Fin.sum_univ_three]
    simp only [inner_vacuum_genAnnihilProd_two]; rfl)
  symm; rw [genAnnihilProd_succ]; apply genAnnihilOp_congr_val J F₁
  rw [genAnnihilProd_succ]; apply genAnnihilOp_congr_val J F₂
  rw [genAnnihilProd_succ]; apply genAnnihilOp_congr_val J F₃; rw [genAnnihilProd_succ]; rfl
end VacuumWick

/-! ### 6. Concrete Non-Vacuity Witnesses on `ℂ` -/

section ConcreteWitnesses
/-- Concrete four-point Gaussian moment witness on `H = ℂ`: for $F = q(1)$, expectation is $3$. -/
theorem genAnnihilOp_four_complex_witness :
    let F : WithLp 2 (ℂ × ℂ) := qMap complexConjEquiv (1 : ℂ)
    ⟪(vacuum : SymFock ℂ), genAnnihilProd complexConjEquiv 4 (fun _ ↦ F)
        ⟨vacuum, vacuum_mem_numberOpPowDomain 4⟩⟫_ℂ = 3 := by
  intro F; have h : vacuumPair complexConjEquiv F F = 1 := by simp [F, vacuumPair_def, qMap_apply]
  rw [wick_recurrence complexConjEquiv 2 (fun _ ↦ F), Fin.sum_univ_three]
  simp only [inner_vacuum_genAnnihilProd_two, Function.comp_apply, h]; norm_num

/-- Concrete nontrivial generalized CCR witness on `H = ℂ`: `[A_J(1,0), A_J^*(1,0)] Ω = Ω`. -/
theorem genAnnihilOp_genCreateOp_sub_complex_witness :
    let F : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
    genAnnihilOp complexConjEquiv F ⟨genCreateOp complexConjEquiv F
        ⟨vacuum, numberOp_domain_le_numberOpSqrt_domain vacuum_mem_numberOp_domain⟩,
        genCreateOp_mem_numberOpSqrt_domain complexConjEquiv F vacuum_mem_numberOp_domain⟩ -
      genCreateOp complexConjEquiv F ⟨genAnnihilOp complexConjEquiv F
        ⟨vacuum, numberOp_domain_le_numberOpSqrt_domain vacuum_mem_numberOp_domain⟩,
        genAnnihilOp_mem_numberOpSqrt_domain complexConjEquiv F vacuum_mem_numberOp_domain⟩ =
      (vacuum : SymFock ℂ) := by
  intro F; rw [genAnnihilOp_genCreateOp_sub complexConjEquiv F F vacuum_mem_numberOp_domain,
    inner_symplecticSign_apply]; simp [F]
end ConcreteWitnesses
end SymmetricFock
