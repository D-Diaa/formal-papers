/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.PadicRealizations
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Duals, Acyclicity, and Filtration Shrinkage for Filtered $(\varphi, N)$-Modules

Dual filtered $(\varphi, N)$-modules, orthogonal dual filtrations, Fargues–Fontaine degrees and
slopes, canonical quotients, acyclicity, codimension-$1$ filtration shrinkage to weak admissibility
(both unrestricted and bounded within a fixed filtration window), and $\mathbb{Q}_p$ separation
witnesses.

## Main declarations

* **Orthogonal dual filtrations & shrinkage**: `Submodule.orthZFiltration`,
  `Submodule.zGradedDim_orthZFiltration`, `Submodule.hodgeEndpoint_orthZFiltration`,
  `Submodule.hodgeEndpoint_mono_of_le`, `Submodule.shrinkZFiltration`,
  `Submodule.hodgeEndpoint_shrinkZFiltration`, `Submodule.exists_codimOne_between_not_le`.
* **Dual filtered $(\varphi, N)$-modules**: `FilteredPhiNModule.dualFrobenius`,
  `FilteredPhiNModule.dual`, `FilteredPhiNModule.dual_monodromy_eq_zero_iff`,
  `FilteredPhiNModule.hodgeEndpoint_dual`, `FilteredPhiNModule.newtonEndpoint_dual`,
  `FilteredPhiNModule.IsPhiNStable.dualAnnihilator`,
  `FilteredPhiNModule.IsPhiNStable.dualCoannihilator`.
* **Fargues–Fontaine degree, slopes, quotients, & acyclicity**: `FilteredPhiNModule.ffDeg`,
  `FilteredPhiNModule.ffSlope`, `FilteredPhiNModule.ffDeg_dual`, `FilteredPhiNModule.quotient`,
  `FilteredPhiNModule.ffDeg_eq_add_of_strict_exact`,
  `FilteredPhiNModule.ffDeg_subobject_add_quotient`, `FilteredPhiNModule.IsAcyclic`,
  `FilteredPhiNModule.isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero`,
  `FilteredPhiNModule.isAcyclic_iff_forall_quotient_ffDeg_nonneg`,
  `FilteredPhiNModule.IsAcyclic.of_strict_surjective`,
  `FilteredPhiNModule.isWeaklyAdmissible_dual_iff`.
* **Filtration shrinkage**: `FilteredPhiNModule.exists_shrinkZFiltration_isAcyclic_of_pos`,
  `FilteredPhiNModule.isAcyclic_of_le_isWeaklyAdmissible`,
  `FilteredPhiNModule.isAcyclic_iff_exists_le_isWeaklyAdmissible`,
  `FilteredPhiNModule.filtration_one_ne_bot_of_ffDeg_pos`,
  `FilteredPhiNModule.exists_shrinkZFiltration_bounds_of_pos`,
  `FilteredPhiNModule.isAcyclic_iff_exists_le_isWeaklyAdmissible_of_bounds`.
* **Witnesses**: `FilteredPhiNModule.isWeaklyAdmissible_padicRankOneModule_one`,
  `FilteredPhiNModule.isAcyclic_swapPadicModule`,
  `FilteredPhiNModule.isWeaklyAdmissible_swapPadicModule_dual`,
  `FilteredPhiNModule.shiftedRankOnePadicModule`,
  `FilteredPhiNModule.isAcyclic_shiftedRankOnePadicModule`,
  `FilteredPhiNModule.not_isWeaklyAdmissible_shiftedRankOnePadicModule`,
  `FilteredPhiNModule.not_isAcyclic_shiftedRankOnePadicModule_dual`,
  `FilteredPhiNModule.not_isAcyclic_scalarPPadicModule`,
  `FilteredPhiNModule.not_isAcyclic_steinbergPadicModule`,
  `FilteredPhiNModule.steinbergPadicModule_dual_monodromy_ne_zero`.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Orthogonal dual filtrations and hyperplane shrinkage -/

namespace Submodule
section OrthZFiltration
variable {K V : Type*}

section CommSemiring
variable [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- Orthogonal dual filtration $\mathrm{Fil}_\perp^i V^* = (\mathrm{Fil}^{1 - i} V)^\perp$. -/
def orthZFiltration (Fil : ℤ → Submodule K V) : ℤ → Submodule K (Module.Dual K V) :=
  fun i ↦ (Fil (1 - i)).dualAnnihilator

/-- Unfolded definition of `Submodule.orthZFiltration`. -/
theorem orthZFiltration_def (Fil : ℤ → Submodule K V) :
    orthZFiltration Fil = fun i ↦ (Fil (1 - i)).dualAnnihilator := rfl

/-- Evaluation of `Submodule.orthZFiltration` at degree $i \in \mathbb{Z}$. -/
@[simp, grind =] theorem orthZFiltration_apply (Fil : ℤ → Submodule K V) (i : ℤ) :
    orthZFiltration Fil i = (Fil (1 - i)).dualAnnihilator := rfl

/-- Membership criterion for `Submodule.orthZFiltration`. -/
@[grind =] theorem mem_orthZFiltration_iff {Fil : ℤ → Submodule K V} {i : ℤ}
    {φ : Module.Dual K V} : φ ∈ orthZFiltration Fil i ↔ ∀ v ∈ Fil (1 - i), φ v = 0 :=
  Submodule.mem_dualAnnihilator φ

/-- Antitonicity of `orthZFiltration Fil`. -/
theorem _root_.Antitone.orthZFiltration {Fil : ℤ → Submodule K V} (hFil : Antitone Fil) :
    Antitone (orthZFiltration Fil) := fun _ _ hij ↦ Submodule.dualAnnihilator_anti (hFil (by omega))
end CommSemiring

section FiniteField
variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- `orthZFiltration` preserves `IsExhaustiveSeparatedDecreasing`. -/
theorem IsExhaustiveSeparatedDecreasing.orthZFiltration {Fil : ℤ → Submodule K V}
    (hFil : IsExhaustiveSeparatedDecreasing Fil) :
    IsExhaustiveSeparatedDecreasing (Submodule.orthZFiltration Fil) := by
  obtain ⟨N, _, htop, hbot⟩ := hFil.exists_stabilization
  refine ⟨hFil.antitone.orthZFiltration, eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem (-N)
      (by rw [orthZFiltration_apply, hbot (1 - -N) (by omega), Submodule.dualAnnihilator_bot]
          trivial),
    eq_bot_iff.mpr fun _ hφ ↦ (by rw [orthZFiltration_apply, htop (1 - (N + 1)) (by omega),
      Submodule.dualAnnihilator_top] : Submodule.orthZFiltration Fil (N + 1) = ⊥) ▸
      (Submodule.mem_iInf _).mp hφ (N + 1)⟩

/-- $\dim_K \mathrm{gr}^i(\mathrm{Fil}_\perp) = \dim_K \mathrm{gr}^{-i}(\mathrm{Fil})$. -/
theorem zGradedDim_orthZFiltration {Fil : ℤ → Submodule K V} (hFil : Antitone Fil) (i : ℤ) :
    zGradedDim (orthZFiltration Fil) i = zGradedDim Fil (-i) := by
  rw [zGradedDim_eq_sub (hFil.orthZFiltration (by omega : i ≤ i + 1)),
    zGradedDim_eq_sub (hFil (by omega : -i ≤ -i + 1)), orthZFiltration_apply,
    orthZFiltration_apply, show (1 - (i + 1) : ℤ) = -i by omega, show (-i + 1 : ℤ) = 1 - i by omega]
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (Fil (1 - i))
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (Fil (-i))
  have := Submodule.finrank_mono (hFil (by omega : 1 - i ≥ -i))
  have := Submodule.finrank_mono (Submodule.dualAnnihilator_anti (hFil (by omega : 1 - i ≥ -i)))
  omega

/-- $t_H(\mathrm{Fil}_\perp^\bullet) = -t_H(\mathrm{Fil}^\bullet)$. -/
theorem hodgeEndpoint_orthZFiltration {Fil : ℤ → Submodule K V}
    (hFil : IsExhaustiveSeparatedDecreasing Fil) :
    hodgeEndpoint (orthZFiltration Fil) = -hodgeEndpoint Fil := by
  obtain ⟨N, _, htop, hbot⟩ := hFil.exists_stabilization
  have hsupp₂ : Function.support (fun i : ℤ ↦ i * (zGradedDim Fil i : ℤ)) ⊆
      (Finset.Icc (-(N + 1)) (N + 1) : Set ℤ) := fun i hi ↦ by
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_Icc] at hi ⊢
    by_contra hnot; rcases not_and_or.mp hnot with h1 | h2 <;> push Not at * <;>
      [rw [zGradedDim_eq_sub (hFil.antitone (by omega)), htop i (by omega), htop (i + 1) (by omega),
        tsub_self, Nat.cast_zero, mul_zero] at hi;
       rw [zGradedDim_eq_sub (hFil.antitone (by omega)), hbot i (by omega), hbot (i + 1) (by omega),
        tsub_self, Nat.cast_zero, mul_zero] at hi] <;> exact hi rfl
  have hsupp₁ : Function.support (fun i : ℤ ↦ i * (zGradedDim (orthZFiltration Fil) i : ℤ)) ⊆
      (Finset.Icc (-(N + 1)) (N + 1) : Set ℤ) := fun i hi ↦ by
    rw [Function.mem_support, zGradedDim_orthZFiltration hFil.antitone i] at hi
    have hm := hsupp₂ (show (-i) ∈ Function.support (fun j : ℤ ↦ j * (zGradedDim Fil j : ℤ)) by
      simpa [mul_eq_zero] using hi); rw [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  rw [hodgeEndpoint_def, hodgeEndpoint_def, finsum_eq_sum_of_support_subset _ hsupp₁,
    finsum_eq_sum_of_support_subset _ hsupp₂, ← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun i _ ↦ -i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun j hj ↦ ⟨-j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), neg_neg j⟩)
    fun i _ ↦ by rw [zGradedDim_orthZFiltration hFil.antitone i]; ring
end FiniteField

section MonotonicityAndShrinkage
variable [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Monotonicity of `hodgeEndpoint` under pointwise inclusion. -/
theorem hodgeEndpoint_mono_of_le {F₁ F₂ : ℤ → Submodule K V}
    (hF₁ : IsExhaustiveSeparatedDecreasing F₁) (hF₂ : IsExhaustiveSeparatedDecreasing F₂)
    (hle : ∀ i : ℤ, F₁ i ≤ F₂ i) : hodgeEndpoint F₁ ≤ hodgeEndpoint F₂ := by
  obtain ⟨N₁, _, htop₁, hbot₁⟩ := hF₁.exists_stabilization
  obtain ⟨N₂, _, htop₂, hbot₂⟩ := hF₂.exists_stabilization
  let M : ℕ := (max N₁ N₂).toNat
  have hM : (M : ℤ) = max N₁ N₂ := Int.toNat_of_nonneg (by omega)
  rw [hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₁.antitone M (fun i hi ↦ htop₁ i (by omega))
      (fun i hi ↦ hbot₁ i (by omega)), hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF₂.antitone
      M (fun i hi ↦ htop₂ i (by omega)) (fun i hi ↦ hbot₂ i (by omega))]
  have := Finset.sum_le_sum (s := Finset.range (2 * M))
    fun m _ ↦ Int.ofNat_le.mpr (Submodule.finrank_mono (hle (-(M : ℤ) + (m : ℤ) + 1)))
  omega
end MonotonicityAndShrinkage

section ShrinkZFiltration
variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- Replace the degree-$i_0$ step of `Fil` by `H`. -/
def shrinkZFiltration (Fil : ℤ → Submodule K V) (i₀ : ℤ) (H : Submodule K V) :
    ℤ → Submodule K V := fun i ↦ if i = i₀ then H else Fil i

/-- Unfolded definition of `Submodule.shrinkZFiltration`. -/
theorem shrinkZFiltration_def (Fil : ℤ → Submodule K V) (i₀ : ℤ) (H : Submodule K V) :
    shrinkZFiltration Fil i₀ H = fun i ↦ if i = i₀ then H else Fil i := rfl

/-- Evaluation of `Submodule.shrinkZFiltration` at degree $i \in \mathbb{Z}$. -/
@[simp, grind =] theorem shrinkZFiltration_apply (Fil : ℤ → Submodule K V) (i₀ : ℤ)
    (H : Submodule K V) (i : ℤ) : shrinkZFiltration Fil i₀ H i = if i = i₀ then H else Fil i := rfl

/-- Pointwise containment `shrinkZFiltration Fil i₀ H i ≤ Fil i` when `H ≤ Fil i₀`. -/
theorem shrinkZFiltration_le {Fil : ℤ → Submodule K V} {i₀ : ℤ} {H : Submodule K V}
    (hhi : H ≤ Fil i₀) (i : ℤ) : shrinkZFiltration Fil i₀ H i ≤ Fil i := by
  rw [shrinkZFiltration_apply]; split_ifs with h <;> [exact h ▸ hhi; exact le_rfl]

/-- `shrinkZFiltration` preserves `IsExhaustiveSeparatedDecreasing`
when `Fil (i₀ + 1) ≤ H ≤ Fil i₀`. -/
theorem IsExhaustiveSeparatedDecreasing.shrinkZFiltration {Fil : ℤ → Submodule K V}
    (hFil : IsExhaustiveSeparatedDecreasing Fil) {i₀ : ℤ} {H : Submodule K V}
    (hlo : Fil (i₀ + 1) ≤ H) (hhi : H ≤ Fil i₀) :
    IsExhaustiveSeparatedDecreasing (Submodule.shrinkZFiltration Fil i₀ H) := by
  refine ⟨fun i j hij ↦ ?_, eq_top_iff.mpr fun v _ ↦ ?_,
    eq_bot_iff.mpr fun _ hv ↦ (hFil.iInf_eq_bot ▸ iInf_mono (shrinkZFiltration_le hhi)) hv⟩
  · simp only [shrinkZFiltration_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [hi, hj, ↓reduceIte]
    exacts [le_rfl, (hFil.antitone (by omega)).trans hlo, hhi.trans (hFil.antitone (by omega)),
      hFil.antitone hij]
  · obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed Fil fun a b ↦
      ⟨min a b, hFil.antitone (min_le_left a b), hFil.antitone (min_le_right a b)⟩).mp
      (by rw [hFil.iSup_eq_top]; trivial : v ∈ ⨆ i : ℤ, Fil i)
    refine Submodule.mem_iSup_of_mem (min j (i₀ - 1)) ?_; rw [shrinkZFiltration_apply]
    split_ifs with h; exacts [absurd h (by omega), hFil.antitone (min_le_left _ _) hj]
end ShrinkZFiltration

section ShrinkZFiltrationFinite
variable [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Codimension-$1$ shrinkage lowers `hodgeEndpoint` by $1$. -/
theorem hodgeEndpoint_shrinkZFiltration {Fil : ℤ → Submodule K V}
    (hFil : IsExhaustiveSeparatedDecreasing Fil) {i₀ : ℤ} {H : Submodule K V}
    (hlo : Fil (i₀ + 1) ≤ H) (hhi : H ≤ Fil i₀)
    (hcodim : Module.finrank K H + 1 = Module.finrank K (Fil i₀)) :
    hodgeEndpoint (shrinkZFiltration Fil i₀ H) = hodgeEndpoint Fil - 1 := by
  have hFil₁ := hFil.shrinkZFiltration hlo hhi
  obtain ⟨N₀, _, htop₀, hbot₀⟩ := hFil.exists_stabilization
  obtain ⟨N₁, _, htop₁, hbot₁⟩ := hFil₁.exists_stabilization
  let M : ℕ := (max (max N₀ N₁) (|i₀| + 2)).toNat
  have hM : (M : ℤ) = max (max N₀ N₁) (|i₀| + 2) := Int.toNat_of_nonneg (by omega)
  obtain ⟨_, _⟩ := abs_le.mp (show |i₀| ≤ (M : ℤ) - 2 by omega)
  rw [hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hFil₁.antitone M
        (fun i hi ↦ htop₁ i (by omega)) (fun i hi ↦ hbot₁ i (by omega)),
      hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hFil.antitone M
        (fun i hi ↦ htop₀ i (by omega)) (fun i hi ↦ hbot₀ i (by omega))]
  let m₀ : ℕ := (i₀ + (M : ℤ) - 1).toNat
  have hm₀_lt : m₀ ∈ Finset.range (2 * M) := Finset.mem_range.mpr (by dsimp only [m₀]; omega)
  have hm₀_eq : -(M : ℤ) + (m₀ : ℤ) + 1 = i₀ := by dsimp only [m₀]; omega
  have hdiff : ∀ m ∈ Finset.range (2 * M), (Module.finrank K (shrinkZFiltration Fil i₀ H
      (-(M : ℤ) + (m : ℤ) + 1)) : ℤ) = (Module.finrank K (Fil (-(M : ℤ) + (m : ℤ) + 1)) : ℤ) -
        if m = m₀ then 1 else 0 := fun m _ ↦ by
    rw [shrinkZFiltration_apply]; by_cases hmm : m = m₀
    · subst hmm; rw [hm₀_eq, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]; omega
    · have hne : -(M : ℤ) + (m : ℤ) + 1 ≠ i₀ := fun h ↦ hmm (by dsimp only [m₀]; omega)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
        ite_eq_right_of_eq_false _ _ (eq_false hmm), sub_zero]
  rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [hm₀_lt, ↓reduceIte]; ring

/-- Existence of a codimension-$1$ hyperplane $A \le H \le B$ not containing $W \sqcap B$. -/
theorem exists_codimOne_between_not_le {K' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V']
    [FiniteDimensional K' V'] {A B W : Submodule K' V'} (hAB : A ≤ B) (hnot : ¬ W ⊓ B ≤ A) :
    ∃ H : Submodule K' V', A ≤ H ∧ H ≤ B ∧
      Module.finrank K' H + 1 = Module.finrank K' B ∧ ¬ W ⊓ B ≤ H := by
  obtain ⟨y, ⟨hyW, hyB⟩, hyA⟩ : ∃ y, y ∈ W ⊓ B ∧ y ∉ A := by
    by_contra h; push Not at h; exact hnot h
  let Ksub : Submodule K' B := A.comap B.subtype
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K' (show (Submodule.Quotient.mk ⟨y, hyB⟩ :
    B ⧸ Ksub) ≠ 0 from fun hq0 ↦ hyA ((Submodule.Quotient.mk_eq_zero Ksub).mp hq0))
  let f : B →ₗ[K'] K' := ψ.comp Ksub.mkQ
  refine ⟨(LinearMap.ker f).map B.subtype, fun a ha ↦ ⟨⟨a, hAB ha⟩, ?_, rfl⟩,
    Submodule.map_subtype_le B _, ?_, fun hle ↦ ?_⟩
  · change ψ (Submodule.Quotient.mk ⟨a, hAB ha⟩) = 0
    rw [(Submodule.Quotient.mk_eq_zero Ksub).mpr ha, map_zero]
  · rw [Submodule.finrank_map_subtype_eq]; exact Module.Dual.finrank_ker_add_one_of_ne_zero
      fun h0 ↦ one_ne_zero (hψ.symm.trans (by change f ⟨y, hyB⟩ = 0; rw [h0]; rfl))
  · obtain ⟨⟨b, hb⟩, hbf, hby⟩ := hle ⟨hyW, hyB⟩
    exact one_ne_zero (hψ.symm.trans ((Subtype.ext hby : (⟨b, hb⟩ : B) = ⟨y, hyB⟩) ▸ hbf))
end ShrinkZFiltrationFinite
end OrthZFiltration
end Submodule

/-! ### 2. Dual filtered $(\varphi, N)$-modules -/

namespace FilteredPhiNModule
section DualModule
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- Dual $\sigma$-semilinear Frobenius equivalence
$\varphi^*(\mu)(v) = \sigma(\mu(\varphi^{-1}(v)))$. -/
def dualFrobenius (φ : D ≃ₛₗ[σ.toRingHom] D) :
    Module.Dual K₀ D ≃ₛₗ[σ.toRingHom] Module.Dual K₀ D where
  toFun μ :=
    { toFun := fun v ↦ σ (μ (φ.symm v))
      map_add' := fun u v ↦ by rw [φ.symm.map_add, μ.map_add, map_add]
      map_smul' := fun r v ↦ by
        rw [φ.symm.map_smulₛₗ, μ.map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
        change σ (σ.symm r) * σ (μ (φ.symm v)) = r * σ (μ (φ.symm v)); rw [σ.apply_symm_apply] }
  invFun μ :=
    { toFun := fun v ↦ σ.symm (μ (φ v))
      map_add' := fun u v ↦ by rw [φ.map_add, μ.map_add, map_add]
      map_smul' := fun r v ↦ by
        rw [φ.map_smulₛₗ, μ.map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
        change σ.symm (σ r) * σ.symm (μ (φ v)) = r * σ.symm (μ (φ v)); rw [σ.symm_apply_apply] }
  left_inv μ := LinearMap.ext fun v ↦ by
    change σ.symm (σ (μ (φ.symm (φ v)))) = μ v; rw [φ.symm_apply_apply, σ.symm_apply_apply]
  right_inv μ := LinearMap.ext fun v ↦ by
    change σ (σ.symm (μ (φ (φ.symm v)))) = μ v; rw [φ.apply_symm_apply, σ.apply_symm_apply]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [smul_eq_mul]

/-- Evaluation of `dualFrobenius φ μ v`. -/
@[simp, grind =] theorem dualFrobenius_apply (φ : D ≃ₛₗ[σ.toRingHom] D)
    (μ : Module.Dual K₀ D) (v : D) : dualFrobenius φ μ v = σ (μ (φ.symm v)) := rfl

/-- Evaluation of `(dualFrobenius φ).symm μ v`. -/
@[simp, grind =] theorem dualFrobenius_symm_apply (φ : D ≃ₛₗ[σ.toRingHom] D)
    (μ : Module.Dual K₀ D) (v : D) : (dualFrobenius φ).symm μ v = σ.symm (μ (φ v)) := rfl

section FiniteDimensionalDual
variable [FiniteDimensional K₀ D]

/-- The **dual filtered $(\varphi, N)$-module** $\underline{D}^*$. -/
noncomputable def dual (M : FilteredPhiNModule p K₀ σ K D) :
    FilteredPhiNModule p K₀ σ K (Module.Dual K₀ D) where
  frobenius := dualFrobenius M.frobenius
  monodromy := -M.monodromy.dualMap
  filtration := Submodule.pullbackZFiltration
    (TensorProduct.isBaseChange K₀ D K).toDualBaseChange.toLinearMap
    (Submodule.orthZFiltration M.filtration)
  monodromy_nilpotent := by
    obtain ⟨m, hm⟩ := M.monodromy_nilpotent; refine ⟨m, ?_⟩
    have hneg : ∀ k : ℕ, (-M.monodromy.dualMap) ^ k = (-1 : K₀) ^ k • (M.monodromy.dualMap ^ k) :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => ext μ x; simp [pow_succ', mul_apply_eq_comp, ih]
    have hdual : ∀ k : ℕ, M.monodromy.dualMap ^ k = (M.monodromy ^ k).dualMap := fun k ↦ by
      induction k with
      | zero => exact LinearMap.dualMap_id
      | succ k ih => rw [pow_succ', pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ih, LinearMap.dualMap_comp_dualMap]
    rw [hneg, hdual, hm]; ext μ x; simp
  monodromy_frobenius μ := by
    ext x; have hcomm := M.monodromy_frobenius (M.frobenius.symm x)
    rw [M.frobenius.apply_symm_apply] at hcomm
    have hsymm : M.frobenius.symm (M.monodromy x) =
        (p : K₀) • M.monodromy (M.frobenius.symm x) := by
      have h1 := congrArg M.frobenius.symm hcomm
      simp only [map_smulₛₗ, M.frobenius.symm_apply_apply] at h1; simpa using h1
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, dualFrobenius_apply,
      LinearMap.smul_apply, smul_eq_mul, hsymm, μ.map_smul, map_mul, map_natCast, map_neg, mul_neg]
  filtration_exhaustiveSeparatedDecreasing :=
    M.filtration_exhaustiveSeparatedDecreasing.orthZFiltration.pullback_linearEquiv
      (TensorProduct.isBaseChange K₀ D K).toDualBaseChange

/-- The Frobenius bijection on `M.dual`. -/
@[simp] theorem dual_frobenius (M : FilteredPhiNModule p K₀ σ K D) :
    M.dual.frobenius = dualFrobenius M.frobenius := rfl

/-- The monodromy operator on `M.dual`. -/
@[simp] theorem dual_monodromy (M : FilteredPhiNModule p K₀ σ K D) :
    M.dual.monodromy = -M.monodromy.dualMap := rfl

/-- The Hodge filtration on `M.dual`. -/
@[simp] theorem dual_filtration (M : FilteredPhiNModule p K₀ σ K D) :
    M.dual.filtration = Submodule.pullbackZFiltration
      (TensorProduct.isBaseChange K₀ D K).toDualBaseChange.toLinearMap
      (Submodule.orthZFiltration M.filtration) := rfl

/-- Dualization preserves vanishing of monodromy: $N^* = 0 \iff N = 0$. -/
theorem dual_monodromy_eq_zero_iff (M : FilteredPhiNModule p K₀ σ K D) :
    M.dual.monodromy = 0 ↔ M.monodromy = 0 := by
  rw [dual_monodromy, neg_eq_zero]
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h ↦ by ext μ x; simp [h]⟩
  rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff K₀ (M.monodromy x)]
  exact fun μ ↦ DFunLike.congr_fun (LinearMap.congr_fun h μ) x

/-- The Hodge endpoint of `M.dual` is $-t_H(M)$. -/
theorem hodgeEndpoint_dual (M : FilteredPhiNModule p K₀ σ K D) :
    M.dual.hodgeEndpoint = -M.hodgeEndpoint := by
  rw [hodgeEndpoint_def, dual_filtration, Submodule.hodgeEndpoint_pullback_linearEquiv,
    Submodule.hodgeEndpoint_orthZFiltration M.filtration_exhaustiveSeparatedDecreasing,
    hodgeEndpoint_def]

/-- Under a $\sigma$-invariant valuation $v$, `M.dual.newtonEndpoint v = -M.newtonEndpoint v`. -/
theorem newtonEndpoint_dual (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.dual.newtonEndpoint v = -M.newtonEndpoint v := by
  classical
  let b := Module.finBasis K₀ D; let φ₀ := M.frobenius.toLinearMap
  let φ₁ := M.frobenius.symm.toLinearMap
  have hinv_mat : b.semilinearToMatrix φ₀ * (b.semilinearToMatrix φ₁).map σ.toRingHom = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j, b.semilinearToMatrix φ₀ i j * σ (b.semilinearToMatrix φ₁ j k) =
        b.repr (M.frobenius (M.frobenius.symm (b k))) i := by
      conv_rhs => rw [show M.frobenius.symm (b k) = φ₁ (b k) from rfl,
        b.apply_eq_sum_semilinearToMatrix φ₁ k, map_sum, map_sum,
        ← Finsupp.applyAddHom_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finsupp.applyAddHom_apply, M.frobenius.map_smulₛₗ (b.semilinearToMatrix φ₁ c k) (b c),
        b.repr.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    simp only [Matrix.map_apply]
    change ∑ j, b.semilinearToMatrix φ₀ i j * σ (b.semilinearToMatrix φ₁ j k) =
      if i = k then 1 else 0
    rw [hsum, M.frobenius.apply_symm_apply, b.repr_self, Finsupp.single_apply]
    by_cases h : i = k
    · subst h; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h))]
  have hdet_inv : (b.semilinearToMatrix φ₀).det * σ ((b.semilinearToMatrix φ₁).det) = 1 := by
    have h := congrArg Matrix.det hinv_mat
    rwa [Matrix.det_mul, Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  have hsum_val : v.intVal (b.semilinearToMatrix φ₀).det +
      v.intVal (b.semilinearToMatrix φ₁).det = 0 := by
    have hmul := v.intVal_mul_of_ne_zero (b.det_semilinearToMatrix_ne_zero M.frobenius)
      ((map_ne_zero σ.toRingHom).mpr (b.det_semilinearToMatrix_ne_zero M.frobenius.symm))
    rw [show σ.toRingHom (b.semilinearToMatrix φ₁).det = σ (b.semilinearToMatrix φ₁).det from rfl,
      hdet_inv, v.intVal_one, show v.intVal (σ (b.semilinearToMatrix φ₁).det) =
        v.intVal (b.semilinearToMatrix φ₁).det from hv.intVal_apply _] at hmul; exact hmul.symm
  have hdual_mat : b.dualBasis.semilinearToMatrix M.dual.frobenius.toLinearMap =
      ((b.semilinearToMatrix φ₁).transpose).map σ.toRingHom := by
    ext i j; simp only [φ₁, Module.Basis.semilinearToMatrix_apply, dual_frobenius, b.dualBasis_repr,
      Matrix.map_apply, Matrix.transpose_apply, RingEquiv.toRingHom_eq_coe]
    change (dualFrobenius M.frobenius (b.dualBasis j)) (b i) =
      σ ((b.repr (M.frobenius.symm (b i))) j); rw [dualFrobenius_apply, b.dualBasis_apply]
  rw [newtonEndpoint_def, M.dual.frobenius.newtonEndpoint_eq_basis hv b.dualBasis,
    Module.Basis.newtonEndpoint_def, hdual_mat, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Matrix.det_transpose, hv.intVal_apply, newtonEndpoint_def,
    M.frobenius.newtonEndpoint_eq_basis hv b, Module.Basis.newtonEndpoint_def]
  change v.intVal (b.semilinearToMatrix φ₁).det = -v.intVal (b.semilinearToMatrix φ₀).det; omega

/-- If $U \le D$ is $(\varphi, N)$-stable in $M$, then $U^\perp$ is stable in `M.dual`. -/
theorem IsPhiNStable.dualAnnihilator {M : FilteredPhiNModule p K₀ σ K D} {U : Submodule K₀ D}
    (hU : M.IsPhiNStable U) : M.dual.IsPhiNStable U.dualAnnihilator := by
  refine ⟨fun μ hμ ↦ (Submodule.mem_dualAnnihilator _).mpr fun u hu ↦ ?_,
    fun μ hμ ↦ (Submodule.mem_dualAnnihilator _).mpr fun u hu ↦ ?_⟩
  · obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp ((M.map_frobenius_eq_self hU).symm ▸ hu)
    rw [dual_frobenius, dualFrobenius_apply, (Submodule.mem_dualAnnihilator _).mp hμ _
      ((M.frobenius.symm_apply_apply w ▸ congrArg M.frobenius.symm hweq) ▸ hw), map_zero]
  · simp [dual_monodromy, (Submodule.mem_dualAnnihilator _).mp hμ _ (hU.2 u hu)]

/-- If $W \le D^*$ is stable in `M.dual`, then `W.dualCoannihilator` is stable in $M$. -/
theorem IsPhiNStable.dualCoannihilator {M : FilteredPhiNModule p K₀ σ K D}
    {W : Submodule K₀ (Module.Dual K₀ D)} (hW : M.dual.IsPhiNStable W) :
    M.IsPhiNStable W.dualCoannihilator := by
  refine ⟨fun u hu ↦ (Submodule.mem_dualCoannihilator _).mpr fun μ hμ ↦ ?_,
    fun u hu ↦ (Submodule.mem_dualCoannihilator _).mpr fun μ hμ ↦ ?_⟩
  · obtain ⟨ν, hν, hνeq⟩ := Submodule.mem_map.mp ((M.dual.map_frobenius_eq_self hW).symm ▸ hμ)
    have h0 := (Submodule.mem_dualCoannihilator _).mp hu _
      ((M.dual.frobenius.symm_apply_apply ν ▸ congrArg M.dual.frobenius.symm hνeq) ▸ hν)
    rw [dual_frobenius, dualFrobenius_symm_apply] at h0; exact σ.symm.injective (by simpa using h0)
  · have h0 := (Submodule.mem_dualCoannihilator _).mp hu _ (hW.2 μ hμ)
    simpa [dual_monodromy] using h0
end FiniteDimensionalDual
end DualModule

/-! ### 3. Fargues–Fontaine degree, slopes, quotients, and acyclicity -/

section DegreeSlopeAcyclic
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]
  [FiniteDimensional K₀ D]

/-- Fargues–Fontaine degree
$\deg_{\mathrm{FF}}(\underline{D}) = t_H(\underline{D}) - t_{N, v}(\underline{D})$. -/
noncomputable def ffDeg (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) : ℤ :=
  M.hodgeEndpoint - M.newtonEndpoint v

/-- Unfolded definition of `FilteredPhiNModule.ffDeg`. -/
theorem ffDeg_def (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.ffDeg v = M.hodgeEndpoint - M.newtonEndpoint v := rfl

/-- Fargues–Fontaine slope
$\mu_{\mathrm{FF}}(\underline{D}) = \deg_{\mathrm{FF}}(\underline{D}) / \dim_{K_0} D$. -/
noncomputable def ffSlope (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    ℚ := (M.ffDeg v : ℚ) / (Module.finrank K₀ D : ℚ)

/-- Unfolded definition of `FilteredPhiNModule.ffSlope`. -/
theorem ffSlope_def (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.ffSlope v = (M.ffDeg v : ℚ) / (Module.finrank K₀ D : ℚ) := rfl

/-- On a zero-dimensional module, `ffSlope` equals $0$. -/
theorem ffSlope_of_finrank_eq_zero (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) (h0 : Module.finrank K₀ D = 0) : M.ffSlope v = 0 := by
  simp [ffSlope_def, h0]

/-- On a zero-dimensional module, `ffDeg` equals $0$. -/
theorem ffDeg_of_finrank_eq_zero (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) (h0 : Module.finrank K₀ D = 0) : M.ffDeg v = 0 := by
  have := Module.finrank_zero_iff.mp h0
  have : Subsingleton (K ⊗[K₀] D) := by
    rw [← Module.finrank_zero_iff (R := K), Module.finrank_baseChange, h0]
  have hfil : M.filtration = Submodule.stepZFiltration K (K ⊗[K₀] D) 0 := by
    funext i; ext x; rw [Subsingleton.elim x 0]; simp [Submodule.stepZFiltration_apply]
  rw [ffDeg_def, hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_stepZFiltration, zero_mul,
    newtonEndpoint_def, LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
    ← Matrix.det_reindex_self (finCongr h0), Matrix.det_isEmpty, v.intVal_one, sub_zero]

/-- The trivial subobject $\bot \le D$ has `ffDeg = 0`. -/
@[simp] theorem ffDeg_subobject_bot (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) : (M.subobject ⊥ M.isPhiNStable_bot).ffDeg v = 0 :=
  (M.subobject ⊥ M.isPhiNStable_bot).ffDeg_of_finrank_eq_zero v Module.finrank_zero_of_subsingleton

/-- Multiplying `ffSlope` by `finrank` recovers `ffDeg`. -/
theorem ffSlope_mul_finrank (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.ffSlope v * (Module.finrank K₀ D : ℚ) = (M.ffDeg v : ℚ) := by
  by_cases h0 : Module.finrank K₀ D = 0
  · rw [M.ffSlope_of_finrank_eq_zero v h0, zero_mul, M.ffDeg_of_finrank_eq_zero v h0, Int.cast_zero]
  · rw [ffSlope_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]

/-- Guarded nonnegativity equivalence for `ffSlope` when $\dim_{K_0} D > 0$. -/
theorem ffSlope_nonneg_iff (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ))
    (hdim : 0 < Module.finrank K₀ D) : 0 ≤ M.ffSlope v ↔ 0 ≤ M.ffDeg v := by
  rw [ffSlope_def, le_div_iff₀ (Nat.cast_pos.mpr hdim), zero_mul]
  exact Int.cast_nonneg_iff (R := ℚ)

/-- `M.dual.ffDeg v = -M.ffDeg v`. -/
theorem ffDeg_dual (M : FilteredPhiNModule p K₀ σ K D) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) : M.dual.ffDeg v = -M.ffDeg v := by
  rw [ffDeg_def, ffDeg_def, M.hodgeEndpoint_dual, M.newtonEndpoint_dual hv]; ring

private lemma ffDeg_eq_of_equiv {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    (e : D₁ ≃ₗ[K₀] D₂) (hφ : ∀ x, M₂.frobenius (e x) = e (M₁.frobenius x))
    (hfil : Submodule.pullbackZFiltration (e.baseChange K₀ K D₁ D₂).toLinearMap M₂.filtration =
      M₁.filtration) : M₂.ffDeg v = M₁.ffDeg v := by
  have hN : M₂.newtonEndpoint v = M₁.newtonEndpoint v := by
    let b₁ := Module.finBasis K₀ D₁
    rw [newtonEndpoint_def, newtonEndpoint_def, M₁.frobenius.newtonEndpoint_eq_basis hv b₁,
      M₂.frobenius.newtonEndpoint_eq_basis hv (b₁.map e), Module.Basis.newtonEndpoint_def,
      Module.Basis.newtonEndpoint_def]
    congr 2; ext i j; simp only [Module.Basis.semilinearToMatrix_apply, Module.Basis.map_apply,
      LinearEquiv.coe_coe, hφ, Module.Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]
  rw [ffDeg_def, ffDeg_def, hodgeEndpoint_def, hodgeEndpoint_def, ← hfil,
    Submodule.hodgeEndpoint_pullback_linearEquiv, hN]

/-- `(M.subobject ⊤ _).ffDeg v = M.ffDeg v`. -/
theorem ffDeg_subobject_top (M : FilteredPhiNModule p K₀ σ K D) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) :
    (M.subobject ⊤ M.isPhiNStable_top).ffDeg v = M.ffDeg v :=
  (ffDeg_eq_of_equiv hv (Submodule.topEquiv : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D)
    (fun _ ↦ rfl) rfl).symm

/-- **Quotient filtered $(\varphi, N)$-module** $M / D'$ for a stable subspace $D' \le D$. -/
noncomputable def quotient (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') : FilteredPhiNModule p K₀ σ K (D ⧸ D') where
  frobenius :=
    let f := Submodule.liftQ D' (D'.mkQ.comp M.frobenius.toLinearMap) fun x hx ↦
      (Submodule.Quotient.mk_eq_zero D').mpr ((isPhiNStable_iff.mp hD').1 x hx)
    let g := Submodule.liftQ D' (D'.mkQ.comp M.frobenius.symm.toLinearMap) fun x hx ↦ by
      obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp ((M.map_frobenius_eq_self hD').symm ▸ hx)
      exact (Submodule.Quotient.mk_eq_zero D').mpr
        ((M.frobenius.symm_apply_apply w ▸ congrArg M.frobenius.symm hweq) ▸ hw)
    { toFun := f, invFun := g, map_add' := f.map_add, map_smul' := f.map_smulₛₗ
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D' q
        exact congrArg Submodule.Quotient.mk (M.frobenius.symm_apply_apply x)
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D' q
        exact congrArg Submodule.Quotient.mk (M.frobenius.apply_symm_apply x) }
  monodromy := D'.mapQ D' M.monodromy (isPhiNStable_iff.mp hD').2
  filtration := Submodule.pushforwardZFiltration (D'.mkQ.baseChange K) M.filtration
  monodromy_nilpotent := by
    obtain ⟨m, hm⟩ := M.monodromy_nilpotent; refine ⟨m, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D' q
    have hpow : ∀ k : ℕ, ((D'.mapQ D' M.monodromy (isPhiNStable_iff.mp hD').2) ^ k)
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((M.monodromy ^ k) x) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]; change Submodule.Quotient.mk (M.monodromy _) = _
        rw [← mul_apply_eq_comp, ← pow_succ']
    rw [hpow m, hm, LinearMap.zero_apply, Submodule.Quotient.mk_zero, LinearMap.zero_apply]
  monodromy_frobenius q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D' q
    change Submodule.Quotient.mk (M.monodromy (M.frobenius x)) =
      (p : K₀) • Submodule.Quotient.mk (M.frobenius (M.monodromy x))
    rw [M.monodromy_frobenius x, ← Submodule.Quotient.mk_smul]
  filtration_exhaustiveSeparatedDecreasing := by
    obtain ⟨N, _, htop, hbot⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_stabilization
    have hr : LinearMap.range (D'.mkQ.baseChange K) = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.lTensor_surjective K D'.mkQ_surjective)
    refine ⟨fun _ _ hij ↦ Submodule.map_mono
        (M.filtration_exhaustiveSeparatedDecreasing.antitone hij),
      eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem (-N) ?_, eq_bot_iff.mpr fun _ hz ↦ ?_⟩
    · rw [Submodule.pushforwardZFiltration_apply, htop (-N) le_rfl, Submodule.map_top, hr]; trivial
    · have h : Submodule.pushforwardZFiltration (D'.mkQ.baseChange K) M.filtration (N + 1) = ⊥ := by
        rw [Submodule.pushforwardZFiltration_apply, hbot (N + 1) le_rfl, Submodule.map_bot]
      exact h ▸ (Submodule.mem_iInf _).mp hz (N + 1)

/-- Action of `(M.quotient D' hD').frobenius` on quotient classes. -/
@[simp, grind =] theorem quotient_frobenius_mk (M : FilteredPhiNModule p K₀ σ K D)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') (x : D) :
    (M.quotient D' hD').frobenius (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.frobenius x) := rfl

/-- Action of `(M.quotient D' hD').monodromy` on quotient classes. -/
@[simp, grind =] theorem quotient_monodromy_mk (M : FilteredPhiNModule p K₀ σ K D)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') (x : D) :
    (M.quotient D' hD').monodromy (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.monodromy x) := rfl

/-- The Hodge filtration on `M.quotient D' hD'`. -/
@[simp] theorem quotient_filtration (M : FilteredPhiNModule p K₀ σ K D) (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D') : (M.quotient D' hD').filtration =
      Submodule.pushforwardZFiltration (D'.mkQ.baseChange K) M.filtration := rfl

private lemma injective_baseChange_k {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module K₀ E₁] [AddCommGroup E₂] [Module K₀ E₂]
    {f : E₁ →ₗ[K₀] E₂} (hf : Function.Injective f) : Function.Injective (f.baseChange K) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hcomp : (r.baseChange K).comp (f.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

/-- Additivity of `ffDeg` on a strict short exact sequence $0 \to M_1 \to M \to M_2 \to 0$. -/
theorem ffDeg_eq_add_of_strict_exact {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M : FilteredPhiNModule p K₀ σ K D}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hιφ : ∀ x, M.frobenius (ι x) = ι (M₁.frobenius x))
    (hπφ : ∀ x, π (M.frobenius x) = M₂.frobenius (π x))
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i) :
    M.ffDeg v = M₁.ffDeg v + M₂.ffDeg v := by
  have hN := LinearEquiv.newtonEndpoint_eq_add_of_exact hv hι hπ hex hιφ hπφ
  have hH := Submodule.hodgeEndpoint_eq_add_of_strict_exact (K := K) (injective_baseChange_k hι)
    (LinearMap.lTensor_surjective K hπ) (fun z ↦ lTensor_exact K hex hπ z)
    M₁.filtration_exhaustiveSeparatedDecreasing M.filtration_exhaustiveSeparatedDecreasing
    M₂.filtration_exhaustiveSeparatedDecreasing hfil_comap hfil_map
  rw [ffDeg_def, ffDeg_def, ffDeg_def, newtonEndpoint_def, newtonEndpoint_def, newtonEndpoint_def,
    hodgeEndpoint_def, hodgeEndpoint_def, hodgeEndpoint_def, hN, hH]; ring

/-- Additivity of `ffDeg` across a stable subobject and its canonical quotient. -/
theorem ffDeg_subobject_add_quotient (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    (M.subobject D' hD').ffDeg v + (M.quotient D' hD').ffDeg v = M.ffDeg v :=
  (ffDeg_eq_add_of_strict_exact hv D'.injective_subtype D'.mkQ_surjective
    (fun x ↦ by simp [Submodule.Quotient.mk_eq_zero]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

/-- **Acyclicity**: $\deg_{\mathrm{FF}}(D') \le \deg_{\mathrm{FF}}(M)$ for all stable $D' \le D$. -/
def IsAcyclic (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) : Prop :=
  ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'), (M.subobject D' hD').ffDeg v ≤ M.ffDeg v

/-- Unfolded definition of `FilteredPhiNModule.IsAcyclic`. -/
theorem isAcyclic_def (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.IsAcyclic v = (∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      (M.subobject D' hD').ffDeg v ≤ M.ffDeg v) := rfl

/-- Equivalence characterization of `FilteredPhiNModule.IsAcyclic`. -/
@[simp, grind =] theorem isAcyclic_iff {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} : M.IsAcyclic v ↔
      ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
        (M.subobject D' hD').ffDeg v ≤ M.ffDeg v := Iff.rfl

/-- An acyclic module has $\deg_{\mathrm{FF}}(M) \ge 0$. -/
theorem IsAcyclic.ffDeg_nonneg {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hA : M.IsAcyclic v) : 0 ≤ M.ffDeg v := by
  have h := hA ⊥ M.isPhiNStable_bot; rwa [M.ffDeg_subobject_bot v] at h

/-- An acyclic module has $\mu_{\mathrm{FF}}(M) \ge 0$. -/
theorem IsAcyclic.ffSlope_nonneg {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hA : M.IsAcyclic v) : 0 ≤ M.ffSlope v := by
  by_cases hdim : 0 < Module.finrank K₀ D
  · exact (M.ffSlope_nonneg_iff v hdim).mpr hA.ffDeg_nonneg
  · rw [M.ffSlope_of_finrank_eq_zero v (by omega)]

/-- A module is weakly admissible iff it is acyclic and `ffDeg = 0`. -/
theorem isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero
    (M : FilteredPhiNModule p K₀ σ K D) (v : AddValuation K₀ (WithTop ℤ)) :
    M.IsWeaklyAdmissible v ↔ M.IsAcyclic v ∧ M.ffDeg v = 0 := by
  rw [isWeaklyAdmissible_iff, isAcyclic_iff]
  refine ⟨fun ⟨hEq, hle⟩ ↦ ⟨fun D' hD' ↦ ?_, by rw [ffDeg_def, hEq, sub_self]⟩,
    fun ⟨hle, h0⟩ ↦ ⟨by rw [ffDeg_def] at h0; omega, fun D' hD' ↦ ?_⟩⟩
  · rw [ffDeg_def, ffDeg_def, hEq, sub_self]; have := hle D' hD'; omega
  · have h := hle D' hD'; rw [h0, ffDeg_def] at h; omega

/-- Every weakly admissible module is acyclic. -/
theorem IsWeaklyAdmissible.isAcyclic {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hWA : M.IsWeaklyAdmissible v) : M.IsAcyclic v :=
  ((isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero M v).mp hWA).1

/-- Every weakly admissible module has Fargues–Fontaine slope $0$. -/
theorem IsWeaklyAdmissible.ffSlope_eq_zero {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hWA : M.IsWeaklyAdmissible v) : M.ffSlope v = 0 := by
  rw [ffSlope_def, ffDeg_def, hWA.1, sub_self, Int.cast_zero, zero_div]

/-- Quotient characterization: $M$ is acyclic iff every quotient $M / D'$ has `ffDeg ≥ 0`. -/
theorem isAcyclic_iff_forall_quotient_ffDeg_nonneg (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.IsAcyclic v ↔
      ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'), 0 ≤ (M.quotient D' hD').ffDeg v := by
  refine ⟨fun hA D' hD' ↦ ?_, fun hq D' hD' ↦ ?_⟩ <;>
    have hsum := M.ffDeg_subobject_add_quotient hv D' hD'
  · have := hA D' hD'; omega
  · have := hq D' hD'; omega

/-- Every strict quotient $M_2$ of an acyclic module $M$ is acyclic. -/
theorem IsAcyclic.of_strict_surjective {D₂ : Type*}
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    {M : FilteredPhiNModule p K₀ σ K D} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {π : D →ₗ[K₀] D₂} (hπ : Function.Surjective π)
    (hπφ : ∀ x, π (M.frobenius x) = M₂.frobenius (π x))
    (hπN : ∀ x, π (M.monodromy x) = M₂.monodromy (π x))
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i)
    (hA : M.IsAcyclic v) : M₂.IsAcyclic v := by
  rw [isAcyclic_iff_forall_quotient_ffDeg_nonneg M₂ hv]; intro D'₂ hD'₂
  let π₂ : D →ₗ[K₀] (D₂ ⧸ D'₂) := D'₂.mkQ.comp π; let D' := LinearMap.ker π₂
  have hD' : M.IsPhiNStable D' :=
    ⟨fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; change Submodule.Quotient.mk (π (M.frobenius x)) = 0
      rw [hπφ x, Submodule.Quotient.mk_eq_zero]
      exact hD'₂.1 (π x) ((Submodule.Quotient.mk_eq_zero D'₂).mp hx),
     fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; change Submodule.Quotient.mk (π (M.monodromy x)) = 0
      rw [hπN x, Submodule.Quotient.mk_eq_zero]
      exact hD'₂.2 (π x) ((Submodule.Quotient.mk_eq_zero D'₂).mp hx)⟩
  let e : (D ⧸ D') ≃ₗ[K₀] (D₂ ⧸ D'₂) := π₂.quotKerEquivOfSurjective (D'₂.mkQ_surjective.comp hπ)
  have hcomm : (e.baseChange K₀ K (D ⧸ D') (D₂ ⧸ D'₂)).toLinearMap ∘ₗ D'.mkQ.baseChange K =
      D'₂.mkQ.baseChange K ∘ₗ π.baseChange K := by
    rw [show (e.baseChange K₀ K (D ⧸ D') (D₂ ⧸ D'₂)).toLinearMap = e.toLinearMap.baseChange K
      from rfl, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl
  have hfil : Submodule.pullbackZFiltration (e.baseChange K₀ K (D ⧸ D') (D₂ ⧸ D'₂)).toLinearMap
      (M₂.quotient D'₂ hD'₂).filtration = (M.quotient D' hD').filtration := by
    funext i; rw [Submodule.pullbackZFiltration_apply, quotient_filtration, quotient_filtration,
      Submodule.pushforwardZFiltration_apply, Submodule.pushforwardZFiltration_apply, ← hfil_map i,
      ← Submodule.map_comp, ← hcomm, Submodule.map_comp,
      Submodule.comap_map_eq_of_injective (e.baseChange K₀ K (D ⧸ D') (D₂ ⧸ D'₂)).injective]
  have hdeg := ffDeg_eq_of_equiv hv e (fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D' q
    change (M₂.quotient D'₂ hD'₂).frobenius (Submodule.Quotient.mk (π x)) =
      Submodule.Quotient.mk (π (M.frobenius x)); rw [quotient_frobenius_mk, hπφ x]) hfil
  have hq := (isAcyclic_iff_forall_quotient_ffDeg_nonneg M hv).mp hA D' hD'; omega

private lemma ffDeg_dual_subobject_annihilator (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (U : Submodule K₀ D) (hU : M.IsPhiNStable U) :
    (M.dual.subobject U.dualAnnihilator hU.dualAnnihilator).ffDeg v =
      (M.subobject U hU).ffDeg v - M.ffDeg v := by
  let Q := M.quotient U hU
  let qDual : Module.Dual K₀ (D ⧸ U) ≃ₗ[K₀] U.dualAnnihilator :=
    Submodule.dualQuotEquivDualAnnihilator U
  have hcomm : (TensorProduct.isBaseChange K₀ D K).toDualBaseChange.toLinearMap ∘ₗ
      U.dualAnnihilator.subtype.baseChange K ∘ₗ
      (qDual.baseChange K₀ K (Module.Dual K₀ (D ⧸ U)) U.dualAnnihilator).toLinearMap =
      (U.mkQ.baseChange K).dualMap ∘ₗ
        (TensorProduct.isBaseChange K₀ (D ⧸ U) K).toDualBaseChange.toLinearMap := by
    apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
    | tmul c f =>
      apply LinearMap.ext; intro w; induction w using TensorProduct.inductionOn with
      | tmul a d =>
        rw [show a ⊗ₜ[K₀] d = a • ((1 : K) ⊗ₜ[K₀] d) from by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]; congr 1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
          Submodule.coe_subtype, LinearMap.dualMap_apply, LinearMap.baseChange_tmul]
        rw [show (1 : K) ⊗ₜ[K₀] d = TensorProduct.mk K₀ K D 1 d from rfl,
          show (1 : K) ⊗ₜ[K₀] U.mkQ d = TensorProduct.mk K₀ K (D ⧸ U) 1 (U.mkQ d) from rfl,
          IsBaseChange.toDualBaseChange_tmul, IsBaseChange.toDualBaseChange_tmul]; rfl
      | add _ _ hu hv => simp only [map_add, hu, hv]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have hfil_eq : Submodule.pullbackZFiltration
      (qDual.baseChange K₀ K (Module.Dual K₀ (D ⧸ U)) U.dualAnnihilator).toLinearMap
      (M.dual.subobject U.dualAnnihilator hU.dualAnnihilator).filtration = Q.dual.filtration := by
    funext i; ext z; have hz := LinearMap.congr_fun hcomm z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hz
    simp only [Submodule.pullbackZFiltration_apply, subobject_filtration, dual_filtration,
      Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.orthZFiltration_apply,
      Submodule.mem_dualAnnihilator]
    rw [hz]; dsimp only [Q]; rw [quotient_filtration, Submodule.pushforwardZFiltration_apply]
    exact ⟨fun h y ⟨w, hw, heq⟩ ↦ heq ▸ by simpa [LinearMap.dualMap_apply] using h w hw,
      fun h w hw ↦ by simpa [LinearMap.dualMap_apply] using h _ ⟨w, hw, rfl⟩⟩
  have hφ : ∀ f : Module.Dual K₀ (D ⧸ U),
      (M.dual.subobject U.dualAnnihilator hU.dualAnnihilator).frobenius (qDual f) =
        qDual (Q.dual.frobenius f) := fun f ↦ Subtype.ext (LinearMap.ext fun u ↦ by
    have hsymm : Q.frobenius.symm (U.mkQ u) = U.mkQ (M.frobenius.symm u) :=
      Q.frobenius.symm_apply_eq.mpr (by dsimp only [Q]; rw [U.mkQ_apply, U.mkQ_apply,
        quotient_frobenius_mk, M.frobenius.apply_symm_apply])
    rw [subobject_frobenius, coe_restrictFrobenius, dual_frobenius, dualFrobenius_apply]
    change σ (f (U.mkQ (M.frobenius.symm u))) = (Q.dual.frobenius f) (U.mkQ u)
    rw [dual_frobenius, dualFrobenius_apply, hsymm])
  have hff := ffDeg_eq_of_equiv hv qDual hφ hfil_eq
  dsimp only [Q] at hff; rw [hff, (M.quotient U hU).ffDeg_dual hv]
  have hsum := M.ffDeg_subobject_add_quotient hv U hU; omega

/-- Under a $\sigma$-invariant valuation $v$, `M.dual` is weakly admissible iff `M` is. -/
theorem isWeaklyAdmissible_dual_iff (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.dual.IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v := by
  have hsub_eq : ∀ {A B : Submodule K₀ (Module.Dual K₀ D)}
      (hA : M.dual.IsPhiNStable A) (hB : M.dual.IsPhiNStable B), A = B →
      (M.dual.subobject A hA).ffDeg v = (M.dual.subobject B hB).ffDeg v := by
    rintro A B hA hB rfl; rfl
  refine ⟨fun hD ↦ ?_, fun hM ↦ ?_⟩ <;>
    rw [isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero] at *
  · refine ⟨fun U hU ↦ ?_, by have := hD.2; rw [M.ffDeg_dual hv] at this; omega⟩
    have hsub := M.ffDeg_dual_subobject_annihilator hv U hU
    have hle := hD.1 U.dualAnnihilator hU.dualAnnihilator; rw [hD.2, hsub] at hle; omega
  · refine ⟨fun W hW ↦ ?_, by rw [M.ffDeg_dual hv, hM.2, neg_zero]⟩
    let U := W.dualCoannihilator; have hU := hW.dualCoannihilator
    have hsub := M.ffDeg_dual_subobject_annihilator hv U hU; have hle := hM.1 U hU
    have hsub' := hsub_eq hW hU.dualAnnihilator Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    rw [M.ffDeg_dual hv, hM.2, neg_zero, hsub', hsub, hM.2]; omega
end DegreeSlopeAcyclic

/-! ### 4. Filtration shrinkage and reduction to weak admissibility -/

section FiltrationShrinkageBase
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]

private lemma isPhiNStable_inf {M : FilteredPhiNModule p K₀ σ K D} {D₁ D₂ : Submodule K₀ D}
    (hD₁ : M.IsPhiNStable D₁) (hD₂ : M.IsPhiNStable D₂) : M.IsPhiNStable (D₁ ⊓ D₂) :=
  ⟨fun x hx ↦ ⟨hD₁.1 x hx.1, hD₂.1 x hx.2⟩, fun x hx ↦ ⟨hD₁.2 x hx.1, hD₂.2 x hx.2⟩⟩

private lemma isPhiNStable_sup {M : FilteredPhiNModule p K₀ σ K D} {D₁ D₂ : Submodule K₀ D}
    (hD₁ : M.IsPhiNStable D₁) (hD₂ : M.IsPhiNStable D₂) : M.IsPhiNStable (D₁ ⊔ D₂) :=
  ⟨fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hD₁.1 a ha))
      (Submodule.mem_sup_right (hD₂.1 b hb)),
   fun _ hx ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx; rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hD₁.2 a ha))
      (Submodule.mem_sup_right (hD₂.2 b hb))⟩
end FiltrationShrinkageBase

section FiltrationShrinkage
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
  {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]
  [FiniteDimensional K₀ D]

private lemma ffDeg_inf_add_sup_ge (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (D₁ D₂ : Submodule K₀ D) (hD₁ : M.IsPhiNStable D₁) (hD₂ : M.IsPhiNStable D₂) :
    (M.subobject D₁ hD₁).ffDeg v + (M.subobject D₂ hD₂).ffDeg v ≤
      (M.subobject (D₁ ⊓ D₂) (isPhiNStable_inf hD₁ hD₂)).ffDeg v +
      (M.subobject (D₁ ⊔ D₂) (isPhiNStable_sup hD₁ hD₂)).ffDeg v := by
  let Msup := M.subobject (D₁ ⊔ D₂) (isPhiNStable_sup hD₁ hD₂)
  let M₁ := M.subobject D₁ hD₁; let Minf := M.subobject (D₁ ⊓ D₂) (isPhiNStable_inf hD₁ hD₂)
  let U : Submodule K₀ ↥(D₁ ⊔ D₂) := D₂.comap (D₁ ⊔ D₂).subtype
  have hU : Msup.IsPhiNStable U := ⟨fun x hx ↦ hD₂.1 x.1 hx, fun x hx ↦ hD₂.2 x.1 hx⟩
  let Q := Msup.quotient U hU
  let e₂ : D₂ ≃ₗ[K₀] U :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Submodule.mem_sup_right hx⟩, hx⟩
      invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he₂_sub : (Msup.subobject U hU).ffDeg v = (M.subobject D₂ hD₂).ffDeg v :=
    ffDeg_eq_of_equiv hv e₂ (fun _ ↦ rfl) (by
      funext i; ext z
      have hz := LinearMap.congr_fun (show (D₁ ⊔ D₂).subtype.baseChange K ∘ₗ U.subtype.baseChange K
          ∘ₗ e₂.toLinearMap.baseChange K = D₂.subtype.baseChange K from by
        rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; rfl) z
      simp only [LinearMap.comp_apply] at hz; simp only [Msup, Submodule.pullbackZFiltration_apply,
        subobject_filtration, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]; exact hz ▸ Iff.rfl)
  have hsum_sup := Msup.ffDeg_subobject_add_quotient hv U hU; rw [he₂_sub] at hsum_sup
  let ι : ↥(D₁ ⊓ D₂) →ₗ[K₀] D₁ := Submodule.inclusion inf_le_left
  let π : D₁ →ₗ[K₀] (↥(D₁ ⊔ D₂) ⧸ U) := U.mkQ.comp (Submodule.inclusion le_sup_left)
  have hι : Function.Injective ι := Submodule.inclusion_injective inf_le_left
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨⟨_, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective U q
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨⟨a, ha⟩, (Submodule.Quotient.eq U).mpr
      (by change a - (a + b) ∈ D₂; simpa [sub_add_eq_sub_sub] using neg_mem hb)⟩
  have hex : Function.Exact ι π := fun ⟨x, hx₁⟩ ↦ by
    simp only [π, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Set.mem_range]
    exact ⟨fun hx₂ ↦ ⟨⟨x, hx₁, hx₂⟩, rfl⟩, fun ⟨⟨y, _, hy₂⟩, heq⟩ ↦ by
      have hxy : y = x := congrArg (fun p : D₁ ↦ (p : D)) heq; change x ∈ D₂; exact hxy ▸ hy₂⟩
  have hN₁ := LinearEquiv.newtonEndpoint_eq_add_of_exact hv hι hπ hex (φ₁ := Minf.frobenius)
    (φ := M₁.frobenius) (φ₂ := Q.frobenius) (fun _ ↦ rfl) fun x ↦ by
      change Submodule.Quotient.mk (⟨M.frobenius x.1, (le_sup_left : D₁ ≤ D₁ ⊔ D₂)
        (hD₁.1 x.1 x.2)⟩ : ↥(D₁ ⊔ D₂)) = Q.frobenius (Submodule.Quotient.mk ⟨x.1, _⟩)
      dsimp only [Q]; rw [quotient_frobenius_mk]; rfl
  have hH₁ := Submodule.hodgeEndpoint_le_add_of_exact (K := K) (injective_baseChange_k hι)
    (LinearMap.lTensor_surjective K hπ) (fun z ↦ lTensor_exact K hex hπ z)
    Minf.filtration_exhaustiveSeparatedDecreasing M₁.filtration_exhaustiveSeparatedDecreasing
    Q.filtration_exhaustiveSeparatedDecreasing (fun i ↦ by
      ext z; have hcomp : D₁.subtype.baseChange K ∘ₗ ι.baseChange K =
          (D₁ ⊓ D₂).subtype.baseChange K := by rw [← LinearMap.baseChange_comp]; rfl
      simp only [M₁, Minf, Submodule.mem_comap, subobject_filtration,
        Submodule.pullbackZFiltration_apply, ← LinearMap.comp_apply, LinearMap.congr_fun hcomp z])
    (by rintro i _ ⟨w, hw, rfl⟩
        have hcomp : (D₁ ⊔ D₂).subtype.baseChange K ∘ₗ
            (Submodule.inclusion (le_sup_left : D₁ ≤ D₁ ⊔ D₂)).baseChange K =
            D₁.subtype.baseChange K := by rw [← LinearMap.baseChange_comp]; rfl
        have hmem : (Submodule.inclusion (le_sup_left : D₁ ≤ D₁ ⊔ D₂)).baseChange K w ∈
            Msup.filtration i := by
          simp only [M₁, Msup, subobject_filtration, Submodule.pullbackZFiltration_apply,
            Submodule.mem_comap] at hw ⊢
          simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hcomp w).symm ▸ hw
        change (U.mkQ.comp (Submodule.inclusion le_sup_left)).baseChange K w ∈ Q.filtration i
        dsimp only [Q]; rw [LinearMap.baseChange_comp, LinearMap.comp_apply, quotient_filtration,
          Submodule.pushforwardZFiltration_apply]; exact Submodule.mem_map_of_mem hmem)
  simp only [ffDeg_def, newtonEndpoint_def, hodgeEndpoint_def] at hsum_sup ⊢
  dsimp only [Q, Msup, M₁, Minf] at hsum_sup hH₁ hN₁; omega

private lemma exists_min_phiNStable_ffDeg_eq (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) (hA : M.IsAcyclic v) :
    ∃ (Dmin : Submodule K₀ D) (hDmin : M.IsPhiNStable Dmin),
      (M.subobject Dmin hDmin).ffDeg v = M.ffDeg v ∧
        ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
          (M.subobject D' hD').ffDeg v = M.ffDeg v → Dmin ≤ D' := by
  obtain ⟨Dmin, hDmin, hff_min, hrank_min⟩ := Nat.sInf_mem (s := {n | ∃ (D' : Submodule K₀ D)
    (hD' : M.IsPhiNStable D'), (M.subobject D' hD').ffDeg v = M.ffDeg v ∧
    Module.finrank K₀ D' = n}) ⟨_, ⊤, M.isPhiNStable_top, M.ffDeg_subobject_top hv, rfl⟩
  refine ⟨Dmin, hDmin, hff_min, fun D' hD' hff' ↦ ?_⟩
  have := M.ffDeg_inf_add_sup_ge hv Dmin D' hDmin hD'
  have := hA (Dmin ⊓ D') (isPhiNStable_inf hDmin hD')
  have := hA (Dmin ⊔ D') (isPhiNStable_sup hDmin hD')
  have hrank_le : Module.finrank K₀ Dmin ≤ Module.finrank K₀ (Dmin ⊓ D' : Submodule K₀ D) :=
    hrank_min ▸ Nat.sInf_le ⟨Dmin ⊓ D', isPhiNStable_inf hDmin hD', by omega, rfl⟩
  exact Submodule.eq_of_le_of_finrank_le inf_le_left hrank_le ▸ inf_le_right

private lemma shrinkZFiltration_subobject_ffDeg (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} {i₀ : ℤ} {H : Submodule K (K ⊗[K₀] D)}
    (hlo : M.filtration (i₀ + 1) ≤ H) (hhi : H ≤ M.filtration i₀)
    (hcodim : Module.finrank K H + 1 = Module.finrank K (M.filtration i₀))
    (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D') :
    let Fil₁ := Submodule.shrinkZFiltration M.filtration i₀ H
    let M₁ : FilteredPhiNModule p K₀ σ K D :=
      { M with filtration := Fil₁
               filtration_exhaustiveSeparatedDecreasing :=
                 M.filtration_exhaustiveSeparatedDecreasing.shrinkZFiltration hlo hhi }
    (M₁.subobject D' hD').ffDeg v ≤ (M.subobject D' hD').ffDeg v ∧
      (¬ LinearMap.range (D'.subtype.baseChange K) ⊓ M.filtration i₀ ≤ H →
        (M₁.subobject D' hD').ffDeg v = (M.subobject D' hD').ffDeg v - 1) := by
  intro Fil₁ M₁; have hD'₁ : M₁.IsPhiNStable D' := hD'
  have hH_le := Submodule.hodgeEndpoint_mono_of_le
    (M₁.subobject D' hD'₁).filtration_exhaustiveSeparatedDecreasing
    (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing
    fun i ↦ Submodule.comap_mono (Submodule.shrinkZFiltration_le hhi i)
  have hfrob : (M₁.subobject D' hD'₁).frobenius = (M.subobject D' hD').frobenius := rfl
  refine ⟨by rw [ffDeg_def, ffDeg_def, hodgeEndpoint_def, hodgeEndpoint_def, newtonEndpoint_def,
      newtonEndpoint_def, hfrob]; omega, fun hnot ↦ ?_⟩
  let j := D'.subtype.baseChange K; let A := H.comap j; let B := (M.filtration i₀).comap j
  have hAB : A ≤ B := Submodule.comap_mono hhi
  have hrank_le := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB fun heq ↦
    hnot fun z ⟨⟨u, hu⟩, hz⟩ ↦ by rw [← hu] at hz; exact hu ▸ (heq.symm ▸ hz : u ∈ A))
  let H₀ : Submodule K (M.filtration i₀) := H.comap (M.filtration i₀).subtype
  have hQ_rank : Module.finrank K ((M.filtration i₀) ⧸ H₀) = 1 := by
    have := Submodule.finrank_quotient_add_finrank H₀
    have hm := Submodule.finrank_map_subtype_eq (M.filtration i₀) H₀
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hhi] at hm; omega
  let f : B →ₗ[K] ((M.filtration i₀) ⧸ H₀) :=
    H₀.mkQ.comp ((j.comp B.subtype).codRestrict (M.filtration i₀) fun ⟨_, hu⟩ ↦ hu)
  have hker_rank : Module.finrank K (LinearMap.ker f) = Module.finrank K A := by
    have hker : LinearMap.ker f = A.comap B.subtype := by
      ext ⟨u, hu⟩; simp [f, H₀, A, Submodule.Quotient.mk_eq_zero]
    have hm := Submodule.finrank_map_subtype_eq B (A.comap B.subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hAB] at hm; rw [hker]; exact hm.symm
  have := f.finrank_range_add_finrank_ker
  have := hQ_rank ▸ Submodule.finrank_le (LinearMap.range f)
  have hcodim_B : Module.finrank K A + 1 = Module.finrank K B := by omega
  have hsub_eq : (M₁.subobject D' hD'₁).filtration =
      Submodule.shrinkZFiltration (M.subobject D' hD').filtration i₀ A := by
    funext i; rw [subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.shrinkZFiltration_apply, subobject_filtration, Submodule.pullbackZFiltration_apply]
    change (Fil₁ i).comap j = _; dsimp only [Fil₁]; rw [Submodule.shrinkZFiltration_apply]
    split_ifs <;> rfl
  have hH_drop : (M₁.subobject D' hD'₁).hodgeEndpoint = (M.subobject D' hD').hodgeEndpoint - 1 := by
    rw [hodgeEndpoint_def, hsub_eq, Submodule.hodgeEndpoint_shrinkZFiltration
      (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing
      (Submodule.comap_mono hlo) hAB hcodim_B, hodgeEndpoint_def]
  rw [ffDeg_def, ffDeg_def, hH_drop, newtonEndpoint_def, newtonEndpoint_def, hfrob]; omega

private lemma shrinkZFiltration_step_at_jump (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hA : M.IsAcyclic v)
    {Dmin : Submodule K₀ D} (hDmin : M.IsPhiNStable Dmin)
    (hmin : ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      (M.subobject D' hD').ffDeg v = M.ffDeg v → Dmin ≤ D')
    {i₀ : ℤ} (hi₀_mem : (M.subobject Dmin hDmin).filtration i₀ ≠ ⊥)
    (hi₀_succ : (M.subobject Dmin hDmin).filtration (i₀ + 1) = ⊥) :
    ∃ (H : Submodule K (K ⊗[K₀] D)) (hlo : M.filtration (i₀ + 1) ≤ H) (hhi : H ≤ M.filtration i₀),
      Module.finrank K H + 1 = Module.finrank K (M.filtration i₀) ∧
      let M₁ : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := Submodule.shrinkZFiltration M.filtration i₀ H
                 filtration_exhaustiveSeparatedDecreasing :=
                   M.filtration_exhaustiveSeparatedDecreasing.shrinkZFiltration hlo hhi }
      M₁.IsAcyclic v ∧ M₁.ffDeg v = M.ffDeg v - 1 := by
  let W : Submodule K (K ⊗[K₀] D) := LinearMap.range (Dmin.subtype.baseChange K)
  obtain ⟨H, hlo, hhi, hcodim, hnotH⟩ := Submodule.exists_codimOne_between_not_le (W := W)
    (M.filtration_exhaustiveSeparatedDecreasing.antitone (by omega : i₀ ≤ i₀ + 1))
    fun hle ↦ hi₀_mem (le_bot_iff.mp (hi₀_succ ▸ fun z hz ↦ hle ⟨⟨z, rfl⟩, hz⟩))
  let M₁ : FilteredPhiNModule p K₀ σ K D :=
    { M with filtration := Submodule.shrinkZFiltration M.filtration i₀ H
             filtration_exhaustiveSeparatedDecreasing :=
               M.filtration_exhaustiveSeparatedDecreasing.shrinkZFiltration hlo hhi }
  have hM₁_ff : M₁.ffDeg v = M.ffDeg v - 1 := by
    rw [ffDeg_def, ffDeg_def, hodgeEndpoint_def, show M₁.filtration =
        Submodule.shrinkZFiltration M.filtration i₀ H from rfl,
      Submodule.hodgeEndpoint_shrinkZFiltration M.filtration_exhaustiveSeparatedDecreasing
        hlo hhi hcodim, ← hodgeEndpoint_def, newtonEndpoint_def, newtonEndpoint_def]
    change M.hodgeEndpoint - 1 - M.frobenius.newtonEndpoint v =
      M.hodgeEndpoint - M.frobenius.newtonEndpoint v - 1; omega
  refine ⟨H, hlo, hhi, hcodim, fun D' hD' ↦ ?_, hM₁_ff⟩
  have hstep := M.shrinkZFiltration_subobject_ffDeg (v := v) hlo hhi hcodim D' hD'; rw [hM₁_ff]
  by_cases heq : (M.subobject D' hD').ffDeg v = M.ffDeg v
  · have hW_le : W ≤ LinearMap.range (D'.subtype.baseChange K) := by
      rintro _ ⟨z, rfl⟩
      have hcomp : D'.subtype.baseChange K ∘ₗ (Submodule.inclusion (hmin D' hD' heq)).baseChange K =
          Dmin.subtype.baseChange K := by rw [← LinearMap.baseChange_comp]; rfl
      exact ⟨_, LinearMap.congr_fun hcomp z⟩
    rw [hstep.2 fun hle ↦ hnotH ((inf_le_inf_right _ hW_le).trans hle), heq]
  · have := hA D' hD'; exact hstep.1.trans (by omega)

/-- One-step acyclicity-preserving codimension-$1$ filtration shrinkage: if $M$ is acyclic with
$\deg_{\mathrm{FF}}(M) > 0$, some degree $i_0$ admits a codimension-$1$ subspace
$\mathrm{Fil}^{i_0 + 1} \le H \le \mathrm{Fil}^{i_0}$ whose shrunken filtration remains acyclic
and lowers $\deg_{\mathrm{FF}}$ by $1$. -/
theorem exists_shrinkZFiltration_isAcyclic_of_pos (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hA : M.IsAcyclic v) (hpos : 0 < M.ffDeg v) :
    ∃ (i₀ : ℤ) (H : Submodule K (K ⊗[K₀] D))
      (hlo : M.filtration (i₀ + 1) ≤ H) (hhi : H ≤ M.filtration i₀),
      Module.finrank K H + 1 = Module.finrank K (M.filtration i₀) ∧
      let M₁ : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := Submodule.shrinkZFiltration M.filtration i₀ H
                 filtration_exhaustiveSeparatedDecreasing :=
                   M.filtration_exhaustiveSeparatedDecreasing.shrinkZFiltration hlo hhi }
      M₁.IsAcyclic v ∧ M₁.ffDeg v = M.ffDeg v - 1 := by
  obtain ⟨Dmin, hDmin, hff_min, hmin⟩ := M.exists_min_phiNStable_ffDeg_eq hv hA
  have hDmin_pos : 0 < Module.finrank K₀ Dmin := Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
    subst hbot; rw [M.ffDeg_subobject_bot v] at hff_min; omega
  obtain ⟨N, _, htop, hbot⟩ :=
    (M.subobject Dmin hDmin).filtration_exhaustiveSeparatedDecreasing.exists_stabilization
  have htop_ne : (M.subobject Dmin hDmin).filtration (-N) ≠ ⊥ := fun htb ↦ by
    have h0 : Module.finrank K (K ⊗[K₀] Dmin) = 0 := by
      rw [← finrank_top K (K ⊗[K₀] Dmin), ← htop (-N) le_rfl, htb, finrank_bot]
    rw [Module.finrank_baseChange] at h0; omega
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Int.exists_greatest_of_bdd (P := fun i ↦ (M.subobject Dmin hDmin).filtration i ≠ ⊥)
      ⟨N, fun i hi ↦ by by_contra hlt; exact hi (hbot i (by omega))⟩ ⟨-N, htop_ne⟩
  exact ⟨i₀, M.shrinkZFiltration_step_at_jump hA hDmin hmin hi₀_mem
    (by by_contra hne; have := hi₀_max (i₀ + 1) hne; omega)⟩

/-- If $M$ admits a pointwise smaller exhaustive separated decreasing filtration making it weakly
admissible, then $M$ is acyclic. -/
theorem isAcyclic_of_le_isWeaklyAdmissible (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    {Fil₁ : ℤ → Submodule K (K ⊗[K₀] D)} (hFil₁ : Submodule.IsExhaustiveSeparatedDecreasing Fil₁)
    (hle : ∀ i : ℤ, Fil₁ i ≤ M.filtration i)
    (hWA : ({ M with filtration := Fil₁
                     filtration_exhaustiveSeparatedDecreasing := hFil₁ } :
        FilteredPhiNModule p K₀ σ K D).IsWeaklyAdmissible v) : M.IsAcyclic v := by
  let M₁ : FilteredPhiNModule p K₀ σ K D :=
    { M with filtration := Fil₁, filtration_exhaustiveSeparatedDecreasing := hFil₁ }
  rw [isAcyclic_iff_forall_quotient_ffDeg_nonneg M hv]; intro D' hD'
  have hD'₁ : M₁.IsPhiNStable D' := hD'
  have hq₁ := (isAcyclic_iff_forall_quotient_ffDeg_nonneg M₁ hv).mp hWA.isAcyclic D' hD'₁
  have hH_le : (M₁.quotient D' hD'₁).hodgeEndpoint ≤ (M.quotient D' hD').hodgeEndpoint := by
    rw [hodgeEndpoint_def, hodgeEndpoint_def]
    exact Submodule.hodgeEndpoint_mono_of_le
      (M₁.quotient D' hD'₁).filtration_exhaustiveSeparatedDecreasing
      (M.quotient D' hD').filtration_exhaustiveSeparatedDecreasing fun i ↦ by
        rw [quotient_filtration, quotient_filtration, Submodule.pushforwardZFiltration_apply,
          Submodule.pushforwardZFiltration_apply]; exact Submodule.map_mono (hle i)
  have hN_eq : (M₁.quotient D' hD'₁).newtonEndpoint v = (M.quotient D' hD').newtonEndpoint v := by
    rw [newtonEndpoint_def, newtonEndpoint_def]; rfl
  rw [ffDeg_def] at hq₁ ⊢; rw [hN_eq] at hq₁; omega

private lemma exists_le_isWeaklyAdmissible_of_step (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (P : (ℤ → Submodule K (K ⊗[K₀] D)) → Prop)
    (hstep : ∀ (F : ℤ → Submodule K (K ⊗[K₀] D)) (hF : Submodule.IsExhaustiveSeparatedDecreasing F),
      P F →
      let M' : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := F, filtration_exhaustiveSeparatedDecreasing := hF }
      M'.IsAcyclic v → 0 < M'.ffDeg v →
      ∃ (i₀ : ℤ) (H : Submodule K (K ⊗[K₀] D)) (hlo : F (i₀ + 1) ≤ H) (hhi : H ≤ F i₀),
        let Fil₁ := Submodule.shrinkZFiltration F i₀ H
        let M₁ : FilteredPhiNModule p K₀ σ K D :=
          { M with filtration := Fil₁
                   filtration_exhaustiveSeparatedDecreasing := hF.shrinkZFiltration hlo hhi }
        P Fil₁ ∧ M₁.IsAcyclic v ∧ M₁.ffDeg v = M'.ffDeg v - 1)
    {F : ℤ → Submodule K (K ⊗[K₀] D)} (hF : Submodule.IsExhaustiveSeparatedDecreasing F) (hP : P F)
    (hA : ({ M with filtration := F, filtration_exhaustiveSeparatedDecreasing := hF } :
      FilteredPhiNModule p K₀ σ K D).IsAcyclic v) :
    ∃ (Fil₁ : ℤ → Submodule K (K ⊗[K₀] D)) (hFil₁ : Submodule.IsExhaustiveSeparatedDecreasing Fil₁),
      (∀ i : ℤ, Fil₁ i ≤ F i) ∧ P Fil₁ ∧
        ({ M with filtration := Fil₁, filtration_exhaustiveSeparatedDecreasing := hFil₁ } :
          FilteredPhiNModule p K₀ σ K D).IsWeaklyAdmissible v := by
  suffices h : ∀ n : ℕ, ∀ (G : ℤ → Submodule K (K ⊗[K₀] D))
      (hG : Submodule.IsExhaustiveSeparatedDecreasing G), P G →
      let M' : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := G, filtration_exhaustiveSeparatedDecreasing := hG }
      M'.IsAcyclic v → (M'.ffDeg v).toNat = n →
      ∃ (Fil₁ : ℤ → Submodule K (K ⊗[K₀] D))
        (hFil₁ : Submodule.IsExhaustiveSeparatedDecreasing Fil₁),
        (∀ i : ℤ, Fil₁ i ≤ G i) ∧ P Fil₁ ∧
          ({ M with filtration := Fil₁, filtration_exhaustiveSeparatedDecreasing := hFil₁ } :
            FilteredPhiNModule p K₀ σ K D).IsWeaklyAdmissible v from h _ F hF hP hA rfl
  intro n; induction n with
  | zero =>
    intro G hG hPG M' hA' hdeg0; have := hA'.ffDeg_nonneg
    exact ⟨G, hG, fun _ ↦ le_rfl, hPG,
      (isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero M' v).mpr ⟨hA', by omega⟩⟩
  | succ k ih =>
    intro G hG hPG M' hA' hdegk; have := hA'.ffDeg_nonneg; dsimp only [M'] at hdegk
    obtain ⟨i₀, H, hlo, hhi, hP', hA₁, hdeg₁⟩ := hstep G hG hPG hA' (by omega)
    obtain ⟨Fil₁, hFil₁, hle₁, hP₁, hWA₁⟩ :=
      ih (Submodule.shrinkZFiltration G i₀ H) (hG.shrinkZFiltration hlo hhi) hP' hA₁ (by omega)
    exact ⟨Fil₁, hFil₁, fun i ↦ (hle₁ i).trans (Submodule.shrinkZFiltration_le hhi i), hP₁, hWA₁⟩

/-- Characterization of acyclicity via filtration shrinkage: $M$ is acyclic iff there exists a
pointwise smaller exhaustive separated decreasing filtration making it weakly admissible. -/
theorem isAcyclic_iff_exists_le_isWeaklyAdmissible (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.IsAcyclic v ↔
      ∃ (Fil₁ : ℤ → Submodule K (K ⊗[K₀] D))
        (hFil₁ : Submodule.IsExhaustiveSeparatedDecreasing Fil₁),
        (∀ i : ℤ, Fil₁ i ≤ M.filtration i) ∧
          ({ M with filtration := Fil₁
                    filtration_exhaustiveSeparatedDecreasing := hFil₁ } :
            FilteredPhiNModule p K₀ σ K D).IsWeaklyAdmissible v := by
  refine ⟨fun hA ↦ ?_, fun ⟨Fil₁, hFil₁, hle, hWA⟩ ↦
    M.isAcyclic_of_le_isWeaklyAdmissible hv hFil₁ hle hWA⟩
  obtain ⟨Fil₁, hFil₁, hle, _, hWA⟩ := M.exists_le_isWeaklyAdmissible_of_step
    (fun _ ↦ True) (fun F hF _ hA' hpos ↦ by
      let M' : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := F, filtration_exhaustiveSeparatedDecreasing := hF }
      obtain ⟨i₀, H, hlo, hhi, _, hA₁, hdeg₁⟩ :=
        M'.exists_shrinkZFiltration_isAcyclic_of_pos hv hA' hpos
      exact ⟨i₀, H, hlo, hhi, trivial, hA₁, hdeg₁⟩)
    M.filtration_exhaustiveSeparatedDecreasing trivial hA
  exact ⟨Fil₁, hFil₁, hle, hWA⟩

/-- First-step nonvanishing: if $\mathrm{Fil}^0 = \top$, $t_{N, v}(M) \ge 0$, and
$\deg_{\mathrm{FF}}(M) > 0$, then $\mathrm{Fil}^1 \ne \bot$. -/
theorem filtration_one_ne_bot_of_ffDeg_pos (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)}
    (h0 : M.filtration 0 = ⊤) (hN : 0 ≤ M.newtonEndpoint v) (hpos : 0 < M.ffDeg v) :
    M.filtration 1 ≠ ⊥ := by
  intro h1
  have hstep : M.filtration = Submodule.stepZFiltration K (K ⊗[K₀] D) 0 := by
    funext i; rw [Submodule.stepZFiltration_apply]; split_ifs with hi
    · exact top_unique (h0 ▸ M.filtration_exhaustiveSeparatedDecreasing.antitone hi)
    · exact bot_unique (h1 ▸ M.filtration_exhaustiveSeparatedDecreasing.antitone (by omega))
  rw [ffDeg_def, hodgeEndpoint_def, hstep, Submodule.hodgeEndpoint_stepZFiltration, zero_mul]
    at hpos; omega

/-- One-step bounded filtration shrinkage: when $\mathrm{Fil}^0 = \top$,
$\mathrm{Fil}^{r+1} = \bot$, and every $(\varphi, N)$-stable subobject has nonnegative Newton
endpoint, one-step shrinkage can be performed at a degree $i_0 \in [1, r]$, preserving the
filtration bounds $[0, r]$. -/
theorem exists_shrinkZFiltration_bounds_of_pos (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hA : M.IsAcyclic v) (hpos : 0 < M.ffDeg v) {r : ℤ}
    (h0 : M.filtration 0 = ⊤) (hr : M.filtration (r + 1) = ⊥)
    (hN_nonneg : ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      0 ≤ (M.subobject D' hD').newtonEndpoint v) :
    ∃ (i₀ : ℤ) (H : Submodule K (K ⊗[K₀] D))
      (hlo : M.filtration (i₀ + 1) ≤ H) (hhi : H ≤ M.filtration i₀),
      1 ≤ i₀ ∧ i₀ ≤ r ∧ Module.finrank K H + 1 = Module.finrank K (M.filtration i₀) ∧
      let Fil₁ := Submodule.shrinkZFiltration M.filtration i₀ H
      let M₁ : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := Fil₁
                 filtration_exhaustiveSeparatedDecreasing :=
                   M.filtration_exhaustiveSeparatedDecreasing.shrinkZFiltration hlo hhi }
      Fil₁ 0 = ⊤ ∧ Fil₁ (r + 1) = ⊥ ∧ M₁.IsAcyclic v ∧ M₁.ffDeg v = M.ffDeg v - 1 := by
  obtain ⟨Dmin, hDmin, hff_min, hmin⟩ := M.exists_min_phiNStable_ffDeg_eq hv hA
  let Mmin := M.subobject Dmin hDmin
  have hmin_0 : Mmin.filtration 0 = ⊤ := by
    rw [subobject_filtration, Submodule.pullbackZFiltration_apply, h0, Submodule.comap_top]
  have hmin_r : Mmin.filtration (r + 1) = ⊥ := by
    rw [subobject_filtration, Submodule.pullbackZFiltration_apply, hr, Submodule.comap_bot,
      LinearMap.ker_eq_bot]; exact injective_baseChange_k Dmin.injective_subtype
  have hmin_1 : Mmin.filtration 1 ≠ ⊥ :=
    Mmin.filtration_one_ne_bot_of_ffDeg_pos hmin_0 (hN_nonneg Dmin hDmin) (hff_min ▸ hpos)
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Int.exists_greatest_of_bdd (P := fun i ↦ Mmin.filtration i ≠ ⊥)
    ⟨r, fun i hi ↦ by by_contra hlt; exact hi (bot_unique (hmin_r ▸
      Mmin.filtration_exhaustiveSeparatedDecreasing.antitone (by omega : r + 1 ≤ i)))⟩ ⟨1, hmin_1⟩
  have hi₀_ge : 1 ≤ i₀ := hi₀_max 1 hmin_1
  have hi₀_le : i₀ ≤ r := by by_contra hlt; exact hi₀_mem (bot_unique (hmin_r ▸
    Mmin.filtration_exhaustiveSeparatedDecreasing.antitone (by omega : r + 1 ≤ i₀)))
  obtain ⟨H, hlo, hhi, hcodim, hA₁, hdeg₁⟩ := M.shrinkZFiltration_step_at_jump hA hDmin hmin hi₀_mem
    (by by_contra hne; have := hi₀_max (i₀ + 1) hne; omega)
  exact ⟨i₀, H, hlo, hhi, hi₀_ge, hi₀_le, hcodim,
    by simp [Submodule.shrinkZFiltration_apply, show (0 : ℤ) ≠ i₀ by omega, h0],
    by simp [Submodule.shrinkZFiltration_apply, show r + 1 ≠ i₀ by omega, hr], hA₁, hdeg₁⟩

/-- Bounded reduction to weak admissibility: if $\mathrm{Fil}^0 = \top$,
$\mathrm{Fil}^{r+1} = \bot$, and every $(\varphi, N)$-stable subobject has nonnegative Newton
endpoint, then $M$ is acyclic iff there exists a pointwise smaller weakly admissible subfiltration
with the same bounds $[0, r]$. -/
theorem isAcyclic_iff_exists_le_isWeaklyAdmissible_of_bounds (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) {r : ℤ}
    (h0 : M.filtration 0 = ⊤) (hr : M.filtration (r + 1) = ⊥)
    (hN_nonneg : ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      0 ≤ (M.subobject D' hD').newtonEndpoint v) :
    M.IsAcyclic v ↔
      ∃ (Fil₁ : ℤ → Submodule K (K ⊗[K₀] D))
        (hFil₁ : Submodule.IsExhaustiveSeparatedDecreasing Fil₁),
        (∀ i : ℤ, Fil₁ i ≤ M.filtration i) ∧ Fil₁ 0 = ⊤ ∧ Fil₁ (r + 1) = ⊥ ∧
          ({ M with filtration := Fil₁
                    filtration_exhaustiveSeparatedDecreasing := hFil₁ } :
            FilteredPhiNModule p K₀ σ K D).IsWeaklyAdmissible v := by
  refine ⟨fun hA ↦ ?_, fun ⟨Fil₁, hFil₁, hle, _, _, hWA⟩ ↦
    M.isAcyclic_of_le_isWeaklyAdmissible hv hFil₁ hle hWA⟩
  obtain ⟨Fil₁, hFil₁, hle, ⟨h10, h1r⟩, hWA⟩ := M.exists_le_isWeaklyAdmissible_of_step
    (fun F ↦ F 0 = ⊤ ∧ F (r + 1) = ⊥)
    (fun F hF ⟨hF0, hFr⟩ hA' hpos ↦ by
      let M' : FilteredPhiNModule p K₀ σ K D :=
        { M with filtration := F, filtration_exhaustiveSeparatedDecreasing := hF }
      obtain ⟨i₀, H, hlo, hhi, _, _, _, hFil'0, hFil'r, hA₁, hdeg₁⟩ :=
        M'.exists_shrinkZFiltration_bounds_of_pos hv hA' hpos hF0 hFr
          (fun D' hD' ↦ hN_nonneg D' hD')
      exact ⟨i₀, H, hlo, hhi, ⟨hFil'0, hFil'r⟩, hA₁, hdeg₁⟩)
    M.filtration_exhaustiveSeparatedDecreasing ⟨h0, hr⟩ hA
  exact ⟨Fil₁, hFil₁, hle, h10, h1r, hWA⟩
end FiltrationShrinkage

/-! ### 5. Authentic `[Nontrivial]` $p$-adic separation witnesses -/

section PadicWitnesses

private lemma isAcyclic_iff_ffDeg_nonneg_of_finrank_eq_one {p : ℕ} {K₀ : Type*} [Field K₀]
    {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D]
    [Module K₀ D] [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hdim : Module.finrank K₀ D = 1) : M.IsAcyclic v ↔ 0 ≤ M.ffDeg v := by
  refine ⟨fun h ↦ h.ffDeg_nonneg, fun h0 D' hD' ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdim ▸ Submodule.finrank_le D') with hr0 | hr1
  · have hbot : D' = ⊥ := Submodule.finrank_eq_zero.mp hr0
    subst hbot; rwa [M.ffDeg_subobject_bot v]
  · have htop : D' = ⊤ := Submodule.eq_top_of_finrank_eq (hr1.trans hdim.symm)
    subst htop; rw [M.ffDeg_subobject_top hv]

variable (p : ℕ) [hp : Fact p.Prime]

private lemma newtonEndpoint_padicRankOneModule (c : ℚ_[p]ˣ) :
    (padicRankOneModule p c).newtonEndpoint (Padic.addValuation (p := p)) =
      (Padic.addValuation (p := p)).intVal (c : ℚ_[p]) := by
  let b := Module.Basis.singleton Unit ℚ_[p]
  have hfrob : (padicRankOneModule p c).frobenius (b ()) = (c : ℚ_[p]) • b () := by
    change (padicRankOneModule p c).frobenius (b () : ℚ_[p]) = (c : ℚ_[p]) * (b () : ℚ_[p])
    rw [Module.Basis.singleton_apply]; rfl
  rw [newtonEndpoint_def, (padicRankOneModule p c).frobenius.newtonEndpoint_eq_basis
      (fun _ ↦ rfl) b, Module.Basis.newtonEndpoint_def, Matrix.det_unique,
    Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, hfrob, b.repr.map_smul,
    b.repr_self]
  simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Positive witness: `padicRankOneModule p 1` is weakly admissible (hence acyclic). -/
theorem isWeaklyAdmissible_padicRankOneModule_one :
    (padicRankOneModule p 1).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  have hff : (padicRankOneModule p 1).ffDeg (Padic.addValuation (p := p)) = 0 := by
    rw [ffDeg_def, hodgeEndpoint_def, padicRankOneModule_filtration,
      Submodule.hodgeEndpoint_stepZFiltration, zero_mul, newtonEndpoint_padicRankOneModule p 1,
      Units.val_one, AddValuation.intVal_one, sub_zero]
  rw [isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero,
    isAcyclic_iff_ffDeg_nonneg_of_finrank_eq_one _ (fun _ ↦ rfl) (Module.finrank_self ℚ_[p])]
  exact ⟨by omega, hff⟩

/-- Positive witness: `swapPadicModule p` is acyclic. -/
theorem isAcyclic_swapPadicModule :
    (swapPadicModule p).IsAcyclic (Padic.addValuation (p := p)) :=
  (isWeaklyAdmissible_swapPadicModule p).isAcyclic

/-- Duality witness: `(swapPadicModule p).dual` is weakly admissible. -/
theorem isWeaklyAdmissible_swapPadicModule_dual :
    (swapPadicModule p).dual.IsWeaklyAdmissible (Padic.addValuation (p := p)) :=
  ((swapPadicModule p).isWeaklyAdmissible_dual_iff (fun _ ↦ rfl)).mpr
    (isWeaklyAdmissible_swapPadicModule p)

/-- Rank-$1$ filtered $(\varphi, N)$-module on $\mathbb{Q}_p$ with $\varphi = \mathrm{id}$, $N = 0$,
and step-$1$ Hodge filtration (`stepZFiltration 1`). -/
noncomputable def shiftedRankOnePadicModule :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] :=
  { padicRankOneModule p 1 with
    filtration := Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 1
    filtration_exhaustiveSeparatedDecreasing :=
      Submodule.isExhaustiveSeparatedDecreasing_stepZFiltration 1 }

/-- The Hodge filtration on `shiftedRankOnePadicModule p` is `stepZFiltration 1`. -/
@[simp] theorem shiftedRankOnePadicModule_filtration :
    (shiftedRankOnePadicModule p).filtration =
      Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 1 := rfl

/-- The Fargues–Fontaine degree of `shiftedRankOnePadicModule p` is $1$. -/
theorem ffDeg_shiftedRankOnePadicModule :
    (shiftedRankOnePadicModule p).ffDeg (Padic.addValuation (p := p)) = 1 := by
  have hN : (shiftedRankOnePadicModule p).newtonEndpoint (Padic.addValuation (p := p)) = 0 := by
    rw [newtonEndpoint_def]; exact (newtonEndpoint_padicRankOneModule p 1).trans (by simp)
  rw [ffDeg_def, hodgeEndpoint_def, shiftedRankOnePadicModule_filtration,
    Submodule.hodgeEndpoint_stepZFiltration, Module.finrank_baseChange, Module.finrank_self,
    Nat.cast_one, one_mul, hN, sub_zero]

/-- Separating witness (`IsAcyclic ∧ ¬ IsWeaklyAdmissible`): `shiftedRankOnePadicModule p` is
acyclic. -/
theorem isAcyclic_shiftedRankOnePadicModule :
    (shiftedRankOnePadicModule p).IsAcyclic (Padic.addValuation (p := p)) := by
  rw [isAcyclic_iff_ffDeg_nonneg_of_finrank_eq_one _ (fun _ ↦ rfl) (Module.finrank_self ℚ_[p]),
    ffDeg_shiftedRankOnePadicModule p]; omega

/-- Separating witness (`IsAcyclic ∧ ¬ IsWeaklyAdmissible`): `shiftedRankOnePadicModule p` is not
weakly admissible. -/
theorem not_isWeaklyAdmissible_shiftedRankOnePadicModule :
    ¬ (shiftedRankOnePadicModule p).IsWeaklyAdmissible (Padic.addValuation (p := p)) := by
  rw [isWeaklyAdmissible_iff_isAcyclic_and_ffDeg_eq_zero, ffDeg_shiftedRankOnePadicModule p]
  intro ⟨_, h⟩; omega

/-- Negative duality witness: `(shiftedRankOnePadicModule p).dual` is not acyclic. -/
theorem not_isAcyclic_shiftedRankOnePadicModule_dual :
    ¬ (shiftedRankOnePadicModule p).dual.IsAcyclic (Padic.addValuation (p := p)) := by
  intro hA; have hnonneg := hA.ffDeg_nonneg
  rw [(shiftedRankOnePadicModule p).ffDeg_dual (fun _ ↦ rfl),
    ffDeg_shiftedRankOnePadicModule p] at hnonneg; omega

/-- Negative witness (`¬ IsAcyclic`): `scalarPPadicModule p`. -/
theorem not_isAcyclic_scalarPPadicModule :
    ¬ (scalarPPadicModule p).IsAcyclic (Padic.addValuation (p := p)) := by
  intro hA; have hnonneg := hA.ffDeg_nonneg
  rw [ffDeg_def, newtonEndpoint_scalarPPadicModule p, hodgeEndpoint_scalarPPadicModule p] at hnonneg
  omega

/-- The Newton endpoint of `steinbergPadicModule p` is $1$. -/
theorem newtonEndpoint_steinbergPadicModule :
    (steinbergPadicModule p).newtonEndpoint (Padic.addValuation (p := p)) = 1 := by
  obtain ⟨hι, hπ, hex, hιφ, hπφ, _⟩ := steinbergPadicModule_strict_exact p
  let u : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hadd := LinearEquiv.newtonEndpoint_eq_add_of_exact (v := Padic.addValuation (p := p))
    (fun _ ↦ rfl) hι hπ hex hιφ hπφ
  rw [← newtonEndpoint_def, ← newtonEndpoint_def, ← newtonEndpoint_def,
    newtonEndpoint_padicRankOneModule p 1, newtonEndpoint_padicRankOneModule p u,
    Units.val_one, AddValuation.intVal_one, zero_add] at hadd
  rw [hadd]; exact (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast

/-- Negative witness (`¬ IsAcyclic`) with nontrivial monodromy: `steinbergPadicModule p`. -/
theorem not_isAcyclic_steinbergPadicModule :
    ¬ (steinbergPadicModule p).IsAcyclic (Padic.addValuation (p := p)) := by
  intro hA; have hnonneg := hA.ffDeg_nonneg
  rw [ffDeg_def, hodgeEndpoint_def, steinbergPadicModule_filtration,
    Submodule.hodgeEndpoint_stepZFiltration, zero_mul, newtonEndpoint_steinbergPadicModule p]
    at hnonneg
  omega

/-- Monodromy duality witness: `(steinbergPadicModule p).dual.monodromy ≠ 0`. -/
theorem steinbergPadicModule_dual_monodromy_ne_zero :
    (steinbergPadicModule p).dual.monodromy ≠ 0 := by
  rw [ne_eq, (steinbergPadicModule p).dual_monodromy_eq_zero_iff]
  exact steinbergPadicModule_monodromy_ne_zero p
end PadicWitnesses

end FilteredPhiNModule
