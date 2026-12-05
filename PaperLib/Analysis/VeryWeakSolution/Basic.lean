module

public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Very Weak Solutions: Scalar, Normed-Space, and Smooth Spatial Nets

Reusable Layer 3 foundations for Colombeau-style nets `ε ∈ Set.Ioc (0 : ℝ) 1` (and `Ioc 0 ε₀`)
across scalar/normed spaces and smooth spatial functions on normed spaces and `ℝⁿ`.

## Main declarations

* Normed-space nets: `VeryWeakSolution.IsBoundedNetOn`, `VeryWeakSolution.IsBoundedNet`,
  `VeryWeakSolution.IsModerateNetOn`, `VeryWeakSolution.IsModerateNet`,
  `VeryWeakSolution.IsNegligibleNetOn`, `VeryWeakSolution.IsNegligibleNet`,
  `VeryWeakSolution.IsLogModerateNet`, `VeryWeakSolution.IsLogModerateOneAddNet`,
  `VeryWeakSolution.exp_mul_abs_log_eq_rpow`,
  `VeryWeakSolution.isModerateNet_exp_mul_norm_of_isLogModerateOneAddNet`, and operator-family
  lemmas `VeryWeakSolution.IsModerateNet.clm_apply`, `.clm_apply_negligible`,
  `VeryWeakSolution.IsNegligibleNet.clm_apply_moderate`.
* Smooth spatial nets: `VeryWeakSolution.IsModerateSmoothNet`,
  `VeryWeakSolution.IsNegligibleSmoothNet`, `VeryWeakSolution.IsLogModerateLInftyNet`,
  `VeryWeakSolution.isModerateSmoothNet_iff_coordinateDeriv`,
  `VeryWeakSolution.isNegligibleSmoothNet_iff_coordinateDeriv`.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped ContDiff Topology

namespace VeryWeakSolution

/-! ### Auxiliary uniform bound helpers -/

private lemma zpow_neg_mono {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {M N : ℕ} (hMN : M ≤ N) :
    ε ^ (-(M : ℤ)) ≤ ε ^ (-(N : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hε.1 N) (pow_le_pow_of_le_one hε.1.le hε.2 hMN)

private lemma mul_zpow_neg_eq {ε : ℝ} (hε : 0 < ε) (N₁ N₂ : ℕ) (c₁ c₂ : ℝ) :
    (c₁ * ε ^ (-(N₁ : ℤ))) * (c₂ * ε ^ (-(N₂ : ℤ))) =
      (c₁ * c₂) * ε ^ (-((N₁ + N₂ : ℕ) : ℤ)) := by
  have hz : ε ^ (-(N₁ : ℤ)) * ε ^ (-(N₂ : ℤ)) = ε ^ (-((N₁ + N₂ : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hε.ne']; congr 1; push_cast; ring
  linear_combination (c₁ * c₂) * hz

private lemma zpow_neg_mul_pow_add {ε : ℝ} (hε : 0 < ε) (N q : ℕ) :
    ε ^ (-(N : ℤ)) * ε ^ (q + N) = ε ^ q := by
  rw [← zpow_natCast ε (q + N), ← zpow_natCast ε q, ← zpow_add₀ hε.ne']; congr 1; push_cast; ring

private lemma combine_finset_pos {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ i ∈ s, ∀ {c c' : ℝ}, 0 ≤ c → c ≤ c' → P i c → P i c')
    (h : ∀ i ∈ s, ∃ c > 0, P i c) : ∃ c > 0, ∀ i ∈ s, P i c := by
  classical
  choose cf hcp hP using fun i (hi : i ∈ s) ↦ h i hi
  have hs : 0 ≤ ∑ i ∈ s.attach, cf i.1 i.2 := Finset.sum_nonneg fun i _ ↦ (hcp i.1 i.2).le
  refine ⟨(∑ i ∈ s.attach, cf i.1 i.2) + 1, by linarith, fun i hi ↦ ?_⟩
  have hle : cf i hi ≤ ∑ j ∈ s.attach, cf j.1 j.2 :=
    Finset.single_le_sum (f := fun j : s ↦ cf j.1 j.2)
      (fun j _ ↦ (hcp j.1 j.2).le) (Finset.mem_attach s ⟨i, hi⟩)
  exact hmono i hi (hcp i hi).le (by linarith) (hP i hi)

private lemma combine_moderate_finset {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℝ → Prop}
    (hmono : ∀ i ∈ s, ∀ {N N' : ℕ} {c c' : ℝ}, 0 ≤ c → N ≤ N' → c ≤ c' → P i N c → P i N' c')
    (h : ∀ i ∈ s, ∃ N : ℕ, ∃ c > 0, P i N c) : ∃ N : ℕ, ∃ c > 0, ∀ i ∈ s, P i N c := by
  classical
  choose Nf cf hcp hP using fun i (hi : i ∈ s) ↦ h i hi
  let N : ℕ := s.attach.sup fun i ↦ Nf i.1 i.2
  obtain ⟨c, hc, hP'⟩ := combine_finset_pos s (P := fun i c ↦ P i N c)
    (fun i hi _ _ hc0 hcc ↦ hmono i hi hc0 le_rfl hcc) fun i hi ↦ ⟨cf i hi, hcp i hi,
      hmono i hi (hcp i hi).le (Finset.le_sup (f := fun j : s ↦ Nf j.1 j.2)
        (Finset.mem_attach s ⟨i, hi⟩)) le_rfl (hP i hi)⟩
  exact ⟨N, c, hc, hP'⟩

private def ModBd {α : Type*} (S : Set α) (f : ℝ → α → ℝ) : Prop :=
  ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, f ε x ≤ c * ε ^ (-(N : ℤ))

private def NegBd {α : Type*} (S : Set α) (f : ℝ → α → ℝ) : Prop :=
  ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, f ε x ≤ c * ε ^ q

private lemma ModBd.mono_le {α : Type*} {S : Set α} {f g : ℝ → α → ℝ} (hf : ModBd S f)
    (hle : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, g ε x ≤ f ε x) : ModBd S g :=
  let ⟨N, c, hc, h⟩ := hf; ⟨N, c, hc, fun ε hε x hx ↦ (hle ε hε x hx).trans (h ε hε x hx)⟩

private lemma NegBd.mono_le {α : Type*} {S : Set α} {f g : ℝ → α → ℝ} (hf : NegBd S f)
    (hle : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, g ε x ≤ f ε x) : NegBd S g :=
  fun q ↦ let ⟨c, hc, h⟩ := hf q; ⟨c, hc, fun ε hε x hx ↦ (hle ε hε x hx).trans (h ε hε x hx)⟩

private lemma NegBd.to_modBd {α : Type*} {S : Set α} {f : ℝ → α → ℝ} (hf : NegBd S f) :
    ModBd S f := let ⟨c, hc, h⟩ := hf 0; ⟨0, c, hc, fun ε hε x hx ↦ by simpa using h ε hε x hx⟩

private lemma modBd_add {α : Type*} {S : Set α} {f g : ℝ → α → ℝ} (hf : ModBd S f)
    (hg : ModBd S g) : ModBd S (fun ε x ↦ f ε x + g ε x) := by
  obtain ⟨N₁, c₁, hc₁, h₁⟩ := hf; obtain ⟨N₂, c₂, hc₂, h₂⟩ := hg
  refine ⟨max N₁ N₂, c₁ + c₂, add_pos hc₁ hc₂, fun ε hε x hx ↦ ?_⟩
  have hz₁ := zpow_neg_mono hε (le_max_left N₁ N₂)
  have hz₂ := zpow_neg_mono hε (le_max_right N₁ N₂)
  calc f ε x + g ε x ≤ c₁ * ε ^ (-(N₁ : ℤ)) + c₂ * ε ^ (-(N₂ : ℤ)) :=
        add_le_add (h₁ ε hε x hx) (h₂ ε hε x hx)
    _ ≤ (c₁ + c₂) * ε ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by rw [add_mul]; gcongr

private lemma negBd_add {α : Type*} {S : Set α} {f g : ℝ → α → ℝ} (hf : NegBd S f)
    (hg : NegBd S g) : NegBd S (fun ε x ↦ f ε x + g ε x) := fun q ↦
  let ⟨c₁, hc₁, h₁⟩ := hf q; let ⟨c₂, hc₂, h₂⟩ := hg q
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε x hx ↦
    (add_le_add (h₁ ε hε x hx) (h₂ ε hε x hx)).trans (by rw [add_mul])⟩

private lemma modBd_const_mul {α : Type*} {S : Set α} {f : ℝ → α → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ModBd S f) : ModBd S (fun ε x ↦ a * f ε x) :=
  let ⟨N, c, hc, h⟩ := hf; ⟨N, (a + 1) * c, by positivity, fun ε hε x hx ↦
    (mul_le_mul_of_nonneg_left (h ε hε x hx) ha).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (zpow_nonneg hε.1.le _))⟩

private lemma negBd_const_mul {α : Type*} {S : Set α} {f : ℝ → α → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : NegBd S f) : NegBd S (fun ε x ↦ a * f ε x) := fun q ↦
  let ⟨c, hc, h⟩ := hf q; ⟨(a + 1) * c, by positivity, fun ε hε x hx ↦
    (mul_le_mul_of_nonneg_left (h ε hε x hx) ha).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hε.1.le q))⟩

private lemma modBd_mul {α : Type*} {S : Set α} {f u₁ u₂ : ℝ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfu : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, f ε x ≤ C * u₁ ε x * u₂ ε x)
    (hu₁0 : ∀ ε x, 0 ≤ u₁ ε x) (hu₂0 : ∀ ε x, 0 ≤ u₂ ε x)
    (h₁ : ModBd S u₁) (h₂ : ModBd S u₂) : ModBd S f := by
  obtain ⟨N₁, c₁, hc₁, hbd₁⟩ := h₁; obtain ⟨N₂, c₂, hc₂, hbd₂⟩ := h₂
  refine ⟨N₁ + N₂, (C + 1) * (c₁ * c₂), by positivity, fun ε hε x hx ↦ ?_⟩
  have hε0 := hε.1
  calc f ε x ≤ C * u₁ ε x * u₂ ε x := hfu ε hε x hx
    _ ≤ (C + 1) * (c₁ * ε ^ (-(N₁ : ℤ))) * (c₂ * ε ^ (-(N₂ : ℤ))) :=
        mul_le_mul (mul_le_mul (by linarith) (hbd₁ ε hε x hx) (hu₁0 ε x) (by positivity))
          (hbd₂ ε hε x hx) (hu₂0 ε x) (by positivity)
    _ = ((C + 1) * (c₁ * c₂)) * ε ^ (-((N₁ + N₂ : ℕ) : ℤ)) := by
        rw [mul_assoc, mul_zpow_neg_eq hε0 N₁ N₂ c₁ c₂, ← mul_assoc]

private lemma negBd_mul_right {α : Type*} {S : Set α} {f u₁ u₂ : ℝ → α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfu : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, f ε x ≤ C * u₁ ε x * u₂ ε x)
    (hu₁0 : ∀ ε x, 0 ≤ u₁ ε x) (hu₂0 : ∀ ε x, 0 ≤ u₂ ε x)
    (h₁ : ModBd S u₁) (h₂ : NegBd S u₂) : NegBd S f := fun q ↦ by
  obtain ⟨N, c₁, hc₁, hbd₁⟩ := h₁; obtain ⟨c₂, hc₂, hbd₂⟩ := h₂ (q + N)
  refine ⟨(C + 1) * (c₁ * c₂), by positivity, fun ε hε x hx ↦ ?_⟩
  have hε0 := hε.1
  calc f ε x ≤ C * u₁ ε x * u₂ ε x := hfu ε hε x hx
    _ ≤ (C + 1) * (c₁ * ε ^ (-(N : ℤ))) * (c₂ * ε ^ (q + N)) :=
        mul_le_mul (mul_le_mul (by linarith) (hbd₁ ε hε x hx) (hu₁0 ε x) (by positivity))
          (hbd₂ ε hε x hx) (hu₂0 ε x) (by positivity)
    _ = ((C + 1) * (c₁ * c₂)) * ε ^ q := by rw [← zpow_neg_mul_pow_add hε0 N q]; ring

private lemma modBd_leibniz {k : ℕ} {α : Type*} {S : Set α} {A B : ℝ → α → ℕ → ℝ}
    (hA : ∀ i ≤ k, ModBd S (fun ε x ↦ A ε x i)) (hB : ∀ i ≤ k, ModBd S (fun ε x ↦ B ε x i))
    (hA0 : ∀ ε x i, 0 ≤ A ε x i) (hB0 : ∀ ε x i, 0 ≤ B ε x i) :
    ModBd S (fun ε x ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A ε x i * B ε x (k - i)) := by
  have hi : ∀ i ∈ Finset.range (k + 1),
      ModBd S (fun ε x ↦ (k.choose i : ℝ) * A ε x i * B ε x (k - i)) := fun i hi ↦
    modBd_mul (Nat.cast_nonneg _) (fun _ _ _ _ ↦ le_rfl) (fun ε x ↦ hA0 ε x i)
      (fun ε x ↦ hB0 ε x (k - i)) (hA i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (hB (k - i) (Nat.sub_le k i))
  obtain ⟨N, c, hc, hcomb⟩ := combine_moderate_finset (Finset.range (k + 1))
    (fun i _ N N' c c' hc0 hNN hcc hP ε hε x hx ↦ (hP ε hε x hx).trans
      (mul_le_mul hcc (zpow_neg_mono hε hNN) (zpow_nonneg hε.1.le _) (hc0.trans hcc))) hi
  refine ⟨N, (k + 1 : ℝ) * c, by positivity, fun ε hε x hx ↦
    (Finset.sum_le_sum fun i hi ↦ hcomb i hi ε hε x hx).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma negBd_leibniz_right {k : ℕ} {α : Type*} {S : Set α} {A B : ℝ → α → ℕ → ℝ}
    (hA : ∀ i ≤ k, ModBd S (fun ε x ↦ A ε x i)) (hB : ∀ i ≤ k, NegBd S (fun ε x ↦ B ε x i))
    (hA0 : ∀ ε x i, 0 ≤ A ε x i) (hB0 : ∀ ε x i, 0 ≤ B ε x i) :
    NegBd S (fun ε x ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A ε x i * B ε x (k - i)) :=
  fun q ↦ by
  have hi : ∀ i ∈ Finset.range (k + 1), ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S,
      (k.choose i : ℝ) * A ε x i * B ε x (k - i) ≤ c * ε ^ q := fun i hi ↦
    negBd_mul_right (Nat.cast_nonneg _) (fun _ _ _ _ ↦ le_rfl)
      (fun ε x ↦ hA0 ε x i) (fun ε x ↦ hB0 ε x (k - i))
      (hA i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (hB (k - i) (Nat.sub_le k i)) q
  obtain ⟨c, hc, hcomb⟩ := combine_finset_pos (Finset.range (k + 1))
    (fun i _ _ _ _ hcc hP ε hε x hx ↦ (hP ε hε x hx).trans
      (mul_le_mul_of_nonneg_right hcc (pow_nonneg hε.1.le q))) hi
  refine ⟨(k + 1 : ℝ) * c, by positivity, fun ε hε x hx ↦
    (Finset.sum_le_sum fun i hi ↦ hcomb i hi ε hε x hx).trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma norm_iteratedFDeriv_add_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ :=
  (iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt).symm ▸ norm_add_le _ _

private lemma norm_iteratedFDeriv_const_smul_le' {𝕜 E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (a : 𝕜) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (a • f) x‖ = ‖a‖ * ‖iteratedFDeriv ℝ k f x‖ := by
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt, norm_smul]


/-! ### 1. Scalar and Normed-Space Nets -/

section NormedNets

variable {F : Type*} [NormedAddCommGroup F]

/-- A net `v : ℝ → F` is uniformly bounded (`O(1)`) on `Ioc 0 ε₀`. -/
def IsBoundedNetOn (ε₀ : ℝ) (v : ℝ → F) : Prop := ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ C

theorem isBoundedNetOn_def (ε₀ : ℝ) (v : ℝ → F) :
    IsBoundedNetOn ε₀ v = ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ C := rfl

@[simp, grind =] theorem isBoundedNetOn_iff {ε₀ : ℝ} {v : ℝ → F} :
    IsBoundedNetOn ε₀ v ↔ ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ C := Iff.rfl

/-- A net `v : ℝ → F` is uniformly bounded (`O(1)`) on `Ioc 0 1`. -/
def IsBoundedNet (v : ℝ → F) : Prop := IsBoundedNetOn 1 v

theorem isBoundedNet_def (v : ℝ → F) :
    IsBoundedNet v = ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ C := rfl

@[simp, grind =] theorem isBoundedNet_iff {v : ℝ → F} :
    IsBoundedNet v ↔ ∃ C > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ C := Iff.rfl

/-- A net `v : ℝ → F` is moderate on `Ioc 0 ε₀` if `‖v ε‖ ≤ c * ε ^ (-(N : ℤ))`. -/
def IsModerateNetOn (ε₀ : ℝ) (v : ℝ → F) : Prop :=
  ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateNetOn_def (ε₀ : ℝ) (v : ℝ → F) :
    IsModerateNetOn ε₀ v = ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ (-(N : ℤ)) := rfl

@[simp, grind =] theorem isModerateNetOn_iff {ε₀ : ℝ} {v : ℝ → F} :
    IsModerateNetOn ε₀ v ↔ ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- A net `v : ℝ → F` is moderate on `Ioc 0 1`. -/
def IsModerateNet (v : ℝ → F) : Prop := IsModerateNetOn 1 v

theorem isModerateNet_def (v : ℝ → F) :
    IsModerateNet v = ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * ε ^ (-(N : ℤ)) := rfl

@[simp, grind =] theorem isModerateNet_iff {v : ℝ → F} :
    IsModerateNet v ↔ ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- A net `v : ℝ → F` is negligible on `Ioc 0 ε₀` if for all `q : ℕ`, `‖v ε‖ ≤ c * ε ^ q`. -/
def IsNegligibleNetOn (ε₀ : ℝ) (v : ℝ → F) : Prop :=
  ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ q

theorem isNegligibleNetOn_def (ε₀ : ℝ) (v : ℝ → F) :
    IsNegligibleNetOn ε₀ v = ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ q := rfl

@[simp, grind =] theorem isNegligibleNetOn_iff {ε₀ : ℝ} {v : ℝ → F} :
    IsNegligibleNetOn ε₀ v ↔ ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc 0 ε₀, ‖v ε‖ ≤ c * ε ^ q := Iff.rfl

/-- A net `v : ℝ → F` is negligible on `Ioc 0 1`. -/
def IsNegligibleNet (v : ℝ → F) : Prop := IsNegligibleNetOn 1 v

theorem isNegligibleNet_def (v : ℝ → F) :
    IsNegligibleNet v = ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * ε ^ q := rfl

@[simp, grind =] theorem isNegligibleNet_iff {v : ℝ → F} :
    IsNegligibleNet v ↔ ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * ε ^ q := Iff.rfl

/-- A net `v : ℝ → F` is logarithmically moderate if `‖v ε‖ ≤ c * |Real.log ε|` on `Ioc 0 1`. -/
def IsLogModerateNet (v : ℝ → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * |Real.log ε|

theorem isLogModerateNet_def (v : ℝ → F) :
    IsLogModerateNet v = ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * |Real.log ε| := rfl

@[simp, grind =] theorem isLogModerateNet_iff {v : ℝ → F} :
    IsLogModerateNet v ↔ ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * |Real.log ε| := Iff.rfl

/-- A net `v : ℝ → F` is shifted-logarithmically moderate if
`‖v ε‖ ≤ c * (1 + |Real.log ε|)` on `Ioc 0 1`. -/
def IsLogModerateOneAddNet (v : ℝ → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * (1 + |Real.log ε|)

theorem isLogModerateOneAddNet_def (v : ℝ → F) :
    IsLogModerateOneAddNet v =
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * (1 + |Real.log ε|) := rfl

@[simp, grind =] theorem isLogModerateOneAddNet_iff {v : ℝ → F} :
    IsLogModerateOneAddNet v ↔
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖v ε‖ ≤ c * (1 + |Real.log ε|) := Iff.rfl

private lemma isModerateNet_iff_modBd {v : ℝ → F} :
    IsModerateNet v ↔ ModBd (univ : Set Unit) (fun ε _ ↦ ‖v ε‖) :=
  ⟨fun ⟨N, c, hc, h⟩ ↦ ⟨N, c, hc, fun ε hε _ _ ↦ h ε hε⟩,
    fun ⟨N, c, hc, h⟩ ↦ ⟨N, c, hc, fun ε hε ↦ h ε hε () trivial⟩⟩

private lemma isNegligibleNet_iff_negBd {v : ℝ → F} :
    IsNegligibleNet v ↔ NegBd (univ : Set Unit) (fun ε _ ↦ ‖v ε‖) :=
  ⟨fun h q ↦ let ⟨c, hc, hbd⟩ := h q; ⟨c, hc, fun ε hε _ _ ↦ hbd ε hε⟩,
    fun h q ↦ let ⟨c, hc, hbd⟩ := h q; ⟨c, hc, fun ε hε ↦ hbd ε hε () trivial⟩⟩

theorem IsBoundedNetOn.mono {ε₀ ε₁ : ℝ} {v : ℝ → F} (h : ε₁ ≤ ε₀) (hv : IsBoundedNetOn ε₀ v) :
    IsBoundedNetOn ε₁ v := let ⟨C, hC, hbd⟩ := hv; ⟨C, hC, fun ε hε ↦ hbd ε ⟨hε.1, hε.2.trans h⟩⟩

theorem IsModerateNetOn.mono {ε₀ ε₁ : ℝ} {v : ℝ → F} (h : ε₁ ≤ ε₀) (hv : IsModerateNetOn ε₀ v) :
    IsModerateNetOn ε₁ v :=
  let ⟨N, c, hc, hbd⟩ := hv; ⟨N, c, hc, fun ε hε ↦ hbd ε ⟨hε.1, hε.2.trans h⟩⟩

theorem IsNegligibleNetOn.mono {ε₀ ε₁ : ℝ} {v : ℝ → F} (h : ε₁ ≤ ε₀)
    (hv : IsNegligibleNetOn ε₀ v) : IsNegligibleNetOn ε₁ v :=
  fun q ↦ let ⟨c, hc, hbd⟩ := hv q; ⟨c, hc, fun ε hε ↦ hbd ε ⟨hε.1, hε.2.trans h⟩⟩

theorem IsModerateNet.isModerateNetOn {ε₀ : ℝ} {v : ℝ → F} (hε₀ : ε₀ ≤ 1)
    (hv : IsModerateNet v) : IsModerateNetOn ε₀ v := IsModerateNetOn.mono hε₀ hv

theorem IsNegligibleNet.isNegligibleNetOn {ε₀ : ℝ} {v : ℝ → F} (hε₀ : ε₀ ≤ 1)
    (hv : IsNegligibleNet v) : IsNegligibleNetOn ε₀ v := IsNegligibleNetOn.mono hε₀ hv

theorem IsModerateNetOn.isModerateNet_of_bddOn {ε₀ : ℝ} {v : ℝ → F}
    (hv : IsModerateNetOn ε₀ v) (hbdd : ∃ M : ℝ, ∀ ε ∈ Icc ε₀ 1, ‖v ε‖ ≤ M) :
    IsModerateNet v := by
  obtain ⟨N, c, hc, hbd⟩ := hv; obtain ⟨M, hM⟩ := hbdd
  refine ⟨N, max c M + 1, by positivity, fun ε hε ↦ ?_⟩
  by_cases hle : ε ≤ ε₀
  · exact (hbd ε ⟨hε.1, hle⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left c M).trans (le_add_of_nonneg_right zero_le_one)) (zpow_nonneg hε.1.le _))
  · exact (hM ε ⟨le_of_not_ge hle, hε.2⟩).trans (((le_max_right c M).trans
      (le_add_of_nonneg_right zero_le_one)).trans (le_mul_of_one_le_right (by positivity)
      (by simpa using zpow_neg_mono hε (Nat.zero_le N))))

theorem IsNegligibleNetOn.isNegligibleNet_of_bddOn {ε₀ : ℝ} (hε₀ : 0 < ε₀) {v : ℝ → F}
    (hv : IsNegligibleNetOn ε₀ v) (hbdd : ∃ M : ℝ, ∀ ε ∈ Icc ε₀ 1, ‖v ε‖ ≤ M) :
    IsNegligibleNet v := by
  obtain ⟨M, hM⟩ := hbdd; intro q; obtain ⟨c, hc, hbd⟩ := hv q
  refine ⟨max c (max M 0 * ε₀⁻¹ ^ q) + 1, by positivity, fun ε hε ↦ ?_⟩
  by_cases hle : ε ≤ ε₀
  · exact (hbd ε ⟨hε.1, hle⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (pow_nonneg hε.1.le q))
  · have hmem : ε ∈ Icc ε₀ 1 := ⟨le_of_not_ge hle, hε.2⟩
    have hpow : 1 ≤ ε₀⁻¹ ^ q * ε ^ q := by
      rw [← mul_pow]; exact one_le_pow₀ (by rw [inv_mul_eq_div, one_le_div hε₀]; exact hmem.1)
    calc ‖v ε‖ ≤ max M 0 := (hM ε hmem).trans (le_max_left M 0)
      _ ≤ max M 0 * ε₀⁻¹ ^ q * ε ^ q := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (le_max_right M 0) hpow
      _ ≤ (max c (max M 0 * ε₀⁻¹ ^ q) + 1) * ε ^ q := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (pow_nonneg hε.1.le q)

theorem IsLogModerateNet.isLogModerateOneAddNet {v : ℝ → F} (hv : IsLogModerateNet v) :
    IsLogModerateOneAddNet v := let ⟨c, hc, hbd⟩ := hv
  ⟨c, hc, fun ε hε ↦ (hbd ε hε).trans (by nlinarith [abs_nonneg (Real.log ε)])⟩

theorem IsLogModerateOneAddNet.isModerateNet {v : ℝ → F} (hv : IsLogModerateOneAddNet v) :
    IsModerateNet v := by
  obtain ⟨c, hc, hbd⟩ := hv
  refine ⟨1, c, hc, fun ε hε ↦ (hbd ε hε).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε.1)
  rw [abs_of_nonpos (Real.log_nonpos hε.1.le hε.2), ← Real.log_inv, Nat.cast_one, zpow_neg_one]
  linarith

theorem IsLogModerateNet.isModerateNet {v : ℝ → F} (hv : IsLogModerateNet v) : IsModerateNet v :=
  hv.isLogModerateOneAddNet.isModerateNet

theorem IsBoundedNet.isLogModerateOneAddNet {v : ℝ → F} (hv : IsBoundedNet v) :
    IsLogModerateOneAddNet v := let ⟨C, hC, hbd⟩ := hv; ⟨C, hC, fun ε hε ↦ (hbd ε hε).trans
  (le_mul_of_one_le_right hC.le (by linarith [abs_nonneg (Real.log ε)]))⟩

theorem IsBoundedNet.isModerateNet {v : ℝ → F} (hv : IsBoundedNet v) : IsModerateNet v :=
  hv.isLogModerateOneAddNet.isModerateNet

theorem IsNegligibleNet.isBoundedNet {v : ℝ → F} (hv : IsNegligibleNet v) : IsBoundedNet v :=
  let ⟨c, hc, hbd⟩ := hv 0; ⟨c, hc, fun ε hε ↦ by simpa using hbd ε hε⟩

theorem IsNegligibleNet.isLogModerateOneAddNet {v : ℝ → F} (hv : IsNegligibleNet v) :
    IsLogModerateOneAddNet v := hv.isBoundedNet.isLogModerateOneAddNet

theorem IsNegligibleNet.isModerateNet {v : ℝ → F} (hv : IsNegligibleNet v) : IsModerateNet v :=
  hv.isBoundedNet.isModerateNet

/-- Every negligible net converges to `0` as `ε → 0⁺`. -/
theorem IsNegligibleNet.tendsto_zero {v : ℝ → F} (hv : IsNegligibleNet v) :
    Tendsto v (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨c, hc, hbd⟩ := hv 1; rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  refine ⟨min 1 (δ / (2 * c)), lt_min one_pos (by positivity), fun {ε} hε0 hdist ↦ ?_⟩
  have hε_lt : ε < min 1 (δ / (2 * c)) := by simpa [Real.dist_eq, abs_of_pos hε0] using hdist
  rw [dist_zero_right]
  calc ‖v ε‖ ≤ c * ε ^ 1 := hbd ε ⟨hε0, (hε_lt.trans_le (min_le_left _ _)).le⟩
    _ < c * (δ / (2 * c)) := by
        simpa using mul_lt_mul_of_pos_left (hε_lt.trans_le (min_le_right _ _)) hc
    _ = δ / 2 := by field_simp [hc.ne']
    _ < δ := half_lt_self hδ

/-- On `ε ∈ Ioc 0 1`, `exp (a * |log ε|) = ε ^ (-a)`. -/
theorem exp_mul_abs_log_eq_rpow (a : ℝ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Real.exp (a * |Real.log ε|) = ε ^ (-a) := by
  rw [abs_of_nonpos (Real.log_nonpos hε.1.le hε.2), Real.rpow_def_of_pos hε.1]; congr 1; ring

/-- For every `a : ℝ`, `ε ↦ Real.exp (a * |Real.log ε|)` is a moderate net. -/
theorem isModerateNet_exp_mul_abs_log (a : ℝ) :
    IsModerateNet (fun ε ↦ Real.exp (a * |Real.log ε|)) := by
  refine ⟨Nat.ceil (max a 0), 1, one_pos, fun ε hε ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, exp_mul_abs_log_eq_rpow a hε, one_mul,
    ← Real.rpow_intCast ε (-(Nat.ceil (max a 0) : ℤ))]
  exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2
    (by push_cast; linarith [Nat.le_ceil (max a 0), le_max_left a 0])

/-- If `v` is shifted-logarithmically moderate, then `ε ↦ Real.exp (T * ‖v ε‖)` is moderate. -/
theorem isModerateNet_exp_mul_norm_of_isLogModerateOneAddNet (T : ℝ) {v : ℝ → F}
    (hv : IsLogModerateOneAddNet v) : IsModerateNet (fun ε ↦ Real.exp (T * ‖v ε‖)) := by
  by_cases hT : T ≤ 0
  · refine ⟨0, 1, one_pos, fun ε _ ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hT (norm_nonneg _))
  · obtain ⟨c, hc, hbd⟩ := hv
    refine ⟨Nat.ceil (T * c), Real.exp (T * c), Real.exp_pos _, fun ε hε ↦ ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (T * ‖v ε‖) ≤ Real.exp (T * c + T * c * |Real.log ε|) :=
          Real.exp_le_exp.mpr (by nlinarith [hbd ε hε])
      _ = Real.exp (T * c) * ε ^ (-(T * c)) := by rw [Real.exp_add, exp_mul_abs_log_eq_rpow _ hε]
      _ ≤ Real.exp (T * c) * ε ^ (-(Nat.ceil (T * c) : ℤ)) := by
          rw [← Real.rpow_intCast ε (-(Nat.ceil (T * c) : ℤ))]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2
            (by push_cast; linarith [Nat.le_ceil (T * c)])) (Real.exp_pos _).le

/-- If `v` is logarithmically moderate, then `ε ↦ Real.exp (T * ‖v ε‖)` is moderate. -/
theorem isModerateNet_exp_mul_norm_of_isLogModerateNet (T : ℝ) {v : ℝ → F}
    (hv : IsLogModerateNet v) : IsModerateNet (fun ε ↦ Real.exp (T * ‖v ε‖)) :=
  isModerateNet_exp_mul_norm_of_isLogModerateOneAddNet T hv.isLogModerateOneAddNet

theorem isModerateNet_zero : IsModerateNet (0 : ℝ → F) := ⟨0, 1, one_pos, fun _ _ ↦ by simp⟩

theorem isModerateNet_const (x : F) : IsModerateNet (fun _ : ℝ ↦ x) :=
  ⟨0, ‖x‖ + 1, by positivity, fun _ _ ↦ by simp⟩

theorem IsModerateNet.mono_norm {G : Type*} [NormedAddCommGroup G] {v : ℝ → F} {w : ℝ → G}
    (hv : IsModerateNet v) (h : ∀ ε ∈ Ioc (0 : ℝ) 1, ‖w ε‖ ≤ ‖v ε‖) : IsModerateNet w :=
  isModerateNet_iff_modBd.mpr ((isModerateNet_iff_modBd.mp hv).mono_le fun ε hε _ _ ↦ h ε hε)

theorem IsModerateNet.norm {v : ℝ → F} (hv : IsModerateNet v) : IsModerateNet (fun ε ↦ ‖v ε‖) :=
  hv.mono_norm fun _ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]

theorem IsModerateNet.add {u v : ℝ → F} (hu : IsModerateNet u) (hv : IsModerateNet v) :
    IsModerateNet (u + v) := isModerateNet_iff_modBd.mpr ((modBd_add (isModerateNet_iff_modBd.mp hu)
  (isModerateNet_iff_modBd.mp hv)).mono_le fun ε _ _ _ ↦ norm_add_le (u ε) (v ε))

theorem IsModerateNet.neg {v : ℝ → F} (hv : IsModerateNet v) : IsModerateNet (-v) :=
  hv.mono_norm fun _ _ ↦ by simp

theorem IsModerateNet.sub {u v : ℝ → F} (hu : IsModerateNet u) (hv : IsModerateNet v) :
    IsModerateNet (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsModerateNet.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (a : 𝕜) {v : ℝ → F} (hv : IsModerateNet v) : IsModerateNet (a • v) :=
  isModerateNet_iff_modBd.mpr ((modBd_const_mul (norm_nonneg a)
    (isModerateNet_iff_modBd.mp hv)).mono_le fun ε _ _ _ ↦ norm_smul_le a (v ε))

theorem IsModerateNet.smul_net {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {a : ℝ → 𝕜} {v : ℝ → F} (ha : IsModerateNet a) (hv : IsModerateNet v) :
    IsModerateNet (fun ε ↦ a ε • v ε) := isModerateNet_iff_modBd.mpr (modBd_mul zero_le_one
  (fun ε _ _ _ ↦ by simpa using norm_smul_le (a ε) (v ε)) (fun _ _ ↦ norm_nonneg _)
  (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp ha) (isModerateNet_iff_modBd.mp hv))

theorem IsModerateNet.sum {ι : Type*} (s : Finset ι) {v : ι → ℝ → F}
    (hv : ∀ i ∈ s, IsModerateNet (v i)) : IsModerateNet (∑ i ∈ s, v i) := by
  classical
  exact Finset.sum_induction v (fun w ↦ IsModerateNet w)
    (fun _ _ ↦ IsModerateNet.add) isModerateNet_zero hv

theorem IsModerateNet.mul {R : Type*} [NormedRing R] {u v : ℝ → R}
    (hu : IsModerateNet u) (hv : IsModerateNet v) : IsModerateNet (u * v) :=
  isModerateNet_iff_modBd.mpr (modBd_mul zero_le_one
    (fun ε _ _ _ ↦ by simpa using norm_mul_le (u ε) (v ε)) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hu) (isModerateNet_iff_modBd.mp hv))

theorem IsModerateNet.bilinear {𝕜 F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃)
    {u : ℝ → F₁} {v : ℝ → F₂} (hu : IsModerateNet u) (hv : IsModerateNet v) :
    IsModerateNet (fun ε ↦ B (u ε) (v ε)) := isModerateNet_iff_modBd.mpr
  (modBd_mul (norm_nonneg B) (fun ε _ _ _ ↦ B.le_opNorm₂ (u ε) (v ε)) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hu) (isModerateNet_iff_modBd.mp hv))

theorem isNegligibleNet_zero : IsNegligibleNet (0 : ℝ → F) :=
  fun _ ↦ ⟨1, one_pos, fun _ hε ↦ by simpa using pow_nonneg hε.1.le _⟩

theorem IsNegligibleNet.mono_norm {G : Type*} [NormedAddCommGroup G] {v : ℝ → F} {w : ℝ → G}
    (hv : IsNegligibleNet v) (h : ∀ ε ∈ Ioc (0 : ℝ) 1, ‖w ε‖ ≤ ‖v ε‖) : IsNegligibleNet w :=
  isNegligibleNet_iff_negBd.mpr ((isNegligibleNet_iff_negBd.mp hv).mono_le fun ε hε _ _ ↦ h ε hε)

theorem IsNegligibleNet.norm {v : ℝ → F} (hv : IsNegligibleNet v) :
    IsNegligibleNet (fun ε ↦ ‖v ε‖) :=
  hv.mono_norm fun _ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]

theorem IsNegligibleNet.add {u v : ℝ → F} (hu : IsNegligibleNet u) (hv : IsNegligibleNet v) :
    IsNegligibleNet (u + v) := isNegligibleNet_iff_negBd.mpr ((negBd_add
  (isNegligibleNet_iff_negBd.mp hu) (isNegligibleNet_iff_negBd.mp hv)).mono_le
  fun ε _ _ _ ↦ norm_add_le (u ε) (v ε))

theorem IsNegligibleNet.neg {v : ℝ → F} (hv : IsNegligibleNet v) : IsNegligibleNet (-v) :=
  hv.mono_norm fun _ _ ↦ by simp

theorem IsNegligibleNet.sub {u v : ℝ → F} (hu : IsNegligibleNet u) (hv : IsNegligibleNet v) :
    IsNegligibleNet (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsNegligibleNet.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (a : 𝕜) {v : ℝ → F} (hv : IsNegligibleNet v) : IsNegligibleNet (a • v) :=
  isNegligibleNet_iff_negBd.mpr ((negBd_const_mul (norm_nonneg a)
    (isNegligibleNet_iff_negBd.mp hv)).mono_le fun ε _ _ _ ↦ norm_smul_le a (v ε))

theorem IsNegligibleNet.sum {ι : Type*} (s : Finset ι) {v : ι → ℝ → F}
    (hv : ∀ i ∈ s, IsNegligibleNet (v i)) : IsNegligibleNet (∑ i ∈ s, v i) := by
  classical
  exact Finset.sum_induction v (fun w ↦ IsNegligibleNet w)
    (fun _ _ ↦ IsNegligibleNet.add) isNegligibleNet_zero hv

/-- Ideal property: moderate scalar net times negligible net is negligible. -/
theorem IsModerateNet.smul_isNegligibleNet {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {a : ℝ → 𝕜} {v : ℝ → F} (ha : IsModerateNet a) (hv : IsNegligibleNet v) :
    IsNegligibleNet (fun ε ↦ a ε • v ε) := isNegligibleNet_iff_negBd.mpr
  (negBd_mul_right zero_le_one (fun ε _ _ _ ↦ by simpa using norm_smul_le (a ε) (v ε))
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp ha)
    (isNegligibleNet_iff_negBd.mp hv))

/-- Ideal property: negligible scalar net times moderate net is negligible. -/
theorem IsNegligibleNet.smul_isModerateNet {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] {a : ℝ → 𝕜} {v : ℝ → F} (ha : IsNegligibleNet a) (hv : IsModerateNet v) :
    IsNegligibleNet (fun ε ↦ a ε • v ε) := isNegligibleNet_iff_negBd.mpr
  (negBd_mul_right zero_le_one (fun ε _ _ _ ↦ by rw [one_mul, mul_comm]; exact norm_smul_le _ _)
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hv)
    (isNegligibleNet_iff_negBd.mp ha))

theorem IsModerateNet.mul_isNegligibleNet {R : Type*} [NormedRing R] {u v : ℝ → R}
    (hu : IsModerateNet u) (hv : IsNegligibleNet v) : IsNegligibleNet (u * v) :=
  isNegligibleNet_iff_negBd.mpr (negBd_mul_right zero_le_one
    (fun ε _ _ _ ↦ by simpa using norm_mul_le (u ε) (v ε)) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hu) (isNegligibleNet_iff_negBd.mp hv))

theorem IsNegligibleNet.mul_isModerateNet {R : Type*} [NormedRing R] {u v : ℝ → R}
    (hu : IsNegligibleNet u) (hv : IsModerateNet v) : IsNegligibleNet (u * v) :=
  isNegligibleNet_iff_negBd.mpr (negBd_mul_right zero_le_one
    (fun ε _ _ _ ↦ by rw [one_mul, mul_comm]; exact norm_mul_le (u ε) (v ε))
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (isModerateNet_iff_modBd.mp hv) (isNegligibleNet_iff_negBd.mp hu))

theorem isLogModerateNet_zero : IsLogModerateNet (0 : ℝ → F) := ⟨1, one_pos, fun _ _ ↦ by simp⟩

theorem IsLogModerateNet.add {u v : ℝ → F} (hu : IsLogModerateNet u) (hv : IsLogModerateNet v) :
    IsLogModerateNet (u + v) := let ⟨c₁, hc₁, h₁⟩ := hu; let ⟨c₂, hc₂, h₂⟩ := hv
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε ↦
    (norm_add_le _ _).trans ((add_le_add (h₁ ε hε) (h₂ ε hε)).trans (by rw [add_mul]))⟩

theorem IsLogModerateNet.neg {v : ℝ → F} (hv : IsLogModerateNet v) : IsLogModerateNet (-v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε ↦ by simpa using hbd ε hε⟩

theorem IsLogModerateNet.sub {u v : ℝ → F} (hu : IsLogModerateNet u) (hv : IsLogModerateNet v) :
    IsLogModerateNet (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsLogModerateNet.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (a : 𝕜) {v : ℝ → F} (hv : IsLogModerateNet v) : IsLogModerateNet (a • v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨(‖a‖ + 1) * c, by positivity, fun ε hε ↦ by
    calc ‖(a • v) ε‖ ≤ ‖a‖ * ‖v ε‖ := norm_smul_le _ _
      _ ≤ (‖a‖ + 1) * (c * |Real.log ε|) :=
          mul_le_mul (by linarith) (hbd ε hε) (norm_nonneg _) (by positivity)
      _ = (‖a‖ + 1) * c * |Real.log ε| := by ring⟩

theorem isLogModerateOneAddNet_zero : IsLogModerateOneAddNet (0 : ℝ → F) :=
  ⟨1, one_pos, fun _ _ ↦ by simp only [Pi.zero_apply, norm_zero, one_mul]; positivity⟩

theorem isLogModerateOneAddNet_const (x : F) : IsLogModerateOneAddNet (fun _ : ℝ ↦ x) :=
  (isBoundedNet_iff.mpr ⟨‖x‖ + 1, by positivity, fun _ _ ↦ by linarith⟩).isLogModerateOneAddNet

theorem IsLogModerateOneAddNet.add {u v : ℝ → F} (hu : IsLogModerateOneAddNet u)
    (hv : IsLogModerateOneAddNet v) : IsLogModerateOneAddNet (u + v) :=
  let ⟨c₁, hc₁, h₁⟩ := hu; let ⟨c₂, hc₂, h₂⟩ := hv
  ⟨c₁ + c₂, add_pos hc₁ hc₂, fun ε hε ↦
    (norm_add_le _ _).trans ((add_le_add (h₁ ε hε) (h₂ ε hε)).trans (by rw [add_mul]))⟩

theorem IsLogModerateOneAddNet.neg {v : ℝ → F} (hv : IsLogModerateOneAddNet v) :
    IsLogModerateOneAddNet (-v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε ↦ by simpa using hbd ε hε⟩

theorem IsLogModerateOneAddNet.sub {u v : ℝ → F} (hu : IsLogModerateOneAddNet u)
    (hv : IsLogModerateOneAddNet v) : IsLogModerateOneAddNet (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsLogModerateOneAddNet.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (a : 𝕜) {v : ℝ → F} (hv : IsLogModerateOneAddNet v) : IsLogModerateOneAddNet (a • v) :=
  let ⟨c, hc, hbd⟩ := hv; ⟨(‖a‖ + 1) * c, by positivity, fun ε hε ↦ by
    calc ‖(a • v) ε‖ ≤ ‖a‖ * ‖v ε‖ := norm_smul_le _ _
      _ ≤ (‖a‖ + 1) * (c * (1 + |Real.log ε|)) :=
          mul_le_mul (by linarith) (hbd ε hε) (norm_nonneg _) (by positivity)
      _ = (‖a‖ + 1) * c * (1 + |Real.log ε|) := by ring⟩

section OperatorFamilies

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A moderate continuous linear operator family maps moderate nets to moderate nets. -/
theorem IsModerateNet.clm_apply {L : ℝ → X →L[𝕜] Y} {v : ℝ → X}
    (hL : IsModerateNet L) (hv : IsModerateNet v) : IsModerateNet (fun ε ↦ L ε (v ε)) :=
  isModerateNet_iff_modBd.mpr (modBd_mul zero_le_one
    (fun ε _ _ _ ↦ by simpa using (L ε).le_opNorm (v ε)) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hL) (isModerateNet_iff_modBd.mp hv))

/-- A moderate continuous linear operator family maps negligible nets to negligible nets. -/
theorem IsModerateNet.clm_apply_negligible {L : ℝ → X →L[𝕜] Y} {v : ℝ → X}
    (hL : IsModerateNet L) (hv : IsNegligibleNet v) : IsNegligibleNet (fun ε ↦ L ε (v ε)) :=
  isNegligibleNet_iff_negBd.mpr (negBd_mul_right zero_le_one
    (fun ε _ _ _ ↦ by simpa using (L ε).le_opNorm (v ε)) (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ norm_nonneg _) (isModerateNet_iff_modBd.mp hL) (isNegligibleNet_iff_negBd.mp hv))

/-- A negligible continuous linear operator family maps moderate nets to negligible nets. -/
theorem IsNegligibleNet.clm_apply_moderate {L : ℝ → X →L[𝕜] Y} {v : ℝ → X}
    (hL : IsNegligibleNet L) (hv : IsModerateNet v) : IsNegligibleNet (fun ε ↦ L ε (v ε)) :=
  isNegligibleNet_iff_negBd.mpr (negBd_mul_right zero_le_one
    (fun ε _ _ _ ↦ by rw [one_mul, mul_comm]; exact (L ε).le_opNorm (v ε))
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (isModerateNet_iff_modBd.mp hv) (isNegligibleNet_iff_negBd.mp hL))

/-- A uniformly bounded (`O(1)`) operator family maps moderate nets to moderate nets. -/
theorem IsBoundedNet.clm_apply_moderate {L : ℝ → X →L[𝕜] Y} {v : ℝ → X}
    (hL : IsBoundedNet L) (hv : IsModerateNet v) : IsModerateNet (fun ε ↦ L ε (v ε)) :=
  hL.isModerateNet.clm_apply hv

/-- A uniformly bounded (`O(1)`) operator family maps negligible nets to negligible nets. -/
theorem IsBoundedNet.clm_apply_negligible {L : ℝ → X →L[𝕜] Y} {v : ℝ → X}
    (hL : IsBoundedNet L) (hv : IsNegligibleNet v) : IsNegligibleNet (fun ε ↦ L ε (v ε)) :=
  hL.isModerateNet.clm_apply_negligible hv

end OperatorFamilies

end NormedNets

/-! ### 2. Smooth Spatial Nets -/

section LInftyLog

variable {E F : Type*} [NormedAddCommGroup F]

/-- Uniform `L^∞`-logarithmic moderateness: `‖v ε x‖ ≤ c * |Real.log ε|` on `Ioc 0 1 ×ˢ univ`. -/
def IsLogModerateLInftyNet (v : ℝ → E → F) : Prop :=
  ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * |Real.log ε|

theorem isLogModerateLInftyNet_def (v : ℝ → E → F) :
    IsLogModerateLInftyNet v =
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * |Real.log ε| := rfl

@[simp, grind =] theorem isLogModerateLInftyNet_iff {v : ℝ → E → F} :
    IsLogModerateLInftyNet v ↔
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : E, ‖v ε x‖ ≤ c * |Real.log ε| := Iff.rfl

theorem IsLogModerateLInftyNet.eval {v : ℝ → E → F} (hv : IsLogModerateLInftyNet v) (x : E) :
    IsLogModerateNet (fun ε ↦ v ε x) := let ⟨c, hc, hbd⟩ := hv; ⟨c, hc, fun ε hε ↦ hbd ε hε x⟩

end LInftyLog

section SmoothNets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth spatial net `v : ℝ → E → F` is `C^∞`-moderate on compacts. -/
def IsModerateSmoothNet (v : ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
    ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0,
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateSmoothNet_def (v : ℝ → E → F) :
    IsModerateSmoothNet v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ (-(N : ℤ))) := rfl

@[simp, grind =] theorem isModerateSmoothNet_iff {v : ℝ → E → F} :
    IsModerateSmoothNet v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- A smooth spatial net `v : ℝ → E → F` is `C^∞`-negligible on compacts. -/
def IsNegligibleSmoothNet (v : ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
    ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0,
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ q

theorem isNegligibleSmoothNet_def (v : ℝ → E → F) :
    IsNegligibleSmoothNet v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ q) := rfl

@[simp, grind =] theorem isNegligibleSmoothNet_iff {v : ℝ → E → F} :
    IsNegligibleSmoothNet v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε) x‖ ≤ c * ε ^ q := Iff.rfl

theorem IsNegligibleSmoothNet.isModerateSmoothNet {v : ℝ → E → F}
    (hv : IsNegligibleSmoothNet v) : IsModerateSmoothNet v :=
  ⟨hv.1, fun K hK k ↦ NegBd.to_modBd (hv.2 K hK k)⟩

theorem IsModerateSmoothNet.eval {v : ℝ → E → F} (hv : IsModerateSmoothNet v) (x : E) :
    IsModerateNet (fun ε ↦ v ε x) := let ⟨N, c, hc, hbd⟩ := hv.2 {x} isCompact_singleton 0
  ⟨N, c, hc, fun ε hε ↦ by simpa [norm_iteratedFDeriv_zero] using hbd ε hε x rfl⟩

theorem IsNegligibleSmoothNet.eval {v : ℝ → E → F} (hv : IsNegligibleSmoothNet v) (x : E) :
    IsNegligibleNet (fun ε ↦ v ε x) := fun q ↦
  let ⟨c, hc, hbd⟩ := hv.2 {x} isCompact_singleton 0 q
  ⟨c, hc, fun ε hε ↦ by simpa [norm_iteratedFDeriv_zero] using hbd ε hε x rfl⟩

theorem isModerateSmoothNet_zero : IsModerateSmoothNet (0 : ℝ → E → F) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ ↦ ⟨0, 1, one_pos, fun _ _ _ _ ↦ by simp⟩⟩

theorem isModerateSmoothNet_of_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) :
    IsModerateSmoothNet (fun _ ↦ f) := ⟨fun _ _ ↦ hf, fun K hK k ↦ by
  have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ k f x‖) K :=
    (hf.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  exact ⟨0, max M 0 + 1, by positivity, fun _ _ x hx ↦ by
    simpa using (hM ⟨x, hx, rfl⟩).trans ((le_max_left M 0).trans (by linarith))⟩⟩

theorem isModerateSmoothNet_const (y : F) : IsModerateSmoothNet (fun _ : ℝ ↦ fun _ : E ↦ y) :=
  isModerateSmoothNet_of_contDiff contDiff_const

theorem IsModerateSmoothNet.add {u v : ℝ → E → F} (hu : IsModerateSmoothNet u)
    (hv : IsModerateSmoothNet v) : IsModerateSmoothNet (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), fun K hK k ↦
    (modBd_add (hu.2 K hK k) (hv.2 K hK k)).mono_le fun ε hε x _ ↦
      norm_iteratedFDeriv_add_le' (hu.1 ε hε) (hv.1 ε hε) k x⟩

theorem IsModerateSmoothNet.neg {v : ℝ → E → F} (hv : IsModerateSmoothNet v) :
    IsModerateSmoothNet (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, fun K hK k ↦ ModBd.mono_le (hv.2 K hK k) fun _ _ _ _ ↦ by
    change ‖iteratedFDeriv ℝ k (-v _) _‖ ≤ _; rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]⟩

theorem IsModerateSmoothNet.sub {u v : ℝ → E → F} (hu : IsModerateSmoothNet u)
    (hv : IsModerateSmoothNet v) : IsModerateSmoothNet (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsModerateSmoothNet.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (a : 𝕜) {v : ℝ → E → F}
    (hv : IsModerateSmoothNet v) : IsModerateSmoothNet (a • v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).const_smul a, fun K hK k ↦
    (modBd_const_mul (norm_nonneg a) (hv.2 K hK k)).mono_le fun ε hε x _ ↦
      (norm_iteratedFDeriv_const_smul_le' a (hv.1 ε hε) k x).le⟩

theorem IsModerateSmoothNet.smul_net {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {a : ℝ → 𝕜} {v : ℝ → E → F}
    (ha : IsModerateNet a) (hv : IsModerateSmoothNet v) :
    IsModerateSmoothNet (fun ε x ↦ a ε • v ε x) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).const_smul (a ε), fun K hK k ↦ modBd_mul zero_le_one (fun ε hε x _ ↦ by
    change ‖iteratedFDeriv ℝ k (a ε • v ε) x‖ ≤ _
    rw [norm_iteratedFDeriv_const_smul_le' (a ε) (hv.1 ε hε) k x, one_mul])
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    (let ⟨N, c, hc, h⟩ := ha; ⟨N, c, hc, fun ε hε _ _ ↦ h ε hε⟩) (hv.2 K hK k)⟩

theorem IsModerateSmoothNet.smul_smooth {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {a : ℝ → E → 𝕜} {v : ℝ → E → F}
    (ha : IsModerateSmoothNet a) (hv : IsModerateSmoothNet v) :
    IsModerateSmoothNet (fun ε x ↦ a ε x • v ε x) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).smul (hv.1 ε hε), fun K hK k ↦
    (modBd_leibniz (fun i _ ↦ ha.2 K hK i) (fun i _ ↦ hv.2 K hK i)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)).mono_le fun ε hε x _ ↦
        norm_iteratedFDeriv_smul_le (ha.1 ε hε) (hv.1 ε hε) x (by simp)⟩

theorem IsModerateSmoothNet.mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {u v : ℝ → E → R} (hu : IsModerateSmoothNet u) (hv : IsModerateSmoothNet v) :
    IsModerateSmoothNet (u * v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).mul (hv.1 ε hε), fun K hK k ↦
    (modBd_leibniz (fun i _ ↦ hu.2 K hK i) (fun i _ ↦ hv.2 K hK i)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)).mono_le fun ε hε x _ ↦
        norm_iteratedFDeriv_mul_le (hu.1 ε hε) (hv.1 ε hε) x (by simp)⟩

theorem IsModerateSmoothNet.sum {ι : Type*} (s : Finset ι) {v : ι → ℝ → E → F}
    (hv : ∀ i ∈ s, IsModerateSmoothNet (v i)) : IsModerateSmoothNet (∑ i ∈ s, v i) := by
  classical
  exact Finset.sum_induction v (fun w ↦ IsModerateSmoothNet w)
    (fun _ _ ↦ IsModerateSmoothNet.add) isModerateSmoothNet_zero hv

theorem isNegligibleSmoothNet_zero : IsNegligibleSmoothNet (0 : ℝ → E → F) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ q ↦
    ⟨1, one_pos, fun _ hε _ _ ↦ by simpa using pow_nonneg hε.1.le q⟩⟩

theorem IsNegligibleSmoothNet.add {u v : ℝ → E → F} (hu : IsNegligibleSmoothNet u)
    (hv : IsNegligibleSmoothNet v) : IsNegligibleSmoothNet (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), fun K hK k ↦
    (negBd_add (hu.2 K hK k) (hv.2 K hK k)).mono_le fun ε hε x _ ↦
      norm_iteratedFDeriv_add_le' (hu.1 ε hε) (hv.1 ε hε) k x⟩

theorem IsNegligibleSmoothNet.neg {v : ℝ → E → F} (hv : IsNegligibleSmoothNet v) :
    IsNegligibleSmoothNet (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, fun K hK k ↦ NegBd.mono_le (hv.2 K hK k) fun _ _ _ _ ↦ by
    change ‖iteratedFDeriv ℝ k (-v _) _‖ ≤ _; rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]⟩

theorem IsNegligibleSmoothNet.sub {u v : ℝ → E → F} (hu : IsNegligibleSmoothNet u)
    (hv : IsNegligibleSmoothNet v) : IsNegligibleSmoothNet (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsNegligibleSmoothNet.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (a : 𝕜) {v : ℝ → E → F}
    (hv : IsNegligibleSmoothNet v) : IsNegligibleSmoothNet (a • v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).const_smul a, fun K hK k ↦
    (negBd_const_mul (norm_nonneg a) (hv.2 K hK k)).mono_le fun ε hε x _ ↦
      (norm_iteratedFDeriv_const_smul_le' a (hv.1 ε hε) k x).le⟩

/-- Ideal property: moderate smooth net times negligible smooth net is negligible. -/
theorem IsModerateSmoothNet.smul_isNegligibleSmoothNet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {a : ℝ → E → 𝕜}
    {v : ℝ → E → F} (ha : IsModerateSmoothNet a) (hv : IsNegligibleSmoothNet v) :
    IsNegligibleSmoothNet (fun ε x ↦ a ε x • v ε x) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).smul (hv.1 ε hε), fun K hK k ↦
    (negBd_leibniz_right (fun i _ ↦ ha.2 K hK i) (fun i _ ↦ hv.2 K hK i)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)).mono_le fun ε hε x _ ↦
        norm_iteratedFDeriv_smul_le (ha.1 ε hε) (hv.1 ε hε) x (by simp)⟩

/-- Ideal property: negligible smooth net times moderate smooth net is negligible. -/
theorem IsNegligibleSmoothNet.smul_isModerateSmoothNet {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {a : ℝ → E → 𝕜}
    {v : ℝ → E → F} (ha : IsNegligibleSmoothNet a) (hv : IsModerateSmoothNet v) :
    IsNegligibleSmoothNet (fun ε x ↦ a ε x • v ε x) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).smul (hv.1 ε hε), fun K hK k ↦
    (negBd_leibniz_right (fun i _ ↦ hv.2 K hK i) (fun i _ ↦ ha.2 K hK i)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)).mono_le fun ε hε x _ ↦ by
        refine (norm_iteratedFDeriv_smul_le (ha.1 ε hε) (hv.1 ε hε) x (by simp)).trans_eq ?_
        rw [← Finset.sum_range_reflect (fun i ↦ (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (v ε) x‖ * ‖iteratedFDeriv ℝ (k - i) (a ε) x‖) (k + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hv_eq : ∀ m n : ℕ, m = n →
            ‖iteratedFDeriv ℝ m (v ε) x‖ = ‖iteratedFDeriv ℝ n (v ε) x‖ := by rintro m _ rfl; rfl
        have ha_eq : ∀ m n : ℕ, m = n →
            ‖iteratedFDeriv ℝ m (a ε) x‖ = ‖iteratedFDeriv ℝ n (a ε) x‖ := by rintro m _ rfl; rfl
        rw [hv_eq _ _ (show k + 1 - 1 - i = k - i by omega),
          ha_eq _ _ (show k - (k + 1 - 1 - i) = i by omega),
          show k.choose (k + 1 - 1 - i) = k.choose i by
            rw [show k + 1 - 1 - i = k - i by omega, Nat.choose_symm hik]]
        ring⟩

theorem IsModerateSmoothNet.iteratedFDeriv_net {v : ℝ → E → F} (hv : IsModerateSmoothNet v)
    (k : ℕ) : IsModerateSmoothNet (fun ε x ↦ iteratedFDeriv ℝ k (v ε) x) :=
  ⟨fun ε hε ↦ _root_.ContDiff.iteratedFDeriv_right (hv.1 ε hε) (by simp), fun K hK j ↦
    let ⟨N, c, hc, hbd⟩ := hv.2 K hK (j + k)
    ⟨N, c, hc, fun ε hε x hx ↦ by
      simpa only [norm_iteratedFDeriv_iteratedFDeriv] using hbd ε hε x hx⟩⟩

theorem IsNegligibleSmoothNet.iteratedFDeriv_net {v : ℝ → E → F} (hv : IsNegligibleSmoothNet v)
    (k : ℕ) : IsNegligibleSmoothNet (fun ε x ↦ iteratedFDeriv ℝ k (v ε) x) :=
  ⟨fun ε hε ↦ _root_.ContDiff.iteratedFDeriv_right (hv.1 ε hε) (by simp), fun K hK j q ↦
    let ⟨c, hc, hbd⟩ := hv.2 K hK (j + k) q
    ⟨c, hc, fun ε hε x hx ↦ by
      simpa only [norm_iteratedFDeriv_iteratedFDeriv] using hbd ε hε x hx⟩⟩

section CoordinateDeriv

variable {n : ℕ}

/-- On `ℝⁿ`, `C^∞`-moderateness is equivalent to uniform moderateness of all coordinate
partial derivatives `coordinateDeriv α (v ε)` on compact sets. -/
theorem isModerateSmoothNet_iff_coordinateDeriv {v : ℝ → CoordinateSpace n → F} :
    IsModerateSmoothNet v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α : List (Fin n),
        ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K,
          ‖coordinateDeriv α (v ε) x‖ ≤ c * ε ^ (-(N : ℤ)) := by
  refine ⟨fun hv ↦ ⟨hv.1, fun K hK α ↦ let ⟨N, c, hcp, hbd⟩ := hv.2 K hK α.length
    ⟨N, c, hcp, fun ε hε x hx ↦ (norm_coordinateDeriv_le α (contDiff_infty.1 (hv.1 ε hε) _) x).trans
      (hbd ε hε x hx)⟩⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, fun K hK k ↦ ?_⟩⟩
  obtain ⟨N, c, hcp, hcomb⟩ := combine_moderate_finset (Finset.univ : Finset (Fin k → Fin n))
    (fun r _ N N' c c' hc0 hNN hcc hP ε hε x hx ↦ (hP ε hε x hx).trans (mul_le_mul hcc
      (zpow_neg_mono hε hNN) (zpow_nonneg hε.1.le _) (hc0.trans hcc)))
    (fun r _ ↦ hc K hK (List.ofFn r))
  refine ⟨N, ((Finset.univ : Finset (Fin k → Fin n)).card : ℝ) * c + 1, by positivity,
    fun ε hε x hx ↦ ?_⟩
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1 (hs ε hε) _) x).trans ?_
  refine (Finset.sum_le_sum fun r _ ↦ hcomb r (Finset.mem_univ r) ε hε x hx).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hε.1.le _)

/-- On `ℝⁿ`, `C^∞`-negligibility is equivalent to uniform negligibility of all coordinate
partial derivatives `coordinateDeriv α (v ε)` on compact sets. -/
theorem isNegligibleSmoothNet_iff_coordinateDeriv {v : ℝ → CoordinateSpace n → F} :
    IsNegligibleSmoothNet v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (v ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α : List (Fin n), ∀ q : ℕ,
        ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖coordinateDeriv α (v ε) x‖ ≤ c * ε ^ q := by
  refine ⟨fun hv ↦ ⟨hv.1, fun K hK α q ↦ let ⟨c, hcp, hbd⟩ := hv.2 K hK α.length q
    ⟨c, hcp, fun ε hε x hx ↦ (norm_coordinateDeriv_le α (contDiff_infty.1 (hv.1 ε hε) _) x).trans
      (hbd ε hε x hx)⟩⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, fun K hK k q ↦ ?_⟩⟩
  obtain ⟨c, hcp, hcomb⟩ := combine_finset_pos (Finset.univ : Finset (Fin k → Fin n))
    (fun r _ _ _ _ hcc hP ε hε x hx ↦ (hP ε hε x hx).trans (mul_le_mul_of_nonneg_right hcc
      (pow_nonneg hε.1.le q))) (fun r _ ↦ hc K hK (List.ofFn r) q)
  refine ⟨((Finset.univ : Finset (Fin k → Fin n)).card : ℝ) * c + 1, by positivity,
    fun ε hε x hx ↦ ?_⟩
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1 (hs ε hε) _) x).trans ?_
  refine (Finset.sum_le_sum fun r _ ↦ hcomb r (Finset.mem_univ r) ε hε x hx).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hε.1.le q)

theorem IsModerateSmoothNet.coordinateDeriv {v : ℝ → CoordinateSpace n → F}
    (hv : IsModerateSmoothNet v) (α : List (Fin n)) :
    IsModerateSmoothNet (fun ε ↦ coordinateDeriv α (v ε)) := by
  rw [isModerateSmoothNet_iff_coordinateDeriv] at hv ⊢
  exact ⟨fun ε hε ↦ (hv.1 ε hε).coordinateDeriv α, fun K hK β ↦ by
    simpa only [← coordinateDeriv_append] using hv.2 K hK (β ++ α)⟩

theorem IsNegligibleSmoothNet.coordinateDeriv {v : ℝ → CoordinateSpace n → F}
    (hv : IsNegligibleSmoothNet v) (α : List (Fin n)) :
    IsNegligibleSmoothNet (fun ε ↦ coordinateDeriv α (v ε)) := by
  rw [isNegligibleSmoothNet_iff_coordinateDeriv] at hv ⊢
  exact ⟨fun ε hε ↦ (hv.1 ε hε).coordinateDeriv α, fun K hK β q ↦ by
    simpa only [← coordinateDeriv_append] using hv.2 K hK (β ++ α) q⟩

end CoordinateDeriv

end SmoothNets

end VeryWeakSolution
