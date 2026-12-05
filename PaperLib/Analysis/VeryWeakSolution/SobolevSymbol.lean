module

public import PaperLib.Analysis.VeryWeakSolution.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Very Weak Solutions: Time-Dependent, Sobolev, and Symbol Nets

Reusable Layer 3 foundations for Colombeau-style nets `ε ∈ Set.Ioc (0 : ℝ) 1` across
time-dependent smooth spaces `C([0, T], C^∞)` and `C^∞([0, T] × E)`, Bessel-potential Sobolev
spaces `H^{s}(E, F)` and `C([0, T], H^s)`, Hörmander symbol classes `S^m_{1,0}` and
`C([0, T], S^m_{1,0})`, and non-vacuity/separation witnesses on `[Nontrivial]` carriers.

## Main declarations

* Time-dependent smooth nets: `VeryWeakSolution.IsModerateTimeSmoothNet`,
  `VeryWeakSolution.IsNegligibleTimeSmoothNet`,
  `VeryWeakSolution.IsModerateSpaceTimeSmoothNet`,
  `VeryWeakSolution.IsNegligibleSpaceTimeSmoothNet`.
* Bessel-potential Sobolev nets: `VeryWeakSolution.IsModerateSobolevNet`,
  `VeryWeakSolution.IsNegligibleSobolevNet`, `VeryWeakSolution.IsModerateTimeSobolevNet`,
  `VeryWeakSolution.IsNegligibleTimeSobolevNet`,
  `VeryWeakSolution.isModerateTimeSobolevNet_iff_sSup`.
* Hörmander symbol nets `S^m_{1,0}`: `VeryWeakSolution.IsModerateSymbolNet`,
  `VeryWeakSolution.IsNegligibleSymbolNet`, `VeryWeakSolution.IsModerateTimeSymbolNet`,
  `VeryWeakSolution.IsNegligibleTimeSymbolNet`, `VeryWeakSolution.IsModerateSymbolNet.comp`,
  `VeryWeakSolution.IsModerateSmoothNet.to_symbolNet`.
* Non-vacuity and separation witnesses on `[Nontrivial]` carriers:
  `VeryWeakSolution.exists_isModerateNet_and_not`,
  `VeryWeakSolution.exists_isNegligibleNet_and_not`,
  `VeryWeakSolution.exists_isLogModerateNet_and_not`,
  `VeryWeakSolution.exists_isModerateSmoothNet_and_not`,
  `VeryWeakSolution.exists_isModerateTimeSmoothNet_and_not`,
  `VeryWeakSolution.exists_isModerateSobolevNet_and_not`,
  `VeryWeakSolution.exists_isModerateSymbolNet_and_not`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ContDiff Topology BesselPotentialSpace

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

private lemma modBd_time_add {T : ℝ} {E : Type*} {K : Set E} {f g h : ℝ → ℝ → E → ℝ}
    (h1 : ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      f ε t x ≤ c * ε ^ (-(N : ℤ)))
    (h2 : ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      g ε t x ≤ c * ε ^ (-(N : ℤ)))
    (hle : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, h ε t x ≤ f ε t x + g ε t x) :
    ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      h ε t x ≤ c * ε ^ (-(N : ℤ)) :=
  let ⟨N, c, hc, hbd⟩ := (modBd_add (S := Icc 0 T ×ˢ K)
    (let ⟨N, c, hc, h'⟩ := h1; ⟨N, c, hc, fun ε hε p hp ↦ h' ε hε p.1 hp.1 p.2 hp.2⟩)
    (let ⟨N, c, hc, h'⟩ := h2; ⟨N, c, hc, fun ε hε p hp ↦ h' ε hε p.1 hp.1 p.2 hp.2⟩)).mono_le
      fun ε hε p hp ↦ hle ε hε p.1 hp.1 p.2 hp.2
  ⟨N, c, hc, fun ε hε t ht x hx ↦ hbd ε hε (t, x) ⟨ht, hx⟩⟩

private lemma negBd_time_add {T : ℝ} {E : Type*} {K : Set E} {f g h : ℝ → ℝ → E → ℝ}
    (h1 : ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, f ε t x ≤ c * ε ^ q)
    (h2 : ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, g ε t x ≤ c * ε ^ q)
    (hle : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, h ε t x ≤ f ε t x + g ε t x) :
    ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, h ε t x ≤ c * ε ^ q := fun q ↦
  let ⟨c, hc, hbd⟩ := ((negBd_add (S := Icc 0 T ×ˢ K)
    (fun r ↦ let ⟨c, hc, h'⟩ := h1 r; ⟨c, hc, fun ε hε p hp ↦ h' ε hε p.1 hp.1 p.2 hp.2⟩)
    (fun r ↦ let ⟨c, hc, h'⟩ := h2 r; ⟨c, hc, fun ε hε p hp ↦ h' ε hε p.1 hp.1 p.2 hp.2⟩)).mono_le
      fun ε hε p hp ↦ hle ε hε p.1 hp.1 p.2 hp.2) q
  ⟨c, hc, fun ε hε t ht x hx ↦ hbd ε hε (t, x) ⟨ht, hx⟩⟩


/-! ### 3. Time-Dependent Smooth Nets on `[0, T]` -/

section TimeSmoothNets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `C([0, T], C^∞)`-moderateness of a time-dependent spatial net `v : ℝ → ℝ → E → F`. -/
def IsModerateTimeSmoothNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
    ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateTimeSmoothNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsModerateTimeSmoothNet T v = ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ (-(N : ℤ))) := rfl

@[simp, grind =] theorem isModerateTimeSmoothNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsModerateTimeSmoothNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ (-(N : ℤ)) := Iff.rfl

/-- `C([0, T], C^∞)`-negligibility of a time-dependent spatial net `v : ℝ → ℝ → E → F`. -/
def IsNegligibleTimeSmoothNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
    ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0,
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ q

theorem isNegligibleTimeSmoothNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsNegligibleTimeSmoothNet T v = ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ q) := rfl

@[simp, grind =] theorem isNegligibleTimeSmoothNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsNegligibleTimeSmoothNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) ∧
      ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (v ε t) x‖ ≤ c * ε ^ q := Iff.rfl

/-- `C^∞([0, T] × E)`-moderateness of a space-time net `v : ℝ → ℝ → E → F`. -/
def IsModerateSpaceTimeSmoothNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε))) ∧
    ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateSpaceTimeSmoothNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsModerateSpaceTimeSmoothNet T v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε)))
      ∧ ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ (-(N : ℤ))) := rfl

@[simp, grind =] theorem isModerateSpaceTimeSmoothNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsModerateSpaceTimeSmoothNet T v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε)))
      ∧ ∀ K : Set E, IsCompact K → ∀ k : ℕ, ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- `C^∞([0, T] × E)`-negligibility of a space-time net `v : ℝ → ℝ → E → F`. -/
def IsNegligibleSpaceTimeSmoothNet (T : ℝ) (v : ℝ → ℝ → E → F) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε))) ∧
    ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ q

theorem isNegligibleSpaceTimeSmoothNet_def (T : ℝ) (v : ℝ → ℝ → E → F) :
    IsNegligibleSpaceTimeSmoothNet T v =
      ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε))) ∧
        ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
          ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ q) := rfl

@[simp, grind =] theorem isNegligibleSpaceTimeSmoothNet_iff {T : ℝ} {v : ℝ → ℝ → E → F} :
    IsNegligibleSpaceTimeSmoothNet T v ↔
      (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (Function.uncurry (v ε))) ∧
        ∀ K : Set E, IsCompact K → ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
          ∀ x ∈ K, ‖iteratedFDeriv ℝ k (Function.uncurry (v ε)) (t, x)‖ ≤ c * ε ^ q := Iff.rfl

private lemma timeSmooth_reg_add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : ∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (u ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u ε p.1) p.2) (Icc 0 T ×ˢ univ))
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) :
    ∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((u + v) ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k ((u + v) ε p.1) p.2)
        (Icc 0 T ×ˢ univ) := fun ε hε ↦
  ⟨fun t ht ↦ ((hu ε hε).1 t ht).add ((hv ε hε).1 t ht),
    fun k ↦ (((hu ε hε).2 k).add ((hv ε hε).2 k)).congr fun p hp ↦ by
      change iteratedFDeriv ℝ k (u ε p.1 + v ε p.1) p.2 = _
      exact iteratedFDeriv_add_apply (((hu ε hε).1 p.1 hp.1).of_le (by simp)).contDiffAt
        (((hv ε hε).1 p.1 hp.1).of_le (by simp)).contDiffAt⟩

private lemma timeSmooth_reg_neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : ∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (v ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (v ε p.1) p.2) (Icc 0 T ×ˢ univ)) :
    ∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((-v) ε t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k ((-v) ε p.1) p.2)
        (Icc 0 T ×ˢ univ) := fun ε hε ↦
  ⟨fun t ht ↦ ((hv ε hε).1 t ht).neg, fun k ↦ ((hv ε hε).2 k).neg.congr fun p _ ↦ by
    change iteratedFDeriv ℝ k (-v ε p.1) p.2 = _; simp [iteratedFDeriv_neg]⟩

theorem IsNegligibleTimeSmoothNet.isModerateTimeSmoothNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleTimeSmoothNet T v) : IsModerateTimeSmoothNet T v :=
  ⟨hv.1, fun K hK k ↦ let ⟨c, hc, hbd⟩ := hv.2 K hK k 0
    ⟨0, c, hc, fun ε hε t ht x hx ↦ by simpa using hbd ε hε t ht x hx⟩⟩

theorem IsNegligibleSpaceTimeSmoothNet.isModerateSpaceTimeSmoothNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleSpaceTimeSmoothNet T v) : IsModerateSpaceTimeSmoothNet T v :=
  ⟨hv.1, fun K hK k ↦ let ⟨c, hc, hbd⟩ := hv.2 K hK k 0
    ⟨0, c, hc, fun ε hε t ht x hx ↦ by simpa using hbd ε hε t ht x hx⟩⟩

theorem IsModerateSpaceTimeSmoothNet.isModerateTimeSmoothNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsModerateSpaceTimeSmoothNet T v) : IsModerateTimeSmoothNet T v :=
  ⟨fun ε hε ↦ ⟨fun _ _ ↦ (hv.1 ε hε).comp (contDiff_const.prodMk contDiff_id),
      fun k ↦ (_root_.ContDiff.continuous_iteratedFDeriv_prod_right (hv.1 ε hε) k
        (by simp)).continuousOn⟩,
    fun K hK k ↦ let ⟨N, c, hc, hbd⟩ := hv.2 K hK k; ⟨N, c, hc, fun ε hε t ht x hx ↦
      ((hv.1 ε hε).contDiffAt.norm_iteratedFDeriv_prod_right_le k (by simp)).trans
        (hbd ε hε t ht x hx)⟩⟩

theorem IsNegligibleSpaceTimeSmoothNet.isNegligibleTimeSmoothNet {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleSpaceTimeSmoothNet T v) : IsNegligibleTimeSmoothNet T v :=
  ⟨fun ε hε ↦ ⟨fun _ _ ↦ (hv.1 ε hε).comp (contDiff_const.prodMk contDiff_id),
      fun k ↦ (_root_.ContDiff.continuous_iteratedFDeriv_prod_right (hv.1 ε hε) k
        (by simp)).continuousOn⟩,
    fun K hK k q ↦ let ⟨c, hc, hbd⟩ := hv.2 K hK k q; ⟨c, hc, fun ε hε t ht x hx ↦
      ((hv.1 ε hε).contDiffAt.norm_iteratedFDeriv_prod_right_le k (by simp)).trans
        (hbd ε hε t ht x hx)⟩⟩

theorem IsModerateTimeSmoothNet.eval_time {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsModerateTimeSmoothNet T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsModerateSmoothNet (fun ε ↦ v ε t) :=
  isModerateSmoothNet_iff.mpr ⟨fun ε hε ↦ (hv.1 ε hε).1 t ht, fun K hK k ↦
    let ⟨N, c, hc, hbd⟩ := hv.2 K hK k; ⟨N, c, hc, fun ε hε x hx ↦ hbd ε hε t ht x hx⟩⟩

theorem IsNegligibleTimeSmoothNet.eval_time {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleTimeSmoothNet T v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsNegligibleSmoothNet (fun ε ↦ v ε t) :=
  isNegligibleSmoothNet_iff.mpr ⟨fun ε hε ↦ (hv.1 ε hε).1 t ht, fun K hK k q ↦
    let ⟨c, hc, hbd⟩ := hv.2 K hK k q; ⟨c, hc, fun ε hε x hx ↦ hbd ε hε t ht x hx⟩⟩

theorem IsModerateTimeSmoothNet.restrict_time {T T' : ℝ} (hTT' : T' ≤ T) {v : ℝ → ℝ → E → F}
    (hv : IsModerateTimeSmoothNet T v) : IsModerateTimeSmoothNet T' v :=
  ⟨fun ε hε ↦ ⟨fun t ht ↦ (hv.1 ε hε).1 t ⟨ht.1, ht.2.trans hTT'⟩,
      fun k ↦ ((hv.1 ε hε).2 k).mono (prod_mono_left (Icc_subset_Icc_right hTT'))⟩,
    fun K hK k ↦ let ⟨N, c, hc, hbd⟩ := hv.2 K hK k
      ⟨N, c, hc, fun ε hε t ht x hx ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩ x hx⟩⟩

theorem IsModerateSpaceTimeSmoothNet.restrict_time {T T' : ℝ} (hTT' : T' ≤ T) {v : ℝ → ℝ → E → F}
    (hv : IsModerateSpaceTimeSmoothNet T v) : IsModerateSpaceTimeSmoothNet T' v :=
  ⟨hv.1, fun K hK k ↦ let ⟨N, c, hc, hbd⟩ := hv.2 K hK k
    ⟨N, c, hc, fun ε hε t ht x hx ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩ x hx⟩⟩

theorem isModerateTimeSmoothNet_zero (T : ℝ) : IsModerateTimeSmoothNet T (0 : ℝ → ℝ → E → F) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ contDiff_const, fun _ ↦ by simpa using continuousOn_const⟩,
    fun _ _ _ ↦ ⟨0, 1, one_pos, fun _ _ _ _ _ _ ↦ by simp⟩⟩

theorem isModerateTimeSmoothNet_const (T : ℝ) (y : F) :
    IsModerateTimeSmoothNet T (fun _ _ : ℝ ↦ fun _ : E ↦ y) :=
  ((isModerateSpaceTimeSmoothNet_iff (E := E)).mpr ⟨fun _ _ ↦ contDiff_const, fun _ _ k ↦ by
    rcases k with _ | k
    · exact ⟨0, ‖y‖ + 1, by positivity, fun _ _ _ _ _ _ ↦ by simp⟩
    · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ ↦ by
        rw [show Function.uncurry (fun _ : ℝ ↦ fun _ : E ↦ y) = fun _ : ℝ × E ↦ y from rfl,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; norm_num⟩⟩
    ).isModerateTimeSmoothNet

theorem IsModerateTimeSmoothNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsModerateTimeSmoothNet T u) (hv : IsModerateTimeSmoothNet T v) :
    IsModerateTimeSmoothNet T (u + v) :=
  ⟨timeSmooth_reg_add hu.1 hv.1, fun K hK k ↦ modBd_time_add (hu.2 K hK k) (hv.2 K hK k)
    fun ε hε t ht x _ ↦ norm_iteratedFDeriv_add_le' ((hu.1 ε hε).1 t ht) ((hv.1 ε hε).1 t ht) k x⟩

theorem IsModerateTimeSmoothNet.neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsModerateTimeSmoothNet T v) : IsModerateTimeSmoothNet T (-v) :=
  ⟨timeSmooth_reg_neg hv.1, fun K hK k ↦ let ⟨N, c, hc, hbd⟩ := hv.2 K hK k
    ⟨N, c, hc, fun ε hε t ht x hx ↦ by
      change ‖iteratedFDeriv ℝ k (-v ε t) x‖ ≤ _
      rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hbd ε hε t ht x hx⟩⟩

theorem IsModerateTimeSmoothNet.sub {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsModerateTimeSmoothNet T u) (hv : IsModerateTimeSmoothNet T v) :
    IsModerateTimeSmoothNet T (u - v) := sub_eq_add_neg u v ▸ hu.add hv.neg

theorem IsModerateTimeSmoothNet.smul {T : ℝ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (a : 𝕜)
    {v : ℝ → ℝ → E → F} (hv : IsModerateTimeSmoothNet T v) :
    IsModerateTimeSmoothNet T (a • v) :=
  ⟨fun ε hε ↦ ⟨fun t ht ↦ ((hv.1 ε hε).1 t ht).const_smul a,
      fun k ↦ (((hv.1 ε hε).2 k).const_smul a).congr fun p hp ↦ by
        change iteratedFDeriv ℝ k (a • v ε p.1) p.2 = a • iteratedFDeriv ℝ k (v ε p.1) p.2
        exact iteratedFDeriv_const_smul_apply
          (((hv.1 ε hε).1 p.1 hp.1).of_le (by simp)).contDiffAt⟩,
    fun K hK k ↦ by
      obtain ⟨N, c, hc, hbd⟩ := (modBd_const_mul (norm_nonneg a) (S := Icc 0 T ×ˢ K)
        (let ⟨N, c, hc, h⟩ := hv.2 K hK k
          ; ⟨N, c, hc, fun ε hε p hp ↦ h ε hε p.1 hp.1 p.2 hp.2⟩)).mono_le
        fun ε hε p hp ↦ (norm_iteratedFDeriv_const_smul_le' a ((hv.1 ε hε).1 p.1 hp.1) k p.2).le
      exact ⟨N, c, hc, fun ε hε t ht x hx ↦ hbd ε hε (t, x) ⟨ht, hx⟩⟩⟩

theorem isNegligibleTimeSmoothNet_zero (T : ℝ) : IsNegligibleTimeSmoothNet T (0 : ℝ → ℝ → E → F) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ contDiff_const, fun _ ↦ by simpa using continuousOn_const⟩,
    fun _ _ _ q ↦ ⟨1, one_pos, fun _ hε _ _ _ _ ↦ by simpa using pow_nonneg hε.1.le q⟩⟩

theorem IsNegligibleTimeSmoothNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsNegligibleTimeSmoothNet T u) (hv : IsNegligibleTimeSmoothNet T v) :
    IsNegligibleTimeSmoothNet T (u + v) :=
  ⟨timeSmooth_reg_add hu.1 hv.1, fun K hK k ↦ negBd_time_add (hu.2 K hK k) (hv.2 K hK k)
    fun ε hε t ht x _ ↦ norm_iteratedFDeriv_add_le' ((hu.1 ε hε).1 t ht) ((hv.1 ε hε).1 t ht) k x⟩

theorem IsNegligibleTimeSmoothNet.neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleTimeSmoothNet T v) : IsNegligibleTimeSmoothNet T (-v) :=
  ⟨timeSmooth_reg_neg hv.1, fun K hK k q ↦ let ⟨c, hc, hbd⟩ := hv.2 K hK k q
    ⟨c, hc, fun ε hε t ht x hx ↦ by
      change ‖iteratedFDeriv ℝ k (-v ε t) x‖ ≤ _
      rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hbd ε hε t ht x hx⟩⟩

theorem IsNegligibleTimeSmoothNet.sub {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsNegligibleTimeSmoothNet T u) (hv : IsNegligibleTimeSmoothNet T v) :
    IsNegligibleTimeSmoothNet T (u - v) := sub_eq_add_neg u v ▸ hu.add hv.neg

theorem isModerateSpaceTimeSmoothNet_zero (T : ℝ) :
    IsModerateSpaceTimeSmoothNet T (0 : ℝ → ℝ → E → F) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ ↦ ⟨0, 1, one_pos, fun _ _ _ _ _ _ ↦ by
    have : Function.uncurry (0 : ℝ → E → F) = 0 := rfl; simp [this]⟩⟩

theorem IsModerateSpaceTimeSmoothNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsModerateSpaceTimeSmoothNet T u) (hv : IsModerateSpaceTimeSmoothNet T v) :
    IsModerateSpaceTimeSmoothNet T (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), fun K hK k ↦ modBd_time_add (hu.2 K hK k) (hv.2 K hK k)
    fun ε hε t _ x _ ↦ norm_iteratedFDeriv_add_le' (hu.1 ε hε) (hv.1 ε hε) k (t, x)⟩

theorem IsModerateSpaceTimeSmoothNet.neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsModerateSpaceTimeSmoothNet T v) : IsModerateSpaceTimeSmoothNet T (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, fun K hK k ↦ let ⟨N, c, hc, hbd⟩ := hv.2 K hK k
    ⟨N, c, hc, fun ε hε t ht x hx ↦ by
      have hfn : Function.uncurry ((-v) ε) = -Function.uncurry (v ε) := rfl
      rw [hfn, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hbd ε hε t ht x hx⟩⟩

theorem IsModerateSpaceTimeSmoothNet.sub {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsModerateSpaceTimeSmoothNet T u) (hv : IsModerateSpaceTimeSmoothNet T v) :
    IsModerateSpaceTimeSmoothNet T (u - v) := sub_eq_add_neg u v ▸ hu.add hv.neg

theorem IsModerateSpaceTimeSmoothNet.mul {T : ℝ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {u v : ℝ → ℝ → E → R} (hu : IsModerateSpaceTimeSmoothNet T u)
    (hv : IsModerateSpaceTimeSmoothNet T v) : IsModerateSpaceTimeSmoothNet T (u * v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).mul (hv.1 ε hε), fun K hK k ↦
    let ⟨N, c, hc, hbd⟩ := modBd_leibniz (k := k) (S := Icc 0 T ×ˢ K)
      (A := fun ε p i ↦ ‖iteratedFDeriv ℝ i (Function.uncurry (u ε)) p‖)
      (B := fun ε p i ↦ ‖iteratedFDeriv ℝ i (Function.uncurry (v ε)) p‖)
      (fun i _ ↦ let ⟨N, c, hc, h⟩ := hu.2 K hK i
        ⟨N, c, hc, fun ε hε p hp ↦ h ε hε p.1 hp.1 p.2 hp.2⟩)
      (fun i _ ↦ let ⟨N, c, hc, h⟩ := hv.2 K hK i
        ⟨N, c, hc, fun ε hε p hp ↦ h ε hε p.1 hp.1 p.2 hp.2⟩)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)
    ⟨N, c, hc, fun ε hε t ht x hx ↦
      (norm_iteratedFDeriv_mul_le (hu.1 ε hε) (hv.1 ε hε) (t, x) (by simp)).trans
        (hbd ε hε (t, x) ⟨ht, hx⟩)⟩⟩

theorem isNegligibleSpaceTimeSmoothNet_zero (T : ℝ) :
    IsNegligibleSpaceTimeSmoothNet T (0 : ℝ → ℝ → E → F) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ q ↦ ⟨1, one_pos, fun _ hε _ _ _ _ ↦ by
    have : Function.uncurry (0 : ℝ → E → F) = 0 := rfl; simpa [this] using pow_nonneg hε.1.le q⟩⟩

theorem IsNegligibleSpaceTimeSmoothNet.add {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsNegligibleSpaceTimeSmoothNet T u) (hv : IsNegligibleSpaceTimeSmoothNet T v) :
    IsNegligibleSpaceTimeSmoothNet T (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε), fun K hK k ↦ negBd_time_add (hu.2 K hK k) (hv.2 K hK k)
    fun ε hε t _ x _ ↦ norm_iteratedFDeriv_add_le' (hu.1 ε hε) (hv.1 ε hε) k (t, x)⟩

theorem IsNegligibleSpaceTimeSmoothNet.neg {T : ℝ} {v : ℝ → ℝ → E → F}
    (hv : IsNegligibleSpaceTimeSmoothNet T v) : IsNegligibleSpaceTimeSmoothNet T (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, fun K hK k q ↦ let ⟨c, hc, hbd⟩ := hv.2 K hK k q
    ⟨c, hc, fun ε hε t ht x hx ↦ by
      have hfn : Function.uncurry ((-v) ε) = -Function.uncurry (v ε) := rfl
      rw [hfn, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hbd ε hε t ht x hx⟩⟩

theorem IsNegligibleSpaceTimeSmoothNet.sub {T : ℝ} {u v : ℝ → ℝ → E → F}
    (hu : IsNegligibleSpaceTimeSmoothNet T u) (hv : IsNegligibleSpaceTimeSmoothNet T v) :
    IsNegligibleSpaceTimeSmoothNet T (u - v) := sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Ideal property: product of a `C^∞([0, T] × E)`-moderate net and a
`C^∞([0, T] × E)`-negligible net is `C^∞([0, T] × E)`-negligible. -/
theorem IsModerateSpaceTimeSmoothNet.mul_isNegligibleSpaceTimeSmoothNet {T : ℝ} {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] {u v : ℝ → ℝ → E → R}
    (hu : IsModerateSpaceTimeSmoothNet T u) (hv : IsNegligibleSpaceTimeSmoothNet T v) :
    IsNegligibleSpaceTimeSmoothNet T (u * v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).mul (hv.1 ε hε), fun K hK k q ↦
    let ⟨c, hc, hbd⟩ := negBd_leibniz_right (k := k) (S := Icc 0 T ×ˢ K)
      (A := fun ε p i ↦ ‖iteratedFDeriv ℝ i (Function.uncurry (u ε)) p‖)
      (B := fun ε p i ↦ ‖iteratedFDeriv ℝ i (Function.uncurry (v ε)) p‖)
      (fun i _ ↦ let ⟨N, c, hc, h⟩ := hu.2 K hK i
        ⟨N, c, hc, fun ε hε p hp ↦ h ε hε p.1 hp.1 p.2 hp.2⟩)
      (fun i _ r ↦ let ⟨c, hc, h⟩ := hv.2 K hK i r
        ⟨c, hc, fun ε hε p hp ↦ h ε hε p.1 hp.1 p.2 hp.2⟩)
      (fun _ _ _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _) q
    ⟨c, hc, fun ε hε t ht x hx ↦
      (norm_iteratedFDeriv_mul_le (hu.1 ε hε) (hv.1 ε hε) (t, x) (by simp)).trans
        (hbd ε hε (t, x) ⟨ht, hx⟩)⟩⟩

end TimeSmoothNets

/-! ### 4. Bessel-Potential Sobolev Nets -/

section SobolevNets

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [CompleteSpace F]

section NormedSobolev

variable [NormedSpace ℂ F]

/-- A Sobolev net `v : ℝ → H^{s}(E, F)` is moderate if `‖v ε‖ ≤ c * ε ^ (-N)` on `Ioc 0 1`. -/
def IsModerateSobolevNet (s : ℝ) (v : ℝ → H^{s}(E, F)) : Prop := IsModerateNet v

theorem isModerateSobolevNet_def (s : ℝ) (v : ℝ → H^{s}(E, F)) :
    IsModerateSobolevNet s v = IsModerateNet v := rfl

@[simp, grind =] theorem isModerateSobolevNet_iff {s : ℝ} {v : ℝ → H^{s}(E, F)} :
    IsModerateSobolevNet s v ↔ IsModerateNet v := Iff.rfl

/-- A Sobolev net `v : ℝ → H^{s}(E, F)` is negligible if `‖v ε‖ ≤ c * ε ^ q` for all `q`. -/
def IsNegligibleSobolevNet (s : ℝ) (v : ℝ → H^{s}(E, F)) : Prop := IsNegligibleNet v

theorem isNegligibleSobolevNet_def (s : ℝ) (v : ℝ → H^{s}(E, F)) :
    IsNegligibleSobolevNet s v = IsNegligibleNet v := rfl

@[simp, grind =] theorem isNegligibleSobolevNet_iff {s : ℝ} {v : ℝ → H^{s}(E, F)} :
    IsNegligibleSobolevNet s v ↔ IsNegligibleNet v := Iff.rfl

/-- `C([0, T], H^s)`-moderateness of a time-dependent Sobolev net `v : ℝ → ℝ → H^{s}(E, F)`. -/
def IsModerateTimeSobolevNet (T s : ℝ) (v : ℝ → ℝ → H^{s}(E, F)) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
    ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ))

theorem isModerateTimeSobolevNet_def (T s : ℝ) (v : ℝ → ℝ → H^{s}(E, F)) :
    IsModerateTimeSobolevNet T s v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ))) := rfl

@[simp, grind =] theorem isModerateTimeSobolevNet_iff {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)} :
    IsModerateTimeSobolevNet T s v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ (-(N : ℤ)) :=
  Iff.rfl

/-- `C([0, T], H^s)`-negligibility of a time-dependent Sobolev net `v : ℝ → ℝ → H^{s}(E, F)`. -/
def IsNegligibleTimeSobolevNet (T s : ℝ) (v : ℝ → ℝ → H^{s}(E, F)) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
    ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q

theorem isNegligibleTimeSobolevNet_def (T s : ℝ) (v : ℝ → ℝ → H^{s}(E, F)) :
    IsNegligibleTimeSobolevNet T s v = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q) := rfl

@[simp, grind =] theorem isNegligibleTimeSobolevNet_iff {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)} :
    IsNegligibleTimeSobolevNet T s v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖v ε t‖ ≤ c * ε ^ q := Iff.rfl

/-- For `T ≥ 0`, `C([0, T], H^s)`-moderateness is equivalent to a moderate supremum bound over
`Icc 0 T`. -/
theorem isModerateTimeSobolevNet_iff_sSup {T s : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → H^{s}(E, F)} :
    IsModerateTimeSobolevNet T s v ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (v ε) (Icc 0 T)) ∧
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
        sSup ((fun t ↦ ‖v ε t‖) '' Icc 0 T) ≤ c * ε ^ (-(N : ℤ)) :=
  and_congr_right fun hcont ↦ ⟨fun ⟨N, c, hc, hbd⟩ ↦ ⟨N, c, hc, fun ε hε ↦
    csSup_le (Nonempty.image _ ⟨0, left_mem_Icc.mpr hT⟩) fun _ ⟨t, ht, hrt⟩ ↦
      hrt ▸ hbd ε hε t ht⟩, fun ⟨N, c, hc, hbd⟩ ↦ ⟨N, c, hc, fun ε hε t ht ↦
      (le_csSup (isCompact_Icc.bddAbove_image (hcont ε hε).norm) ⟨t, ht, rfl⟩).trans (hbd ε hε)⟩⟩

theorem IsNegligibleSobolevNet.isModerateSobolevNet {s : ℝ} {v : ℝ → H^{s}(E, F)}
    (hv : IsNegligibleSobolevNet s v) : IsModerateSobolevNet s v := IsNegligibleNet.isModerateNet hv

theorem IsNegligibleTimeSobolevNet.isModerateTimeSobolevNet {T s : ℝ}
    {v : ℝ → ℝ → H^{s}(E, F)} (hv : IsNegligibleTimeSobolevNet T s v) :
    IsModerateTimeSobolevNet T s v := ⟨hv.1, NegBd.to_modBd hv.2⟩

theorem IsModerateTimeSobolevNet.eval_time {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsModerateTimeSobolevNet T s v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsModerateSobolevNet s (fun ε ↦ v ε t) :=
  isModerateSobolevNet_iff.mpr <| isModerateNet_iff.mpr <|
    let ⟨N, c, hc, hbd⟩ := hv.2; ⟨N, c, hc, fun ε hε ↦ hbd ε hε t ht⟩

theorem IsNegligibleTimeSobolevNet.eval_time {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsNegligibleTimeSobolevNet T s v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsNegligibleSobolevNet s (fun ε ↦ v ε t) :=
  isNegligibleSobolevNet_iff.mpr <| isNegligibleNet_iff.mpr fun q ↦
    let ⟨c, hc, hbd⟩ := hv.2 q; ⟨c, hc, fun ε hε ↦ hbd ε hε t ht⟩

theorem IsModerateTimeSobolevNet.restrict_time {T T' s : ℝ} (hTT' : T' ≤ T)
    {v : ℝ → ℝ → H^{s}(E, F)} (hv : IsModerateTimeSobolevNet T s v) :
    IsModerateTimeSobolevNet T' s v :=
  ⟨fun ε hε ↦ (hv.1 ε hε).mono (Icc_subset_Icc_right hTT'),
    let ⟨N, c, hc, hbd⟩ := hv.2; ⟨N, c, hc, fun ε hε t ht ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩⟩⟩

theorem isModerateTimeSobolevNet_zero (T s : ℝ) :
    IsModerateTimeSobolevNet T s (0 : ℝ → ℝ → H^{s}(E, F)) :=
  ⟨fun _ _ ↦ continuousOn_const, 0, 1, one_pos, fun _ _ _ _ ↦ by simp⟩

theorem IsModerateTimeSobolevNet.add {T s : ℝ} {u v : ℝ → ℝ → H^{s}(E, F)}
    (hu : IsModerateTimeSobolevNet T s u) (hv : IsModerateTimeSobolevNet T s v) :
    IsModerateTimeSobolevNet T s (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε),
    (modBd_add hu.2 hv.2).mono_le fun ε _ t _ ↦ norm_add_le (u ε t) (v ε t)⟩

theorem IsModerateTimeSobolevNet.neg {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsModerateTimeSobolevNet T s v) : IsModerateTimeSobolevNet T s (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, ModBd.mono_le hv.2 fun _ _ _ _ ↦ by simp⟩

theorem IsModerateTimeSobolevNet.sub {T s : ℝ} {u v : ℝ → ℝ → H^{s}(E, F)}
    (hu : IsModerateTimeSobolevNet T s u) (hv : IsModerateTimeSobolevNet T s v) :
    IsModerateTimeSobolevNet T s (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem IsModerateTimeSobolevNet.smul {T s : ℝ} (a : ℂ) {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsModerateTimeSobolevNet T s v) : IsModerateTimeSobolevNet T s (a • v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).const_smul a,
    (modBd_const_mul (norm_nonneg a) hv.2).mono_le fun ε _ t _ ↦ norm_smul_le a (v ε t)⟩

theorem isNegligibleTimeSobolevNet_zero (T s : ℝ) :
    IsNegligibleTimeSobolevNet T s (0 : ℝ → ℝ → H^{s}(E, F)) :=
  ⟨fun _ _ ↦ continuousOn_const,
    fun q ↦ ⟨1, one_pos, fun _ hε _ _ ↦ by simpa using pow_nonneg hε.1.le q⟩⟩

theorem IsNegligibleTimeSobolevNet.add {T s : ℝ} {u v : ℝ → ℝ → H^{s}(E, F)}
    (hu : IsNegligibleTimeSobolevNet T s u) (hv : IsNegligibleTimeSobolevNet T s v) :
    IsNegligibleTimeSobolevNet T s (u + v) :=
  ⟨fun ε hε ↦ (hu.1 ε hε).add (hv.1 ε hε),
    (negBd_add hu.2 hv.2).mono_le fun ε _ t _ ↦ norm_add_le (u ε t) (v ε t)⟩

theorem IsNegligibleTimeSobolevNet.neg {T s : ℝ} {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsNegligibleTimeSobolevNet T s v) : IsNegligibleTimeSobolevNet T s (-v) :=
  ⟨fun ε hε ↦ (hv.1 ε hε).neg, NegBd.mono_le hv.2 fun _ _ _ _ ↦ by simp⟩

theorem IsNegligibleTimeSobolevNet.sub {T s : ℝ} {u v : ℝ → ℝ → H^{s}(E, F)}
    (hu : IsNegligibleTimeSobolevNet T s u) (hv : IsNegligibleTimeSobolevNet T s v) :
    IsNegligibleTimeSobolevNet T s (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg

end NormedSobolev

section Inclusion

variable [InnerProductSpace ℂ F]

theorem IsModerateSobolevNet.inclusion {r s : ℝ} (hrs : r ≤ s) {v : ℝ → H^{s}(E, F)}
    (hv : IsModerateSobolevNet s v) :
    IsModerateSobolevNet r (fun ε ↦ BesselPotentialSpace.inclusion hrs (v ε)) :=
  IsModerateNet.mono_norm hv fun ε _ ↦ BesselPotentialSpace.norm_inclusion_apply_le hrs (v ε)

theorem IsNegligibleSobolevNet.inclusion {r s : ℝ} (hrs : r ≤ s) {v : ℝ → H^{s}(E, F)}
    (hv : IsNegligibleSobolevNet s v) :
    IsNegligibleSobolevNet r (fun ε ↦ BesselPotentialSpace.inclusion hrs (v ε)) :=
  IsNegligibleNet.mono_norm hv fun ε _ ↦ BesselPotentialSpace.norm_inclusion_apply_le hrs (v ε)

theorem IsModerateTimeSobolevNet.inclusion {T r s : ℝ} (hrs : r ≤ s) {v : ℝ → ℝ → H^{s}(E, F)}
    (hv : IsModerateTimeSobolevNet T s v) :
    IsModerateTimeSobolevNet T r (fun ε t ↦ BesselPotentialSpace.inclusion hrs (v ε t)) :=
  ⟨fun ε hε ↦ (BesselPotentialSpace.inclusion hrs).continuous.comp_continuousOn (hv.1 ε hε),
    ModBd.mono_le hv.2 fun ε _ t _ ↦ BesselPotentialSpace.norm_inclusion_apply_le hrs (v ε t)⟩

end Inclusion

end SobolevNets

/-! ### 5. Hörmander Symbol Nets `S^m_{1,0}` -/

section SymbolNets

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `S^m_{1,0}`-moderateness of a symbol net `a : ℝ → ℝⁿ × ℝⁿ → A`. -/
def IsModerateSymbolNet (m : ℝ) (a : ℝ → CoordinateSpace n × CoordinateSpace n → A) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
    ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (a ε) x ξ‖ ≤ c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

theorem isModerateSymbolNet_def (m : ℝ) (a : ℝ → CoordinateSpace n × CoordinateSpace n → A) :
    IsModerateSymbolNet m a = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n), ∃ N : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε) x ξ‖ ≤
          c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := rfl

@[simp, grind =] theorem isModerateSymbolNet_iff {m : ℝ}
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} :
    IsModerateSymbolNet m a ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n), ∃ N : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε) x ξ‖ ≤
          c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

/-- `S^m_{1,0}`-negligibility of a symbol net `a : ℝ → ℝⁿ × ℝⁿ → A`. -/
def IsNegligibleSymbolNet (m : ℝ) (a : ℝ → CoordinateSpace n × CoordinateSpace n → A) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
    ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n), ∀ q : ℕ,
      ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (a ε) x ξ‖ ≤ c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

theorem isNegligibleSymbolNet_def (m : ℝ) (a : ℝ → CoordinateSpace n × CoordinateSpace n → A) :
    IsNegligibleSymbolNet m a = ((∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n), ∀ q : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε) x ξ‖ ≤
          c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := rfl

@[simp, grind =] theorem isNegligibleSymbolNet_iff {m : ℝ}
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} :
    IsNegligibleSymbolNet m a ↔ (∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (a ε)) ∧
      ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n), ∀ q : ℕ, ∃ c > 0,
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε) x ξ‖ ≤
          c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

/-- `C([0, T], S^m_{1,0})`-moderateness of a time-dependent symbol net. -/
def IsModerateTimeSymbolNet (T m : ℝ)
    (a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧ ∀ α β : List (Fin n), ContinuousOn
    (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦ mixedDeriv α β (a ε p.1) p.2.1 p.2.2)
    (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
      ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (a ε t) x ξ‖ ≤ c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

theorem isModerateTimeSymbolNet_def (T m : ℝ)
    (a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) :
    IsModerateTimeSymbolNet T m a = ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧
      ∀ α β : List (Fin n), ContinuousOn (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        mixedDeriv α β (a ε p.1) p.2.1 p.2.2) (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n),
      IsCompact K → ∀ α β : List (Fin n), ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε t) x ξ‖ ≤
          c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := rfl

@[simp, grind =] theorem isModerateTimeSymbolNet_iff {T m : ℝ}
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A} :
    IsModerateTimeSymbolNet T m a ↔ ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧
      ∀ α β : List (Fin n), ContinuousOn (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        mixedDeriv α β (a ε p.1) p.2.1 p.2.2) (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n),
      IsCompact K → ∀ α β : List (Fin n), ∃ N : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε t) x ξ‖ ≤
          c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := Iff.rfl

/-- `C([0, T], S^m_{1,0})`-negligibility of a time-dependent symbol net. -/
def IsNegligibleTimeSymbolNet (T m : ℝ)
    (a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) : Prop :=
  (∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧ ∀ α β : List (Fin n), ContinuousOn
    (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦ mixedDeriv α β (a ε p.1) p.2.1 p.2.2)
    (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
      ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β (a ε t) x ξ‖ ≤ c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

theorem isNegligibleTimeSymbolNet_def (T m : ℝ)
    (a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) :
    IsNegligibleTimeSymbolNet T m a = ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧
      ∀ α β : List (Fin n), ContinuousOn (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        mixedDeriv α β (a ε p.1) p.2.1 p.2.2) (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n),
      IsCompact K → ∀ α β : List (Fin n), ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε t) x ξ‖ ≤
          c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := rfl

@[simp, grind =] theorem isNegligibleTimeSymbolNet_iff {T m : ℝ}
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A} :
    IsNegligibleTimeSymbolNet T m a ↔ ((∀ ε ∈ Ioc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (a ε t)) ∧
      ∀ α β : List (Fin n), ContinuousOn (fun p : ℝ × CoordinateSpace n × CoordinateSpace n ↦
        mixedDeriv α β (a ε p.1) p.2.1 p.2.2) (Icc 0 T ×ˢ univ)) ∧ ∀ K : Set (CoordinateSpace n),
      IsCompact K → ∀ α β : List (Fin n), ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T,
        ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (a ε t) x ξ‖ ≤
          c * ε ^ q * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := Iff.rfl

theorem IsNegligibleSymbolNet.isModerateSymbolNet {m : ℝ}
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsNegligibleSymbolNet m a) :
    IsModerateSymbolNet m a := ⟨ha.1, fun K hK α β ↦ let ⟨c, hc, hbd⟩ := ha.2 K hK α β 0
  ⟨0, c, hc, fun ε hε x hx ξ ↦ by simpa using hbd ε hε x hx ξ⟩⟩

theorem IsNegligibleTimeSymbolNet.isModerateTimeSymbolNet {T m : ℝ}
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsNegligibleTimeSymbolNet T m a) : IsModerateTimeSymbolNet T m a :=
  ⟨ha.1, fun K hK α β ↦ let ⟨c, hc, hbd⟩ := ha.2 K hK α β 0
    ⟨0, c, hc, fun ε hε t ht x hx ξ ↦ by simpa using hbd ε hε t ht x hx ξ⟩⟩

theorem IsModerateSymbolNet.inclusion {m m' : ℝ} (hmm' : m ≤ m')
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsModerateSymbolNet m a) :
    IsModerateSymbolNet m' a :=
  ⟨ha.1, fun K hK α β ↦ let ⟨N, c, hc, hbd⟩ := ha.2 K hK α β
    ⟨N, c, hc, fun ε hε x hx ξ ↦ (hbd ε hε x hx ξ).trans (mul_le_mul_of_nonneg_left
      (rpow_weight_le_rpow_weight ξ (by linarith)) (mul_nonneg hc.le (zpow_nonneg hε.1.le _)))⟩⟩

theorem IsNegligibleSymbolNet.inclusion {m m' : ℝ} (hmm' : m ≤ m')
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsNegligibleSymbolNet m a) :
    IsNegligibleSymbolNet m' a :=
  ⟨ha.1, fun K hK α β q ↦ let ⟨c, hc, hbd⟩ := ha.2 K hK α β q
    ⟨c, hc, fun ε hε x hx ξ ↦ (hbd ε hε x hx ξ).trans (mul_le_mul_of_nonneg_left
      (rpow_weight_le_rpow_weight ξ (by linarith)) (mul_nonneg hc.le (pow_nonneg hε.1.le q)))⟩⟩

theorem IsModerateTimeSymbolNet.eval_time {T m : ℝ}
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsModerateTimeSymbolNet T m a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsModerateSymbolNet m (fun ε ↦ a ε t) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).1 t ht, fun K hK α β ↦
    let ⟨N, c, hc, hbd⟩ := ha.2 K hK α β; ⟨N, c, hc, fun ε hε x hx ξ ↦ hbd ε hε t ht x hx ξ⟩⟩

theorem IsNegligibleTimeSymbolNet.eval_time {T m : ℝ}
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsNegligibleTimeSymbolNet T m a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsNegligibleSymbolNet m (fun ε ↦ a ε t) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).1 t ht, fun K hK α β q ↦
    let ⟨c, hc, hbd⟩ := ha.2 K hK α β q; ⟨c, hc, fun ε hε x hx ξ ↦ hbd ε hε t ht x hx ξ⟩⟩

theorem IsModerateTimeSymbolNet.restrict_time {T T' m : ℝ} (hTT' : T' ≤ T)
    {a : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsModerateTimeSymbolNet T m a) : IsModerateTimeSymbolNet T' m a :=
  ⟨fun ε hε ↦ ⟨fun t ht ↦ (ha.1 ε hε).1 t ⟨ht.1, ht.2.trans hTT'⟩,
      fun α β ↦ ((ha.1 ε hε).2 α β).mono (prod_mono_left (Icc_subset_Icc_right hTT'))⟩,
    fun K hK α β ↦ let ⟨N, c, hc, hbd⟩ := ha.2 K hK α β
      ⟨N, c, hc, fun ε hε t ht x hx ξ ↦ hbd ε hε t ⟨ht.1, ht.2.trans hTT'⟩ x hx ξ⟩⟩

theorem isModerateSymbolNet_zero (m : ℝ) :
    IsModerateSymbolNet m (0 : ℝ → CoordinateSpace n × CoordinateSpace n → A) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ β ↦ ⟨0, 1, one_pos, fun _ _ _ _ ξ ↦ by
    simp only [Pi.zero_apply, mixedDeriv_zero, norm_zero, CharP.cast_eq_zero, neg_zero, zpow_zero,
      one_mul]; exact (rpow_weight_pos ξ (m - β.length)).le⟩⟩

theorem IsModerateSymbolNet.add {m : ℝ} {a b : ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsModerateSymbolNet m a) (hb : IsModerateSymbolNet m b) :
    IsModerateSymbolNet m (a + b) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).add (hb.1 ε hε), fun K hK α β ↦
    let ⟨N₁, c₁, hc₁, hbd₁⟩ := ha.2 K hK α β; let ⟨N₂, c₂, hc₂, hbd₂⟩ := hb.2 K hK α β
    ⟨max N₁ N₂, c₁ + c₂, add_pos hc₁ hc₂, fun ε hε x hx ξ ↦ by
      change ‖mixedDeriv α β (a ε + b ε) x ξ‖ ≤ _; rw [mixedDeriv_add (ha.1 ε hε) (hb.1 ε hε)]
      have hz₁ := zpow_neg_mono hε (le_max_left N₁ N₂)
      have hz₂ := zpow_neg_mono hε (le_max_right N₁ N₂)
      have hw := (rpow_weight_pos ξ (m - β.length)).le
      exact (norm_add_le _ _).trans ((add_le_add (hbd₁ ε hε x hx ξ) (hbd₂ ε hε x hx ξ)).trans
        (by rw [add_mul, add_mul]; gcongr))⟩⟩

theorem IsModerateSymbolNet.neg {m : ℝ} {a : ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsModerateSymbolNet m a) : IsModerateSymbolNet m (-a) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).neg, fun K hK α β ↦ let ⟨N, c, hc, hbd⟩ := ha.2 K hK α β
    ⟨N, c, hc, fun ε hε x hx ξ ↦ by
      change ‖mixedDeriv α β (-a ε) x ξ‖ ≤ _; rw [mixedDeriv_neg, norm_neg]; exact hbd ε hε x hx ξ⟩⟩

theorem IsModerateSymbolNet.sub {m : ℝ} {a b : ℝ → CoordinateSpace n × CoordinateSpace n → A}
    (ha : IsModerateSymbolNet m a) (hb : IsModerateSymbolNet m b) :
    IsModerateSymbolNet m (a - b) := by rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem IsModerateSymbolNet.smul {m : ℝ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 A] [IsScalarTower ℝ 𝕜 A] (c₀ : 𝕜)
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsModerateSymbolNet m a) :
    IsModerateSymbolNet m (c₀ • a) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).const_smul c₀, fun K hK α β ↦
    let ⟨N, c, hc, hbd⟩ := ha.2 K hK α β
    ⟨N, (‖c₀‖ + 1) * c, by positivity, fun ε hε x hx ξ ↦ by
      have hz := zpow_nonneg hε.1.le (-(N : ℤ)); have hw := (rpow_weight_pos ξ (m - β.length)).le
      calc ‖mixedDeriv α β (c₀ • a ε) x ξ‖
          = ‖c₀‖ * ‖mixedDeriv α β (a ε) x ξ‖ := by rw [mixedDeriv_const_smul, norm_smul]
        _ ≤ (‖c₀‖ + 1) * (c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :=
            mul_le_mul (by linarith) (hbd ε hε x hx ξ) (norm_nonneg _) (by positivity)
        _ = (‖c₀‖ + 1) * c * ε ^ (-(N : ℤ)) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring⟩⟩

theorem IsModerateSymbolNet.spatialDeriv {m : ℝ} (j : Fin n)
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsModerateSymbolNet m a) :
    IsModerateSymbolNet m (fun ε p ↦ coordinateDeriv [j] (fun y ↦ a ε (y, p.2)) p.1) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).coordinateDeriv_fst [j], fun K hK α β ↦
    let ⟨N, c, hc, hbd⟩ := ha.2 K hK (α ++ [j]) β
    ⟨N, c, hc, fun ε hε x hx ξ ↦ by
      rw [mixedDeriv_coordinateDeriv_fst (ha.1 ε hε)]; exact hbd ε hε x hx ξ⟩⟩

theorem IsModerateSymbolNet.frequencyDeriv {m : ℝ} (j : Fin n)
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → A} (ha : IsModerateSymbolNet m a) :
    IsModerateSymbolNet (m - 1) (fun ε p ↦ coordinateDeriv [j] (fun η ↦ a ε (p.1, η)) p.2) :=
  ⟨fun ε hε ↦ (ha.1 ε hε).coordinateDeriv_snd [j], fun K hK α β ↦
    let ⟨N, c, hc, hbd⟩ := ha.2 K hK α (β ++ [j])
    ⟨N, c, hc, fun ε hε x hx ξ ↦ by
      rw [mixedDeriv_coordinateDeriv_snd, Symbol.order_sub_one_sub_length]; exact hbd ε hε x hx ξ⟩⟩

/-- Pointwise composition of operator-valued `S^{m'}_{1,0}` and `S^m_{1,0}` moderate symbol nets
is `S^{m' + m}_{1,0}`-moderate. -/
theorem IsModerateSymbolNet.comp {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
    {m' m : ℝ} {b : ℝ → CoordinateSpace n × CoordinateSpace n → W →L[ℂ] U}
    {a : ℝ → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hb : IsModerateSymbolNet m' b) (ha : IsModerateSymbolNet m a) :
    IsModerateSymbolNet (m' + m) (fun ε p ↦ (b ε p).comp (a ε p)) := by
  let B := (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ
  refine ⟨fun ε hε ↦ (B.isBoundedBilinearMap.contDiff (n := ∞)).comp
      ((hb.1 ε hε).prodMk (ha.1 ε hε)), fun K hK α β ↦ ?_⟩
  choose Nb cb hcb hbd_b using fun s t ↦ hb.2 K hK s t
  choose Na ca hca hbd_a using fun s t ↦ ha.2 K hK s t
  let N : ℕ := (β.sublists'.revzip ×ˢ α.sublists'.revzip).toFinset.sup
    fun p ↦ Nb p.2.1 p.1.1 + Na p.2.2 p.1.2
  let S : ℝ := (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
    cb s.1 t.1 * ca s.2 t.2).sum).sum
  have hS : 0 ≤ S := List.sum_nonneg fun _ ht ↦ let ⟨t, _, htr⟩ := List.mem_map.1 ht
    htr ▸ List.sum_nonneg fun _ hs ↦ let ⟨s, _, hsr⟩ := List.mem_map.1 hs
      hsr ▸ mul_nonneg (hcb s.1 t.1).le (hca s.2 t.2).le
  refine ⟨N, S + 1, by positivity, fun ε hε x hx ξ ↦ (Symbol.norm_mixedDeriv_comp_le (hb.1 ε hε)
    (ha.1 ε hε) (fun s t ↦ hbd_b s t ε hε x hx ξ) (fun s t ↦ hbd_a s t ε hε x hx ξ) α β).trans
    (mul_le_mul_of_nonneg_right ?_ (rpow_weight_pos ξ _).le)⟩
  have hle : (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
      (cb s.1 t.1 * ε ^ (-(Nb s.1 t.1 : ℤ))) * (ca s.2 t.2 * ε ^ (-(Na s.2 t.2 : ℤ)))).sum).sum ≤
      (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
        cb s.1 t.1 * ca s.2 t.2 * ε ^ (-(N : ℤ))).sum).sum := List.sum_le_sum fun t ht ↦
    List.sum_le_sum fun s hs ↦ by
      rw [mul_zpow_neg_eq hε.1 (Nb s.1 t.1) (Na s.2 t.2)]
      exact mul_le_mul_of_nonneg_left (zpow_neg_mono hε (Finset.le_sup
        (f := fun p : (List (Fin n) × List (Fin n)) × (List (Fin n) × List (Fin n)) ↦
          Nb p.2.1 p.1.1 + Na p.2.2 p.1.2)
        (List.mem_toFinset.mpr (List.mem_product.mpr ⟨ht, hs⟩))))
        (mul_nonneg (hcb s.1 t.1).le (hca s.2 t.2).le)
  have hfac : (β.sublists'.revzip.map fun t ↦ (α.sublists'.revzip.map fun s ↦
      cb s.1 t.1 * ca s.2 t.2 * ε ^ (-(N : ℤ))).sum).sum = S * ε ^ (-(N : ℤ)) := by
    simp only [S, ← List.sum_map_mul_right]
  exact hle.trans (hfac ▸ mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg hε.1.le _))

theorem isNegligibleSymbolNet_zero (m : ℝ) :
    IsNegligibleSymbolNet m (0 : ℝ → CoordinateSpace n × CoordinateSpace n → A) :=
  ⟨fun _ _ ↦ contDiff_const, fun _ _ _ β q ↦ ⟨1, one_pos, fun _ hε _ _ ξ ↦ by
    simp only [Pi.zero_apply, mixedDeriv_zero, norm_zero, one_mul]
    exact mul_nonneg (pow_nonneg hε.1.le q) (rpow_weight_pos ξ _).le⟩⟩

theorem isModerateTimeSymbolNet_zero (T m : ℝ) :
    IsModerateTimeSymbolNet T m (0 : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ by
      simpa using (continuousOn_const : ContinuousOn
        (fun _ : ℝ × CoordinateSpace n × CoordinateSpace n ↦ (0 : A)) (Icc 0 T ×ˢ univ))⟩,
    fun _ _ _ β ↦ ⟨0, 1, one_pos, fun _ _ _ _ _ _ ξ ↦ by
      simp only [Pi.zero_apply, mixedDeriv_zero, norm_zero, CharP.cast_eq_zero, neg_zero,
        zpow_zero, one_mul, mul_one]; exact (rpow_weight_pos ξ _).le⟩⟩

theorem isNegligibleTimeSymbolNet_zero (T m : ℝ) :
    IsNegligibleTimeSymbolNet T m (0 : ℝ → ℝ → CoordinateSpace n × CoordinateSpace n → A) :=
  ⟨fun _ _ ↦ ⟨fun _ _ ↦ contDiff_const, fun _ _ ↦ by
      simpa using (continuousOn_const : ContinuousOn
        (fun _ : ℝ × CoordinateSpace n × CoordinateSpace n ↦ (0 : A)) (Icc 0 T ×ˢ univ))⟩,
    fun _ _ _ β q ↦ ⟨1, one_pos, fun _ hε _ _ _ _ ξ ↦ by
      simp only [Pi.zero_apply, mixedDeriv_zero, norm_zero, one_mul]
      exact mul_nonneg (pow_nonneg hε.1.le q) (rpow_weight_pos ξ _).le⟩⟩

/-- Embedding of a `C^∞`-moderate spatial net as an order-`0` `S^0_{1,0}`-moderate symbol net
independent of the frequency variable. -/
theorem IsModerateSmoothNet.to_symbolNet {v : ℝ → CoordinateSpace n → A}
    (hv : IsModerateSmoothNet v) : IsModerateSymbolNet 0 (fun ε p ↦ v ε p.1) := by
  have hv' := isModerateSmoothNet_iff.mp hv
  refine ⟨fun ε hε ↦ (hv'.1 ε hε).comp contDiff_fst, fun K hK α β ↦ ?_⟩
  rcases eq_or_ne β [] with rfl | hβ
  · obtain ⟨N, c, hc, hbd⟩ := hv'.2 K hK α.length
    exact ⟨N, c, hc, fun ε hε x hx ξ ↦ by
      simpa [mixedDeriv_def, coordinateDeriv_nil] using
        (norm_coordinateDeriv_le α (contDiff_infty.1 (hv'.1 ε hε) _) x).trans (hbd ε hε x hx)⟩
  · exact ⟨0, 1, one_pos, fun ε _ x _ ξ ↦ by
      rw [mixedDeriv_comp_fst (v ε) α hβ, norm_zero]
      exact mul_nonneg (by norm_num) (rpow_weight_pos ξ _).le⟩

end SymbolNets

/-! ### 6. Non-Vacuity and Separation Witnesses on `[Nontrivial]` Carriers -/

section Witnesses

private lemma exp_neg_inv_le_factorial_mul_pow {ε : ℝ} (hε : 0 < ε) (q : ℕ) :
    Real.exp (-ε⁻¹) ≤ (q.factorial : ℝ) * ε ^ q := by
  have h1 := Real.pow_div_factorial_le_exp ε⁻¹ (inv_nonneg.mpr hε.le) q
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have h2 : (ε⁻¹) ^ q ≤ Real.exp ε⁻¹ * (q.factorial : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos q))).mp h1
  calc (1 : ℝ) = ε ^ q * (ε⁻¹) ^ q := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
    _ ≤ (q.factorial : ℝ) * ε ^ q * Real.exp ε⁻¹ := by nlinarith [pow_nonneg hε.le q]

private lemma not_isModerateNet_exp_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : F} (hy : y ≠ 0) : ¬ IsModerateNet (fun ε : ℝ ↦ Real.exp ε⁻¹ • y) := by
  intro h; obtain ⟨N, c, _, hbd⟩ := isModerateNet_iff.mp h
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let M : ℝ := c / ‖y‖ * ((N + 1).factorial : ℝ) + 1; let ε : ℝ := min 1 (1 / (2 * M))
  have hden : 0 < 2 * M := by positivity
  have hε_pos : 0 < ε := lt_min one_pos (one_div_pos.mpr hden)
  have hε_inv : M < ε⁻¹ := by
    have : 2 * M ≤ ε⁻¹ := by
      rw [le_inv_comm₀ hden hε_pos, ← one_div (2 * M)]; exact min_le_right _ _
    linarith
  have hbd_ε := hbd ε ⟨hε_pos, min_le_left _ _⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, zpow_neg, zpow_natCast, ← inv_pow]
    at hbd_ε
  have hexp : c / ‖y‖ * (ε⁻¹) ^ N < Real.exp ε⁻¹ := by
    have hpow : c / ‖y‖ * (ε⁻¹) ^ N < (ε⁻¹) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      rw [lt_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))), pow_succ]
      nlinarith [pow_pos (inv_pos.mpr hε_pos) N]
    exact hpow.trans_le (Real.pow_div_factorial_le_exp ε⁻¹ (inv_nonneg.mpr hε_pos.le) (N + 1))
  have : c * (ε⁻¹) ^ N < Real.exp ε⁻¹ * ‖y‖ := by
    calc c * (ε⁻¹) ^ N = (c / ‖y‖ * (ε⁻¹) ^ N) * ‖y‖ := by field_simp [hy_pos.ne']
      _ < Real.exp ε⁻¹ * ‖y‖ := mul_lt_mul_of_pos_right hexp hy_pos
  linarith

section NormedWitnesses

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]

/-- Non-vacuity and non-tautology witnesses for `IsModerateNet`. -/
theorem exists_isModerateNet_and_not :
    (∃ v : ℝ → F, IsModerateNet v ∧ ¬ IsBoundedNet v) ∧ (∃ v : ℝ → F, ¬ IsModerateNet v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F); have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨⟨fun ε ↦ ε⁻¹ • y, isModerateNet_iff.mpr ⟨1, ‖y‖, hy_pos, fun ε hε ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le), Nat.cast_one,
        zpow_neg_one, mul_comm]⟩, fun h ↦ ?_⟩,
    ⟨fun ε ↦ Real.exp ε⁻¹ • y, not_isModerateNet_exp_inv hy⟩⟩
  obtain ⟨C, hC, hbd⟩ := isBoundedNet_iff.mp h
  let ε : ℝ := min 1 (‖y‖ / (2 * C)); have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have h1 := hbd ε ⟨hε_pos, min_le_left _ _⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at h1
  have h3 : 2 * C / ‖y‖ ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε_pos, inv_div]; exact min_le_right _ _
  have : 2 * C ≤ ε⁻¹ * ‖y‖ := by
    calc 2 * C = (2 * C / ‖y‖) * ‖y‖ := by field_simp [hy_pos.ne']
      _ ≤ ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right h3 hy_pos.le
  linarith

/-- Non-vacuity and non-tautology witnesses for `IsNegligibleNet`. -/
theorem exists_isNegligibleNet_and_not :
    (∃ v : ℝ → F, IsNegligibleNet v ∧ v 1 ≠ 0) ∧
      (∃ v : ℝ → F, IsBoundedNet v ∧ ¬ IsNegligibleNet v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F); have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨⟨fun ε ↦ Real.exp (-ε⁻¹) • y, isNegligibleNet_iff.mpr fun q ↦
    ⟨(q.factorial : ℝ) * ‖y‖, by positivity, fun ε hε ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right (exp_neg_inv_le_factorial_mul_pow hε.1 q)
        hy_pos.le).trans_eq (by ring)⟩, smul_ne_zero (Real.exp_pos _).ne' hy⟩,
    ⟨fun _ ↦ y, isBoundedNet_iff.mpr ⟨‖y‖, hy_pos, fun _ _ ↦ le_rfl⟩, fun h ↦ ?_⟩⟩
  obtain ⟨c, hc, hbd⟩ := (isNegligibleNet_iff.mp h) 1
  have h1 : ‖y‖ ≤ c * min 1 (‖y‖ / (2 * c)) := by
    simpa using hbd (min 1 (‖y‖ / (2 * c))) ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have h2 : c * min 1 (‖y‖ / (2 * c)) ≤ ‖y‖ / 2 := by
    calc c * min 1 (‖y‖ / (2 * c)) ≤ c * (‖y‖ / (2 * c)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = ‖y‖ / 2 := by field_simp [hc.ne']
  linarith

/-- Non-vacuity, negative, and separation witnesses for `IsLogModerateNet` and
`IsLogModerateOneAddNet`. -/
theorem exists_isLogModerateNet_and_not :
    (∃ v : ℝ → F, IsLogModerateNet v ∧ v (1 / 2) ≠ 0) ∧
      (∃ v : ℝ → F, IsLogModerateOneAddNet v ∧ ¬ IsLogModerateNet v) ∧
      (∃ v : ℝ → F, IsModerateNet v ∧ ¬ IsLogModerateOneAddNet v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F); have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  refine ⟨⟨fun ε ↦ Real.log ε • y, isLogModerateNet_iff.mpr ⟨‖y‖, hy_pos, fun ε _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]⟩,
    smul_ne_zero (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)) hy⟩,
    ⟨fun _ ↦ y, isLogModerateOneAddNet_const y, fun h ↦ by
      obtain ⟨c, _, hbd⟩ := isLogModerateNet_iff.mp h
      have h1 := hbd 1 ⟨one_pos, le_rfl⟩; simp only [Real.log_one, abs_zero, mul_zero] at h1
      linarith⟩,
    ⟨fun ε ↦ ε⁻¹ • y, isModerateNet_iff.mpr ⟨1, ‖y‖, hy_pos, fun ε hε ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le), Nat.cast_one, zpow_neg_one,
        mul_comm]⟩, fun h ↦ ?_⟩⟩
  obtain ⟨c, hc, hbd⟩ := isLogModerateOneAddNet_iff.mp h
  let ε : ℝ := min 1 ((‖y‖ / (4 * c)) ^ 2)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, min_le_left _ _⟩
  have hbd_ε := hbd ε hε_mem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at hbd_ε
  have hlog : |Real.log ε| ≤ 2 * Real.sqrt ε⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hε_pos.le hε_mem.2), ← Real.log_inv]
    have hsq : Real.log ε⁻¹ = 2 * Real.log (Real.sqrt ε⁻¹) := by
      rw [← Real.log_rpow (Real.sqrt_pos.mpr (inv_pos.mpr hε_pos)), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (inv_nonneg.mpr hε_pos.le)]; norm_num
    rw [hsq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hε_pos))]
  have h1_le : 1 ≤ Real.sqrt ε⁻¹ := Real.one_le_sqrt.mpr ((one_le_inv₀ hε_pos).mpr hε_mem.2)
  have h3 : c * (1 + |Real.log ε|) ≤ 3 * c * Real.sqrt ε⁻¹ := by nlinarith
  have h5 : Real.sqrt ε⁻¹ * ‖y‖ ≤ 3 * c := by
    have hsq_pos : 0 < Real.sqrt ε⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hε_pos)
    have hsq_eq : ε⁻¹ = Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹ :=
      (Real.mul_self_sqrt (inv_nonneg.mpr hε_pos.le)).symm
    nlinarith [hbd_ε.trans h3]
  have h6 : 4 * c / ‖y‖ ≤ Real.sqrt ε⁻¹ := by
    have hinv : (4 * c / ‖y‖) ^ 2 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hε_pos, ← inv_pow, inv_div]; exact min_le_right _ _
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hinv)
  have : 4 * c ≤ Real.sqrt ε⁻¹ * ‖y‖ := by
    calc 4 * c = (4 * c / ‖y‖) * ‖y‖ := by field_simp [hy_pos.ne']
      _ ≤ Real.sqrt ε⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right h6 hy_pos.le
  linarith

end NormedWitnesses

section SmoothAndTimeWitnesses

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]

/-- Non-vacuity and non-tautology witnesses for `IsModerateSmoothNet`. -/
theorem exists_isModerateSmoothNet_and_not :
    (∃ v : ℝ → E → F, IsModerateSmoothNet v ∧ ∀ x, v 1 x ≠ 0) ∧
      (∃ v : ℝ → E → F, ¬ IsModerateSmoothNet v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  refine ⟨⟨fun ε _ ↦ ε⁻¹ • y, isModerateSmoothNet_iff.mpr
    ⟨fun _ _ ↦ contDiff_const, fun _ _ k ↦ ?_⟩, fun _ ↦ by simp [hy]⟩,
    ⟨fun ε _ ↦ Real.exp ε⁻¹ • y, fun h ↦ not_isModerateNet_exp_inv hy (h.eval 0)⟩⟩
  rcases k with _ | k
  · exact ⟨1, ‖y‖ + 1, by positivity, fun ε hε _ _ ↦ by
      rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le),
        Nat.cast_one, zpow_neg_one]; nlinarith [inv_pos.mpr hε.1]⟩
  · exact ⟨0, 1, one_pos, fun ε _ _ _ ↦ by
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; norm_num⟩

/-- Non-vacuity and non-tautology witnesses for `IsModerateTimeSmoothNet T` when `0 ≤ T`. -/
theorem exists_isModerateTimeSmoothNet_and_not {T : ℝ} (hT : 0 ≤ T) :
    (∃ v : ℝ → ℝ → E → F, IsModerateTimeSmoothNet T v ∧ v 1 0 0 ≠ 0) ∧
      (∃ v : ℝ → ℝ → E → F, ¬ IsModerateTimeSmoothNet T v) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  refine ⟨⟨fun ε _ _ ↦ ε⁻¹ • y, ?_, by simp [hy]⟩,
    ⟨fun ε _ _ ↦ Real.exp ε⁻¹ • y, fun h ↦
      not_isModerateNet_exp_inv hy ((h.eval_time (left_mem_Icc.mpr hT)).eval 0)⟩⟩
  refine ((isModerateSpaceTimeSmoothNet_iff (E := E)).mpr
    ⟨fun _ _ ↦ contDiff_const, fun _ _ k ↦ ?_⟩).isModerateTimeSmoothNet
  rcases k with _ | k
  · exact ⟨1, ‖y‖ + 1, by positivity, fun ε hε _ _ _ _ ↦ by
      rw [norm_iteratedFDeriv_zero]; dsimp [Function.uncurry]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le), zpow_neg_one]
      nlinarith [inv_pos.mpr hε.1]⟩
  · exact ⟨0, 1, one_pos, fun ε hε _ _ _ _ ↦ by
      have hfn : Function.uncurry (fun _ : ℝ ↦ fun _ : E ↦ ε⁻¹ • y) =
          fun _ : ℝ × E ↦ ε⁻¹ • y := rfl
      rw [hfn, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      exact mul_nonneg zero_le_one (zpow_nonneg hε.1.le _)⟩

end SmoothAndTimeWitnesses

section SobolevAndSymbolWitnesses

private lemma exists_ne_zero_besselPotentialSpace {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] (s : ℝ) : ∃ u : H^{s}(E, F), u ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  let B : Set E := Metric.ball 0 1
  have hB_pos : 0 < volume B := Metric.measure_ball_pos volume 0 one_pos
  have hmem : MemLp (B.indicator fun _ : E ↦ y) 2 (volume : Measure E) :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet y (Or.inr measure_ball_lt_top.ne)
  refine ⟨BesselPotentialSpace.ofLp s (hmem.toLp _), fun h ↦ ?_⟩
  have h0 : hmem.toLp (B.indicator fun _ : E ↦ y) = 0 := by
    simpa using congrArg BesselPotentialSpace.toLp h
  have hae : (B.indicator fun _ : E ↦ y) =ᵐ[volume] 0 :=
    hmem.coeFn_toLp.symm.trans (by rw [h0]; exact Lp.coeFn_zero F 2 volume)
  exact hB_pos.ne' (measure_mono_null (fun x hx ↦ by
    change (B.indicator (fun _ ↦ y)) x ≠ 0; simp [hx, hy]) hae)

/-- Non-vacuity and non-tautology witnesses for `IsModerateSobolevNet s`. -/
theorem exists_isModerateSobolevNet_and_not {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] (s : ℝ) :
    (∃ v : ℝ → H^{s}(E, F), IsModerateSobolevNet s v ∧ v 1 ≠ 0) ∧
      (∃ v : ℝ → H^{s}(E, F), ¬ IsModerateSobolevNet s v) := by
  obtain ⟨u, hu⟩ := exists_ne_zero_besselPotentialSpace (E := E) (F := F) s
  refine ⟨⟨fun ε ↦ ((ε⁻¹ : ℝ) : ℂ) • u, isModerateSobolevNet_iff.mpr <|
    isModerateNet_iff.mpr ⟨1, ‖u‖, norm_pos_iff.mpr hu, fun ε hε ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le),
        Nat.cast_one, zpow_neg_one, mul_comm]⟩, by simpa using hu⟩,
    ⟨fun ε ↦ ((Real.exp ε⁻¹ : ℝ) : ℂ) • u, fun h ↦
      not_isModerateNet_exp_inv hu (IsModerateNet.mono_norm h fun ε _ ↦ by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])⟩⟩

/-- Non-vacuity and non-tautology witnesses for `IsModerateSymbolNet m`. -/
theorem exists_isModerateSymbolNet_and_not {n : ℕ} {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [Nontrivial A] (m : ℝ) :
    (∃ a : ℝ → CoordinateSpace n × CoordinateSpace n → A,
      IsModerateSymbolNet m a ∧ a 1 (0, 0) ≠ 0) ∧
      (∃ a : ℝ → CoordinateSpace n × CoordinateSpace n → A, ¬ IsModerateSymbolNet m a) := by
  obtain ⟨T, hT⟩ := exists_ne (0 : A)
  let φ : CoordinateSpace n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ξ ↦ by positivity
  have hφ_bd : ∀ k : ℕ, ∃ C, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k φ ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k : ℝ) / 2) := fun k ↦ by
    simpa [sub_div] using
      exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := CoordinateSpace n) (m / 2) k
  refine ⟨⟨fun ε p ↦ (ε⁻¹ * φ p.2) • T, ⟨fun ε _ ↦
      (contDiff_const.mul (hφ.comp contDiff_snd)).smul contDiff_const, fun K _ α β ↦ ?_⟩,
      by simp [φ, hT]⟩,
    ⟨fun ε p ↦ (Real.exp ε⁻¹ * φ p.2) • T, fun ha ↦ ?_⟩⟩
  · obtain ⟨C, _, hC⟩ :=
      exists_bound_mixedDeriv_comp_snd (contDiff_infty.1 hφ _) (hφ_bd β.length) α
    refine ⟨1, (C + 1) * ‖T‖, by positivity, fun ε hε x _ ξ ↦ ?_⟩
    have hfn : (fun p : CoordinateSpace n × CoordinateSpace n ↦ (ε⁻¹ * φ p.2) • T) =
        ε⁻¹ • fun p : CoordinateSpace n × CoordinateSpace n ↦ φ p.2 • T := by
      ext p; rw [Pi.smul_apply, mul_smul]
    dsimp only
    rw [hfn, mixedDeriv_const_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le),
      Nat.cast_one, zpow_neg_one]
    let L : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight T
    have hL : (fun p : CoordinateSpace n × CoordinateSpace n ↦ φ p.2 • T) = L ∘ (φ ∘ Prod.snd) :=
      rfl
    have hmix : ‖mixedDeriv α β (fun p : CoordinateSpace n × CoordinateSpace n ↦ φ p.2 • T) x ξ‖ ≤
        C * ‖T‖ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
      rw [hL, L.mixedDeriv_comp_left (hφ.comp contDiff_snd)]
      calc ‖L (mixedDeriv α β (φ ∘ Prod.snd) x ξ)‖
          ≤ ‖L‖ * ‖mixedDeriv α β (φ ∘ Prod.snd) x ξ‖ := L.le_opNorm _
        _ ≤ ‖T‖ * (C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :=
            mul_le_mul (by simp [L]) (hC x ξ) (norm_nonneg _) (norm_nonneg T)
        _ = C * ‖T‖ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring
    have hp : 0 ≤ ε⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
      mul_nonneg (inv_nonneg.mpr hε.1.le) (rpow_weight_pos ξ _).le
    calc ε⁻¹ * ‖mixedDeriv α β (fun p ↦ φ p.2 • T) x ξ‖
        ≤ (C * ‖T‖) * (ε⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := by
            nlinarith [inv_nonneg.mpr hε.1.le]
      _ ≤ ((C + 1) * ‖T‖) * (ε⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg T)) hp
      _ = (C + 1) * ‖T‖ * ε⁻¹ * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring
  · obtain ⟨N, c, hc, hbd⟩ := ha.2 {0} isCompact_singleton [] []
    exact not_isModerateNet_exp_inv hT ⟨N, c, hc, fun ε hε ↦ by
      simpa [mixedDeriv_nil_nil, φ] using hbd ε hε 0 rfl 0⟩

end SobolevAndSymbolWitnesses

end Witnesses

end VeryWeakSolution
