module

public import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.ReidTaiAge.Cyclotomic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tai's Genus-Five Canonicity Theorem and Low-Genus Classification

This module establishes the exhaustive classification of subcanonical crystallographic rational
phase families across genera $1 \le \lvert I \rvert \le 4$ and deduces Tai's theorem that every
non-trivial crystallographic phase family in genus $\lvert I \rvert \ge 5$ has symmetric-square
deformation age at least $1$, together with sharp Eisenstein witnesses in genera $4$ and $5$.

## Main declarations
- `TauCeti.AlgebraicGeometry.AbelianVariety.IsSubcanonicalCrystallographicProfile`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isSubcanonicalCrystallographicProfile_iff`: Tai's
  eight low-genus subcanonical crystallographic profiles in genera $1 \le \lvert I \rvert \le 4$.
- `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_lt_one_iff_of_isCrystallographicPhase`:
  characterization of subcanonical ($\mathrm{age}_{\mathrm{Sym}^2}(\theta) < 1$) non-trivial
  crystallographic phase families across all genera.
- `TauCeti.AlgebraicGeometry.AbelianVariety.one_le_sym2Age_of_isCrystallographicPhase`: Tai's
  theorem on canonical singularities in genus $\lvert I \rvert \ge 5$.
- `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isCrystallographicPhase_one_le_sym2Age`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isCrystallographicPhase_sym2Age_lt_one`:
  non-vacuity witness in genus $5$ and sharpness witness in genus $4$.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

section Canonical

universe u

/-- A phase family $\theta : I \to \mathbb{Q}$ is a subcanonical crystallographic profile if the
cardinality $g = \lvert I \rvert$ satisfies $1 \le g \le 4$ and up to a central-inversion shift
$\delta \in \{0, \frac{1}{2}\}$ and a bijection $\sigma : \mathrm{Fin}\,g \xrightarrow{\sim} I$, the
shifted fractional-part tuple $r \mapsto \{\theta(\sigma(r)) + \delta\}$ is one of Tai's eight
low-genus profiles. -/
def IsSubcanonicalCrystallographicProfile {I : Type*} [Fintype I] (θ : I → ℚ) : Prop :=
  ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧
    ∃ e : Fin (Fintype.card I) ≃ I,
      let u : Fin (Fintype.card I) → ℚ := fun r ↦ Int.fract (θ (e r) + δ)
      (∃ h : Fintype.card I = 1,
        (u (Fin.cast h.symm 0) = 1 / 6 ∨ u (Fin.cast h.symm 0) = 1 / 4 ∨
          u (Fin.cast h.symm 0) = 1 / 3)) ∨
      (∃ h : Fintype.card I = 2,
        ((u (Fin.cast h.symm 0) = 1 / 2 ∧ u (Fin.cast h.symm 1) = 0) ∨
          (u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0) ∨
          (u (Fin.cast h.symm 0) = 1 / 4 ∧ u (Fin.cast h.symm 1) = 0))) ∨
      (∃ h : Fintype.card I = 3,
        u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0 ∧
          u (Fin.cast h.symm 2) = 0) ∨
      (∃ h : Fintype.card I = 4,
        u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0 ∧
          u (Fin.cast h.symm 2) = 0 ∧ u (Fin.cast h.symm 3) = 0)

@[simp]
theorem isSubcanonicalCrystallographicProfile_iff {I : Type*} [Fintype I] {θ : I → ℚ} :
    IsSubcanonicalCrystallographicProfile θ ↔
      ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧
        ∃ e : Fin (Fintype.card I) ≃ I,
          let u : Fin (Fintype.card I) → ℚ := fun r ↦ Int.fract (θ (e r) + δ)
          (∃ h : Fintype.card I = 1,
            (u (Fin.cast h.symm 0) = 1 / 6 ∨ u (Fin.cast h.symm 0) = 1 / 4 ∨
              u (Fin.cast h.symm 0) = 1 / 3)) ∨
          (∃ h : Fintype.card I = 2,
            ((u (Fin.cast h.symm 0) = 1 / 2 ∧ u (Fin.cast h.symm 1) = 0) ∨
              (u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0) ∨
              (u (Fin.cast h.symm 0) = 1 / 4 ∧ u (Fin.cast h.symm 1) = 0))) ∨
          (∃ h : Fintype.card I = 3,
            u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0 ∧
              u (Fin.cast h.symm 2) = 0) ∨
          (∃ h : Fintype.card I = 4,
            u (Fin.cast h.symm 0) = 1 / 6 ∧ u (Fin.cast h.symm 1) = 0 ∧
              u (Fin.cast h.symm 2) = 0 ∧ u (Fin.cast h.symm 3) = 0) := by
  rfl

private def smallCyclotomicFracts : Finset ℚ :=
  {1 / 6, 5 / 6, 1 / 3, 2 / 3, 1 / 4, 3 / 4}

private lemma fract_mem_of_isCrystallographicPhase_of_sym2Age_lt_one :
    ∀ {I : Type u} [Fintype I] {θ : I → ℚ},
      IsCrystallographicPhase θ → sym2Age θ < 1 →
        ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2 ∨
          Int.fract (θ i) ∈ smallCyclotomicFracts := by
  intro I _ θ hθ
  induction hθ with
  | empty θ => exact fun _ i ↦ isEmptyElim i
  | halfIntSingleton θ h0 =>
    intro _ i; rw [Subsingleton.elim i default]
    exact h0.elim Or.inl (Or.inr ∘ Or.inl)
  | @cyclotomicBlock J _ d θ hcyc =>
    intro hlt j
    have hcyc' := isCyclotomicHalfBlock_iff.mp hcyc
    have hd_small : d = 3 ∨ d = 4 ∨ d = 6 := by
      have hd3 := hcyc'.1
      by_contra hnot; push Not at hnot
      linarith [one_le_sym2Age_of_isCyclotomicHalfBlock (by omega) hnot.2.2 hcyc]
    rcases hcyc' with ⟨_, _, k, hk_prop, _⟩
    have hj := hk_prop j
    have hk1 := hj.1; have hkd := hj.2.1; have hk_cop := hj.2.2.1
    right; right; rw [hj.2.2.2]
    simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton]
    rcases hd_small with rfl | rfl | rfl
    · have : k j = 1 ∨ k j = 2 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
    · have : k j = 1 ∨ k j = 2 ∨ k j = 3 := by omega
      rcases this with h | h | h
      · rw [h]; norm_num
      · exfalso; rw [h] at hk_cop; revert hk_cop; decide
      · rw [h]; norm_num
    · have : k j = 1 ∨ k j = 2 ∨ k j = 3 ∨ k j = 4 ∨ k j = 5 := by omega
      rcases this with h | h | h | h | h
      · rw [h]; norm_num
      · exfalso; rw [h] at hk_cop; revert hk_cop; decide
      · exfalso; rw [h] at hk_cop; revert hk_cop; decide
      · exfalso; rw [h] at hk_cop; revert hk_cop; decide
      · rw [h]; norm_num
  | @sumElim I₁ I₂ _ _ θ₁ θ₂ _ _ ih₁ ih₂ =>
    intro hlt i
    rcases i with i₁ | i₂
    · exact ih₁ (lt_of_le_of_lt
        (sym2Age_le_of_injective Sum.inl Sum.inl_injective (Sum.elim θ₁ θ₂)) hlt) i₁
    · exact ih₂ (lt_of_le_of_lt
        (sym2Age_le_of_injective Sum.inr Sum.inr_injective (Sum.elim θ₁ θ₂)) hlt) i₂
  | compEquiv e _ ih =>
    intro hlt j; rw [sym2Age_comp_equiv] at hlt; exact ih hlt (e j)

private lemma two_point_sym2Age_eq {I : Type*} [Fintype I] {θ : I → ℚ} {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) :
    Int.fract (θ i₀ + θ i₀) + Int.fract (θ i₀ + θ i₁) + Int.fract (θ i₁ + θ i₁) ≤ sym2Age θ := by
  let f : Fin 2 → I := ![i₀, i₁]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  have hle := sym2Age_le_of_injective f hf_inj θ
  have h2 := two_mul_sym2Age (θ ∘ f)
  have hs1 : ∑ a : Fin 2, ∑ b : Fin 2, Int.fract ((θ ∘ f) a + (θ ∘ f) b) =
      Int.fract (θ i₀ + θ i₀) + Int.fract (θ i₀ + θ i₁) +
      (Int.fract (θ i₁ + θ i₀) + Int.fract (θ i₁ + θ i₁)) := by
    simp [Fin.sum_univ_two, f, add_assoc]
  have hs2 : ∑ a : Fin 2, Int.fract ((θ ∘ f) a + (θ ∘ f) a) =
      Int.fract (θ i₀ + θ i₀) + Int.fract (θ i₁ + θ i₁) := by
    simp [Fin.sum_univ_two, f]
  rw [hs1, hs2, add_comm (θ i₁) (θ i₀)] at h2
  linarith

private lemma pair_smallCyclotomicFracts_ge_one {a b : ℚ}
    (ha : a ∈ smallCyclotomicFracts) (hb : b ∈ smallCyclotomicFracts) :
    1 ≤ Int.fract (a + a) + Int.fract (a + b) + Int.fract (b + b) := by
  simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Int.fract]

private lemma subcanonicalProfile_of_fract_mem_zero_half {I : Type u} [Fintype I] {θ : I → ℚ}
    (h0half : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2)
    (hne : sym2Age θ ≠ 0) (hlt : sym2Age θ < 1) :
    IsSubcanonicalCrystallographicProfile θ := by
  classical
  let S₁ : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2
  have hk_pos : 1 ≤ S₁.card := by
    by_contra hk0
    have hall0 : ∀ i : I, Int.fract (θ i) = 0 := fun i ↦ (h0half i).resolve_right fun hh ↦ by
      have hm : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh⟩
      rw [Finset.card_eq_zero.mp (by omega : S₁.card = 0)] at hm
      exact Finset.notMem_empty i hm
    exact hne ((sym2Age_eq_zero_iff θ).mpr (Or.inl hall0))
  have hk_lt : S₁.card < Fintype.card I := by
    by_contra hge
    have huniv : S₁ = Finset.univ :=
      Finset.eq_univ_of_card S₁ (le_antisymm (Finset.card_le_univ S₁) (by omega))
    have hallh : ∀ i : I, Int.fract (θ i) = 1 / 2 := fun i ↦ by
      have hm : i ∈ S₁ := huniv ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp hm).2
    exact hne ((sym2Age_eq_zero_iff θ).mpr (Or.inr hallh))
  have hg2 : Fintype.card I = 2 := by
    by_cases hg3 : 3 ≤ Fintype.card I
    · linarith [one_le_sym2Age_of_fract_mem_zero_half h0half hg3 hk_pos hk_lt]
    · omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by omega : S₁.card = 1)
  have hi₀_half : Int.fract (θ i₀) = 1 / 2 := by
    have hm : i₀ ∈ S₁ := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hm).2
  let S₀ : Finset I := Finset.univ.erase i₀
  have hS₀_card : S₀.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hg2]
  obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hS₀_card
  have hne01 : i₁ ≠ i₀ := by
    have hm : i₁ ∈ S₀ := by rw [hi₁_eq]; exact Finset.mem_singleton_self i₁
    exact Finset.ne_of_mem_erase hm
  have hi₁_zero : Int.fract (θ i₁) = 0 := (h0half i₁).resolve_right fun hh ↦ by
    have hm : i₁ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hh⟩
    rw [hi₀_eq, Finset.mem_singleton] at hm
    exact hne01 hm
  let f : Fin 2 → I := ![i₀, i₁]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        · rfl
        · exact (hne01.symm hab).elim
        · exact (hne01 hab).elim
        · rfl, by simp [hg2]⟩
  let e : Fin (Fintype.card I) ≃ I := (finCongr hg2).trans (Equiv.ofBijective f hf_bij)
  refine ⟨0, Or.inl rfl, e, Or.inr (Or.inl ⟨hg2, Or.inl ?_⟩)⟩
  have he0 : e (Fin.cast hg2.symm 0) = i₀ := rfl
  have he1 : e (Fin.cast hg2.symm 1) = i₁ := rfl
  simp [he0, he1, hi₀_half, hi₁_zero]

private lemma subcanonicalProfile_of_unique_smallCyclotomic {I : Type u} [Fintype I] {θ : I → ℚ}
    (i₀ : I) (hi₀_mem : Int.fract (θ i₀) ∈ smallCyclotomicFracts)
    (hother_0half : ∀ j : I, j ≠ i₀ → Int.fract (θ j) = 0 ∨ Int.fract (θ j) = 1 / 2)
    (hlt : sym2Age θ < 1) :
    IsSubcanonicalCrystallographicProfile θ := by
  classical
  have hδ_exists : ∃ δ : ℚ, (δ = 0 ∨ δ = 1 / 2) ∧
      (Int.fract (θ i₀ + δ) = 1 / 6 ∨ Int.fract (θ i₀ + δ) = 1 / 4 ∨
        Int.fract (θ i₀ + δ) = 1 / 3) := by
    simp only [smallCyclotomicFracts, Finset.mem_insert, Finset.mem_singleton] at hi₀_mem
    rcases hi₀_mem with h | h | h | h | h | h
    · exact ⟨0, Or.inl rfl, Or.inl (by simp [h])⟩
    · exact ⟨1 / 2, Or.inr rfl,
        Or.inr (Or.inr (by rw [← Int.fract_fract_add, h]; norm_num [Int.fract]))⟩
    · exact ⟨0, Or.inl rfl, Or.inr (Or.inr (by simp [h]))⟩
    · exact ⟨1 / 2, Or.inr rfl,
        Or.inl (by rw [← Int.fract_fract_add, h]; norm_num [Int.fract])⟩
    · exact ⟨0, Or.inl rfl, Or.inr (Or.inl (by simp [h]))⟩
    · exact ⟨1 / 2, Or.inr rfl,
        Or.inr (Or.inl (by rw [← Int.fract_fract_add, h]; norm_num [Int.fract]))⟩
  obtain ⟨δ, hδ_val, hc_mem⟩ := hδ_exists
  let θ' : I → ℚ := fun i ↦ θ i + δ
  have hθ'_lt : sym2Age θ' < 1 := by
    have hθ'_age : sym2Age θ' = sym2Age θ := by
      rcases hδ_val with rfl | rfl
      · simp [θ']
      · exact sym2Age_add_half θ
    exact hθ'_age.trans_lt hlt
  let c := Int.fract (θ' i₀)
  have hother_zero : ∀ j : I, j ≠ i₀ → Int.fract (θ' j) = 0 := fun j hj ↦ by
    have hj0h : Int.fract (θ' j) = 0 ∨ Int.fract (θ' j) = 1 / 2 := by
      change Int.fract (θ j + δ) = 0 ∨ Int.fract (θ j + δ) = 1 / 2
      rw [← Int.fract_fract_add (θ j) δ]
      rcases hother_0half j hj with h0 | hh <;> rcases hδ_val with rfl | rfl
      · left; rw [h0]; norm_num
      · right; rw [h0]; norm_num [Int.fract]
      · right; rw [hh]; norm_num [Int.fract]
      · left; rw [hh]; norm_num [Int.fract]
    refine hj0h.resolve_right fun hh ↦ ?_
    have h2pt := two_point_sym2Age_eq (θ := θ') hj.symm
    rw [← Int.fract_fract_add_fract (θ' i₀) (θ' i₀), ← Int.fract_fract_add_fract (θ' i₀) (θ' j),
      ← Int.fract_fract_add_fract (θ' j) (θ' j)] at h2pt
    change Int.fract (c + c) + Int.fract (c + Int.fract (θ' j)) +
        Int.fract (Int.fract (θ' j) + Int.fract (θ' j)) ≤ sym2Age θ' at h2pt
    rw [hh] at h2pt
    rcases hc_mem with hc6 | hc4 | hc3
    · change c = 1 / 6 at hc6; rw [hc6] at h2pt; norm_num [Int.fract] at h2pt; linarith
    · change c = 1 / 4 at hc4; rw [hc4] at h2pt; norm_num [Int.fract] at h2pt; linarith
    · change c = 1 / 3 at hc3; rw [hc3] at h2pt; norm_num [Int.fract] at h2pt; linarith
  have hg_pos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i₀⟩
  obtain ⟨n, hn_eq⟩ : ∃ n, Fintype.card I = n + 1 := ⟨Fintype.card I - 1, by omega⟩
  have hcompl_card : Fintype.card (Finset.univ.erase i₀) = n := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hn_eq,
      Nat.add_sub_cancel]
  have hex_e : ∃ e_fin : Fin (n + 1) ≃ I,
      e_fin 0 = i₀ ∧ ∀ r : Fin n, e_fin r.succ ≠ i₀ := by
    obtain ⟨e_rest⟩ := Fintype.truncEquivFinOfCardEq hcompl_card
    let f_fin : Fin (n + 1) → I := Fin.cases i₀ (fun r ↦ (e_rest.symm r).1)
    have hf_inj : Function.Injective f_fin := fun a b hab ↦ by
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ b' => exact ((Finset.ne_of_mem_erase (e_rest.symm b').2) hab.symm).elim
      | succ a' =>
        induction b using Fin.cases with
        | zero => exact ((Finset.ne_of_mem_erase (e_rest.symm a').2) hab).elim
        | succ b' =>
          exact congrArg Fin.succ (e_rest.symm.injective (Subtype.ext hab))
    have hf_bij : Function.Bijective f_fin :=
      (Fintype.bijective_iff_injective_and_card f_fin).mpr ⟨hf_inj, by simp [hn_eq]⟩
    exact ⟨Equiv.ofBijective f_fin hf_bij, rfl,
      fun r ↦ Finset.ne_of_mem_erase (e_rest.symm r).2⟩
  obtain ⟨e_fin, he0, he_succ⟩ := hex_e
  have hθ'_comp : sym2Age θ' = ((n : ℚ) + 2) * c := by
    rw [← sym2Age_comp_equiv e_fin θ']
    have hcongr : sym2Age (θ' ∘ e_fin) = sym2Age (Fin.cases c (fun _ : Fin n ↦ (0 : ℚ))) := by
      refine sym2Age_congr_fract fun r ↦ ?_
      induction r using Fin.cases with
      | zero =>
        change Int.fract (θ' (e_fin 0)) = Int.fract c
        rw [he0]; exact (Int.fract_fract _).symm
      | succ r' =>
        change Int.fract (θ' (e_fin r'.succ)) = Int.fract 0
        rw [hother_zero (e_fin r'.succ) (he_succ r'), Int.fract_zero]
    have hc2 : 2 * c < 1 := by rcases hc_mem with h | h | h <;> change c = _ at h <;> linarith
    rw [hcongr, sym2Age_fin_cases_const (Int.fract_nonneg _) hc2]
  have hn_lt : ((n : ℚ) + 2) * c < 1 := hθ'_comp ▸ hθ'_lt
  let e_I : Fin (Fintype.card I) ≃ I := (finCongr hn_eq).trans e_fin
  refine ⟨δ, hδ_val, e_I, ?_⟩
  have hu0 : Int.fract (θ (e_I (Fin.cast hn_eq.symm 0)) + δ) = c := by
    change Int.fract (θ' (e_fin 0)) = c; rw [he0]
  have hu_succ : ∀ r : Fin n, Int.fract (θ (e_I (Fin.cast hn_eq.symm r.succ)) + δ) = 0 :=
    fun r ↦ hother_zero (e_fin r.succ) (he_succ r)
  rcases hc_mem with hc6 | hc4 | hc3
  · change c = 1 / 6 at hc6
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      have hn4 : n < 4 := by exact_mod_cast (by rw [hc6] at hn_lt; linarith : (n : ℚ) < 4)
      omega
    rcases hn_cases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hn_eq, Or.inl (by simpa [hc6] using hu0)⟩
    · exact Or.inr (Or.inl ⟨hn_eq, Or.inr (Or.inl ⟨by simpa [hc6] using hu0, hu_succ 0⟩)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hn_eq, by simpa [hc6] using hu0, hu_succ 0, hu_succ 1⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hn_eq, by simpa [hc6] using hu0, hu_succ 0, hu_succ 1, hu_succ 2⟩))
  · change c = 1 / 4 at hc4
    have hn_cases : n = 0 ∨ n = 1 := by
      have hn2 : n < 2 := by exact_mod_cast (by rw [hc4] at hn_lt; linarith : (n : ℚ) < 2)
      omega
    rcases hn_cases with rfl | rfl
    · exact Or.inl ⟨hn_eq, Or.inr (Or.inl (by simpa [hc4] using hu0))⟩
    · exact Or.inr (Or.inl ⟨hn_eq, Or.inr (Or.inr ⟨by simpa [hc4] using hu0, hu_succ 0⟩)⟩)
  · change c = 1 / 3 at hc3
    have hn_eq0 : n = 0 := by
      have hn1 : n < 1 := by exact_mod_cast (by rw [hc3] at hn_lt; linarith : (n : ℚ) < 1)
      omega
    subst hn_eq0
    exact Or.inl ⟨hn_eq, Or.inr (Or.inr (by simpa [hc3] using hu0))⟩

private lemma sym2Age_lt_one_of_subcanonicalProfile {I : Type u} [Fintype I] {θ : I → ℚ}
    (hprof : IsSubcanonicalCrystallographicProfile θ) : sym2Age θ < 1 := by
  rcases hprof with ⟨δ, hδ_val, e, hcases⟩
  let θ' : Fin (Fintype.card I) → ℚ := fun r ↦ θ (e r) + δ
  have hage_eq : sym2Age θ = sym2Age θ' := by
    have h1 : sym2Age θ' = sym2Age (θ ∘ e) := by
      rcases hδ_val with rfl | rfl
      · simp [θ']; rfl
      · exact sym2Age_add_half (θ ∘ e)
    rw [h1, sym2Age_comp_equiv]
  rw [hage_eq]
  dsimp only at hcases
  have h_eisenstein : ∀ (m : ℕ) (hm : Fintype.card I = m + 1),
      Int.fract (θ (e (Fin.cast hm.symm 0)) + δ) = 1 / 6 →
      (∀ r : Fin m, Int.fract (θ (e (Fin.cast hm.symm r.succ)) + δ) = 0) →
      sym2Age θ' = (m + 2 : ℚ) / 6 := fun m hm h0 hs ↦ by
    rw [← sym2Age_comp_equiv (finCongr hm.symm) θ']
    have hc : sym2Age (θ' ∘ finCongr hm.symm) = sym2Age (eisensteinPhase m) := by
      refine sym2Age_congr_fract fun r ↦ ?_
      induction r using Fin.cases with
      | zero =>
        change Int.fract (θ (e (Fin.cast hm.symm 0)) + δ) = Int.fract (eisensteinPhase m 0)
        rw [h0, eisensteinPhase_zero]; norm_num [Int.fract]
      | succ r' =>
        change Int.fract (θ (e (Fin.cast hm.symm r'.succ)) + δ) =
          Int.fract (eisensteinPhase m r'.succ)
        rw [hs r', eisensteinPhase_succ, Int.fract_zero]
    rw [hc, sym2Age_eisensteinPhase]
  rcases hcases with ⟨h1, h1_cases⟩ | ⟨h2, h2_cases⟩ | ⟨h3, h3_0, h3_1, h3_2⟩ |
    ⟨h4, h4_0, h4_1, h4_2, h4_3⟩
  · set c := Int.fract (θ' (Fin.cast h1.symm 0))
    rw [← sym2Age_comp_equiv (finCongr h1.symm) θ']
    have hcongr : sym2Age (θ' ∘ finCongr h1.symm) =
        sym2Age (Fin.cases c (fun _ : Fin 0 ↦ (0 : ℚ))) := by
      refine sym2Age_congr_fract fun r ↦ ?_
      fin_cases r; exact (Int.fract_fract _).symm
    have hc2 : 2 * c < 1 := by rcases h1_cases with hc | hc | hc <;> change c = _ at hc <;> linarith
    rw [hcongr, sym2Age_fin_cases_const (Int.fract_nonneg _) hc2]
    change ((0 : ℕ) + 2 : ℚ) * c < 1
    simp only [Nat.cast_zero, zero_add]
    exact hc2
  · rcases h2_cases with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
    · rw [← sym2Age_comp_equiv (finCongr h2.symm) θ']
      have hcongr : sym2Age (θ' ∘ finCongr h2.symm) = sym2Age (![(1 / 2 : ℚ), 0] : Fin 2 → ℚ) := by
        refine sym2Age_congr_fract fun r ↦ ?_
        fin_cases r
        · change Int.fract (θ (e (Fin.cast h2.symm 0)) + δ) = Int.fract (1 / 2 : ℚ)
          rw [hu0]; norm_num [Int.fract]
        · change Int.fract (θ (e (Fin.cast h2.symm 1)) + δ) = Int.fract (0 : ℚ)
          rw [hu1, Int.fract_zero]
      rw [hcongr]
      have h2mul := two_mul_sym2Age (![(1 / 2 : ℚ), 0] : Fin 2 → ℚ)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2mul
      norm_num [Int.fract] at h2mul; linarith
    · rw [h_eisenstein 1 h2 hu0 fun r ↦ by fin_cases r; exact hu1]; norm_num
    · rw [← sym2Age_comp_equiv (finCongr h2.symm) θ']
      have hcongr : sym2Age (θ' ∘ finCongr h2.symm) = sym2Age (gaussianPhase 1) := by
        refine sym2Age_congr_fract fun r ↦ ?_
        fin_cases r
        · change Int.fract (θ (e (Fin.cast h2.symm 0)) + δ) = Int.fract (gaussianPhase 1 0)
          rw [hu0, gaussianPhase_zero]; norm_num [Int.fract]
        · change Int.fract (θ (e (Fin.cast h2.symm 1)) + δ) =
            Int.fract (gaussianPhase 1 (0 : Fin 1).succ)
          rw [hu1, gaussianPhase_succ, Int.fract_zero]
      rw [hcongr, sym2Age_gaussianPhase]; norm_num
  · rw [h_eisenstein 2 h3 h3_0 fun r ↦ by fin_cases r; exacts [h3_1, h3_2]]; norm_num
  · rw [h_eisenstein 3 h4 h4_0 fun r ↦ by fin_cases r; exacts [h4_1, h4_2, h4_3]]; norm_num

/-- Low-genus subcanonical classification: for a crystallographic phase family $\theta : I \to
\mathbb{Q}$ with $\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ne 0$, one has
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) < 1$ if and only if $\theta$ is a subcanonical
crystallographic profile (`IsSubcanonicalCrystallographicProfile θ`). -/
theorem sym2Age_lt_one_iff_of_isCrystallographicPhase {I : Type u} [Fintype I] {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (hne : sym2Age θ ≠ 0) :
    sym2Age θ < 1 ↔ IsSubcanonicalCrystallographicProfile θ := by
  classical
  refine ⟨fun hlt ↦ ?_, sym2Age_lt_one_of_subcanonicalProfile⟩
  have hmem := fract_mem_of_isCrystallographicPhase_of_sym2Age_lt_one hθ hlt
  let C : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) ∈ smallCyclotomicFracts
  have hC_le : C.card ≤ 1 := by
    by_contra hgt
    obtain ⟨i₀, hi₀, i₁, hi₁, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have h1 := pair_smallCyclotomicFracts_ge_one
      (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hi₁).2
    have h2 := two_point_sym2Age_eq (θ := θ) hij
    rw [← Int.fract_fract_add_fract (θ i₀) (θ i₀), ← Int.fract_fract_add_fract (θ i₀) (θ i₁),
      ← Int.fract_fract_add_fract (θ i₁) (θ i₁)] at h2
    linarith
  by_cases hC0 : C.card = 0
  · refine subcanonicalProfile_of_fract_mem_zero_half (fun i ↦ ?_) hne hlt
    rcases hmem i with h0 | hh | hc
    · exact Or.inl h0
    · exact Or.inr hh
    · exfalso
      have hm : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩
      rw [Finset.card_eq_zero.mp hC0] at hm
      exact Finset.notMem_empty i hm
  · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
    have hi₀_mem : Int.fract (θ i₀) ∈ smallCyclotomicFracts := by
      have hm : i₀ ∈ C := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      exact (Finset.mem_filter.mp hm).2
    refine subcanonicalProfile_of_unique_smallCyclotomic i₀ hi₀_mem (fun j hj ↦ ?_) hlt
    rcases hmem j with h0 | hh | hc
    · exact Or.inl h0
    · exact Or.inr hh
    · exfalso
      have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩
      rw [hi₀_eq, Finset.mem_singleton] at hm
      exact hj hm

/-- Tai's theorem on canonical singularities in genus at least five: every crystallographic phase
family $\theta : I \to \mathbb{Q}$ with $\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ne 0$ and
$\lvert I \rvert \ge 5$ satisfies $\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ge 1$. -/
theorem one_le_sym2Age_of_isCrystallographicPhase {I : Type u} [Fintype I] {θ : I → ℚ}
    (hθ : IsCrystallographicPhase θ) (hne : sym2Age θ ≠ 0) (hg : 5 ≤ Fintype.card I) :
    1 ≤ sym2Age θ := by
  by_contra hlt
  push Not at hlt
  have hprof := (sym2Age_lt_one_iff_of_isCrystallographicPhase hθ hne).mp hlt
  rcases hprof with ⟨_, _, _, ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩⟩ <;> omega

end Canonical

section Witnesses

private def finSuccEquivSum (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := by induction i using Fin.cases <;> rfl
  right_inv s := by
    rcases s with a | b
    · fin_cases a; rfl
    · rfl

private lemma isCrystallographicPhase_zero_fin :
    ∀ n : ℕ, IsCrystallographicPhase (0 : Fin n → ℚ)
  | 0 => IsCrystallographicPhase.empty _
  | n + 1 => by
    let θ₁ : Fin 1 → ℚ := 0
    have h₁ : IsCrystallographicPhase θ₁ :=
      IsCrystallographicPhase.halfIntSingleton θ₁ (Or.inl (by simp [θ₁]))
    have hsum := IsCrystallographicPhase.sumElim h₁ (isCrystallographicPhase_zero_fin n)
    have hcomp := IsCrystallographicPhase.compEquiv (finSuccEquivSum n) hsum
    have heq : Sum.elim θ₁ (0 : Fin n → ℚ) ∘ finSuccEquivSum n = (0 : Fin (n + 1) → ℚ) := by
      ext i
      induction i using Fin.cases <;> rfl
    rwa [heq] at hcomp

private lemma isCrystallographicPhase_eisensteinPhase (n : ℕ) :
    IsCrystallographicPhase (eisensteinPhase n) := by
  let θ₆ : Fin 1 → ℚ := fun _ ↦ 1 / 6
  have hcyc : IsCyclotomicHalfBlock 6 θ₆ := by
    rw [isCyclotomicHalfBlock_iff]
    refine ⟨by omega, by decide, fun _ ↦ 1, ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    intro _
    exact ⟨le_rfl, (by decide : 1 < 6), Nat.coprime_one_left 6, by norm_num [θ₆, Int.fract]⟩
  have hsum := IsCrystallographicPhase.sumElim (IsCrystallographicPhase.cyclotomicBlock hcyc)
    (isCrystallographicPhase_zero_fin n)
  have hcomp := IsCrystallographicPhase.compEquiv (finSuccEquivSum n) hsum
  have heq : Sum.elim θ₆ (0 : Fin n → ℚ) ∘ finSuccEquivSum n = eisensteinPhase n := by
    ext i
    induction i using Fin.cases <;> simp [finSuccEquivSum, θ₆]
  rwa [heq] at hcomp

/-- Non-vacuity witness for Tai's genus-five theorem: `eisensteinPhase 4` on `Fin 5` is a
crystallographic phase family with non-zero symmetric-square age equal to $1 \ge 1$. -/
theorem exists_isCrystallographicPhase_one_le_sym2Age :
    ∃ θ : Fin 5 → ℚ, IsCrystallographicPhase θ ∧ sym2Age θ ≠ 0 ∧ 1 ≤ sym2Age θ :=
  ⟨eisensteinPhase 4, isCrystallographicPhase_eisensteinPhase 4,
    by rw [sym2Age_eisensteinPhase]; norm_num,
    by rw [sym2Age_eisensteinPhase]; norm_num⟩

/-- Non-tautology witness in genus $4$: `eisensteinPhase 3` on `Fin 4` is a crystallographic phase
family with non-zero symmetric-square age $\frac{5}{6} < 1$, witnessing sharpness of the genus
threshold $\lvert I \rvert \ge 5$ in `one_le_sym2Age_of_isCrystallographicPhase`. -/
theorem exists_isCrystallographicPhase_sym2Age_lt_one :
    ∃ θ : Fin 4 → ℚ, IsCrystallographicPhase θ ∧ sym2Age θ ≠ 0 ∧ sym2Age θ < 1 :=
  ⟨eisensteinPhase 3, isCrystallographicPhase_eisensteinPhase 3,
    by rw [sym2Age_eisensteinPhase]; norm_num,
    by rw [sym2Age_eisensteinPhase]; norm_num⟩

end Witnesses

end TauCeti.AlgebraicGeometry.AbelianVariety
