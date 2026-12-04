module

public import PaperLib.GroupTheory.Braid.BraidCenter

import Mathlib.Tactic.Group

/-!
# Perfectness of Braid Derived Subgroups and Direct-Product Splitting of `P_3`

This module develops three structural results on Artin braid groups `BraidGroup n` and pure braid
subgroups `pureSubgroup n`:

1. **Splitting of the Artin exponent sum (`n ≥ 2`)**: the canonical section
   `exponentSumSection n hn : Multiplicative ℤ →* BraidGroup n` sending `ofAdd k ↦ sigma 0 ^ k`
   splits `ArtinGroup.exponentSum` on the right (`exponentSum_exponentSumSection`,
   `exponentSumSection_injective`, `exponentSum_surjective`).
2. **Gorin–Lin theorem (`n ≥ 5`)**: the derived subgroup `commutator (BraidGroup n)` is perfect,
   i.e., `⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆ = commutator (BraidGroup n)`
   (`commutator_commutator_eq_commutator_of_five_le`) and equivalently
   `commutator (commutator (BraidGroup n)) = ⊤` (`commutator_derivedSubgroup_eq_top_of_five_le`).
3. **Direct-product splitting of `pureSubgroup 3` and half-twist commutator inversion**:
   identifying `pureSubgroup 2 ≃* Multiplicative ℤ` (`pureSubgroupTwoMulEquiv`) and untwisting the
   Markov–Artin semidirect product `pureBraidCombingEquiv 2` via `artinRep_fullTwist 2` yields a
   canonical direct-product isomorphism
   `pureThreeMulEquiv : FreeGroup (Fin 2) × Multiplicative ℤ ≃* pureSubgroup 3` and surjective
   projection `pureThreeToFreeGroup : pureSubgroup 3 →* FreeGroup (Fin 2)`. Evaluating
   `pureThreeToFreeGroup` on `sigma 0 ^ 2`, `sigma 1 ^ 2`, and their commutator maps
   `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆` up to an automorphism of `FreeGroup (Fin 2)` to the standard
   free-group commutator `⁅FreeGroup.of 0, FreeGroup.of 1⁆`, proving
   `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆ ≠ 1`, while conjugation by `halfTwist 3` inverts
   `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆`.

## Main declarations

- `TauCeti.BraidGroup.exponentSumSection`, `TauCeti.BraidGroup.exponentSumSection_def`,
  `TauCeti.BraidGroup.exponentSumSection_ofAdd`,
  `TauCeti.BraidGroup.exponentSum_exponentSumSection`,
  `TauCeti.BraidGroup.exponentSumSection_injective`, `TauCeti.BraidGroup.exponentSum_surjective`:
  splitting section of the Artin exponent sum for `n ≥ 2`.
- `TauCeti.BraidGroup.commutator_commutator_eq_commutator_of_five_le`,
  `TauCeti.BraidGroup.commutator_derivedSubgroup_eq_top_of_five_le`: Gorin–Lin theorem that
  `[B_n, B_n]` is perfect for `n ≥ 5`.
- `TauCeti.BraidGroup.pureSubgroupTwoMulEquiv`, `TauCeti.BraidGroup.pureThreeMulEquiv`,
  `TauCeti.BraidGroup.pureThreeToFreeGroup`,
  `TauCeti.BraidGroup.pureThreeToFreeGroup_surjective`,
  `TauCeti.BraidGroup.pureThreeToFreeGroup_sigma_zero_sq`,
  `TauCeti.BraidGroup.pureThreeToFreeGroup_sigma_one_sq`,
  `TauCeti.BraidGroup.pureThreeToFreeGroup_commutator_sigma_sq`,
  `TauCeti.BraidGroup.exists_mulEquiv_pureThreeToFreeGroup_commutator_sigma_sq`: direct-product
  splitting `P_3 ≃* F_2 × ℤ` and free-group projection values.
- `TauCeti.BraidGroup.halfTwist_conj_sigma_zero_sq`,
  `TauCeti.BraidGroup.halfTwist_conj_sigma_one_sq`,
  `TauCeti.BraidGroup.halfTwist_conj_commutator_sigma_sq`,
  `TauCeti.BraidGroup.commutator_sigma_sq_ne_one`: half-twist inversion and nontriviality of
  `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆` in `BraidGroup 3`.
-/

public section

open scoped commutatorElement

namespace TauCeti.BraidGroup

/-! ### 1. Splitting Section of the Artin Exponent Sum -/

section ExponentSumSection

/-- For `n ≥ 2`, the canonical splitting section `Multiplicative ℤ →* BraidGroup n` of
`ArtinGroup.exponentSum`, mapping `Multiplicative.ofAdd k` to `sigma ⟨0, _⟩ ^ k`. -/
def exponentSumSection (n : ℕ) (hn : 2 ≤ n) : Multiplicative ℤ →* BraidGroup n where
  toFun k := sigma (n := n) ⟨0, by omega⟩ ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

/-- Defining equation for `exponentSumSection`. -/
theorem exponentSumSection_def (n : ℕ) (hn : 2 ≤ n) (k : Multiplicative ℤ) :
    exponentSumSection n hn k = sigma (n := n) ⟨0, by omega⟩ ^ Multiplicative.toAdd k := (rfl)

/-- Evaluating `exponentSumSection n hn` at `Multiplicative.ofAdd k` gives `sigma ⟨0, _⟩ ^ k`. -/
@[simp, grind =]
theorem exponentSumSection_ofAdd (n : ℕ) (hn : 2 ≤ n) (k : ℤ) :
    exponentSumSection n hn (Multiplicative.ofAdd k) = sigma (n := n) ⟨0, by omega⟩ ^ k := by
  rw [exponentSumSection_def, toAdd_ofAdd]

/-- `exponentSumSection n hn` is a right inverse to `ArtinGroup.exponentSum` for `n ≥ 2`. -/
@[simp, grind =]
theorem exponentSum_exponentSumSection (n : ℕ) (hn : 2 ≤ n) (k : Multiplicative ℤ) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (exponentSumSection n hn k) = k := by
  rw [exponentSumSection_def, map_zpow, exponentSum_sigma]
  exact Multiplicative.toAdd.injective (by simp)

/-- For `n ≥ 2`, `exponentSumSection n hn` is injective. -/
theorem exponentSumSection_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (exponentSumSection n hn) :=
  Function.LeftInverse.injective (exponentSum_exponentSumSection n hn)

/-- For `n ≥ 2`, the Artin exponent-sum homomorphism on `BraidGroup n` is surjective. -/
theorem exponentSum_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1))) :=
  Function.RightInverse.surjective (exponentSum_exponentSumSection n hn)

end ExponentSumSection

/-! ### 2. Gorin–Lin Theorem: Perfectness of `[B_n, B_n]` for `n ≥ 5` -/

section GorinLinPerfect

private lemma sigma_mul_sigma_inv_mem_commutator {n : ℕ} (i j : Fin (n - 1)) :
    sigma i * (sigma j)⁻¹ ∈ commutator (BraidGroup n) := by
  rw [commutator_eq_ker_exponentSum, MonoidHom.mem_ker, map_mul, map_inv,
    exponentSum_sigma, exponentSum_sigma, mul_inv_cancel]

private lemma sigma_one_mul_sigma_zero_inv_mem_second_derived {n : ℕ} (hn : 5 ≤ n) :
    sigma (n := n) ⟨1, by omega⟩ * (sigma (n := n) ⟨0, by omega⟩)⁻¹ ∈
      ⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆ := by
  set s₀ : BraidGroup n := sigma (n := n) ⟨0, by omega⟩
  set s₁ : BraidGroup n := sigma (n := n) ⟨1, by omega⟩
  set s₃ : BraidGroup n := sigma (n := n) ⟨3, by omega⟩
  set z : BraidGroup n := s₀ * s₃⁻¹
  set y : BraidGroup n := s₁ * s₃⁻¹
  have hz_mem : z ∈ commutator (BraidGroup n) := sigma_mul_sigma_inv_mem_commutator _ _
  have hy_mem : y ∈ commutator (BraidGroup n) := sigma_mul_sigma_inv_mem_commutator _ _
  have hc03 : s₀ * s₃ = s₃ * s₀ := sigma_mul_sigma_comm (Or.inl (by simp))
  have hc13 : s₁ * s₃ = s₃ * s₁ := sigma_mul_sigma_comm (Or.inl (by simp))
  have hci03 : s₃⁻¹ * s₀ = s₀ * s₃⁻¹ := by
    calc
      s₃⁻¹ * s₀ = s₃⁻¹ * (s₀ * s₃) * s₃⁻¹ := by group
      _ = s₃⁻¹ * (s₃ * s₀) * s₃⁻¹ := by rw [hc03]
      _ = s₀ * s₃⁻¹ := by group
  have hci13 : s₃⁻¹ * s₁ = s₁ * s₃⁻¹ := by
    calc
      s₃⁻¹ * s₁ = s₃⁻¹ * (s₁ * s₃) * s₃⁻¹ := by group
      _ = s₃⁻¹ * (s₃ * s₁) * s₃⁻¹ := by rw [hc13]
      _ = s₁ * s₃⁻¹ := by group
  have hbraid01 : s₀ * s₁ * s₀ = s₁ * s₀ * s₁ := sigma_braid (Or.inl (by simp))
  have hbraid_zy : z * y * z = y * z * y := by
    calc
      z * y * z = s₀ * (s₃⁻¹ * s₁) * (s₃⁻¹ * s₀) * s₃⁻¹ := by simp only [z, y]; group
      _ = s₀ * (s₁ * s₃⁻¹) * (s₀ * s₃⁻¹) * s₃⁻¹ := by rw [hci13, hci03]
      _ = s₀ * s₁ * (s₃⁻¹ * s₀) * s₃⁻¹ * s₃⁻¹ := by group
      _ = (s₀ * s₁ * s₀) * s₃⁻¹ * s₃⁻¹ * s₃⁻¹ := by rw [hci03]; group
      _ = (s₁ * s₀ * s₁) * s₃⁻¹ * s₃⁻¹ * s₃⁻¹ := by rw [hbraid01]
      _ = s₁ * s₀ * (s₁ * s₃⁻¹) * s₃⁻¹ * s₃⁻¹ := by group
      _ = s₁ * s₀ * (s₃⁻¹ * s₁) * s₃⁻¹ * s₃⁻¹ := by rw [hci13]
      _ = s₁ * (s₀ * s₃⁻¹) * (s₁ * s₃⁻¹) * s₃⁻¹ := by group
      _ = s₁ * (s₃⁻¹ * s₀) * (s₃⁻¹ * s₁) * s₃⁻¹ := by rw [hci03, hci13]
      _ = y * z * y := by simp only [z, y]; group
  have hcomm_eq : ⁅z⁻¹, y⁻¹⁆ = s₁ * s₀⁻¹ := by
    calc
      ⁅z⁻¹, y⁻¹⁆ = z⁻¹ * y⁻¹ * (z * y * z) * z⁻¹ := by rw [commutatorElement_def]; group
      _ = z⁻¹ * y⁻¹ * (y * z * y) * z⁻¹ := by rw [hbraid_zy]
      _ = y * z⁻¹ := by group
      _ = s₁ * s₀⁻¹ := by simp only [z, y]; group
  rw [← hcomm_eq]
  exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hz_mem) (Subgroup.inv_mem _ hy_mem)

private lemma conj_triple_sigma_step {n i : ℕ} (hi : i + 3 < n) :
    let d := sigma (n := n) ⟨i, by omega⟩ * sigma (n := n) ⟨i + 1, by omega⟩ *
      sigma (n := n) ⟨i + 2, by omega⟩
    d * (sigma (n := n) ⟨i + 1, by omega⟩ * (sigma (n := n) ⟨i, by omega⟩)⁻¹) * d⁻¹ =
      sigma (n := n) ⟨i + 2, by omega⟩ * (sigma (n := n) ⟨i + 1, by omega⟩)⁻¹ := by
  intro d
  set a : BraidGroup n := sigma (n := n) ⟨i, by omega⟩
  set b : BraidGroup n := sigma (n := n) ⟨i + 1, by omega⟩
  set c : BraidGroup n := sigma (n := n) ⟨i + 2, by omega⟩
  have hac : a * c = c * a := sigma_mul_sigma_comm (Or.inl (by simp))
  have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp))
  have hbc : b * c * b = c * b * c := sigma_braid (Or.inl (by simp))
  have hda : d * a = b * d := by
    calc
      d * a = a * b * (c * a) := by simp only [d, a, b, c]; group
      _ = (a * b * a) * c := by rw [← hac]; group
      _ = (b * a * b) * c := by rw [hab]
      _ = b * d := by simp only [d, a, b, c]; group
  have hdb : d * b = c * d := by
    calc
      d * b = a * (b * c * b) := by simp only [d, a, b, c]; group
      _ = (a * c) * b * c := by rw [hbc]; group
      _ = (c * a) * b * c := by rw [hac]
      _ = c * d := by simp only [d, a, b, c]; group
  calc
    d * (b * a⁻¹) * d⁻¹ = (d * b) * (d * a)⁻¹ := by group
    _ = (c * d) * (b * d)⁻¹ := by rw [hdb, hda]
    _ = c * b⁻¹ := by group

private lemma sigma_succ_mul_sigma_inv_mem_second_derived {n : ℕ} (hn : 5 ≤ n) :
    ∀ {i : ℕ} (hi : i + 1 < n - 1),
      sigma (n := n) ⟨i + 1, hi⟩ * (sigma (n := n) ⟨i, by omega⟩)⁻¹ ∈
        ⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆ := by
  intro i
  induction i with
  | zero =>
    intro _
    exact sigma_one_mul_sigma_zero_inv_mem_second_derived hn
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hnorm : ⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆.Normal := inferInstance
    let d : BraidGroup n :=
      sigma (n := n) ⟨k, by omega⟩ * sigma (n := n) ⟨k + 1, by omega⟩ *
        sigma (n := n) ⟨k + 2, by omega⟩
    have hconj := hnorm.conj_mem _ hprev d
    rwa [conj_triple_sigma_step (n := n) (i := k) (by omega)] at hconj

/-- **Gorin–Lin Theorem**: for `n ≥ 5`, the derived subgroup `commutator (BraidGroup n)` is
perfect, i.e.,
`⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆ = commutator (BraidGroup n)`. -/
theorem commutator_commutator_eq_commutator_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆ = commutator (BraidGroup n) := by
  set K : Subgroup (BraidGroup n) := ⁅commutator (BraidGroup n), commutator (BraidGroup n)⁆
  refine le_antisymm (Subgroup.commutator_mono le_top le_top) ?_
  have hnorm : K.Normal := inferInstance
  let q : BraidGroup n →* BraidGroup n ⧸ K := QuotientGroup.mk' K
  have hq_sigma : ∀ j : Fin (n - 1), q (sigma j) = q (sigma (n := n) ⟨0, by omega⟩) := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => rfl
    | succ k ih =>
      have hmem : sigma (n := n) ⟨k + 1, hj⟩ * (sigma (n := n) ⟨k, by omega⟩)⁻¹ ∈ K :=
        sigma_succ_mul_sigma_inv_mem_second_derived hn hj
      have hq1 : q (sigma (n := n) ⟨k + 1, hj⟩ * (sigma (n := n) ⟨k, by omega⟩)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at hq1
      exact hq1.trans (ih (by omega))
  have hq_zpow : ∀ b : BraidGroup n, ∃ k : ℤ, q b = q (sigma (n := n) ⟨0, by omega⟩) ^ k := by
    intro b
    induction b using sigma_induction_on with
    | one => exact ⟨0, by simp⟩
    | sigma i => exact ⟨1, by rw [zpow_one, hq_sigma i]⟩
    | mul x y hx hy =>
      rcases hx with ⟨kx, hkx⟩
      rcases hy with ⟨ky, hky⟩
      exact ⟨kx + ky, by rw [map_mul, hkx, hky, zpow_add]⟩
    | inv x hx =>
      rcases hx with ⟨kx, hkx⟩
      exact ⟨-kx, by rw [map_inv, hkx, zpow_neg]⟩
  refine Subgroup.commutator_le.mpr fun a _ b _ ↦ ?_
  rw [← QuotientGroup.eq_one_iff (N := K)]
  change q ⁅a, b⁆ = 1
  obtain ⟨ka, hka⟩ := hq_zpow a
  obtain ⟨kb, hkb⟩ := hq_zpow b
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hka, hkb]
  rw [← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_add]
  have hzero : ka + kb + -ka + -kb = 0 := by omega
  rw [hzero, zpow_zero]

/-- **Gorin–Lin Theorem** (intrinsic form): for `n ≥ 5`, the commutator subgroup of the group
`commutator (BraidGroup n)` equals `⊤`. -/
theorem commutator_derivedSubgroup_eq_top_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    commutator (commutator (BraidGroup n)) = ⊤ := by
  apply Subgroup.map_injective (commutator (BraidGroup n)).subtype_injective
  rw [Subgroup.map_top, Subgroup.range_subtype]
  change Subgroup.map (commutator (BraidGroup n)).subtype ⁅⊤, ⊤⁆ = commutator (BraidGroup n)
  rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  exact commutator_commutator_eq_commutator_of_five_le hn

end GorinLinPerfect

/-! ### 3. Direct-Product Splitting of `pureSubgroup 3` and Half-Twist Inversion -/

section PureBraidThreeSplit

private lemma two_dvd_toAdd_twoMulEquiv_of_mem_pureSubgroup (p : pureSubgroup 2) :
    2 ∣ Multiplicative.toAdd (twoMulEquiv p.1) := by
  have hp_eq : sigma (n := 2) 0 ^ Multiplicative.toAdd (twoMulEquiv p.1) = p.1 := by
    rw [← twoMulEquiv_symm_apply, twoMulEquiv.symm_apply_apply]
  have hpure : sigma (n := 2) 0 ^ Multiplicative.toAdd (twoMulEquiv p.1) ∈ pureSubgroup 2 :=
    hp_eq.symm ▸ p.2
  exact even_iff_two_dvd.mp ((sigma_zpow_mem_pureSubgroup_iff (n := 2) 0 _).mp hpure)

private def pureSubgroupTwoToMulInt : pureSubgroup 2 →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd (twoMulEquiv p.1) / 2)
  map_one' := by simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    simp only [Subgroup.coe_mul, map_mul, toAdd_mul, toAdd_ofAdd]
    have hp := two_dvd_toAdd_twoMulEquiv_of_mem_pureSubgroup p
    have hq := two_dvd_toAdd_twoMulEquiv_of_mem_pureSubgroup q
    omega

private def mulIntToPureSubgroupTwo : Multiplicative ℤ →* pureSubgroup 2 where
  toFun k := pureFullTwist 2 ^ Multiplicative.toAdd k
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

/-- The canonical group isomorphism `pureSubgroup 2 ≃* Multiplicative ℤ`, sending the full twist
`pureFullTwist 2` (`= ⟨fullTwist 2, fullTwist_mem_pureSubgroup 2⟩`) to `Multiplicative.ofAdd 1`. -/
def pureSubgroupTwoMulEquiv : pureSubgroup 2 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv pureSubgroupTwoToMulInt mulIntToPureSubgroupTwo
    (MonoidHom.ext fun p ↦ Subtype.ext <| by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pureSubgroupTwoToMulInt,
        mulIntToPureSubgroupTwo, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Subgroup.coe_zpow,
        coe_pureFullTwist, fullTwist_two]
      have hp := two_dvd_toAdd_twoMulEquiv_of_mem_pureSubgroup p
      have hmul : 2 * (Multiplicative.toAdd (twoMulEquiv p.1) / 2) =
          Multiplicative.toAdd (twoMulEquiv p.1) := by omega
      calc
        (sigma (n := 2) 0 ^ (2 : ℕ)) ^ (Multiplicative.toAdd (twoMulEquiv p.1) / 2) =
            sigma (n := 2) 0 ^ ((2 : ℤ) * (Multiplicative.toAdd (twoMulEquiv p.1) / 2)) := by
          rw [← zpow_natCast, ← zpow_mul]; rfl
        _ = sigma (n := 2) 0 ^ Multiplicative.toAdd (twoMulEquiv p.1) := by rw [hmul]
        _ = p.1 := by rw [← twoMulEquiv_symm_apply, twoMulEquiv.symm_apply_apply])
    (MonoidHom.ext fun k ↦ Multiplicative.toAdd.injective <| by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pureSubgroupTwoToMulInt,
        mulIntToPureSubgroupTwo, MonoidHom.coe_mk, OneHom.coe_mk, coe_pureFullTwist, fullTwist_two,
        map_zpow, map_pow, twoMulEquiv_sigma, toAdd_ofAdd, toAdd_zpow, toAdd_pow, smul_eq_mul,
        nsmul_eq_mul]
      omega)

/-- Defining formula for `pureSubgroupTwoMulEquiv`. -/
theorem pureSubgroupTwoMulEquiv_def (p : pureSubgroup 2) :
    pureSubgroupTwoMulEquiv p =
      Multiplicative.ofAdd (Multiplicative.toAdd (twoMulEquiv p.1) / 2) := (rfl)

/-- Inverse formula for `pureSubgroupTwoMulEquiv.symm`. -/
theorem pureSubgroupTwoMulEquiv_symm_apply (k : Multiplicative ℤ) :
    pureSubgroupTwoMulEquiv.symm k = pureFullTwist 2 ^ Multiplicative.toAdd k := (rfl)

/-- `pureSubgroupTwoMulEquiv` maps `pureFullTwist 2` to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem pureSubgroupTwoMulEquiv_pureFullTwist :
    pureSubgroupTwoMulEquiv (pureFullTwist 2) = Multiplicative.ofAdd 1 := by
  rw [pureSubgroupTwoMulEquiv_def, coe_pureFullTwist, fullTwist_two, map_pow, twoMulEquiv_sigma]
  apply Multiplicative.toAdd.injective
  simp

/-- `pureSubgroupTwoMulEquiv.symm` maps `Multiplicative.ofAdd k` to `pureFullTwist 2 ^ k`. -/
@[simp, grind =]
theorem pureSubgroupTwoMulEquiv_symm_ofAdd (k : ℤ) :
    pureSubgroupTwoMulEquiv.symm (Multiplicative.ofAdd k) = pureFullTwist 2 ^ k := by
  rw [pureSubgroupTwoMulEquiv_symm_apply, toAdd_ofAdd]

private lemma pureSubgroupTwo_eq_zpow (p : pureSubgroup 2) :
    p = pureFullTwist 2 ^ Multiplicative.toAdd (pureSubgroupTwoMulEquiv p) := by
  simpa only [pureSubgroupTwoMulEquiv_symm_apply] using
    (pureSubgroupTwoMulEquiv.symm_apply_apply p).symm

private lemma pureArtinRep_two_zpow_pureFullTwist (k : ℤ) :
    pureArtinRep 2 (pureFullTwist 2 ^ k) = MulAut.conj (orderedGenProd 2 ^ k) := by
  rw [pureArtinRep_apply, Subgroup.coe_zpow, coe_pureFullTwist, artinRep_fullTwist_zpow]

private def untwistPureThreeFwd :
    FreeGroup (Fin 2) × Multiplicative ℤ →*
      FreeGroup (Fin 2) ⋊[pureArtinRep 2] pureSubgroup 2 where
  toFun x := ⟨x.1 * orderedGenProd 2 ^ (-Multiplicative.toAdd x.2),
    pureFullTwist 2 ^ Multiplicative.toAdd x.2⟩
  map_one' := SemidirectProduct.ext (by simp) (by simp)
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ ?_
    · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, SemidirectProduct.mul_left,
        pureArtinRep_two_zpow_pureFullTwist, MulAut.conj_apply, neg_add, zpow_add]
      group
    · simp only [Prod.snd_mul, toAdd_mul, SemidirectProduct.mul_right, zpow_add]

private def untwistPureThreeInv :
    FreeGroup (Fin 2) ⋊[pureArtinRep 2] pureSubgroup 2 →*
      FreeGroup (Fin 2) × Multiplicative ℤ where
  toFun x :=
    (x.left * orderedGenProd 2 ^ Multiplicative.toAdd (pureSubgroupTwoMulEquiv x.right),
      pureSubgroupTwoMulEquiv x.right)
  map_one' := Prod.ext (by simp) (by simp)
  map_mul' x y := by
    refine Prod.ext ?_ ?_
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, toAdd_mul,
        Prod.fst_mul]
      have hx : pureArtinRep 2 x.right =
          MulAut.conj
            (orderedGenProd 2 ^ Multiplicative.toAdd (pureSubgroupTwoMulEquiv x.right)) := by
        have h := pureArtinRep_two_zpow_pureFullTwist
          (Multiplicative.toAdd (pureSubgroupTwoMulEquiv x.right))
        rwa [← pureSubgroupTwo_eq_zpow x.right] at h
      rw [hx, MulAut.conj_apply, zpow_add]
      group
    · simp only [SemidirectProduct.mul_right, map_mul, Prod.snd_mul]

private def untwistPureThreeEquiv :
    FreeGroup (Fin 2) × Multiplicative ℤ ≃*
      FreeGroup (Fin 2) ⋊[pureArtinRep 2] pureSubgroup 2 :=
  MonoidHom.toMulEquiv untwistPureThreeFwd untwistPureThreeInv
    (MonoidHom.ext fun x ↦ Prod.ext
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, untwistPureThreeFwd,
          untwistPureThreeInv, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow,
          pureSubgroupTwoMulEquiv_pureFullTwist, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one,
          zpow_neg, inv_mul_cancel_right])
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, untwistPureThreeFwd,
          untwistPureThreeInv, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow,
          pureSubgroupTwoMulEquiv_pureFullTwist]
        exact Multiplicative.toAdd.injective (by simp)))
    (MonoidHom.ext fun x ↦ SemidirectProduct.ext
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, untwistPureThreeFwd,
          untwistPureThreeInv, MonoidHom.coe_mk, OneHom.coe_mk, zpow_neg, mul_inv_cancel_right])
      (by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, untwistPureThreeFwd,
          untwistPureThreeInv, MonoidHom.coe_mk, OneHom.coe_mk]
        exact (pureSubgroupTwo_eq_zpow x.right).symm))

/-- Canonical direct-product splitting `FreeGroup (Fin 2) × Multiplicative ℤ ≃* pureSubgroup 3`,
obtained by untwisting `pureBraidCombingEquiv 2` via `artinRep_fullTwist 2`. -/
noncomputable def pureThreeMulEquiv :
    FreeGroup (Fin 2) × Multiplicative ℤ ≃* pureSubgroup 3 :=
  untwistPureThreeEquiv.trans (pureBraidCombingEquiv 2)

/-- Defining formula for `pureThreeMulEquiv`. -/
theorem pureThreeMulEquiv_def (x : FreeGroup (Fin 2) × Multiplicative ℤ) :
    pureThreeMulEquiv x =
      pureBraidCombingEquiv 2
        ⟨x.1 * orderedGenProd 2 ^ (-Multiplicative.toAdd x.2),
          pureFullTwist 2 ^ Multiplicative.toAdd x.2⟩ := (rfl)

/-- Forward evaluation of `pureThreeMulEquiv` on `(w, Multiplicative.ofAdd k)`. -/
theorem pureThreeMulEquiv_ofAdd (w : FreeGroup (Fin 2)) (k : ℤ) :
    pureThreeMulEquiv (w, Multiplicative.ofAdd k) =
      pureBraidCombingEquiv 2 ⟨w * orderedGenProd 2 ^ (-k), pureFullTwist 2 ^ k⟩ := by
  rw [pureThreeMulEquiv_def, toAdd_ofAdd]

/-- Coercing `pureThreeMulEquiv (w, Multiplicative.ofAdd k)` to `BraidGroup 3` yields
`pureLastHom 2 w * fullTwist 3 ^ k`. -/
@[simp, grind =]
theorem coe_pureThreeMulEquiv_ofAdd (w : FreeGroup (Fin 2)) (k : ℤ) :
    (pureThreeMulEquiv (w, Multiplicative.ofAdd k) : BraidGroup 3) =
      pureLastHom 2 w * fullTwist 3 ^ k := by
  rw [pureThreeMulEquiv_ofAdd, coe_pureBraidCombingEquiv_apply, map_mul, Subgroup.coe_zpow,
    coe_pureFullTwist, fullTwist_succ_eq_mixedBraidHom 2, ← map_zpow,
    zpow_orderedGenProd_inv_fullTwist 2 k, mixedBraidHom_mk, mul_assoc]

/-- `pureThreeMulEquiv` maps `(1, Multiplicative.ofAdd 1)` to `pureFullTwist 3`. -/
@[simp, grind =]
theorem pureThreeMulEquiv_one_ofAdd_one :
    pureThreeMulEquiv (1, Multiplicative.ofAdd 1) = pureFullTwist 3 := by
  apply Subtype.ext
  rw [coe_pureThreeMulEquiv_ofAdd, map_one, one_mul, zpow_one, coe_pureFullTwist]

/-- Explicit inverse formula for `pureThreeMulEquiv.symm` via `(pureBraidCombingEquiv 2).symm` and
`pureSubgroupTwoMulEquiv`. -/
theorem pureThreeMulEquiv_symm_apply (p : pureSubgroup 3) :
    pureThreeMulEquiv.symm p =
      (((pureBraidCombingEquiv 2).symm p).left *
        orderedGenProd 2 ^
          Multiplicative.toAdd (pureSubgroupTwoMulEquiv ((pureBraidCombingEquiv 2).symm p).right),
        pureSubgroupTwoMulEquiv ((pureBraidCombingEquiv 2).symm p).right) := (rfl)

/-- `pureThreeMulEquiv.symm` sends `pureFullTwist 3` to `(1, Multiplicative.ofAdd 1)`. -/
@[simp, grind =]
theorem pureThreeMulEquiv_symm_pureFullTwist :
    pureThreeMulEquiv.symm (pureFullTwist 3) = (1, Multiplicative.ofAdd 1) :=
  pureThreeMulEquiv.symm_apply_eq.mpr pureThreeMulEquiv_one_ofAdd_one.symm

/-- Canonical surjective projection `pureSubgroup 3 →* FreeGroup (Fin 2)` induced by the direct
product splitting `pureThreeMulEquiv`. -/
noncomputable def pureThreeToFreeGroup : pureSubgroup 3 →* FreeGroup (Fin 2) :=
  (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative ℤ)).comp pureThreeMulEquiv.symm.toMonoidHom

/-- Defining equation for `pureThreeToFreeGroup`. -/
theorem pureThreeToFreeGroup_def :
    pureThreeToFreeGroup =
      (MonoidHom.fst (FreeGroup (Fin 2)) (Multiplicative ℤ)).comp
        pureThreeMulEquiv.symm.toMonoidHom := (rfl)

/-- Evaluating `pureThreeToFreeGroup` after `pureThreeMulEquiv` recovers the first coordinate. -/
@[simp, grind =]
theorem pureThreeToFreeGroup_pureThreeMulEquiv (w : FreeGroup (Fin 2)) (k : Multiplicative ℤ) :
    pureThreeToFreeGroup (pureThreeMulEquiv (w, k)) = w := by
  rw [pureThreeToFreeGroup_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

/-- The projection `pureThreeToFreeGroup : pureSubgroup 3 →* FreeGroup (Fin 2)` is surjective. -/
theorem pureThreeToFreeGroup_surjective : Function.Surjective pureThreeToFreeGroup := fun w ↦
  ⟨pureThreeMulEquiv (w, 1), pureThreeToFreeGroup_pureThreeMulEquiv w 1⟩

/-- `pureThreeToFreeGroup` kills the central full twist `pureFullTwist 3`. -/
@[simp, grind =]
theorem pureThreeToFreeGroup_pureFullTwist : pureThreeToFreeGroup (pureFullTwist 3) = 1 := by
  rw [← pureThreeMulEquiv_one_ofAdd_one, pureThreeToFreeGroup_pureThreeMulEquiv]

/-- `pureThreeToFreeGroup` is a left inverse to `pureLastHom 2` on `FreeGroup (Fin 2)`. -/
@[simp, grind =]
theorem pureThreeToFreeGroup_pureLastHom (w : FreeGroup (Fin 2))
    (h : pureLastHom 2 w ∈ pureSubgroup 3) :
    pureThreeToFreeGroup ⟨pureLastHom 2 w, h⟩ = w := by
  have heq : (⟨pureLastHom 2 w, h⟩ : pureSubgroup 3) =
      pureThreeMulEquiv (w, Multiplicative.ofAdd 0) := by
    apply Subtype.ext
    rw [coe_pureThreeMulEquiv_ofAdd, zpow_zero, mul_one]
  rw [heq, pureThreeToFreeGroup_pureThreeMulEquiv]

/-- The commutator `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆` in `BraidGroup 3` belongs to `pureSubgroup 3`. -/
theorem commutator_sigma_sq_mem_pureSubgroup :
    ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆ ∈ pureSubgroup 3 := by
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (sigma_sq_mem_pureSubgroup 0) (sigma_sq_mem_pureSubgroup 1))
      (Subgroup.inv_mem _ (sigma_sq_mem_pureSubgroup 0)))
    (Subgroup.inv_mem _ (sigma_sq_mem_pureSubgroup 1))

private lemma orderedGenProd_two :
    orderedGenProd 2 = FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) := by
  rw [orderedGenProd_succ_castSucc 1, orderedGenProd_one, FreeGroup.map.of]
  rfl

/-- `pureThreeToFreeGroup` sends `⟨sigma 1 ^ 2, h⟩` to `(FreeGroup.of 1)⁻¹`. -/
theorem pureThreeToFreeGroup_sigma_one_sq (h : sigma (n := 3) 1 ^ 2 ∈ pureSubgroup 3) :
    pureThreeToFreeGroup ⟨sigma (n := 3) 1 ^ 2, h⟩ = (FreeGroup.of (1 : Fin 2))⁻¹ := by
  have heq : (⟨sigma (n := 3) 1 ^ 2, h⟩ : pureSubgroup 3) =
      pureThreeMulEquiv ((FreeGroup.of (1 : Fin 2))⁻¹, Multiplicative.ofAdd 0) := by
    apply Subtype.ext
    rw [coe_pureThreeMulEquiv_ofAdd, zpow_zero, mul_one, map_inv, pureLastHom_of, pureLastGen_def,
      inv_inv]
    exact (pureBraidGen_of_succ (n := 3) (i := 1) (j := 2) (by decide) rfl).symm
  rw [heq, pureThreeToFreeGroup_pureThreeMulEquiv]

/-- `pureThreeToFreeGroup` sends `⟨sigma 0 ^ 2, h⟩` to `FreeGroup.of 0 * FreeGroup.of 1`. -/
theorem pureThreeToFreeGroup_sigma_zero_sq (h : sigma (n := 3) 0 ^ 2 ∈ pureSubgroup 3) :
    pureThreeToFreeGroup ⟨sigma (n := 3) 0 ^ 2, h⟩ =
      FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) := by
  have heq : (⟨sigma (n := 3) 0 ^ 2, h⟩ : pureSubgroup 3) =
      pureThreeMulEquiv (orderedGenProd 2, Multiplicative.ofAdd 1) := by
    apply Subtype.ext
    rw [pureThreeMulEquiv_ofAdd, coe_pureBraidCombingEquiv_apply]
    simp only [zpow_neg, zpow_one, mul_inv_cancel, map_one, one_mul, coe_pureFullTwist,
      fullTwist_two, map_pow, castSuccHom_sigma]
    rfl
  rw [heq, pureThreeToFreeGroup_pureThreeMulEquiv, orderedGenProd_two]

/-- `pureThreeToFreeGroup` sends `⟨⁅sigma 0 ^ 2, sigma 1 ^ 2⁆, h⟩` to
`⁅FreeGroup.of 0 * FreeGroup.of 1, (FreeGroup.of 1)⁻¹⁆`. -/
theorem pureThreeToFreeGroup_commutator_sigma_sq
    (h : ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆ ∈ pureSubgroup 3) :
    pureThreeToFreeGroup ⟨⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆, h⟩ =
      ⁅FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2), (FreeGroup.of (1 : Fin 2))⁻¹⁆ := by
  have hsub : (⟨⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆, h⟩ : pureSubgroup 3) =
      ⁅(⟨sigma (n := 3) 0 ^ 2, sigma_sq_mem_pureSubgroup 0⟩ : pureSubgroup 3),
        (⟨sigma (n := 3) 1 ^ 2, sigma_sq_mem_pureSubgroup 1⟩ : pureSubgroup 3)⁆ := by
    apply Subtype.ext
    simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hsub, map_commutatorElement, pureThreeToFreeGroup_sigma_zero_sq,
    pureThreeToFreeGroup_sigma_one_sq]

/-- There exists an automorphism `e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)` sending
`pureThreeToFreeGroup ⟨⁅sigma 0 ^ 2, sigma 1 ^ 2⁆, h⟩` to the standard free commutator
`⁅FreeGroup.of 0, FreeGroup.of 1⁆`. -/
theorem exists_mulEquiv_pureThreeToFreeGroup_commutator_sigma_sq
    (h : ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆ ∈ pureSubgroup 3) :
    ∃ e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2),
      e (pureThreeToFreeGroup ⟨⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆, h⟩) =
        ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := by
  let f : Fin 2 → FreeGroup (Fin 2) := fun i ↦
    if i = 0 then FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)
    else (FreeGroup.of (1 : Fin 2))⁻¹
  have hinv : (FreeGroup.lift f).comp (FreeGroup.lift f) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i
    · simp [f]
    · simp [f]
  let e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
    MonoidHom.toMulEquiv (FreeGroup.lift f) (FreeGroup.lift f) hinv hinv
  refine ⟨e, ?_⟩
  rw [pureThreeToFreeGroup_commutator_sigma_sq h, map_commutatorElement]
  have he0 : e (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) =
      FreeGroup.of (0 : Fin 2) := by
    change FreeGroup.lift f (FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2)) = _
    simp [f]
  have he1 : e (FreeGroup.of (1 : Fin 2))⁻¹ = FreeGroup.of (1 : Fin 2) := by
    change FreeGroup.lift f (FreeGroup.of (1 : Fin 2))⁻¹ = _
    simp [f]
  rw [he0, he1]

/-- In `BraidGroup 3`, conjugation by `halfTwist 3` maps `sigma 0 ^ 2` to `sigma 1 ^ 2`. -/
theorem halfTwist_conj_sigma_zero_sq :
    halfTwist 3 * sigma (n := 3) 0 ^ 2 * (halfTwist 3)⁻¹ = sigma (n := 3) 1 ^ 2 := by
  have h0 : halfTwist 3 * sigma (n := 3) 0 * (halfTwist 3)⁻¹ = sigma (n := 3) 1 := by
    have h := halfTwist_mul_sigma 3 (0 : Fin (3 - 1))
    rw [show (0 : Fin (3 - 1)).rev = 1 from rfl] at h
    rw [h, mul_inv_cancel_right]
  calc
    halfTwist 3 * sigma (n := 3) 0 ^ 2 * (halfTwist 3)⁻¹ =
        (halfTwist 3 * sigma (n := 3) 0 * (halfTwist 3)⁻¹) ^ 2 := by rw [sq, sq]; group
    _ = sigma (n := 3) 1 ^ 2 := by rw [h0]

/-- In `BraidGroup 3`, conjugation by `halfTwist 3` maps `sigma 1 ^ 2` to `sigma 0 ^ 2`. -/
theorem halfTwist_conj_sigma_one_sq :
    halfTwist 3 * sigma (n := 3) 1 ^ 2 * (halfTwist 3)⁻¹ = sigma (n := 3) 0 ^ 2 := by
  have h1 : halfTwist 3 * sigma (n := 3) 1 * (halfTwist 3)⁻¹ = sigma (n := 3) 0 := by
    have h := halfTwist_mul_sigma 3 (1 : Fin (3 - 1))
    rw [show (1 : Fin (3 - 1)).rev = 0 from rfl] at h
    rw [h, mul_inv_cancel_right]
  calc
    halfTwist 3 * sigma (n := 3) 1 ^ 2 * (halfTwist 3)⁻¹ =
        (halfTwist 3 * sigma (n := 3) 1 * (halfTwist 3)⁻¹) ^ 2 := by rw [sq, sq]; group
    _ = sigma (n := 3) 0 ^ 2 := by rw [h1]

/-- In `BraidGroup 3`, conjugation by `halfTwist 3` inverts the commutator
`⁅sigma 0 ^ 2, sigma 1 ^ 2⁆`. -/
theorem halfTwist_conj_commutator_sigma_sq :
    halfTwist 3 * ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆ * (halfTwist 3)⁻¹ =
      ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆⁻¹ := by
  rw [conjugate_commutatorElement, halfTwist_conj_sigma_zero_sq, halfTwist_conj_sigma_one_sq,
    commutatorElement_inv]

/-- The pure braid commutator `⁅sigma 0 ^ 2, sigma 1 ^ 2⁆` in `BraidGroup 3` is nontrivial. -/
theorem commutator_sigma_sq_ne_one :
    ⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆ ≠ 1 := by
  intro h1
  obtain ⟨e, he⟩ :=
    exists_mulEquiv_pureThreeToFreeGroup_commutator_sigma_sq commutator_sigma_sq_mem_pureSubgroup
  have hsub1 : (⟨⁅sigma (n := 3) 0 ^ 2, sigma (n := 3) 1 ^ 2⁆,
      commutator_sigma_sq_mem_pureSubgroup⟩ : pureSubgroup 3) = 1 :=
    Subtype.ext h1
  rw [hsub1, map_one, map_one] at he
  let ρ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hρ := congrArg ρ he
  rw [map_one, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at hρ
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2⁆ := by decide
  exact hne (by simpa [ρ] using hρ)

end PureBraidThreeSplit

end TauCeti.BraidGroup
