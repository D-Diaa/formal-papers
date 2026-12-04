module

public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs

import Mathlib.Order.Zorn

/-!
# Georgescu–Iorgulescu Primality Criteria, Separation, Maximal Ideals, and Concrete Witnesses

This module proves Georgescu–Iorgulescu's five-way `List.TFAE` characterization of prime ideals
(`PseudoMVIdeal.isPrime_tfae`), Zorn separation by prime ideals
(`PseudoMVIdeal.exists_isPrime_le_and_notMem`), prime-intersection representations of arbitrary
ideals and `{0}`, maximal-to-prime implication (`PseudoMVIdeal.IsMaximal.isPrime`), existence of
maximal ideals above proper ideals (`PseudoMVIdeal.IsProper.exists_le_isMaximal`,
`PseudoMVAlgebra.maximalIdeals_nonempty`), and concrete separating witnesses on `ThreeChain`,
`ThreeChain × ThreeChain`, and `TwistChang`.

## Main declarations

- `PseudoMVIdeal.isPrime_tfae`, `PseudoMVIdeal.isPrime_iff_pSubL_mem_or`,
  `PseudoMVIdeal.isPrime_iff_pSubR_mem_or`, `PseudoMVIdeal.isPrime_iff_of_inf_eq_zero`,
  `PseudoMVIdeal.isPrime_iff_ideal_inf_le`: five-way equivalence characterizing prime ideals.
- `PseudoMVIdeal.exists_isPrime_le_and_notMem`, `PseudoMVIdeal.sInf_isPrime_ge_eq`,
  `PseudoMVIdeal.sInf_isPrime_eq_bot`: prime ideal separation and intersection formulas.
- `PseudoMVIdeal.IsMaximal.isPrime`, `PseudoMVIdeal.IsProper.exists_le_isMaximal`,
  `PseudoMVAlgebra.maximalIdeals_nonempty`: maximal ideals are prime and exist above every proper
  ideal.
- `PseudoMVAlgebra.isMaximal_bot_threeChain`, `PseudoMVAlgebra.isArchimedeanPseudoMV_threeChain`,
  `PseudoMVAlgebra.isSemisimplePseudoMV_threeChain`,
  `PseudoMVAlgebra.not_isPrime_bot_prod_threeChain`,
  `PseudoMVAlgebra.TwistChang.not_isArchimedeanPseudoMV`,
  `PseudoMVAlgebra.TwistChang.not_isSemisimplePseudoMV`: concrete nontrivial witnesses.
-/

@[expose] public section

section PrimalitySeparationAndMaximal

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Orthogonal-element characterization of primality: `P.IsPrime` iff `P ≠ ⊤` and
`x ⊓ y = 0 → x ∈ P ∨ y ∈ P` for all `x, y : M`. -/
theorem isPrime_iff_of_inf_eq_zero (P : PseudoMVIdeal M) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : M⦄, x ⊓ y = 0 → x ∈ P ∨ y ∈ P := by
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun _ _ h0 ↦ hp (h0 ▸ zero_mem P)⟩, ?_⟩
  rintro ⟨hne, horth⟩
  refine ⟨hne, fun x y hxy ↦ ?_⟩
  rcases horth (PseudoMVAlgebra.pMul_pNegL_inf_pMul_pNegL x y) with h₁ | h₂
  · left
    have hx : PseudoMVAlgebra.pMul x (pNegL y) + (y ⊓ x) = x :=
      PseudoMVAlgebra.pMul_pNegL_add_inf y x
    exact hx ▸ add_mem h₁ (inf_comm x y ▸ hxy)
  · right
    have hy : PseudoMVAlgebra.pMul y (pNegL x) + (x ⊓ y) = y :=
      PseudoMVAlgebra.pMul_pNegL_add_inf x y
    exact hy ▸ add_mem h₂ hxy

/-- Condition (P1) characterization of primality: `P.IsPrime` iff `1 ∉ P` and
`pSubL x y ∈ P ∨ pSubL y x ∈ P` for all `x, y : M`. -/
theorem isPrime_iff_pSubL_mem_or (P : PseudoMVIdeal M) :
    P.IsPrime ↔
      (1 : M) ∉ P ∧ ∀ x y : M, PseudoMVAlgebra.pSubL x y ∈ P ∨ PseudoMVAlgebra.pSubL y x ∈ P := by
  rw [isPrime_iff_of_inf_eq_zero]
  refine ⟨fun ⟨hne, horth⟩ ↦ ⟨(P.isProper_iff_ne_top).mpr hne,
    fun x y ↦ horth (PseudoMVAlgebra.pMul_pNegL_inf_pMul_pNegL x y)⟩, ?_⟩
  rintro ⟨hprop, hp1⟩
  refine ⟨(P.isProper_iff_ne_top).mp hprop, fun x y hxy ↦ ?_⟩
  rcases hp1 x y with h₁ | h₂
  · left
    have hx : PseudoMVAlgebra.pMul x (pNegL y) + (y ⊓ x) = x :=
      PseudoMVAlgebra.pMul_pNegL_add_inf y x
    rw [inf_comm, hxy, add_zero] at hx
    exact hx ▸ h₁
  · right
    have hy : PseudoMVAlgebra.pMul y (pNegL x) + (x ⊓ y) = y :=
      PseudoMVAlgebra.pMul_pNegL_add_inf x y
    rw [hxy, add_zero] at hy
    exact hy ▸ h₂

/-- Condition (P2) characterization of primality: `P.IsPrime` iff `1 ∉ P` and
`pSubR x y ∈ P ∨ pSubR y x ∈ P` for all `x, y : M`. -/
theorem isPrime_iff_pSubR_mem_or (P : PseudoMVIdeal M) :
    P.IsPrime ↔
      (1 : M) ∉ P ∧ ∀ x y : M, PseudoMVAlgebra.pSubR x y ∈ P ∨ PseudoMVAlgebra.pSubR y x ∈ P := by
  rw [isPrime_iff_of_inf_eq_zero]
  refine ⟨fun ⟨hne, horth⟩ ↦ ⟨(P.isProper_iff_ne_top).mpr hne,
    fun x y ↦ horth (PseudoMVAlgebra.pMul_pNegR_inf_pMul_pNegR x y)⟩, ?_⟩
  rintro ⟨hprop, hp2⟩
  refine ⟨(P.isProper_iff_ne_top).mp hprop, fun x y hxy ↦ ?_⟩
  rcases hp2 x y with h₁ | h₂
  · left
    have hx : (y ⊓ x) + PseudoMVAlgebra.pMul (pNegR y) x = x :=
      PseudoMVAlgebra.inf_add_pMul_pNegR y x
    rw [inf_comm, hxy, zero_add] at hx
    exact hx ▸ h₁
  · right
    have hy : (x ⊓ y) + PseudoMVAlgebra.pMul (pNegR x) y = y :=
      PseudoMVAlgebra.inf_add_pMul_pNegR x y
    rw [hxy, zero_add] at hy
    exact hy ▸ h₂

/-- Ideal-lattice characterization of primality: `P.IsPrime` iff `P ≠ ⊤` and
`J ⊓ K ≤ P → J ≤ P ∨ K ≤ P` for all ideals `J, K` of `M`. -/
theorem isPrime_iff_ideal_inf_le (P : PseudoMVIdeal M) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ J K : PseudoMVIdeal M, J ⊓ K ≤ P → J ≤ P ∨ K ≤ P := by
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun J K hJK ↦ ?_⟩, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hJP, hKP⟩
    have hexJ : ∃ x ∈ J, x ∉ P := by
      by_contra hall
      push Not at hall
      exact hJP hall
    have hexK : ∃ y ∈ K, y ∉ P := by
      by_contra hall
      push Not at hall
      exact hKP hall
    obtain ⟨x, hxJ, hxP⟩ := hexJ
    obtain ⟨y, hyK, hyP⟩ := hexK
    exact (hp (hJK ⟨J.inf_mem_left hxJ y, K.inf_mem_right x hyK⟩)).elim hxP hyP
  · rintro ⟨hne, hid⟩
    refine ⟨hne, fun x y hxy ↦ ?_⟩
    have hsub : principal x ⊓ principal y ≤ P := by
      rw [principal_inf, principal_le_iff]
      exact hxy
    rcases hid (principal x) (principal y) hsub with hx | hy
    · exact Or.inl (principal_le_iff.mp hx)
    · exact Or.inr (principal_le_iff.mp hy)

/-- **Georgescu–Iorgulescu Primality Characterizations**: for any ideal `P` of `M`, the following
five conditions are pairwise equivalent:
1. `P.IsPrime` (`P ≠ ⊤ ∧ ∀ ⦃x y⦄, x ⊓ y ∈ P → x ∈ P ∨ y ∈ P`);
2. `P ≠ ⊤ ∧ ∀ ⦃x y⦄, x ⊓ y = 0 → x ∈ P ∨ y ∈ P`;
3. `(1 : M) ∉ P ∧ ∀ x y : M, pSubL x y ∈ P ∨ pSubL y x ∈ P` *(condition P1)*;
4. `(1 : M) ∉ P ∧ ∀ x y : M, pSubR x y ∈ P ∨ pSubR y x ∈ P` *(condition P2)*;
5. `P ≠ ⊤ ∧ ∀ J K : PseudoMVIdeal M, J ⊓ K ≤ P → J ≤ P ∨ K ≤ P`. -/
theorem isPrime_tfae (P : PseudoMVIdeal M) :
    List.TFAE
      [P.IsPrime,
       P ≠ ⊤ ∧ ∀ ⦃x y : M⦄, x ⊓ y = 0 → x ∈ P ∨ y ∈ P,
       (1 : M) ∉ P ∧ ∀ x y : M, PseudoMVAlgebra.pSubL x y ∈ P ∨ PseudoMVAlgebra.pSubL y x ∈ P,
       (1 : M) ∉ P ∧ ∀ x y : M, PseudoMVAlgebra.pSubR x y ∈ P ∨ PseudoMVAlgebra.pSubR y x ∈ P,
       P ≠ ⊤ ∧ ∀ J K : PseudoMVIdeal M, J ⊓ K ≤ P → J ≤ P ∨ K ≤ P] := by
  tfae_have 1 ↔ 2 := P.isPrime_iff_of_inf_eq_zero
  tfae_have 1 ↔ 3 := P.isPrime_iff_pSubL_mem_or
  tfae_have 1 ↔ 4 := P.isPrime_iff_pSubR_mem_or
  tfae_have 1 ↔ 5 := P.isPrime_iff_ideal_inf_le
  tfae_finish

/-- **Prime Ideal Separation**: for every ideal `I` of `M` and every `a ∉ I`, there exists a
prime ideal `P` of `M` satisfying `I ≤ P` and `a ∉ P`. -/
theorem exists_isPrime_le_and_notMem (I : PseudoMVIdeal M) {a : M} (ha : a ∉ I) :
    ∃ P : PseudoMVIdeal M, P.IsPrime ∧ I ≤ P ∧ a ∉ P := by
  let S : Set (PseudoMVIdeal M) := {J : PseudoMVIdeal M | I ≤ J ∧ a ∉ J}
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ S
    (fun c hc hchain J₀ hJ₀ ↦ by
      refine ⟨sSup c, ⟨le_trans (hc hJ₀).1 (le_sSup hJ₀), ?_⟩, fun K hK ↦ le_sSup hK⟩
      intro haS
      obtain ⟨K, hKc, haK⟩ :=
        (mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn).mp haS
      exact (hc hKc).2 haK)
    I ⟨le_rfl, ha⟩
  obtain ⟨hIP, haP⟩ := hPmax.prop
  have hPne : P ≠ ⊤ := fun htop ↦ haP (htop ▸ mem_top a)
  refine ⟨P, ⟨hPne, fun x y hxy ↦ ?_⟩, hIP, haP⟩
  by_contra! hnot
  obtain ⟨hxP, hyP⟩ := hnot
  have ha_x : a ∈ P ⊔ principal x := by
    by_contra hax
    have heq := hPmax.eq_of_le ⟨hIP.trans le_sup_left, hax⟩ le_sup_left
    exact hxP (heq ▸ (@le_sup_right (PseudoMVIdeal M) _ P (principal x)) (mem_principal_self x))
  have ha_y : a ∈ P ⊔ principal y := by
    by_contra hay
    have heq := hPmax.eq_of_le ⟨hIP.trans le_sup_left, hay⟩ le_sup_left
    exact hyP (heq ▸ (@le_sup_right (PseudoMVIdeal M) _ P (principal y)) (mem_principal_self y))
  have ha_both : a ∈ (P ⊔ principal x) ⊓ (P ⊔ principal y) := ⟨ha_x, ha_y⟩
  rw [← sup_inf_left, principal_inf, sup_eq_left.mpr (principal_le_iff.mpr hxy)] at ha_both
  exact haP ha_both

/-- Every ideal of `M` equals the intersection of all prime ideals containing it. -/
theorem sInf_isPrime_ge_eq (I : PseudoMVIdeal M) :
    sInf {P : PseudoMVIdeal M | P.IsPrime ∧ I ≤ P} = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun _ hP ↦ hP.2)
  by_contra hxI
  obtain ⟨P, hP, hIP, hxP⟩ := exists_isPrime_le_and_notMem I hxI
  exact hxP (mem_sInf.mp hx P ⟨hP, hIP⟩)

/-- The intersection of all prime ideals of `M` is `⊥ = {0}`. -/
theorem sInf_isPrime_eq_bot :
    sInf {P : PseudoMVIdeal M | P.IsPrime} = (⊥ : PseudoMVIdeal M) := by
  simpa using sInf_isPrime_ge_eq (⊥ : PseudoMVIdeal M)

/-- Every maximal ideal of `M` is prime. -/
theorem IsMaximal.isPrime {I : PseudoMVIdeal M} (hI : I.IsMaximal) : I.IsPrime := by
  refine ⟨hI.ne_top, fun x y hxy ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hxI, hyI⟩ := hnot
  have hx_top : I ⊔ principal x = ⊤ :=
    (hI.eq_or_eq_top le_sup_left).resolve_left fun heq ↦
      hxI (heq ▸ (@le_sup_right (PseudoMVIdeal M) _ I (principal x)) (mem_principal_self x))
  have hy_top : I ⊔ principal y = ⊤ :=
    (hI.eq_or_eq_top le_sup_left).resolve_left fun heq ↦
      hyI (heq ▸ (@le_sup_right (PseudoMVIdeal M) _ I (principal y)) (mem_principal_self y))
  have htop : I = ⊤ := by
    calc I = I ⊔ principal (x ⊓ y) := (sup_eq_left.mpr (principal_le_iff.mpr hxy)).symm
      _ = I ⊔ (principal x ⊓ principal y) := by rw [principal_inf]
      _ = (I ⊔ principal x) ⊓ (I ⊔ principal y) := sup_inf_left _ _ _
      _ = ⊤ := by rw [hx_top, hy_top, top_inf_eq]
  exact hI.ne_top htop

/-- Every proper ideal of `M` is contained in a maximal ideal. -/
theorem IsProper.exists_le_isMaximal {I : PseudoMVIdeal M} (hI : I.IsProper) :
    ∃ J : PseudoMVIdeal M, J.IsMaximal ∧ I ≤ J := by
  let S : Set (PseudoMVIdeal M) := {J : PseudoMVIdeal M | I ≤ J ∧ (1 : M) ∉ J}
  obtain ⟨J, _, hJmax⟩ := zorn_le_nonempty₀ S
    (fun c hc hchain J₀ hJ₀ ↦ by
      refine ⟨sSup c, ⟨le_trans (hc hJ₀).1 (le_sSup hJ₀), ?_⟩, fun K hK ↦ le_sSup hK⟩
      intro h1S
      obtain ⟨K, hKc, h1K⟩ :=
        (mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn).mp h1S
      exact (hc hKc).2 h1K)
    I ⟨le_rfl, hI⟩
  obtain ⟨hIJ, h1J⟩ := hJmax.prop
  refine ⟨J, ⟨(J.isProper_iff_ne_top).mp h1J, fun K hJK ↦ ?_⟩, hIJ⟩
  by_contra hKtop
  have h1K : (1 : M) ∉ K := (K.isProper_iff_ne_top).mpr hKtop
  exact hJK.ne (hJmax.eq_of_le ⟨hIJ.trans hJK.le, h1K⟩ hJK.le)

end PseudoMVIdeal

namespace PseudoMVAlgebra

/-- Whenever `M` is nontrivial (`|M| ≥ 2`), $\mathcal{M}(M) \ne \emptyset$. -/
theorem maximalIdeals_nonempty (M : Type*) [PseudoMVAlgebra M] [Nontrivial M] :
    (maximalIdeals M).Nonempty := by
  have hbot : (⊥ : PseudoMVIdeal M).IsProper :=
    PseudoMVIdeal.isProper_bot_iff_nontrivial.mpr ‹Nontrivial M›
  obtain ⟨J, hJ, _⟩ := hbot.exists_le_isMaximal
  exact ⟨J, hJ⟩

end PseudoMVAlgebra

end PrimalitySeparationAndMaximal

section ConcreteIdealWitnesses

namespace PseudoMVAlgebra

/-- On `ThreeChain`, `{0}` (`⊥`) is proper, prime, and maximal. -/
theorem isMaximal_bot_threeChain : (⊥ : PseudoMVIdeal ThreeChain).IsMaximal := by
  refine ⟨fun h ↦ ?_, fun J hJ ↦ ?_⟩
  · have h1 : (1 : ThreeChain) ∈ (⊥ : PseudoMVIdeal ThreeChain) := h ▸ PseudoMVIdeal.mem_top 1
    rw [PseudoMVIdeal.mem_bot] at h1
    exact absurd h1 nofun
  · rw [PseudoMVIdeal.eq_top_iff_one_mem]
    have hex : ∃ x ∈ J, x ∉ (⊥ : PseudoMVIdeal ThreeChain) := by
      by_contra hall
      push Not at hall
      exact hJ.not_ge hall
    obtain ⟨x, hxJ, hx0⟩ := hex
    rw [PseudoMVIdeal.mem_bot] at hx0
    cases x with
    | zero => exact absurd rfl hx0
    | half =>
      have h1 : ThreeChain.half + ThreeChain.half ∈ J := add_mem hxJ hxJ
      rwa [ThreeChain.half_add_half] at h1
    | one => exact hxJ

/-- On `ThreeChain`, `⊥ = {0}` is prime. -/
theorem isPrime_bot_threeChain : (⊥ : PseudoMVIdeal ThreeChain).IsPrime :=
  isMaximal_bot_threeChain.isPrime

/-- On `ThreeChain`, `⊥ = {0}` is proper. -/
theorem isProper_bot_threeChain : (⊥ : PseudoMVIdeal ThreeChain).IsProper :=
  isMaximal_bot_threeChain.isProper

/-- `ThreeChain` is Archimedean. -/
theorem isArchimedeanPseudoMV_threeChain : IsArchimedeanPseudoMV ThreeChain := by
  intro x hx
  cases x with
  | zero => rfl
  | half =>
    exfalso
    have h2 : IsPartialNSMulDefined 3 ThreeChain.half := hx 2
    rw [isPartialNSMulDefined_succ_iff_nsmul_le_pNegL, two_nsmul, ThreeChain.half_add_half,
      ThreeChain.pNegL_half, le_iff_pNegL_add_eq_one] at h2
    exact absurd h2 (by decide)
  | one => exact absurd hx not_isInfinitesimal_one

/-- `ThreeChain` is semisimple ($\mathrm{Rad}(\mathrm{ThreeChain}) = \bot$). -/
theorem isSemisimplePseudoMV_threeChain : IsSemisimplePseudoMV ThreeChain :=
  le_antisymm (sInf_le isMaximal_bot_threeChain) bot_le

/-- On `ThreeChain × ThreeChain`, `⊥ = {(0, 0)}` is proper. -/
theorem isProper_bot_prod_threeChain :
    (⊥ : PseudoMVIdeal (ThreeChain × ThreeChain)).IsProper :=
  PseudoMVIdeal.isProper_bot_iff_nontrivial.mpr inferInstance

/-- On `ThreeChain × ThreeChain`, `⊥ = {(0, 0)}` is NOT prime (and hence NOT maximal). -/
theorem not_isPrime_bot_prod_threeChain :
    ¬ (⊥ : PseudoMVIdeal (ThreeChain × ThreeChain)).IsPrime := by
  intro hP
  have hinf : ((1, 0) : ThreeChain × ThreeChain) ⊓ (0, 1) = 0 :=
    Prod.ext (inf_eq_right.mpr (zero_le 1)) (inf_eq_left.mpr (zero_le 1))
  rcases hP.mem_or_mem (hinf ▸ zero_mem ⊥) with h₁ | h₂
  · rw [PseudoMVIdeal.mem_bot] at h₁
    exact absurd (congr_arg Prod.fst h₁) nofun
  · rw [PseudoMVIdeal.mem_bot] at h₂
    exact absurd (congr_arg Prod.snd h₂) nofun

/-- On `ThreeChain × ThreeChain`, `⊥ = {(0, 0)}` is NOT maximal. -/
theorem not_isMaximal_bot_prod_threeChain :
    ¬ (⊥ : PseudoMVIdeal (ThreeChain × ThreeChain)).IsMaximal :=
  fun hM ↦ not_isPrime_bot_prod_threeChain hM.isPrime

namespace TwistChang

/-- Lower-rank ideal `{(0, a, b) | a, b ∈ ℕ}` of `TwistChang`, which is its unique maximal ideal. -/
def lowerIdeal : PseudoMVIdeal TwistChang where
  carrier := {x : TwistChang | ∃ a b : ℕ, x = lower a b}
  zero_mem' := ⟨0, 0, rfl⟩
  add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, rfl⟩
  mem_of_le' := by
    rintro x y hyx ⟨a, b, rfl⟩
    cases y with
    | lower c d => exact ⟨c, d, rfl⟩
    | upper c d =>
      rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, pNegL_upper, lower_add_lower, ← one_eq] at hyx
      exact absurd hyx nofun

/-- Every lower-rank element `lower a b` belongs to `TwistChang.lowerIdeal`. -/
@[simp]
lemma lower_mem_lowerIdeal (a b : ℕ) : lower a b ∈ lowerIdeal := ⟨a, b, rfl⟩

/-- No upper-rank element `upper a b` belongs to `TwistChang.lowerIdeal`. -/
@[simp]
lemma upper_notMem_lowerIdeal (a b : ℕ) : upper a b ∉ lowerIdeal := by
  rintro ⟨c, d, h⟩
  cases h

/-- Definitional equality for the underlying carrier of `TwistChang.lowerIdeal`. -/
lemma lowerIdeal_def :
    (lowerIdeal : Set TwistChang) = {x : TwistChang | ∃ a b : ℕ, x = lower a b} := rfl

private lemma nsmul_lower_one_zero (n : ℕ) : n • lower 1 0 = lower n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, ih, lower_add_lower, Nat.add_zero]

/-- `lower 1 0` is a nonzero infinitesimal in `TwistChang`. -/
theorem isInfinitesimal_lower_one_zero : IsInfinitesimal (lower 1 0) := by
  rw [isInfinitesimal_iff_forall_nsmul_le_pNegL]
  intro n
  rw [nsmul_lower_one_zero, pNegL_lower, PseudoMVAlgebra.le_iff_pNegL_add_eq_one,
    pNegL_lower, upper_add_upper, one_eq]

/-- `TwistChang` is NOT Archimedean. -/
theorem not_isArchimedeanPseudoMV : ¬ IsArchimedeanPseudoMV TwistChang := by
  intro h
  have h0 := h isInfinitesimal_lower_one_zero
  rw [← zero_eq] at h0
  cases h0

/-- Every proper ideal of `TwistChang` is contained in `lowerIdeal`. -/
theorem le_lowerIdeal_of_isProper {I : PseudoMVIdeal TwistChang} (hI : I.IsProper) :
    I ≤ lowerIdeal := by
  intro x hx
  cases x with
  | lower a b => exact lower_mem_lowerIdeal a b
  | upper a b =>
    exfalso
    have h2 : upper a b + upper a b ∈ I := add_mem hx hx
    rw [upper_add_upper, one_eq] at h2
    exact hI h2

/-- `lowerIdeal` is the unique maximal ideal of `TwistChang`. -/
theorem isMaximal_lowerIdeal : lowerIdeal.IsMaximal := by
  refine ⟨fun htop ↦ upper_notMem_lowerIdeal 0 0 (htop ▸ PseudoMVIdeal.mem_top _), fun J hJ ↦ ?_⟩
  by_contra hne
  exact hJ.not_ge (le_lowerIdeal_of_isProper ((J.isProper_iff_ne_top).mpr hne))

/-- `TwistChang` is NOT semisimple ($\mathrm{Rad}(\mathrm{TwistChang}) \ne \bot$). -/
theorem not_isSemisimplePseudoMV : ¬ IsSemisimplePseudoMV TwistChang := by
  intro hss
  have hmem : lower 1 0 ∈ radical TwistChang := by
    rw [mem_radical]
    intro I hI
    have heq : I = lowerIdeal :=
      (hI.eq_or_eq_top (le_lowerIdeal_of_isProper hI.isProper)).resolve_right
        isMaximal_lowerIdeal.ne_top |>.symm
    exact heq ▸ lower_mem_lowerIdeal 1 0
  rw [hss, PseudoMVIdeal.mem_bot, ← zero_eq] at hmem
  cases hmem

end TwistChang

end PseudoMVAlgebra

end ConcreteIdealWitnesses

section MVAlgebraIdealBridge

namespace MVAlgebra

/-- An *MV-ideal* of a commutative Chang `MVAlgebra A` is a subset containing `mvZero`, closed
under `mvAdd`, and downward closed under `mvLe`. -/
structure Ideal (A : Type*) [MVAlgebra A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Zero membership `mvZero ∈ carrier`. -/
  mvZero_mem' : mvZero ∈ carrier
  /-- Additive closure under `mvAdd`. -/
  mvAdd_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → mvAdd x y ∈ carrier
  /-- Downward closure under `mvLe`. -/
  mem_of_mvLe' : ∀ {x y : A}, mvLe y x → x ∈ carrier → y ∈ carrier

namespace Ideal

variable {A : Type*} [MVAlgebra A]

/-- `SetLike` instance for `MVAlgebra.Ideal A`. -/
instance instSetLike : SetLike (Ideal A) A where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr

/-- Inclusion partial order on `MVAlgebra.Ideal A`. -/
instance instPartialOrder : PartialOrder (Ideal A) :=
  PartialOrder.ofSetLike (Ideal A)

/-- Extensionality for `MVAlgebra.Ideal A`. -/
@[ext]
lemma ext {I₁ I₂ : Ideal A} (h : ∀ x : A, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Every `MVAlgebra.Ideal A` contains `mvZero`. -/
lemma mvZero_mem (I : Ideal A) : mvZero ∈ I := I.mvZero_mem'

/-- Every `MVAlgebra.Ideal A` is closed under `mvAdd`. -/
lemma mvAdd_mem (I : Ideal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) : mvAdd x y ∈ I :=
  I.mvAdd_mem' hx hy

/-- Every `MVAlgebra.Ideal A` is downward closed under `mvLe`. -/
lemma mem_of_mvLe (I : Ideal A) {x y : A} (hyx : mvLe y x) (hx : x ∈ I) : y ∈ I :=
  I.mem_of_mvLe' hyx hx

/-- Arbitrary infimum of `MVAlgebra.Ideal A` by set intersection. -/
instance instInfSet : InfSet (Ideal A) where
  sInf s :=
    { carrier := ⋂ I ∈ s, (I : Set A)
      mvZero_mem' := Set.mem_iInter₂.mpr fun I _ ↦ I.mvZero_mem
      mvAdd_mem' hx hy := Set.mem_iInter₂.mpr fun I hI ↦
        I.mvAdd_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hy I hI)
      mem_of_mvLe' hyx hx := Set.mem_iInter₂.mpr fun I hI ↦
        I.mem_of_mvLe hyx (Set.mem_iInter₂.mp hx I hI) }

/-- Membership characterization for an arbitrary infimum `sInf s` of MV-ideals. -/
@[simp, grind =]
lemma mem_sInf {s : Set (Ideal A)} {x : A} : x ∈ sInf s ↔ ∀ I ∈ s, x ∈ I :=
  Set.mem_iInter₂

/-- Top ideal `A` of an `MVAlgebra A`. -/
instance instTop : Top (Ideal A) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Bottom ideal `{mvZero}` of an `MVAlgebra A`. -/
instance instBot : Bot (Ideal A) where
  bot :=
    { carrier := {mvZero}
      mvZero_mem' := rfl
      mvAdd_mem' hx hy := by
        rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, mvAdd_zero]
      mem_of_mvLe' hyx hx := by
        rw [Set.mem_singleton_iff] at hx ⊢
        exact mvLe_antisymm (hx ▸ hyx) (zero_mvLe _) }

/-- Every element belongs to the top MV-ideal `⊤`. -/
@[simp] lemma mem_top (x : A) : x ∈ (⊤ : Ideal A) := trivial

/-- Membership in the bottom MV-ideal `⊥` is equivalent to equality with `mvZero`. -/
@[simp, grind =] lemma mem_bot {x : A} : x ∈ (⊥ : Ideal A) ↔ x = mvZero :=
  Set.mem_singleton_iff

/-- Properness of an `MVAlgebra.Ideal A` (`mvOne ∉ I`). -/
def IsProper (I : Ideal A) : Prop :=
  mvOne ∉ I

/-- Unfolding characterization of `MVAlgebra.Ideal.IsProper`. -/
@[simp, grind =]
lemma isProper_iff (I : Ideal A) : I.IsProper ↔ mvOne ∉ I := Iff.rfl

/-- Primality of an `MVAlgebra.Ideal A`. -/
def IsPrime (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvInf x y ∈ I → x ∈ I ∨ y ∈ I

/-- Unfolding characterization of `MVAlgebra.Ideal.IsPrime`. -/
@[simp, grind =]
lemma isPrime_iff (I : Ideal A) :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvInf x y ∈ I → x ∈ I ∨ y ∈ I := Iff.rfl

/-- Maximality of an `MVAlgebra.Ideal A`. -/
def IsMaximal (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ ⦃J : Ideal A⦄, I < J → J = ⊤

/-- Unfolding characterization of `MVAlgebra.Ideal.IsMaximal`. -/
@[simp, grind =]
lemma isMaximal_iff (I : Ideal A) :
    I.IsMaximal ↔ I ≠ ⊤ ∧ ∀ ⦃J : Ideal A⦄, I < J → J = ⊤ := Iff.rfl

end Ideal

variable {A : Type*} [MVAlgebra A]

variable (A) in
/-- Radical $\mathrm{Rad}(A) = \bigcap \mathcal{M}(A)$ of an `MVAlgebra A`. -/
def radical : Ideal A :=
  sInf {I : Ideal A | I.IsMaximal}

variable (A) in
/-- Definitional equality for `MVAlgebra.radical A`. -/
lemma radical_def : radical A = sInf {I : Ideal A | I.IsMaximal} := rfl

/-- Membership characterization for `MVAlgebra.radical A`. -/
@[simp, grind =]
lemma mem_radical {x : A} : x ∈ radical A ↔ ∀ I : Ideal A, I.IsMaximal → x ∈ I :=
  Ideal.mem_sInf

variable (A) in
/-- Semisimplicity ($\mathrm{Rad}(A) = \{0\}$) of a Chang `MVAlgebra A`. -/
def IsSemisimple : Prop :=
  radical A = ⊥

variable (A) in
/-- Unfolding characterization of `MVAlgebra.IsSemisimple`. -/
@[simp, grind =]
lemma isSemisimple_iff : IsSemisimple A ↔ radical A = ⊥ := Iff.rfl

private lemma mvInf_eq_pseudoInf (x y : A) :
    mvInf x y = @Min.min A (MVAlgebra.toPseudoMVAlgebra A).toMin x y := by
  let inst : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have hle (u v : A) : mvLe u v ↔ @LE.le A inst.toLE u v := Iff.rfl
  exact @le_antisymm A inst.toPartialOrder _ _
    (@le_inf A inst.toSemilatticeInf _ _ _ ((hle _ _).mp (mvInf_le_left x y))
      ((hle _ _).mp (mvInf_le_right x y)))
    ((hle _ _).mp (le_mvInf ((hle _ _).mpr (@inf_le_left A inst.toSemilatticeInf _ _))
      ((hle _ _).mpr (@inf_le_right A inst.toSemilatticeInf _ _))))

variable (A) in
/-- Inclusion-preserving order isomorphism identifying Chang MV-ideals `MVAlgebra.Ideal A`
identically with `@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A)`. -/
def idealOrderIsoPseudoMVIdeal :
    Ideal A ≃o @PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A) :=
  let inst : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  { toFun I :=
      @PseudoMVIdeal.mk A inst
        { carrier := I.carrier
          zero_mem' := I.mvZero_mem
          add_mem' := fun hx hy ↦ I.mvAdd_mem hx hy }
        (fun hyx hx ↦ I.mem_of_mvLe hyx hx)
    invFun J :=
      { carrier := J.carrier
        mvZero_mem' := J.zero_mem'
        mvAdd_mem' := fun hx hy ↦ J.add_mem' hx hy
        mem_of_mvLe' := fun hyx hx ↦ J.mem_of_le' hyx hx }
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }

/-- Membership in `idealOrderIsoPseudoMVIdeal A I` coincides with membership in `I`. -/
@[simp, grind =]
lemma mem_idealOrderIsoPseudoMVIdeal (I : Ideal A) (x : A) :
    @Membership.mem A (@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A))
      (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike A (MVAlgebra.toPseudoMVAlgebra A)))
      (idealOrderIsoPseudoMVIdeal A I) x ↔ x ∈ I := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- Membership in `(idealOrderIsoPseudoMVIdeal A).symm J` coincides with membership in `J`. -/
@[simp, grind =]
lemma mem_idealOrderIsoPseudoMVIdeal_symm
    (J : @PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A)) (x : A) :
    x ∈ (idealOrderIsoPseudoMVIdeal A).symm J ↔
      @Membership.mem A (@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A))
        (@SetLike.instMembership _ _ (@PseudoMVIdeal.instSetLike A (MVAlgebra.toPseudoMVAlgebra A)))
        J x := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- Underlying carrier of `idealOrderIsoPseudoMVIdeal A I` equals the carrier of `I`. -/
lemma coe_idealOrderIsoPseudoMVIdeal (I : Ideal A) :
    @SetLike.coe _ A (@PseudoMVIdeal.instSetLike A (MVAlgebra.toPseudoMVAlgebra A))
      (idealOrderIsoPseudoMVIdeal A I) = (I : Set A) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- `idealOrderIsoPseudoMVIdeal A` maps `⊤` to `⊤`. -/
@[simp]
lemma idealOrderIsoPseudoMVIdeal_top :
    idealOrderIsoPseudoMVIdeal A ⊤ =
      @Top.top (@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A))
        (@PseudoMVIdeal.instCompleteLattice A (MVAlgebra.toPseudoMVAlgebra A)).toTop := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- `idealOrderIsoPseudoMVIdeal A` maps `⊥` to `⊥`. -/
@[simp]
lemma idealOrderIsoPseudoMVIdeal_bot :
    idealOrderIsoPseudoMVIdeal A ⊥ =
      @Bot.bot (@PseudoMVIdeal A (MVAlgebra.toPseudoMVAlgebra A))
        (@PseudoMVIdeal.instCompleteLattice A (MVAlgebra.toPseudoMVAlgebra A)).toBot := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- `idealOrderIsoPseudoMVIdeal A` preserves and reflects `IsProper`. -/
theorem isProper_idealOrderIsoPseudoMVIdeal_iff (I : Ideal A) :
    @PseudoMVIdeal.IsProper A (MVAlgebra.toPseudoMVAlgebra A)
      (idealOrderIsoPseudoMVIdeal A I) ↔ I.IsProper := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  rfl

/-- `idealOrderIsoPseudoMVIdeal A` preserves and reflects `IsPrime`. -/
theorem isPrime_idealOrderIsoPseudoMVIdeal_iff (I : Ideal A) :
    @PseudoMVIdeal.IsPrime A (MVAlgebra.toPseudoMVAlgebra A)
      (idealOrderIsoPseudoMVIdeal A I) ↔ I.IsPrime := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let e := idealOrderIsoPseudoMVIdeal A
  rw [PseudoMVIdeal.isPrime_iff, Ideal.isPrime_iff]
  refine and_congr ?_ (forall₂_congr fun x y ↦ ?_)
  · rw [← idealOrderIsoPseudoMVIdeal_top (A := A)]
    exact e.injective.ne_iff
  · rw [mvInf_eq_pseudoInf]
    exact Iff.rfl

/-- `idealOrderIsoPseudoMVIdeal A` preserves and reflects `IsMaximal`. -/
theorem isMaximal_idealOrderIsoPseudoMVIdeal_iff (I : Ideal A) :
    @PseudoMVIdeal.IsMaximal A (MVAlgebra.toPseudoMVAlgebra A)
      (idealOrderIsoPseudoMVIdeal A I) ↔ I.IsMaximal := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let e := idealOrderIsoPseudoMVIdeal A
  have htop_eq : e ⊤ = ⊤ := idealOrderIsoPseudoMVIdeal_top
  rw [PseudoMVIdeal.isMaximal_iff, Ideal.isMaximal_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun h ↦ hne (h ▸ htop_eq), fun J hIJ ↦ ?_⟩,
          fun ⟨hne, hmax⟩ ↦ ⟨fun h ↦ hne (e.injective (h.trans htop_eq.symm)), fun K hIK ↦ ?_⟩⟩
  · exact e.injective ((hmax (e.lt_iff_lt.mpr hIJ)).trans htop_eq.symm)
  · have hlt : I < e.symm K := by
      have hlt' : e.symm (e I) < e.symm K := e.symm.lt_iff_lt.mpr hIK
      rwa [e.symm_apply_apply] at hlt'
    have hK : e.symm K = ⊤ := hmax hlt
    calc K = e (e.symm K) := (e.apply_symm_apply K).symm
      _ = e ⊤ := by rw [hK]
      _ = ⊤ := htop_eq

variable (A) in
/-- `idealOrderIsoPseudoMVIdeal A` maps `MVAlgebra.radical A` to `PseudoMVAlgebra.radical A`. -/
theorem idealOrderIsoPseudoMVIdeal_radical :
    idealOrderIsoPseudoMVIdeal A (radical A) =
      @PseudoMVAlgebra.radical A (MVAlgebra.toPseudoMVAlgebra A) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let e := idealOrderIsoPseudoMVIdeal A
  ext x
  rw [mem_idealOrderIsoPseudoMVIdeal, mem_radical, PseudoMVAlgebra.mem_radical]
  refine ⟨fun h K hK ↦ ?_,
    fun h I hI ↦ h (e I) ((isMaximal_idealOrderIsoPseudoMVIdeal_iff I).mpr hI)⟩
  have hK' : (e.symm K).IsMaximal := by
    rw [← isMaximal_idealOrderIsoPseudoMVIdeal_iff, e.apply_symm_apply]
    exact hK
  exact h (e.symm K) hK'

variable (A) in
/-- `MVAlgebra.IsSemisimple A` coincides with `@IsSemisimplePseudoMV A (toPseudoMVAlgebra A)`. -/
theorem isSemisimple_iff_isSemisimplePseudoMV :
    IsSemisimple A ↔ @IsSemisimplePseudoMV A (MVAlgebra.toPseudoMVAlgebra A) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  let e := idealOrderIsoPseudoMVIdeal A
  rw [isSemisimple_iff, PseudoMVAlgebra.isSemisimplePseudoMV_iff,
    ← idealOrderIsoPseudoMVIdeal_radical A, ← idealOrderIsoPseudoMVIdeal_bot (A := A)]
  exact e.injective.eq_iff.symm

end MVAlgebra

end MVAlgebraIdealBridge
