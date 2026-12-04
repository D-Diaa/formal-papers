module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import PaperLib.InformationTheory.Coding.HomomorphismCode
public import PaperLib.InformationTheory.Coding.StrongNegativeCorrelation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.Solvable.SmallestIndexNormal
import PaperLib.InformationTheory.Coding.MeanListDecoding

/-!
# Abelian Enlargements and Codomain Reduction for Finite Abelian Domains

This module defines the abelian `B`-enlargement `σ_B(T) = ⟨T, C_H(T) ∩ B⟩` in an arbitrary
(possibly infinite) group `H`, proves its structural closure properties, and derives the main
codomain-splitting theorem for homomorphism codes with finite abelian domains:

- For a finite abelian domain `G`, an arbitrary codomain `H`, a received word `f : G → H`, and
  `ε > 0`, there is a finite family `M` of finite abelian subgroups of `H` of size
  `|M| ≤ 1 / (4 (Λ + ε) ε²) + 1 / ε` (strictly `<` when `Λ > 0`) such that every
  `φ ∈ L(Hom(G, H), f, Λ + ε)` satisfies `φ(G) ≤ M` for some `M ∈ M`;
- Consequently, any uniform `K * (1 / ε)^C` combinatorial list-size bound for
  `{abelian → abelian}` homomorphism codes implies a uniform `(5/4) * K * (1 / ε)^(C + 4)`
  list-size bound for `{abelian → arbitrary}` affine homomorphism codes.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.GroupTheory.abelianEnlargement`:
  `σ_B(T) = Subgroup.closure (T ∪ (Subgroup.centralizer T ⊓ B))`.

## Main results

- `PaperLib.GroupTheory.abelianEnlargement_isAbelian_finite`: `σ_B(T)` is finite abelian when `B`
  and `⟨T⟩` are finite abelian.
- `PaperLib.GroupTheory.abelianEnlargement_union_eq`: `σ_B(T ∪ U) = σ_B(T)` whenever `U ⊆ σ_B(T)`.
- `PaperLib.GroupTheory.abelianEnlargement_image_eq`: if `⟨A, Eq(ψ, φ), ker φ⟩ = G`, then
  `σ_{ψ(G)}(φ(A)) = σ_{ψ(G)}(φ(G))`.
- `PaperLib.GroupTheory.exists_finite_abelian_subgroups_covering_bucket`: per-bucket bound
  `|M_ψ| ≤ 1 / ε`.
- `PaperLib.GroupTheory.exists_finite_abelian_subgroups_covering_list`: global bound
  `|M| ≤ 1 / (4 (Λ + ε) ε²) + 1 / ε` (and strict `<` when `Λ > 0`).
- `PaperLib.GroupTheory.maxListSize_aHom_abelian_of_abelian_to_abelian`: parametric reduction
  from `{abelian → abelian}` to `{abelian → arbitrary}` with exponent `C + 4`.

## References

- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.GroupTheory

open PaperLib.Coding
open scoped BigOperators

/-! ### Abelian Enlargements -/

section Enlargement

variable {H : Type*} [Group H]

/-- The abelian `B`-enlargement `σ_B(T) = ⟨T, C_H(T) ∩ B⟩` of a subset `T ⊆ H` by a subgroup
`B ≤ H`. -/
@[expose]
def abelianEnlargement (B : Subgroup H) (T : Set H) : Subgroup H :=
  Subgroup.closure T ⊔ (Subgroup.centralizer T ⊓ B)

theorem subset_abelianEnlargement (B : Subgroup H) (T : Set H) :
    T ⊆ (abelianEnlargement B T : Set H) :=
  Subgroup.subset_closure.trans (SetLike.coe_subset_coe.mpr le_sup_left)

theorem centralizer_inf_le_abelianEnlargement (B : Subgroup H) (T : Set H) :
    Subgroup.centralizer T ⊓ B ≤ abelianEnlargement B T :=
  le_sup_right

theorem abelianEnlargement_closure_eq (B : Subgroup H) (T : Set H) :
    abelianEnlargement B (Subgroup.closure T : Set H) = abelianEnlargement B T := by
  unfold abelianEnlargement
  rw [Subgroup.closure_eq, Subgroup.centralizer_closure]

/-- Every element of `⟨T⟩` commutes with every element of `C_H(T)`. -/
private theorem commute_of_mem_closure_of_mem_centralizer {T : Set H} {x y : H}
    (hx : x ∈ Subgroup.closure T) (hy : y ∈ Subgroup.centralizer T) :
    x * y = y * x := by
  have hy_in : y ∈ Subgroup.centralizer (Subgroup.closure T : Set H) := by
    rwa [Subgroup.centralizer_closure]
  exact Subgroup.mem_centralizer_iff.mp hy_in x hx

/-- If `B ≤ H` is finite abelian and `⟨T⟩ ≤ H` is finite abelian, then `σ_B(T)` is finite and
abelian. -/
theorem abelianEnlargement_isAbelian_finite {B : Subgroup H} {T : Set H}
    (hB_comm : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hB_fin : (B : Set H).Finite)
    (hT_comm : ∀ a ∈ Subgroup.closure T, ∀ b ∈ Subgroup.closure T, a * b = b * a)
    (hT_fin : (Subgroup.closure T : Set H).Finite) :
    (∀ a ∈ abelianEnlargement B T, ∀ b ∈ abelianEnlargement B T, a * b = b * a) ∧
      (abelianEnlargement B T : Set H).Finite := by
  let K : Subgroup H := Subgroup.closure T
  let L : Subgroup H := Subgroup.centralizer T ⊓ B
  have hKL_comm : ∀ a ∈ K, ∀ b ∈ L, a * b = b * a := fun a ha b hb =>
    commute_of_mem_closure_of_mem_centralizer ha hb.1
  have hL_comm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := fun a ha b hb =>
    hB_comm a ha.2 b hb.2
  have hprod_eq : (abelianEnlargement B T : Set H) =
      (fun p : H × H => p.1 * p.2) '' ((K : Set H) ×ˢ (L : Set H)) := by
    refine Set.Subset.antisymm ?_ ?_
    · have hsub : Subgroup.closure ((K : Set H) ∪ (L : Set H)) ≤
          { carrier := (fun p : H × H => p.1 * p.2) '' ((K : Set H) ×ˢ (L : Set H))
            one_mem' := ⟨(1, 1), ⟨K.one_mem, L.one_mem⟩, mul_one 1⟩
            mul_mem' := by
              rintro _ _ ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩
              refine ⟨(a₁ * a₂, b₁ * b₂), ⟨K.mul_mem ha₁ ha₂, L.mul_mem hb₁ hb₂⟩, ?_⟩
              have hc := hKL_comm a₂ ha₂ b₁ hb₁
              calc
                a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
                _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc]
                _ = a₁ * b₁ * (a₂ * b₂) := by group
            inv_mem' := by
              rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
              refine ⟨(a⁻¹, b⁻¹), ⟨K.inv_mem ha, L.inv_mem hb⟩, ?_⟩
              have hc := hKL_comm a⁻¹ (K.inv_mem ha) b⁻¹ (L.inv_mem hb)
              rw [mul_inv_rev, ← hc] } := by
        rw [Subgroup.closure_le]
        rintro x (hx | hx)
        · exact ⟨(x, 1), ⟨hx, L.one_mem⟩, mul_one x⟩
        · exact ⟨(1, x), ⟨K.one_mem, hx⟩, one_mul x⟩
      intro x hx
      have hsup : abelianEnlargement B T = Subgroup.closure ((K : Set H) ∪ (L : Set H)) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
        rfl
      exact hsub (hsup ▸ hx)
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact (abelianEnlargement B T).mul_mem
        ((le_sup_left : K ≤ abelianEnlargement B T) ha)
        ((le_sup_right : L ≤ abelianEnlargement B T) hb)
  constructor
  · intro x hx y hy
    have hx' : x ∈ (abelianEnlargement B T : Set H) := hx
    have hy' : y ∈ (abelianEnlargement B T : Set H) := hy
    rw [hprod_eq] at hx' hy'
    obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ := hx'
    obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩ := hy'
    have hc1 := hT_comm a₁ ha₁ a₂ ha₂
    have hc2 := hL_comm b₁ hb₁ b₂ hb₂
    have hc3 := hKL_comm a₁ ha₁ b₂ hb₂
    have hc4 := hKL_comm a₂ ha₂ b₁ hb₁
    calc
      a₁ * b₁ * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
      _ = a₁ * (a₂ * b₁) * b₂ := by rw [← hc4]
      _ = (a₁ * a₂) * (b₁ * b₂) := by group
      _ = (a₂ * a₁) * (b₂ * b₁) := by rw [hc1, hc2]
      _ = a₂ * (a₁ * b₂) * b₁ := by group
      _ = a₂ * (b₂ * a₁) * b₁ := by rw [hc3]
      _ = a₂ * b₂ * (a₁ * b₁) := by group
  · rw [hprod_eq]
    exact (hT_fin.prod (hB_fin.subset (fun x (hx : x ∈ L) => hx.2))).image _

/-- If `σ_B(T)` is abelian and `U ⊆ σ_B(T)`, then `σ_B(T ∪ U) = σ_B(T)`. -/
theorem abelianEnlargement_union_eq {B : Subgroup H} {T U : Set H}
    (hcomm : ∀ a ∈ abelianEnlargement B T, ∀ b ∈ abelianEnlargement B T, a * b = b * a)
    (hU : U ⊆ (abelianEnlargement B T : Set H)) :
    abelianEnlargement B (T ∪ U) = abelianEnlargement B T := by
  refine le_antisymm ?_ ?_
  · unfold abelianEnlargement
    refine sup_le ?_ ?_
    · rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · exact subset_abelianEnlargement B T hx
      · exact hU hx
    · exact (inf_le_inf_right B (Subgroup.centralizer_le Set.subset_union_left)).trans le_sup_right
  · unfold abelianEnlargement
    refine sup_le ?_ ?_
    · exact (Subgroup.closure_mono Set.subset_union_left).trans le_sup_left
    · refine (le_inf ?_ inf_le_right).trans le_sup_right
      intro x hx u hu
      have hx' : x ∈ abelianEnlargement B T :=
        centralizer_inf_le_abelianEnlargement B T hx
      rcases hu with huT | huU
      · exact hx.1 u huT
      · exact (hcomm x hx' u (hU huU)).symm

/-- For finite abelian `G` and homomorphisms `φ, ψ : G →* H`,
if `⟨A, Eq(ψ, φ), ker φ⟩ = G`, then `σ_{ψ(G)}(φ(A)) = σ_{ψ(G)}(φ(G))`. -/
theorem abelianEnlargement_image_eq {G : Type*} [CommGroup G] [Finite G]
    (φ ψ : G →* H) {A : Set G}
    (hgen : Subgroup.closure (A ∪ (equalizerSubgroup ψ φ : Set G) ∪ (φ.ker : Set G)) = ⊤) :
    abelianEnlargement ψ.range (φ '' A) = abelianEnlargement ψ.range (φ.range : Set H) := by
  let B : Subgroup H := ψ.range
  let T : Set H := φ '' A
  let U : Set H := φ '' (equalizerSubgroup ψ φ : Set G)
  have hB_comm : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hB_fin : (B : Set H).Finite := Set.finite_range ψ
  have hT_sub : Subgroup.closure T ≤ φ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hT_comm : ∀ a ∈ Subgroup.closure T, ∀ b ∈ Subgroup.closure T, a * b = b * a := by
    intro a ha b hb
    obtain ⟨x, rfl⟩ := hT_sub ha
    obtain ⟨y, rfl⟩ := hT_sub hb
    rw [← map_mul, ← map_mul, mul_comm]
  have hT_fin : (Subgroup.closure T : Set H).Finite := (Set.finite_range φ).subset hT_sub
  have hcomm : ∀ a ∈ abelianEnlargement B T, ∀ b ∈ abelianEnlargement B T, a * b = b * a :=
    (abelianEnlargement_isAbelian_finite hB_comm hB_fin hT_comm hT_fin).1
  have hU_sub : U ⊆ (abelianEnlargement B T : Set H) := by
    rintro _ ⟨g, hg, rfl⟩
    have hmemC : φ g ∈ Subgroup.centralizer T := by
      rintro _ ⟨a, _, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    have hmemB : φ g ∈ B := ⟨g, (mem_equalizerSubgroup_iff ψ φ g).mp hg⟩
    exact centralizer_inf_le_abelianEnlargement B T ⟨hmemC, hmemB⟩
  have hcl_TU' : Subgroup.closure (T ∪ U) = φ.range := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ (⟨a, _, rfl⟩ | ⟨g, _, rfl⟩) <;> exact ⟨_, rfl⟩
    · rintro _ ⟨g, rfl⟩
      have hg : g ∈ Subgroup.closure (A ∪ (equalizerSubgroup ψ φ : Set G) ∪ (φ.ker : Set G)) := by
        rw [hgen]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with (hxA | hxEq) | hxKer
        · exact Subgroup.subset_closure (Or.inl ⟨x, hxA, rfl⟩)
        · exact Subgroup.subset_closure (Or.inr ⟨x, hxEq, rfl⟩)
        · rw [MonoidHom.mem_ker.mp hxKer]; exact (Subgroup.closure (T ∪ U)).one_mem
      | one => rw [map_one]; exact (Subgroup.closure (T ∪ U)).one_mem
      | mul x y _ _ ihx ihy => rw [map_mul]; exact (Subgroup.closure (T ∪ U)).mul_mem ihx ihy
      | inv x _ ihx => rw [map_inv]; exact (Subgroup.closure (T ∪ U)).inv_mem ihx
  calc
    abelianEnlargement B T = abelianEnlargement B (T ∪ U) :=
      (abelianEnlargement_union_eq hcomm hU_sub).symm
    _ = abelianEnlargement B (Subgroup.closure (T ∪ U) : Set H) :=
      (abelianEnlargement_closure_eq B (T ∪ U)).symm
    _ = abelianEnlargement B (φ.range : Set H) := by rw [hcl_TU']

/-- Under the hypotheses of `abelianEnlargement_image_eq`, `φ.range ≤ σ_{ψ(G)}(φ(A))`. -/
theorem range_le_abelianEnlargement_of_closure_eq {G : Type*} [CommGroup G] [Finite G]
    (φ ψ : G →* H) {A : Set G}
    (hgen : Subgroup.closure (A ∪ (equalizerSubgroup ψ φ : Set G) ∪ (φ.ker : Set G)) = ⊤) :
    φ.range ≤ abelianEnlargement ψ.range (φ '' A) := by
  rw [abelianEnlargement_image_eq φ ψ hgen]
  exact fun x hx => subset_abelianEnlargement ψ.range (φ.range : Set H) hx

end Enlargement

/-! ### Few Finite Abelian Subgroups in the Codomain -/

section FewSubgroups

variable {G H : Type*} [CommGroup G] [Fintype G] [Group H]

/-- Key index lemma for finite abelian `G`: if `φ, ψ : G →* H` satisfy
`agr(φ, ψ) > Λ_{G, H}^2`, then either `φ = ψ` or `[G : Eq(ψ, φ)]` is prime. -/
private theorem eq_or_prime_index_equalizerSubgroup (φ ψ : G →* H)
    (hagr : (homMaxAgreement G H) ^ 2 < agreement (φ : G → H) ψ) :
    φ = ψ ∨ Nat.Prime (equalizerSubgroup ψ φ).index := by
  let K := equalizerSubgroup ψ φ
  let N := irrelevantKernel G H
  have hNK : N ≤ K := fun x hx => by
    rw [mem_equalizerSubgroup_iff, mem_irrelevantKernel_iff.mp hx ψ,
      mem_irrelevantKernel_iff.mp hx φ]
  by_cases hKtop : K = ⊤
  · left
    ext x
    have hx : x ∈ K := hKtop ▸ trivial
    exact ((mem_equalizerSubgroup_iff ψ φ x).mp hx).symm
  · right
    -- Since `φ ≠ ψ`, `Λ = homMaxAgreement G H = 1 / p` for the smallest prime `p` dividing `|G|`
    -- realized as an element order in `H` (and in fact dividing `[G : N]`).
    have hne : φ ≠ ψ := fun h => hKtop (by
      rw [eq_top_iff]; intro x _
      exact (mem_equalizerSubgroup_iff ψ φ x).mpr (congrFun (congrArg DFunLike.coe h) x).symm)
    have hΛ_pos : 0 < homMaxAgreement G H := by
      have hpos : 0 < agreement (φ : G → H) ψ := by
        have h0 : 0 ≤ (homMaxAgreement G H) ^ 2 := sq_nonneg _
        linarith
      have hle : agreement (φ : G → H) ψ ≤ homMaxAgreement G H := by
        rw [← codeMaxAgreement_homCode_eq]
        exact agreement_le_codeMaxAgreement ⟨φ, rfl⟩ ⟨ψ, rfl⟩
          (fun h => hne (DFunLike.coe_injective h))
      linarith
    rcases homMaxAgreement_eq_of_commGroup (G := G) (H := H) with
      ⟨_, h0, _⟩ | ⟨p, hp, _, _, hmin_p, hΛ_eq⟩
    · linarith
    · -- Show every prime `q ∣ K.index` satisfies `p ≤ q`.
      have hprime_ge : ∀ q : ℕ, Nat.Prime q → q ∣ K.index → p ≤ q := by
        intro q hq hqdvd
        have hqN : q ∣ N.index := hqdvd.trans (Subgroup.index_dvd_of_le hNK)
        obtain ⟨h, hh⟩ := exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel hq hqN
        have hqG : q ∣ Fintype.card G := by
          rw [← Nat.card_eq_fintype_card]
          exact hqN.trans N.index_dvd_card
        exact hmin_p q hq hqG ⟨h, hh⟩
      have hK_lt : K.index < p ^ 2 := by
        have hdens : agreement (φ : G → H) ψ = 1 / (K.index : ℝ) := by
          rw [agreement_comm, agreement_eq_density_equalizer, ← coe_equalizerSubgroup]
          exact density_subgroup K
        rw [hΛ_eq, hdens] at hagr
        have hKpos : (0 : ℝ) < K.index := by
          have hmul := Subgroup.index_mul_card K
          by_contra hle
          have h0' : K.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp (by exact_mod_cast hle))
          rw [h0', zero_mul] at hmul
          exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
          have : 0 < p := hp.pos
          positivity
        have h1 : (1 : ℝ) / ((p : ℝ) ^ 2) < 1 / (K.index : ℝ) := by
          simpa [one_div, inv_pow] using hagr
        have h2 : (K.index : ℝ) < (p : ℝ) ^ 2 := (one_div_lt_one_div hp_pos hKpos).mp h1
        exact_mod_cast h2
      have hK_gt1 : 1 < K.index := by
        have hne1 : K.index ≠ 1 := fun h1 => hKtop (Subgroup.index_eq_one.mp h1)
        have hpos : 0 < K.index := by
          have hmul := Subgroup.index_mul_card K
          by_contra hle
          have h0' : K.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
          rw [h0', zero_mul] at hmul
          exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
        omega
      -- Pick a prime factor `q ∣ K.index`. If `K.index ≠ q`, then `K.index / q ≥ p` as well,
      -- contradicting `K.index < p ^ 2`!
      let q := K.index.minFac
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ K.index := Nat.minFac_dvd K.index
      have hpq : p ≤ q := hprime_ge q hq hqdvd
      by_cases hEq : K.index = q
      · exact hEq ▸ hq
      · exfalso
        have hm_gt1 : 1 < K.index / q := by
          have := Nat.div_mul_cancel hqdvd
          have hpos : 0 < K.index / q := by
            by_contra h0
            have h0' : K.index / q = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
            rw [h0', zero_mul] at this
            omega
          by_contra hle
          have h1 : K.index / q = 1 := by omega
          rw [h1, one_mul] at this
          exact hEq this.symm
        let q' := (K.index / q).minFac
        have hq' : Nat.Prime q' := Nat.minFac_prime (by omega)
        have hq'dvd : q' ∣ K.index := (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hqdvd)
        have hpq' : p ≤ q' := hprime_ge q' hq' hq'dvd
        have hq'le : q' ≤ K.index / q := Nat.le_of_dvd (by omega) (Nat.minFac_dvd _)
        have hprod : p ^ 2 ≤ K.index := by
          calc
            p ^ 2 = p * p := sq p
            _ ≤ q' * q := Nat.mul_le_mul hpq' hpq
            _ ≤ (K.index / q) * q := Nat.mul_le_mul_right q hq'le
            _ = K.index := Nat.div_mul_cancel hqdvd
        omega

/-- If `φ ∈ bucket (homCode G H) f ε ψ` and `g₁ ∈ Eq(f, φ)` satisfies `g₁ ∉ Eq(ψ, φ)` (or `φ = ψ`),
then `σ_{ψ(G)}(f g₁) = σ_{ψ(G)}(φ(G))`. -/
theorem abelianEnlargement_eq_of_mem_bucket (f : G → H)
    {ψ φ : G →* H}
    (hagr : (homMaxAgreement G H) ^ 2 < agreement (φ : G → H) ψ)
    {g₁ : G} (hg₁ : f g₁ = φ g₁)
    (hgen_or : φ = ψ ∨ g₁ ∉ equalizerSubgroup ψ φ) :
    abelianEnlargement ψ.range {f g₁} = abelianEnlargement ψ.range (φ.range : Set H) := by
  have hcl : Subgroup.closure ({g₁} ∪ (equalizerSubgroup ψ φ : Set G) ∪ (φ.ker : Set G)) = ⊤ := by
    rcases hgen_or with rfl | hnotmem
    · rw [eq_top_iff]
      intro x _
      exact Subgroup.subset_closure (Or.inl (Or.inr ((mem_equalizerSubgroup_iff φ φ x).mpr rfl)))
    · rcases eq_or_prime_index_equalizerSubgroup φ ψ hagr with rfl | hprime
      · exfalso; exact hnotmem ((mem_equalizerSubgroup_iff φ φ g₁).mpr rfl)
      · let K := equalizerSubgroup ψ φ
        let M := Subgroup.closure ({g₁} ∪ (K : Set G) ∪ (φ.ker : Set G))
        have hKM : K < M := by
          refine lt_of_le_of_ne (fun x hx => Subgroup.subset_closure (Or.inl (Or.inr hx))) ?_
          intro hEq
          have hg1M : g₁ ∈ M := Subgroup.subset_closure (Or.inl (Or.inl rfl))
          exact hnotmem (show g₁ ∈ K from hEq.symm ▸ hg1M)
        have hdvd : M.index ∣ K.index := Subgroup.index_dvd_of_le hKM.le
        rcases (Nat.dvd_prime hprime).mp hdvd with h1 | hEq
        · exact Subgroup.index_eq_one.mp h1
        · exfalso
          have hrel : K.relIndex M = 1 := by
            have hmul := Subgroup.relIndex_mul_index hKM.le
            rw [hEq] at hmul
            exact Nat.eq_of_mul_eq_mul_right hprime.pos (by simpa using hmul)
          exact not_le_of_gt hKM (Subgroup.relIndex_eq_one.mp hrel)
  rw [hg₁]
  simpa only [Set.image_singleton] using abelianEnlargement_image_eq φ ψ hcl

/-- For a bucket center `ψ : G →* H` and `ε > 0`,
there is a finite set `M_ψ` of finite abelian subgroups of `H` with `|M_ψ| ≤ 1 / ε` such that
every `φ ∈ bucket (homCode G H) f ε ψ` has `φ.range ≤ M` for some `M ∈ M_ψ`. -/
theorem exists_finite_abelian_subgroups_covering_bucket (f : G → H) {ε : ℝ} (hε : 0 < ε)
    (ψ : G →* H) :
    ∃ M_ψ : Finset (Subgroup H),
      (∀ M ∈ M_ψ, (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (M : Set H).Finite) ∧
      (M_ψ.card : ℝ) ≤ 1 / ε ∧
      ∀ φ : G →* H, (φ : G → H) ∈ bucket (homCode G H) f ε ψ →
        ∃ M ∈ M_ψ, φ.range ≤ M := by
  classical
  let Λ := homMaxAgreement G H
  let goodG : Finset (Subgroup H) :=
    (Finset.univ : Finset G).image (fun g => abelianEnlargement ψ.range {f g})
  let M_ψ : Finset (Subgroup H) := goodG.filter fun M =>
    ∃ φ : G →* H, (φ : G → H) ∈ bucket (homCode G H) f ε ψ ∧
      M = abelianEnlargement ψ.range (φ.range : Set H)
  -- For every `M ∈ M_ψ`, the fiber `{g ∈ G | σ_{ψ(G)}(f g) = M}` has density `≥ ε`.
  have hfiber_ge : ∀ M ∈ M_ψ,
      ε * (Fintype.card G : ℝ) ≤
        ((Finset.univ.filter (fun g : G => abelianEnlargement ψ.range {f g} = M)).card : ℝ) := by
    intro M hM
    obtain ⟨φ, hφ_buck, rfl⟩ := (Finset.mem_filter.mp hM).2
    have hφ_agr : Λ + ε ≤ agreement (φ : G → H) f := hφ_buck.1.2
    have hφ_ψ : Λ ^ 2 < agreement (φ : G → H) ψ := hφ_buck.2
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    rcases eq_or_prime_index_equalizerSubgroup φ ψ hφ_ψ with rfl | hprime
    · have hsub : Finset.univ.filter (fun g : G => φ g = f g) ⊆
          Finset.univ.filter (fun g : G =>
            abelianEnlargement φ.range {f g} = abelianEnlargement φ.range (φ.range : Set H)) := by
        intro g hg
        have hfg : f g = φ g := (Finset.mem_filter.mp hg).2.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          abelianEnlargement_eq_of_mem_bucket f hφ_ψ hfg (Or.inl rfl)⟩
      have hcard_ge : ε * (Fintype.card G : ℝ) ≤
          ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) := by
        have hΛ0 : 0 ≤ Λ := codeMaxAgreement_nonneg _
        have hdens : agreement (φ : G → H) f =
            ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) / (Fintype.card G : ℝ) := by
          rw [agreement_eq_density_equalizer, ← density_coe]
          congr 1; ext g; simp [mem_equalizer_iff]
        rw [hdens] at hφ_agr
        have h1 : ε ≤ ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) /
            (Fintype.card G : ℝ) := by linarith
        exact (le_div_iff₀ hGpos).mp h1
      exact hcard_ge.trans (by exact_mod_cast Finset.card_le_card hsub)
    · let K := equalizerSubgroup ψ φ
      have hK_le_Λ : density (K : Set G) ≤ Λ := by
        have hne : (φ : G → H) ≠ ψ := fun h =>
          hprime.ne_one (Subgroup.index_eq_one.mpr (by
            rw [eq_top_iff]; intro x _
            exact (mem_equalizerSubgroup_iff ψ φ x).mpr (congrFun h x).symm))
        have hagr : agreement (φ : G → H) ψ = density (K : Set G) := by
          rw [agreement_comm, agreement_eq_density_equalizer, ← coe_equalizerSubgroup]
        dsimp only [Λ]
        rw [← hagr, ← codeMaxAgreement_homCode_eq]
        exact agreement_le_codeMaxAgreement ⟨φ, rfl⟩ ⟨ψ, rfl⟩ hne
      have hsub : Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K) ⊆
          Finset.univ.filter (fun g : G =>
            abelianEnlargement ψ.range {f g} = abelianEnlargement ψ.range (φ.range : Set H)) := by
        intro g hg
        have h := (Finset.mem_filter.mp hg).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          abelianEnlargement_eq_of_mem_bucket f hφ_ψ h.1.symm (Or.inr h.2)⟩
      have hdiff_ge : ε * (Fintype.card G : ℝ) ≤
          ((Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card : ℝ) := by
        have h1 : (Finset.univ.filter (fun g : G => φ g = f g)).card ≤
            (Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card + (K : Set G).ncard := by
          have hpart := Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun g : G => φ g = f g)) (p := fun g => g ∉ K)
          have hfilter : (Finset.univ.filter (fun g : G => φ g = f g)).filter (fun g => g ∉ K) =
              Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K) := by
            ext g; simp [Finset.mem_filter]
          have hleK : ((Finset.univ.filter (fun g : G => φ g = f g)).filter
              (fun g => ¬ g ∉ K)).card ≤ (K : Set G).ncard := by
            rw [Set.ncard_eq_toFinset_card']
            exact Finset.card_le_card fun g hg => by simpa using (Finset.mem_filter.mp hg).2
          rw [hfilter] at hpart
          omega
        have h1R : ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) ≤
            ((Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card : ℝ) +
              ((K : Set G).ncard : ℝ) := by exact_mod_cast h1
        have hEq_dens : ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) =
            agreement (φ : G → H) f * (Fintype.card G : ℝ) := by
          have hset : (Finset.univ.filter (fun g : G => φ g = f g) : Set G) =
              equalizer (φ : G → H) f := by ext g; simp [mem_equalizer_iff]
          rw [agreement_eq_density_equalizer, ← hset, density_coe, div_mul_cancel₀ _ hGpos.ne']
        have hK_dens : ((K : Set G).ncard : ℝ) = density (K : Set G) * (Fintype.card G : ℝ) := by
          rw [density_eq_ncard_div, div_mul_cancel₀ _ hGpos.ne']
        nlinarith [h1R, hEq_dens, hK_dens, hφ_agr, hK_le_Λ, hGpos]
      exact hdiff_ge.trans (by exact_mod_cast Finset.card_le_card hsub)
  refine ⟨M_ψ, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨φ, -, rfl⟩ := (Finset.mem_filter.mp hM).2
    have hB_comm : ∀ a ∈ ψ.range, ∀ b ∈ ψ.range, a * b = b * a := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
    have hT_comm : ∀ a ∈ Subgroup.closure (φ.range : Set H),
        ∀ b ∈ Subgroup.closure (φ.range : Set H), a * b = b * a := by
      rw [Subgroup.closure_eq]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
    have hT_fin : (Subgroup.closure (φ.range : Set H) : Set H).Finite := by
      rw [Subgroup.closure_eq]; exact Set.finite_range φ
    exact abelianEnlargement_isAbelian_finite hB_comm (Set.finite_range ψ) hT_comm hT_fin
  · -- Disjoint fibers over `M ∈ M_ψ` give `|M_ψ| * ε * |G| ≤ |G|`, hence `|M_ψ| ≤ 1 / ε`.
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hdisj : (M_ψ : Set (Subgroup H)).PairwiseDisjoint
        (fun M => Finset.univ.filter (fun g : G => abelianEnlargement ψ.range {f g} = M)) := by
      intro M₁ _ M₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hsum_le : ∑ M ∈ M_ψ,
        (Finset.univ.filter (fun g : G => abelianEnlargement ψ.range {f g} = M)).card ≤
        Fintype.card G := by
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_univ _).trans_eq rfl
    have hsum_leR : ∑ M ∈ M_ψ,
        ((Finset.univ.filter (fun g : G => abelianEnlargement ψ.range {f g} = M)).card : ℝ) ≤
        (Fintype.card G : ℝ) := by exact_mod_cast hsum_le
    have hsum_ge : (M_ψ.card : ℝ) * (ε * (Fintype.card G : ℝ)) ≤
        ∑ M ∈ M_ψ, ((Finset.univ.filter (fun g : G =>
          abelianEnlargement ψ.range {f g} = M)).card : ℝ) := by
      calc
        (M_ψ.card : ℝ) * (ε * (Fintype.card G : ℝ))
            = ∑ _M ∈ M_ψ, (ε * (Fintype.card G : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ M ∈ M_ψ, _ := Finset.sum_le_sum hfiber_ge
    have hmul : (M_ψ.card : ℝ) * ε ≤ 1 := by
      have h1 : (Fintype.card G : ℝ) * ((M_ψ.card : ℝ) * ε) ≤ (Fintype.card G : ℝ) * 1 := by
        linarith
      exact le_of_mul_le_mul_left h1 hGpos
    exact (le_div_iff₀ hε).mpr hmul
  · intro φ hφ
    have hmem_M : abelianEnlargement ψ.range (φ.range : Set H) ∈ M_ψ := by
      refine Finset.mem_filter.mpr ⟨?_, ⟨φ, hφ, rfl⟩⟩
      -- Need `∃ g : G, σ_{ψ(G)}(f g) = σ_{ψ(G)}(φ(G))`.
      -- Since the fiber has cardinality `≥ ε |G| > 0`, it is nonempty!
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hpos_fib : (0 : ℝ) <
          ((Finset.univ.filter (fun g : G =>
            abelianEnlargement ψ.range {f g} =
              abelianEnlargement ψ.range (φ.range : Set H))).card : ℝ) := by
        have h1 : ε * (Fintype.card G : ℝ) ≤
            ((Finset.univ.filter (fun g : G =>
              abelianEnlargement ψ.range {f g} =
                abelianEnlargement ψ.range (φ.range : Set H))).card : ℝ) := by
          -- Directly invoke the same nonemptiness argument without circularity:
          -- either `φ = ψ` (pick any `g ∈ Eq(f, φ)`, which is nonempty since `agr ≥ Λ + ε > 0`)
          -- or `K = Eq(ψ, φ)` has prime index and `Eq(f, φ) \ K` is nonempty!
          rcases eq_or_prime_index_equalizerSubgroup φ ψ hφ.2 with rfl | hprime
          · have hφ_agr : Λ + ε ≤ agreement (φ : G → H) f := hφ.1.2
            have hΛ0 : 0 ≤ Λ := codeMaxAgreement_nonneg _
            have hsub : Finset.univ.filter (fun g : G => φ g = f g) ⊆
                Finset.univ.filter (fun g : G =>
                  abelianEnlargement φ.range {f g} =
                    abelianEnlargement φ.range (φ.range : Set H)) := fun g hg =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                abelianEnlargement_eq_of_mem_bucket f hφ.2 (Finset.mem_filter.mp hg).2.symm
                  (Or.inl rfl)⟩
            have hdens : agreement (φ : G → H) f =
                ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) /
                  (Fintype.card G : ℝ) := by
              rw [agreement_eq_density_equalizer, ← density_coe]
              congr 1; ext g; simp [mem_equalizer_iff]
            rw [hdens] at hφ_agr
            have h1' : ε * (Fintype.card G : ℝ) ≤
                ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) :=
              (le_div_iff₀ hGpos).mp (by linarith)
            exact h1'.trans (by exact_mod_cast Finset.card_le_card hsub)
          · let K := equalizerSubgroup ψ φ
            have hK_le_Λ : density (K : Set G) ≤ Λ := by
              have hne : (φ : G → H) ≠ ψ := fun h =>
                hprime.ne_one (Subgroup.index_eq_one.mpr (by
                  rw [eq_top_iff]; intro x _
                  exact (mem_equalizerSubgroup_iff ψ φ x).mpr (congrFun h x).symm))
              have hagr : agreement (φ : G → H) ψ = density (K : Set G) := by
                rw [agreement_comm, agreement_eq_density_equalizer, ← coe_equalizerSubgroup]
              dsimp only [Λ]
              rw [← hagr, ← codeMaxAgreement_homCode_eq]
              exact agreement_le_codeMaxAgreement ⟨φ, rfl⟩ ⟨ψ, rfl⟩ hne
            have hsub : Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K) ⊆
                Finset.univ.filter (fun g : G =>
                  abelianEnlargement ψ.range {f g} =
                    abelianEnlargement ψ.range (φ.range : Set H)) := fun g hg =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                abelianEnlargement_eq_of_mem_bucket f hφ.2 (Finset.mem_filter.mp hg).2.1.symm
                  (Or.inr (Finset.mem_filter.mp hg).2.2)⟩
            have h1 : (Finset.univ.filter (fun g : G => φ g = f g)).card ≤
                (Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card +
                  (K : Set G).ncard := by
              have hpart := Finset.card_filter_add_card_filter_not
                (s := Finset.univ.filter (fun g : G => φ g = f g)) (p := fun g => g ∉ K)
              have hfilter : (Finset.univ.filter (fun g : G => φ g = f g)).filter
                  (fun g => g ∉ K) =
                  Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K) := by
                ext g; simp [Finset.mem_filter]
              have hleK : ((Finset.univ.filter (fun g : G => φ g = f g)).filter
                  (fun g => ¬ g ∉ K)).card ≤ (K : Set G).ncard := by
                rw [Set.ncard_eq_toFinset_card']
                exact Finset.card_le_card fun g hg => by simpa using (Finset.mem_filter.mp hg).2
              rw [hfilter] at hpart; omega
            have h1R : ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) ≤
                ((Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card : ℝ) +
                  ((K : Set G).ncard : ℝ) := by exact_mod_cast h1
            have hEq_dens : ((Finset.univ.filter (fun g : G => φ g = f g)).card : ℝ) =
                agreement (φ : G → H) f * (Fintype.card G : ℝ) := by
              have hset : (Finset.univ.filter (fun g : G => φ g = f g) : Set G) =
                  equalizer (φ : G → H) f := by ext g; simp [mem_equalizer_iff]
              rw [agreement_eq_density_equalizer, ← hset, density_coe, div_mul_cancel₀ _ hGpos.ne']
            have hK_dens : ((K : Set G).ncard : ℝ) =
                density (K : Set G) * (Fintype.card G : ℝ) := by
              rw [density_eq_ncard_div, div_mul_cancel₀ _ hGpos.ne']
            have hφ_agr : Λ + ε ≤ agreement (φ : G → H) f := hφ.1.2
            have hdiff_ge : ε * (Fintype.card G : ℝ) ≤
                ((Finset.univ.filter (fun g : G => φ g = f g ∧ g ∉ K)).card : ℝ) := by
              nlinarith
            exact hdiff_ge.trans (by exact_mod_cast Finset.card_le_card hsub)
        nlinarith [h1, mul_pos hε hGpos]
      have hne_fib : (Finset.univ.filter (fun g : G =>
          abelianEnlargement ψ.range {f g} =
            abelianEnlargement ψ.range (φ.range : Set H))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at hpos_fib
        exact lt_irrefl _ hpos_fib
      obtain ⟨g, hg⟩ := hne_fib
      exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, (Finset.mem_filter.mp hg).2⟩
    exact ⟨abelianEnlargement ψ.range (φ.range : Set H), hmem_M,
      fun x hx => subset_abelianEnlargement ψ.range (φ.range : Set H) hx⟩

/-- There exists a finite set `M` of finite abelian subgroups of `H` of size
`|M| ≤ 1 / (4 (Λ + ε) ε²) + 1 / ε` such that every `φ ∈ L(Hom(G, H), f, Λ + ε)` maps `G` into
some `M ∈ M`. -/
theorem exists_finite_abelian_subgroups_covering_list (f : G → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ M_set : Finset (Subgroup H),
      (∀ M ∈ M_set, (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (M : Set H).Finite) ∧
      (M_set.card : ℝ) ≤ 1 / (4 * (homMaxAgreement G H + ε) * ε ^ 2) + 1 / ε ∧
      ∀ φ : G →* H, (φ : G → H) ∈ codeListAgr (homCode G H) f (homMaxAgreement G H + ε) →
        ∃ M ∈ M_set, φ.range ≤ M := by
  classical
  obtain ⟨Ψ, hΨ_sub, hΨ_pair, hΨ_card, hΨ_cov⟩ :=
    exists_bucket_covering (homCode_subset_aHomCode G H) f hε
  have hΨ_hom : ∀ ψ ∈ Ψ, ∃ ψ₀ : G →* H, (ψ₀ : G → H) = ψ := fun ψ hψ => (hΨ_sub hψ).1
  have hbucket_M : ∀ ψ : Ψ,
      ∃ M_ψ : Finset (Subgroup H),
        (∀ M ∈ M_ψ, (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (M : Set H).Finite) ∧
        (M_ψ.card : ℝ) ≤ 1 / ε ∧
        ∀ φ : G →* H, (φ : G → H) ∈ bucket (homCode G H) f ε (hΨ_hom ψ.1 ψ.2).choose →
          ∃ M ∈ M_ψ, φ.range ≤ M := fun ψ =>
    exists_finite_abelian_subgroups_covering_bucket f hε (hΨ_hom ψ.1 ψ.2).choose
  choose M_ψ hM_ab hM_card hM_cov using hbucket_M
  let M_set : Finset (Subgroup H) := Finset.univ.biUnion M_ψ
  refine ⟨M_set, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨ψ, -, hMψ⟩ := Finset.mem_biUnion.mp hM
    exact hM_ab ψ M hMψ
  · have hcard_le : (M_set.card : ℝ) ≤ (Ψ.card : ℝ) * (1 / ε) := by
      have h1 : M_set.card ≤ ∑ ψ : Ψ, (M_ψ ψ).card := Finset.card_biUnion_le
      have h1R : (M_set.card : ℝ) ≤ ∑ ψ : Ψ, ((M_ψ ψ).card : ℝ) := by exact_mod_cast h1
      calc
        (M_set.card : ℝ) ≤ ∑ ψ : Ψ, ((M_ψ ψ).card : ℝ) := h1R
        _ ≤ ∑ _ψ : Ψ, (1 / ε) := Finset.sum_le_sum fun ψ _ => hM_card ψ
        _ = (Ψ.card : ℝ) * (1 / ε) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right hΨ_card (by positivity : 0 ≤ 1 / ε)
    refine hcard_le.trans (hmul.trans ?_)
    have hΛ0 : 0 ≤ homMaxAgreement G H := codeMaxAgreement_nonneg _
    have hrew : (1 / (4 * (homMaxAgreement G H + ε) * ε) + 1) * (1 / ε) =
        1 / (4 * (homMaxAgreement G H + ε) * ε ^ 2) + 1 / ε := by
      field_simp [hε.ne', (show homMaxAgreement G H + ε ≠ 0 by linarith)]
    linarith
  · intro φ hφ
    obtain ⟨ψ, hψ, hφ_buck⟩ := Set.mem_iUnion₂.mp (hΨ_cov hφ)
    have hψ_eq : ((hΨ_hom ψ hψ).choose : G → H) = ψ := (hΨ_hom ψ hψ).choose_spec
    have hφ_buck' : (φ : G → H) ∈ bucket (homCode G H) f ε (hΨ_hom ψ hψ).choose := by
      simpa only [hψ_eq] using hφ_buck
    obtain ⟨M, hM, hle⟩ := hM_cov ⟨ψ, hψ⟩ φ hφ_buck'
    exact ⟨M, Finset.mem_biUnion.mpr ⟨⟨ψ, hψ⟩, Finset.mem_univ _, hM⟩, hle⟩

/-- Strict bound version: when `Λ_{G, H} > 0`, `|M| < 1 / (4 (Λ + ε) ε²) + 1 / ε`. -/
theorem exists_finite_abelian_subgroups_covering_list_lt (f : G → H) {ε : ℝ} (hε : 0 < ε)
    (hΛ : 0 < homMaxAgreement G H) :
    ∃ M_set : Finset (Subgroup H),
      (∀ M ∈ M_set, (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (M : Set H).Finite) ∧
      (M_set.card : ℝ) < 1 / (4 * (homMaxAgreement G H + ε) * ε ^ 2) + 1 / ε ∧
      ∀ φ : G →* H, (φ : G → H) ∈ codeListAgr (homCode G H) f (homMaxAgreement G H + ε) →
        ∃ M ∈ M_set, φ.range ≤ M := by
  classical
  obtain ⟨Ψ, hΨ_sub, hΨ_pair, _, hΨ_cov⟩ :=
    exists_bucket_covering (homCode_subset_aHomCode G H) f hε
  have hΨ_lt : (Ψ.card : ℝ) < 1 / (4 * (homMaxAgreement G H + ε) * ε) + 1 :=
    card_lt_sphere_packing_finset_of_pos f hε hΛ
      (hΨ_sub.trans fun w hw => ⟨homCode_subset_aHomCode G H hw.1, hw.2⟩) hΨ_pair
  have hΨ_hom : ∀ ψ ∈ Ψ, ∃ ψ₀ : G →* H, (ψ₀ : G → H) = ψ := fun ψ hψ => (hΨ_sub hψ).1
  have hbucket_M : ∀ ψ : Ψ,
      ∃ M_ψ : Finset (Subgroup H),
        (∀ M ∈ M_ψ, (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ (M : Set H).Finite) ∧
        (M_ψ.card : ℝ) ≤ 1 / ε ∧
        ∀ φ : G →* H, (φ : G → H) ∈ bucket (homCode G H) f ε (hΨ_hom ψ.1 ψ.2).choose →
          ∃ M ∈ M_ψ, φ.range ≤ M := fun ψ =>
    exists_finite_abelian_subgroups_covering_bucket f hε (hΨ_hom ψ.1 ψ.2).choose
  choose M_ψ hM_ab hM_card hM_cov using hbucket_M
  let M_set : Finset (Subgroup H) := Finset.univ.biUnion M_ψ
  refine ⟨M_set, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨ψ, -, hMψ⟩ := Finset.mem_biUnion.mp hM
    exact hM_ab ψ M hMψ
  · have hcard_le : (M_set.card : ℝ) ≤ (Ψ.card : ℝ) * (1 / ε) := by
      have h1 : M_set.card ≤ ∑ ψ : Ψ, (M_ψ ψ).card := Finset.card_biUnion_le
      have h1R : (M_set.card : ℝ) ≤ ∑ ψ : Ψ, ((M_ψ ψ).card : ℝ) := by exact_mod_cast h1
      calc
        (M_set.card : ℝ) ≤ ∑ ψ : Ψ, ((M_ψ ψ).card : ℝ) := h1R
        _ ≤ ∑ _ψ : Ψ, (1 / ε) := Finset.sum_le_sum fun ψ _ => hM_card ψ
        _ = (Ψ.card : ℝ) * (1 / ε) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_lt_mul_of_pos_right hΨ_lt (by positivity : 0 < 1 / ε)
    have hrew : (1 / (4 * (homMaxAgreement G H + ε) * ε) + 1) * (1 / ε) =
        1 / (4 * (homMaxAgreement G H + ε) * ε ^ 2) + 1 / ε := by
      field_simp [hε.ne', (show homMaxAgreement G H + ε ≠ 0 by linarith)]
    linarith
  · intro φ hφ
    obtain ⟨ψ, hψ, hφ_buck⟩ := Set.mem_iUnion₂.mp (hΨ_cov hφ)
    have hψ_eq : ((hΨ_hom ψ hψ).choose : G → H) = ψ := (hΨ_hom ψ hψ).choose_spec
    have hφ_buck' : (φ : G → H) ∈ bucket (homCode G H) f ε (hΨ_hom ψ hψ).choose := by
      simpa only [hψ_eq] using hφ_buck
    obtain ⟨M, hM, hle⟩ := hM_cov ⟨ψ, hψ⟩ φ hφ_buck'
    exact ⟨M, Finset.mem_biUnion.mpr ⟨⟨ψ, hψ⟩, Finset.mem_univ _, hM⟩, hle⟩

end FewSubgroups

/-- Parametric codomain-splitting reduction:
any uniform `K * (1 / ε)^C` combinatorial list-size bound for `{abelian → abelian}` implies a
uniform `(5 / 4) * K * (1 / ε)^(C + 4)` bound for `{abelian → arbitrary}`. -/
theorem maxListSize_aHom_abelian_of_abelian_to_abelian.{u, v}
    {K : ℝ} {C : ℕ} (hK : 0 < K)
    (hDGKS : ∀ (A : Type u) [CommGroup A] [Fintype A] (B : Type v) [CommGroup B] [Fintype B]
      (ε : ℝ), 0 < ε →
        maxListSize (aHomCode A B) (homMaxAgreement A B + ε) ≤
          (Nat.floor (K * (1 / ε) ^ C) : ℕ∞))
    (G : Type u) [CommGroup G] [Fintype G] (H : Type v) [Group H]
    {ε : ℝ} (hε : 0 < ε) :
    maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
      (Nat.floor ((5 / 4 : ℝ) * K * (1 / ε) ^ (C + 4)) : ℕ∞) := by
  classical
  by_cases hε1 : 1 < ε
  · have hΛ0 : 0 ≤ homMaxAgreement G H := codeMaxAgreement_nonneg _
    have hgt1 : 1 < homMaxAgreement G H + ε := by linarith
    rw [maxListSize_eq_zero_of_one_lt _ hgt1]
    exact bot_le
  · push Not at hε1
    -- First bound `maxListSize (homCode G H) (Λ + ε) ≤ (5/4) * K * (1/ε)^(C + 3)`.
    have hHom_bound :
        maxListSize (homCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor ((5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3)) : ℕ∞) := by
      rw [maxListSize_le_floor_iff _ _ (by positivity)]
      intro f B hB
      obtain ⟨M_set, hM_ab, hM_card, hM_cov⟩ :=
        exists_finite_abelian_subgroups_covering_list (G := G) (H := H) f hε
      have hper_M : ∀ M ∈ M_set,
          ((B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)).card : ℝ) ≤
            K * (1 / ε) ^ C := by
        intro M hM
        let _ : CommGroup M :=
          { (inferInstance : Group M) with
            mul_comm := fun a b => Subtype.ext ((hM_ab M hM).1 a.1 a.2 b.1 b.2) }
        have : Fintype M := (hM_ab M hM).2.fintype
        let f' : G → M := fun g => if hg : f g ∈ M then ⟨f g, hg⟩ else 1
        let BM : Finset (G → M) :=
          (B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)).image
            (fun w g => if hg : w g ∈ M then (⟨w g, hg⟩ : M) else 1)
        have hinj : Set.InjOn (fun (w : G → H) (g : G) =>
            if hg : w g ∈ M then (⟨w g, hg⟩ : M) else 1)
            (B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M) : Set (G → H)) := by
          intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨φ₁, rfl, hle₁⟩ := (Finset.mem_filter.mp hw₁).2
          obtain ⟨φ₂, rfl, hle₂⟩ := (Finset.mem_filter.mp hw₂).2
          funext g
          have h1 : φ₁ g ∈ M := hle₁ ⟨g, rfl⟩
          have h2 : φ₂ g ∈ M := hle₂ ⟨g, rfl⟩
          have hg := congrFun heq g
          simp only [h1, h2, ↓reduceDIte] at hg
          exact congrArg Subtype.val hg
        have hcard :
            (B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)).card = BM.card :=
          (Finset.card_image_of_injOn hinj).symm
        rw [hcard]
        have hBM_sub : (BM : Set (G → M)) ⊆
            codeListAgr (aHomCode G M) f' (homMaxAgreement G M + ε) := by
          rintro _ hmem
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          have hw' := Finset.mem_filter.mp hw
          obtain ⟨φ, rfl, hle⟩ := hw'.2
          let φM : G →* M := φ.codRestrict M (fun g => hle ⟨g, rfl⟩)
          have hfn : (fun g => if hg : φ g ∈ M then (⟨φ g, hg⟩ : M) else 1) = (φM : G → M) := by
            funext g
            have hg : φ g ∈ M := hle ⟨g, rfl⟩
            simp [φM, hg]
          rw [hfn]
          refine ⟨homCode_subset_aHomCode G M ⟨φM, rfl⟩, ?_⟩
          have hmono : homMaxAgreement G M ≤ homMaxAgreement G H :=
            homMaxAgreement_mono_codomain M.subtype Subtype.val_injective
          have hagr_le : agreement (φ : G → H) f ≤ agreement (φM : G → M) f' := by
            refine density_mono ?_
            intro g hg
            change φM g = f' g
            have hfg : f g ∈ M := hg ▸ hle ⟨g, rfl⟩
            apply Subtype.ext
            simpa [φM, f', hfg] using hg
          linarith [(hB hw'.1).2]
        exact (maxListSize_le_floor_iff _ _ (by positivity)).mp (hDGKS G M ε hε) f' BM hBM_sub
      have hB_cov : B ⊆ M_set.biUnion
          (fun M => B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)) := by
        intro w hw
        obtain ⟨φ, rfl⟩ := (hB hw).1
        obtain ⟨M, hM, hle⟩ := hM_cov φ (hB hw)
        exact Finset.mem_biUnion.mpr ⟨M, hM, Finset.mem_filter.mpr ⟨hw, φ, rfl, hle⟩⟩
      have hsum_le : (B.card : ℝ) ≤ (M_set.card : ℝ) * (K * (1 / ε) ^ C) := by
        have h1 : B.card ≤ ∑ M ∈ M_set,
            (B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)).card :=
          (Finset.card_le_card hB_cov).trans Finset.card_biUnion_le
        have h1R : (B.card : ℝ) ≤ ∑ M ∈ M_set,
            ((B.filter (fun w => ∃ φ : G →* H, (φ : G → H) = w ∧ φ.range ≤ M)).card : ℝ) := by
          exact_mod_cast h1
        calc
          (B.card : ℝ) ≤ ∑ M ∈ M_set, _ := h1R
          _ ≤ ∑ _M ∈ M_set, (K * (1 / ε) ^ C) := Finset.sum_le_sum hper_M
          _ = (M_set.card : ℝ) * (K * (1 / ε) ^ C) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hM_le_54 : (M_set.card : ℝ) ≤ (5 / 4 : ℝ) * (1 / ε) ^ 3 := by
        have hΛ0 : 0 ≤ homMaxAgreement G H := codeMaxAgreement_nonneg _
        have h1 : 1 / (4 * (homMaxAgreement G H + ε) * ε ^ 2) ≤ 1 / (4 * ε ^ 3) := by
          have hden : 4 * ε ^ 3 ≤ 4 * (homMaxAgreement G H + ε) * ε ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) hden
        have h2 : 1 / ε ≤ (1 / ε) ^ 3 := by
          have h1e : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
          have hsq : 1 ≤ (1 / ε) ^ 2 := by nlinarith
          nlinarith
        have h3 : 1 / (4 * ε ^ 3) = (1 / 4 : ℝ) * (1 / ε) ^ 3 := by
          field_simp [hε.ne']
        linarith
      calc
        (B.card : ℝ) ≤ (M_set.card : ℝ) * (K * (1 / ε) ^ C) := hsum_le
        _ ≤ ((5 / 4 : ℝ) * (1 / ε) ^ 3) * (K * (1 / ε) ^ C) :=
          mul_le_mul_of_nonneg_right hM_le_54 (by positivity)
        _ = (5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3) := by rw [pow_add]; ring
    -- Lift from `Hom(G, H)` to `aHom(G, H)` via `maxListSize_aHom_le_div_mul_hom`.
    have hΛ0 : 0 ≤ homMaxAgreement G H := codeMaxAgreement_nonneg _
    have hLift := maxListSize_aHom_le_div_mul_hom (G := G) (H := H) (by linarith) (by positivity)
      hHom_bound
    refine hLift.trans (Nat.cast_le.mpr (Nat.floor_mono ?_))
    have hdiv : 1 / (homMaxAgreement G H + ε) ≤ 1 / ε :=
      one_div_le_one_div_of_le hε (by linarith)
    have hrew : (5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3) / (homMaxAgreement G H + ε) =
        ((5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3)) * (1 / (homMaxAgreement G H + ε)) := by
      rw [div_eq_mul_one_div]
    rw [hrew, pow_succ]
    calc
      ((5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3)) * (1 / (homMaxAgreement G H + ε))
          ≤ ((5 / 4 : ℝ) * K * (1 / ε) ^ (C + 3)) * (1 / ε) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (5 / 4 : ℝ) * K * ((1 / ε) ^ (C + 3) * (1 / ε)) := by ring

end PaperLib.GroupTheory
