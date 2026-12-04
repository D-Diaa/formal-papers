module

public import PaperLib.Algebra.Module.BaerInjective
public import PaperLib.RingTheory.OreLocalization.UniformDimension

import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Essential Submodules, Uniform Submodules, Complements, and Goldie Uniform Dimension

This module develops Goodearl--Warfield and McConnell--Robson's theory of essential submodules,
complement (essentially closed) submodules, uniform submodules, and Goldie uniform dimension over
arbitrary associative unital rings, extending `TauCeti.IsEssential`, `Submodule.IsClosedSubmodule`,
`Module.IsUniform`, `Module.HasFiniteGoldieDim`, and `Module.uniformDim`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `RingTheory.GoldieUniformSingular.IsEssentialSubmodule`: transparent alias of
  `TauCeti.IsEssential`, together with transitivity (`isEssentialSubmodule_trans_iff`), finite
  intersections (`isEssentialSubmodule_biInf_finset`), products (`IsEssentialSubmodule.prod`), and
  arbitrary independent direct sums (`isEssentialSubmodule_iSup_of_iSupIndep`).
- `RingTheory.GoldieUniformSingular.IsComplementSubmodule`,
  `RingTheory.GoldieUniformSingular.IsClosedSubmodule`: maximal disjoint complements (via Zorn's
  lemma in `exists_complementSubmodule` and `exists_complementSubmodule_of_disjoint`), transparent
  alias of `Submodule.IsClosedSubmodule`, essentiality of `N ⊔ K`, equivalence between complements
  and essentially closed submodules (`isClosedSubmodule_iff_exists_isComplementSubmodule`), and
  maximal essential extensions (`exists_maximalEssentialExtension`).
- `RingTheory.GoldieUniformSingular.IsUniformSubmodule`,
  `RingTheory.GoldieUniformSingular.HasFiniteUniformDim`,
  `RingTheory.GoldieUniformSingular.goldieUniformRank`: uniform submodules and Goldie uniform
  dimension.
- `RingTheory.GoldieUniformSingular.goldieRank_wellDefined_steinitzReplacement`: **Goldie--Steinitz
  replacement theorem** showing that any two essential finite independent sums of uniform submodules
  have the same cardinality, equal to `goldieUniformRank R M`.
- `RingTheory.GoldieUniformSingular.hasFiniteUniformDim_iff_exists_essential_uniform`,
  `RingTheory.GoldieUniformSingular.hasFiniteUniformDim_iff_goldieUniformRank_lt_top`: equivalence
  between having no infinite independent family, admitting an essential finite uniform direct sum,
  and having finite Goldie rank.
- `RingTheory.GoldieUniformSingular.goldieRank_directSum_additive`,
  `RingTheory.GoldieUniformSingular.goldieUniformRank_eq_of_isEssentialSubmodule`,
  `RingTheory.GoldieUniformSingular.noetherian_implies_finiteUniformDim`: exact additivity on direct
  sums, invariance under essential submodules, and finiteness for Noetherian modules.

## References

- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Math. Soc. Student Texts 61, Cambridge Univ. Press, 2004, Chapter 5.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Section 6.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, GSM 30, AMS, 2001,
  Chapter 2.
-/

public section

namespace RingTheory.GoldieUniformSingular

/-! ### 1. Essential Submodules -/

section EssentialSubmodule

variable {R : Type*} {M : Type*} {M₂ : Type*}
variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂]

/-- A submodule `N` of an `R`-module `M` is *essential* if it intersects every nonzero submodule of
`M` nontrivially. Transparent alias of `TauCeti.IsEssential`. -/
public abbrev IsEssentialSubmodule (N : Submodule R M) : Prop :=
  TauCeti.IsEssential N

/-- Definitional equality for `IsEssentialSubmodule`. -/
theorem isEssentialSubmodule_def (N : Submodule R M) :
    IsEssentialSubmodule N = TauCeti.IsEssential N := rfl

/-- Lattice characterization of essential submodules. -/
theorem isEssentialSubmodule_iff {N : Submodule R M} :
    IsEssentialSubmodule N ↔ ∀ K : Submodule R M, N ⊓ K = ⊥ → K = ⊥ :=
  TauCeti.isEssential_iff

/-- Elementwise characterization of essential submodules. -/
theorem isEssentialSubmodule_iff_forall_exists_smul {N : Submodule R M} :
    IsEssentialSubmodule N ↔ ∀ x : M, x ≠ 0 → ∃ r : R, r • x ∈ N ∧ r • x ≠ 0 :=
  TauCeti.isEssential_iff_forall_exists_smul

/-- The top submodule `⊤` is always essential. -/
theorem isEssentialSubmodule_top : IsEssentialSubmodule (⊤ : Submodule R M) :=
  TauCeti.isEssential_top

/-- The zero submodule `⊥` is essential if and only if `M` is subsingleton. -/
theorem isEssentialSubmodule_bot_iff :
    IsEssentialSubmodule (⊥ : Submodule R M) ↔ Subsingleton M :=
  TauCeti.isEssential_bot_iff

/-- Essentiality is upward-closed in the submodule lattice. -/
theorem IsEssentialSubmodule.mono {N N' : Submodule R M}
    (hN : IsEssentialSubmodule N) (h : N ≤ N') : IsEssentialSubmodule N' :=
  TauCeti.IsEssential.mono hN h

/-- The intersection of two essential submodules is essential. -/
theorem IsEssentialSubmodule.inf {N N' : Submodule R M}
    (hN : IsEssentialSubmodule N) (hN' : IsEssentialSubmodule N') :
    IsEssentialSubmodule (N ⊓ N') :=
  TauCeti.IsEssential.inf hN hN'

/-- `N ⊓ N'` is essential if and only if both `N` and `N'` are essential. -/
theorem isEssentialSubmodule_inf_iff {N N' : Submodule R M} :
    IsEssentialSubmodule (N ⊓ N') ↔ IsEssentialSubmodule N ∧ IsEssentialSubmodule N' :=
  TauCeti.isEssential_inf_iff

/-- Any finite intersection of essential submodules is essential. -/
theorem isEssentialSubmodule_biInf_finset {ι : Type*} (s : Finset ι)
    (N : ι → Submodule R M) (h : ∀ i ∈ s, IsEssentialSubmodule (N i)) :
    IsEssentialSubmodule (⨅ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact (h a (Finset.mem_insert_self a s)).inf
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Pullbacks of essential submodules along linear maps are essential. -/
theorem IsEssentialSubmodule.comap {N : Submodule R M₂}
    (hN : IsEssentialSubmodule N) (f : M →ₗ[R] M₂) :
    IsEssentialSubmodule (N.comap f) :=
  TauCeti.IsEssential.comap hN f

/-- Pushing forward an essential submodule along an essential monomorphism preserves
essentiality. -/
theorem IsEssentialSubmodule.map {N : Submodule R M} (hN : IsEssentialSubmodule N)
    {f : M →ₗ[R] M₂} (hf : Function.Injective f)
    (hrange : IsEssentialSubmodule (LinearMap.range f)) :
    IsEssentialSubmodule (N.map f) :=
  TauCeti.IsEssential.map hN hf hrange

/-- Linear equivalences preserve essential submodules. -/
theorem isEssentialSubmodule_map_equiv_iff {N : Submodule R M} (e : M ≃ₗ[R] M₂) :
    IsEssentialSubmodule (N.map (e : M →ₗ[R] M₂)) ↔ IsEssentialSubmodule N :=
  TauCeti.isEssential_map_equiv_iff e

/-- Transitivity of essential submodules: if `L ≤_e N` and `N ≤_e M`, then `L ≤_e M`. -/
theorem isEssentialSubmodule_trans {L N : Submodule R M}
    (hLN : IsEssentialSubmodule (L.comap N.subtype)) (hNM : IsEssentialSubmodule N) :
    IsEssentialSubmodule L := by
  rw [isEssentialSubmodule_iff_forall_exists_smul]
  intro x hx
  obtain ⟨r, hrxN, hrx0⟩ := isEssentialSubmodule_iff_forall_exists_smul.mp hNM x hx
  obtain ⟨s, hsrxL, hsrx0⟩ :=
    TauCeti.isEssential_comap_subtype_iff.mp hLN (r • x) hrxN hrx0
  exact ⟨s * r, by simpa [mul_smul] using hsrxL, by simpa [mul_smul] using hsrx0⟩

/-- Relative transitivity of essential submodules: if `L ≤_e N` and `N ≤_e P`, then `L ≤_e P`. -/
theorem isEssentialSubmodule_comap_trans {L N P : Submodule R M}
    (hLN : IsEssentialSubmodule (L.comap N.subtype))
    (hNP_ess : IsEssentialSubmodule (N.comap P.subtype)) :
    IsEssentialSubmodule (L.comap P.subtype) :=
  TauCeti.isEssential_comap_subtype_trans hLN hNP_ess

/-- For `L ≤ N`, `L` is essential in `M` if and only if `L` is essential in `N` and `N` is
essential in `M`. -/
theorem isEssentialSubmodule_trans_iff {L N : Submodule R M} (hLN : L ≤ N) :
    IsEssentialSubmodule L ↔
      IsEssentialSubmodule (L.comap N.subtype) ∧ IsEssentialSubmodule N :=
  TauCeti.isEssential_iff_comap_subtype_and_isEssential hLN

/-- The product of two essential submodules is essential in the product module. -/
theorem IsEssentialSubmodule.prod {N₁ : Submodule R M} {N₂ : Submodule R M₂}
    (h₁ : IsEssentialSubmodule N₁) (h₂ : IsEssentialSubmodule N₂) :
    IsEssentialSubmodule (N₁.prod N₂) := by
  have hEq : N₁.prod N₂ =
      N₁.comap (LinearMap.fst R M M₂) ⊓ N₂.comap (LinearMap.snd R M M₂) := by
    ext ⟨x, y⟩; simp [Submodule.mem_prod]
  rw [hEq]
  exact (h₁.comap (LinearMap.fst R M M₂)).inf (h₂.comap (LinearMap.snd R M M₂))

end EssentialSubmodule

section EssentialIndependentSum

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma mem_iSup_iff_exists_finset_sum {ι : Type*} (U : ι → Submodule R M) {x : M} :
    x ∈ (⨆ i, U i) ↔ ∃ (s : Finset ι) (u : ι → M), (∀ i ∈ s, u i ∈ U i) ∧ x = ∑ i ∈ s, u i := by
  constructor
  · intro hx
    induction hx using Submodule.iSup_induction' with
    | mem i y hy => exact ⟨{i}, fun _ ↦ y, by simp [hy], by simp⟩
    | zero => exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
    | add y z _ _ ihy ihz =>
      classical
      obtain ⟨s₁, u₁, hu₁, rfl⟩ := ihy
      obtain ⟨s₂, u₂, hu₂, rfl⟩ := ihz
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then u₁ i else 0) + (if i ∈ s₂ then u₂ i else 0),
        fun i _ ↦ Submodule.add_mem _
          (by split_ifs with h1 <;> [exact hu₁ i h1; exact (U i).zero_mem])
          (by split_ifs with h2 <;> [exact hu₂ i h2; exact (U i).zero_mem]), ?_⟩
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      · rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  · rintro ⟨s, u, hu, rfl⟩
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i (hu i hi)

private lemma eq_zero_of_add_eq_zero_of_disjoint {A B : Submodule R M} (hAB : Disjoint A B)
    {a b : M} (ha : a ∈ A) (hb : b ∈ B) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha' : a = -b := eq_neg_of_add_eq_zero_left h
  have hmem : a ∈ A ⊓ B := ⟨ha, ha' ▸ B.neg_mem hb⟩
  have ha0 : a = 0 := by rw [hAB.eq_bot] at hmem; exact hmem
  exact ⟨ha0, by simpa [ha0] using h⟩

/-- An arbitrary independent sum of essential submodules `V i ≤_e U i` is essential in `⨆ i, U i`.
This is the Goodearl--Warfield / Lam direct-sum essentiality theorem. -/
theorem isEssentialSubmodule_iSup_of_iSupIndep {ι : Type*} {U V : ι → Submodule R M}
    (hind : iSupIndep U) (hVU : ∀ i, V i ≤ U i)
    (hess : ∀ i, IsEssentialSubmodule ((V i).comap (U i).subtype)) :
    IsEssentialSubmodule ((⨆ i, V i).comap (⨆ i, U i).subtype) := by
  classical
  rw [isEssentialSubmodule_def, TauCeti.isEssential_comap_subtype_iff]
  have hmain : ∀ n : ℕ, ∀ (s : Finset ι) (u : ι → M),
      s.card = n → (∀ i ∈ s, u i ∈ U i) → (∑ i ∈ s, u i) ≠ 0 →
      ∃ r : R, r • (∑ i ∈ s, u i) ∈ (⨆ i, V i) ∧ r • (∑ i ∈ s, u i) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro s u hs _ hne
      rw [Finset.card_eq_zero.mp hs, Finset.sum_empty] at hne
      exact (hne rfl).elim
    | succ n ih =>
      intro s u hs hu hne
      have hne_term : ∃ i ∈ s, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      obtain ⟨i₀, hi₀s, hui₀⟩ := hne_term
      have hsplit : ∑ i ∈ s, u i = u i₀ + ∑ i ∈ s.erase i₀, u i :=
        (Finset.add_sum_erase s u hi₀s).symm
      obtain ⟨r, hruV, hru0⟩ :=
        TauCeti.isEssential_comap_subtype_iff.mp (hess i₀) (u i₀) (hu i₀ hi₀s) hui₀
      set y := ∑ i ∈ s.erase i₀, r • u i
      have hyU : y ∈ ⨆ i ≠ i₀, U i := Submodule.sum_mem _ fun j hj ↦
        Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hj).1 <|
          (U j).smul_mem r (hu j (Finset.mem_erase.mp hj).2)
      have hrx : r • (∑ i ∈ s, u i) = r • u i₀ + y := by
        rw [hsplit, smul_add, Finset.smul_sum]
      by_cases hyV : y ∈ (⨆ i, V i)
      · refine ⟨r, ?_, ?_⟩
        · rw [hrx]; exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem i₀ hruV) hyV
        · rw [hrx]; intro hzero
          exact hru0 (eq_zero_of_add_eq_zero_of_disjoint (hind i₀) (hVU i₀ hruV) hyU hzero).1
      · have hy0 : y ≠ 0 := fun h0 ↦ hyV (h0 ▸ Submodule.zero_mem _)
        have hcard : (s.erase i₀).card = n := by
          rw [Finset.card_erase_of_mem hi₀s, hs, Nat.add_sub_cancel]
        obtain ⟨r', hr'yV, hr'y0⟩ := ih (s.erase i₀) (fun j ↦ r • u j) hcard
          (fun j hj ↦ (U j).smul_mem r (hu j (Finset.mem_erase.mp hj).2)) hy0
        refine ⟨r' * r, ?_, ?_⟩
        · rw [mul_smul, hrx, smul_add]
          exact Submodule.add_mem _
            (Submodule.mem_iSup_of_mem i₀ ((V i₀).smul_mem r' hruV)) hr'yV
        · rw [mul_smul, hrx, smul_add]
          intro hzero
          exact hr'y0 (eq_zero_of_add_eq_zero_of_disjoint (hind i₀)
            ((U i₀).smul_mem r' (hVU i₀ hruV)) ((⨆ i ≠ i₀, U i).smul_mem r' hyU) hzero).2
  intro x hx hx0
  obtain ⟨s, u, hu, rfl⟩ := (mem_iSup_iff_exists_finset_sum U).mp hx
  exact hmain s.card s u rfl hu hx0

end EssentialIndependentSum

/-! ### 2. Complement and Essentially Closed Submodules -/

section ComplementAndClosedSemiring

variable {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `K` is a *complement* of `N` in `M` if `K` is maximal among submodules of `M`
disjoint from `N`. -/
def IsComplementSubmodule (K N : Submodule R M) : Prop :=
  Maximal (Disjoint N) K

/-- Definitional equality for `IsComplementSubmodule`. -/
theorem isComplementSubmodule_def (K N : Submodule R M) :
    IsComplementSubmodule K N = Maximal (Disjoint N) K := by rfl

/-- Explicit unfolding of `IsComplementSubmodule`. -/
theorem isComplementSubmodule_iff {K N : Submodule R M} :
    IsComplementSubmodule K N ↔
      Disjoint N K ∧ ∀ L : Submodule R M, Disjoint N L → K ≤ L → L ≤ K :=
  Iff.rfl

/-- Disjointness of a complement submodule from `N`. -/
theorem IsComplementSubmodule.disjoint {K N : Submodule R M} (h : IsComplementSubmodule K N) :
    Disjoint N K := h.prop

/-- Any submodule containing a complement `K` of `N` and disjoint from `N` equals `K`. -/
theorem IsComplementSubmodule.eq_of_le_of_disjoint {K N L : Submodule R M}
    (h : IsComplementSubmodule K N) (hKL : K ≤ L) (hNL : Disjoint N L) : L = K :=
  le_antisymm (h.le_of_ge hNL hKL) hKL

/-- The unique complement of `⊤` is `⊥`. -/
@[simp]
theorem isComplementSubmodule_top_right {K : Submodule R M} :
    IsComplementSubmodule K ⊤ ↔ K = ⊥ := by
  rw [isComplementSubmodule_iff]
  constructor
  · intro ⟨hdisj, _⟩
    exact top_disjoint.mp hdisj
  · rintro rfl
    exact ⟨disjoint_bot_right, fun L hL _ ↦ (top_disjoint.mp hL).le⟩

/-- The unique complement of `⊥` is `⊤`. -/
@[simp]
theorem isComplementSubmodule_bot_right {K : Submodule R M} :
    IsComplementSubmodule K ⊥ ↔ K = ⊤ := by
  rw [isComplementSubmodule_iff]
  constructor
  · intro ⟨_, hmax⟩
    exact top_le_iff.mp (hmax ⊤ disjoint_bot_left le_top)
  · rintro rfl
    exact ⟨disjoint_bot_left, fun _ _ _ ↦ le_top⟩

/-- `⊤` is a complement of `N` if and only if `N = ⊥`. -/
@[simp]
theorem isComplementSubmodule_top_left {N : Submodule R M} :
    IsComplementSubmodule ⊤ N ↔ N = ⊥ := by
  rw [isComplementSubmodule_iff]
  constructor
  · intro ⟨hdisj, _⟩
    exact disjoint_top.mp hdisj
  · rintro rfl
    exact ⟨disjoint_bot_left, fun _ _ _ ↦ le_top⟩

/-- A submodule `K` of `M` is *essentially closed* (or *closed* in the sense of Goldie) if `K` has
no proper essential extension inside `M`. Transparent alias of `Submodule.IsClosedSubmodule`. -/
public abbrev IsClosedSubmodule (K : Submodule R M) : Prop :=
  K.IsClosedSubmodule

/-- Definitional equality for `IsClosedSubmodule`. -/
theorem isClosedSubmodule_def (K : Submodule R M) :
    IsClosedSubmodule K =
      (∀ L : Submodule R M, K ≤ L → IsEssentialSubmodule (K.comap L.subtype) → K = L) :=
  Submodule.isClosedSubmodule_def K

/-- Explicit unfolding of `IsClosedSubmodule`. -/
theorem isClosedSubmodule_iff {K : Submodule R M} :
    IsClosedSubmodule K ↔
      ∀ L : Submodule R M, K ≤ L → IsEssentialSubmodule (K.comap L.subtype) → K = L :=
  Submodule.isClosedSubmodule_iff

/-- `⊤` is always essentially closed. -/
theorem isClosedSubmodule_top : IsClosedSubmodule (⊤ : Submodule R M) :=
  Submodule.isClosedSubmodule_top

/-- `⊥` is always essentially closed. -/
theorem isClosedSubmodule_bot : IsClosedSubmodule (⊥ : Submodule R M) :=
  Submodule.isClosedSubmodule_bot

/-- **Existence of relative complements (Zorn's lemma)**: every submodule `K₀` disjoint from `N`
extends to a maximal complement `K` of `N`. -/
theorem exists_complementSubmodule_of_disjoint {N K₀ : Submodule R M} (hNK₀ : Disjoint N K₀) :
    ∃ K : Submodule R M, K₀ ≤ K ∧ IsComplementSubmodule K N := by
  let s : Set (Submodule R M) := {K | Disjoint N K}
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, ?_, fun _ hz ↦ le_sSup hz⟩
    rw [Set.mem_ofPred_eq, disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxN, hxsSup⟩
    obtain ⟨K, hKc, hxK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hxsSup
    have hxNK : x ∈ N ⊓ K := ⟨hxN, hxK⟩
    rw [(hcs hKc).eq_bot] at hxNK
    exact hxNK
  exact zorn_le_nonempty₀ s hchain K₀ hNK₀

/-- Every submodule `N` of `M` admits a complement submodule `K` in `M`. -/
theorem exists_complementSubmodule (N : Submodule R M) :
    ∃ K : Submodule R M, IsComplementSubmodule K N := by
  obtain ⟨K, -, hK⟩ := exists_complementSubmodule_of_disjoint (N := N) disjoint_bot_right
  exact ⟨K, hK⟩

/-- Every complement submodule is essentially closed. -/
theorem IsComplementSubmodule.isClosedSubmodule {K N : Submodule R M}
    (hK : IsComplementSubmodule K N) : IsClosedSubmodule K := by
  rw [isClosedSubmodule_iff]
  intro L hKL hess
  have hNL : Disjoint N L := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hxN, hxL⟩
    by_contra hx0
    obtain ⟨r, hrxK, hrx0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess x hxL hx0
    have hrxNK : r • x ∈ N ⊓ K := ⟨N.smul_mem r hxN, hrxK⟩
    rw [hK.disjoint.eq_bot] at hrxNK
    exact hrx0 hrxNK
  exact (hK.eq_of_le_of_disjoint hKL hNL).symm

/-- **Existence of maximal essential extensions (Zorn's lemma)**: every submodule `N` of `M` is
essential in an essentially closed submodule `E` of `M`. -/
theorem exists_maximalEssentialExtension (N : Submodule R M) :
    ∃ E : Submodule R M,
      N ≤ E ∧ IsEssentialSubmodule (N.comap E.subtype) ∧ IsClosedSubmodule E := by
  obtain ⟨E, hNE, hEclosed, hess⟩ := Submodule.exists_le_isClosedSubmodule_and_isEssential N
  exact ⟨E, hNE, hess, hEclosed⟩

end ComplementAndClosedSemiring

section ComplementAndClosedRing

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every direct summand (lattice-complemented submodule) is essentially closed. -/
theorem isClosedSubmodule_of_isCompl {K C : Submodule R M} (h : IsCompl K C) :
    IsClosedSubmodule K :=
  Submodule.IsClosedSubmodule.of_isCompl h

/-- If `K` is a complement of `N`, then `N ⊔ K` is essential in `M`. -/
theorem IsComplementSubmodule.isEssential_sup {K N : Submodule R M}
    (hK : IsComplementSubmodule K N) : IsEssentialSubmodule (N ⊔ K) := by
  rw [isEssentialSubmodule_iff]
  intro L hL
  have hdisj : Disjoint N (K ⊔ L) := by
    rw [disjoint_iff, eq_bot_iff]
    have h1 : (N ⊔ K) ⊓ (K ⊔ L) = K := by
      calc (N ⊔ K) ⊓ (K ⊔ L) = (K ⊔ L) ⊓ (N ⊔ K) := inf_comm _ _
        _ = K ⊔ (L ⊓ (N ⊔ K)) := sup_inf_assoc_of_le L le_sup_right
        _ = K := by rw [inf_comm L (N ⊔ K), hL, sup_bot_eq]
    calc N ⊓ (K ⊔ L)
        ≤ N ⊓ ((N ⊔ K) ⊓ (K ⊔ L)) :=
          le_inf inf_le_left (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      _ = N ⊓ K := by rw [h1]
      _ = ⊥ := hK.disjoint.eq_bot
  have hL_le : L ≤ N ⊔ K := le_sup_right.trans ((hK.le_of_ge hdisj le_sup_left).trans le_sup_right)
  rw [← hL, inf_eq_right.mpr hL_le]

/-- Every essentially closed submodule is a complement of some submodule. -/
theorem IsClosedSubmodule.exists_isComplementSubmodule {K : Submodule R M}
    (hK : IsClosedSubmodule K) : ∃ N : Submodule R M, IsComplementSubmodule K N := by
  obtain ⟨N, hN⟩ := exists_complementSubmodule K
  obtain ⟨K', hKK', hK'⟩ := exists_complementSubmodule_of_disjoint hN.disjoint.symm
  have hess : IsEssentialSubmodule (K.comap K'.subtype) := by
    rw [isEssentialSubmodule_iff]
    intro A hA
    have hA_le : A.map K'.subtype ≤ K' := by rintro _ ⟨a, -, rfl⟩; exact a.2
    have hdisj : Disjoint K (N ⊔ A.map K'.subtype) := by
      rw [disjoint_iff, eq_bot_iff]
      have h1 : K' ⊓ (N ⊔ A.map K'.subtype) = A.map K'.subtype := by
        calc K' ⊓ (N ⊔ A.map K'.subtype)
            = (A.map K'.subtype ⊔ N) ⊓ K' := by rw [inf_comm, sup_comm]
          _ = A.map K'.subtype ⊔ (N ⊓ K') := sup_inf_assoc_of_le N hA_le
          _ = A.map K'.subtype := by rw [hK'.disjoint.eq_bot, sup_bot_eq]
      have h2 : K ⊓ A.map K'.subtype = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxK, ⟨⟨y, hyK'⟩, hyA, rfl⟩⟩
        have hy_mem : (⟨y, hyK'⟩ : K') ∈ K.comap K'.subtype ⊓ A := ⟨hxK, hyA⟩
        rw [hA] at hy_mem
        exact congrArg Subtype.val hy_mem
      calc K ⊓ (N ⊔ A.map K'.subtype)
          ≤ K ⊓ (K' ⊓ (N ⊔ A.map K'.subtype)) :=
            le_inf inf_le_left (le_inf (inf_le_left.trans hKK') inf_le_right)
        _ = K ⊓ A.map K'.subtype := by rw [h1]
        _ = ⊥ := h2
    have hA_le_N : A.map K'.subtype ≤ N :=
      le_sup_right.trans (hN.le_of_ge hdisj le_sup_left)
    rw [Submodule.eq_bot_iff]
    intro a ha
    have haN : (a : M) ∈ N ⊓ K' := ⟨hA_le_N ⟨a, ha, rfl⟩, a.2⟩
    rw [hK'.disjoint.eq_bot] at haN
    exact Subtype.ext haN
  exact ⟨N, (isClosedSubmodule_iff.mp hK K' hKK' hess).symm ▸ hK'⟩

/-- A submodule is essentially closed if and only if it is a complement of some submodule. -/
theorem isClosedSubmodule_iff_exists_isComplementSubmodule {K : Submodule R M} :
    IsClosedSubmodule K ↔ ∃ N : Submodule R M, IsComplementSubmodule K N :=
  ⟨IsClosedSubmodule.exists_isComplementSubmodule, fun ⟨_, h⟩ ↦ h.isClosedSubmodule⟩

end ComplementAndClosedRing

/-! ### 3. Uniform Submodules -/

section UniformSubmodule

variable {R : Type*} {M : Type*} {M₂ : Type*}
variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂]

/-- A submodule `U` of an `R`-module `M` is *uniform* if `U` is uniform as an `R`-module, i.e.,
`U ≠ ⊥` and any two nonzero submodules of `U` intersect nontrivially. -/
public abbrev IsUniformSubmodule (U : Submodule R M) : Prop :=
  Module.IsUniform R U

/-- Definitional equality for `IsUniformSubmodule`. -/
theorem isUniformSubmodule_def (U : Submodule R M) :
    IsUniformSubmodule U = Module.IsUniform R U := rfl

/-- Lattice characterization of uniform submodules in terms of ambient submodules of `M`. -/
theorem isUniformSubmodule_iff {U : Submodule R M} :
    IsUniformSubmodule U ↔
      U ≠ ⊥ ∧ ∀ ⦃A B : Submodule R M⦄, A ≤ U → B ≤ U → A ≠ ⊥ → B ≠ ⊥ → A ⊓ B ≠ ⊥ := by
  rw [IsUniformSubmodule, Module.isUniform_iff_inf_ne_bot]
  constructor
  · rintro ⟨hnt, hinf⟩
    refine ⟨fun hbot ↦ ?_, fun A B hAU hBU hA hB hAB ↦ ?_⟩
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt
      rw [hbot] at hx hy
      exact hxy (Subtype.ext (hx.trans hy.symm))
    · have hcomap_ne : ∀ {C : Submodule R M}, C ≤ U → C ≠ ⊥ → C.comap U.subtype ≠ ⊥ := by
        intro C hCU hC hbot; apply hC; rw [Submodule.eq_bot_iff]; intro x hx
        have : (⟨x, hCU hx⟩ : U) ∈ C.comap U.subtype := hx
        rw [hbot] at this; exact congrArg Subtype.val this
      apply hinf (hcomap_ne hAU hA) (hcomap_ne hBU hB)
      rw [Submodule.eq_bot_iff]; intro x ⟨hxA, hxB⟩
      have hxAB : (x : M) ∈ A ⊓ B := ⟨hxA, hxB⟩
      rw [hAB] at hxAB; exact Subtype.ext hxAB
  · rintro ⟨hU, hinf⟩
    refine ⟨?_, fun I J hI hJ hIJ ↦ ?_⟩
    · by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hU; rw [Submodule.eq_bot_iff]; intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U) 0)
    · have hmap_ne : ∀ {I : Submodule R U}, I ≠ ⊥ → I.map U.subtype ≠ ⊥ := by
        intro I hI hbot; apply hI; rw [Submodule.eq_bot_iff]; intro x hx
        have : (x : M) ∈ I.map U.subtype := ⟨x, hx, rfl⟩
        rw [hbot] at this; exact Subtype.ext this
      apply hinf (by rintro _ ⟨x, -, rfl⟩; exact x.2) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
        (hmap_ne hI) (hmap_ne hJ)
      rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨a, haI, rfl⟩, ⟨b, hbJ, hba⟩⟩
      have hmem : a ∈ I ⊓ J := ⟨haI, Subtype.ext hba.symm ▸ hbJ⟩
      rw [hIJ] at hmem; exact congrArg Subtype.val hmem

/-- Essentiality characterization of uniform submodules: `U` is uniform iff `U ≠ ⊥` and every
nonzero submodule of `U` is essential in `U`. -/
theorem isUniformSubmodule_iff_essential {U : Submodule R M} :
    IsUniformSubmodule U ↔
      U ≠ ⊥ ∧ ∀ ⦃A : Submodule R M⦄, A ≤ U → A ≠ ⊥ → IsEssentialSubmodule (A.comap U.subtype) := by
  rw [isUniformSubmodule_iff]
  constructor
  · rintro ⟨hU, hinf⟩
    refine ⟨hU, fun A hAU hA ↦ isEssentialSubmodule_iff.mpr fun B hAB ↦ ?_⟩
    by_contra hB
    have hB' : B.map U.subtype ≠ ⊥ := by
      intro h; apply hB; rw [Submodule.eq_bot_iff]; intro x hx
      have : (x : M) ∈ B.map U.subtype := ⟨x, hx, rfl⟩
      rw [h] at this; exact Subtype.ext this
    apply hinf hAU (by rintro _ ⟨x, -, rfl⟩; exact x.2) hA hB'
    rw [Submodule.eq_bot_iff]; rintro x ⟨hxA, ⟨b, hbB, rfl⟩⟩
    have hmem : b ∈ A.comap U.subtype ⊓ B := ⟨hxA, hbB⟩
    rw [hAB] at hmem; exact congrArg Subtype.val hmem
  · rintro ⟨hU, hess⟩
    refine ⟨hU, fun A B hAU hBU hA hB hAB ↦ ?_⟩
    have hB' : B.comap U.subtype = ⊥ :=
      isEssentialSubmodule_iff.mp (hess hAU hA) (B.comap U.subtype) <| by
        rw [Submodule.eq_bot_iff]; intro x ⟨hxA, hxB⟩
        have hxAB : (x : M) ∈ A ⊓ B := ⟨hxA, hxB⟩
        rw [hAB] at hxAB; exact Subtype.ext hxAB
    apply hB; rw [Submodule.eq_bot_iff]; intro x hxB
    have : (⟨x, hBU hxB⟩ : U) ∈ B.comap U.subtype := hxB
    rw [hB'] at this; exact congrArg Subtype.val this

/-- Every uniform submodule is nonzero. -/
theorem IsUniformSubmodule.ne_bot {U : Submodule R M} (hU : IsUniformSubmodule U) : U ≠ ⊥ :=
  (isUniformSubmodule_iff.mp hU).1

/-- Every nonzero submodule of a uniform submodule is uniform. -/
theorem IsUniformSubmodule.mono_ne_bot {U V : Submodule R M}
    (hU : IsUniformSubmodule U) (hVU : V ≤ U) (hV : V ≠ ⊥) : IsUniformSubmodule V := by
  rw [isUniformSubmodule_iff] at hU ⊢
  exact ⟨hV, fun A B hAV hBV hA hB ↦ hU.2 (hAV.trans hVU) (hBV.trans hVU) hA hB⟩

/-- An essential extension of a uniform submodule is uniform. -/
theorem IsUniformSubmodule.of_essential_extension {U E : Submodule R M}
    (hU : IsUniformSubmodule U) (hUE : U ≤ E)
    (hess : IsEssentialSubmodule (U.comap E.subtype)) : IsUniformSubmodule E := by
  rw [isUniformSubmodule_iff] at hU ⊢
  refine ⟨fun hE ↦ hU.1 (le_bot_iff.mp (hUE.trans hE.le)), fun A B hAE hBE hA hB hAB ↦ ?_⟩
  have hmeet : ∀ {C : Submodule R M}, C ≤ E → C ≠ ⊥ → C ⊓ U ≠ ⊥ := by
    intro C hCE hC h0
    have hC' : C.comap E.subtype = ⊥ :=
      isEssentialSubmodule_iff.mp hess (C.comap E.subtype) <| by
        rw [Submodule.eq_bot_iff]; intro x ⟨hxU, hxC⟩
        have : (x : M) ∈ C ⊓ U := ⟨hxC, hxU⟩
        rw [h0] at this; exact Subtype.ext this
    apply hC; rw [Submodule.eq_bot_iff]; intro x hx
    have : (⟨x, hCE hx⟩ : E) ∈ C.comap E.subtype := hx
    rw [hC'] at this; exact congrArg Subtype.val this
  apply hU.2 inf_le_right inf_le_right (hmeet hAE hA) (hmeet hBE hB)
  rw [eq_bot_iff]
  exact (inf_le_inf inf_le_left inf_le_left).trans hAB.le

/-- The top submodule `⊤` is uniform if and only if `M` is a uniform `R`-module. -/
theorem isUniformSubmodule_top_iff :
    IsUniformSubmodule (⊤ : Submodule R M) ↔ Module.IsUniform R M := by
  rw [IsUniformSubmodule, ← Module.uniformDim_eq_one_iff, ← Module.uniformDim_eq_one_iff,
    (Submodule.topEquiv (R := R) (M := M)).uniformDim_eq]

/-- The image of a uniform submodule under an injective linear map is uniform. -/
theorem IsUniformSubmodule.map_of_injective {U : Submodule R M} (hU : IsUniformSubmodule U)
    {f : M →ₗ[R] M₂} (hf : Function.Injective f) : IsUniformSubmodule (U.map f) := by
  rw [IsUniformSubmodule, ← Module.uniformDim_eq_one_iff] at hU ⊢
  have hrange : LinearMap.range (f.comp U.subtype) = U.map f := by
    ext y; simp [Submodule.mem_map]
  rw [← hrange, ← (LinearEquiv.ofInjective (f.comp U.subtype)
    (hf.comp U.injective_subtype)).uniformDim_eq]
  exact hU

end UniformSubmodule

/-! ### 4. Finite Goldie Dimension, Steinitz--Goldie Replacement, and Additivity -/

section GoldieUniformRank

variable (R : Type*) (M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module `M` has *finite uniform (Goldie) dimension* if it contains no infinite
independent family of nonzero submodules. Transparent alias of `Module.HasFiniteGoldieDim`. -/
public abbrev HasFiniteUniformDim := @Module.HasFiniteGoldieDim

/-- The *Goldie uniform rank* (uniform dimension) of an `R`-module `M`, taking values in `ℕ∞`.
Transparent alias of `Module.uniformDim`. -/
public noncomputable abbrev goldieUniformRank : ℕ∞ :=
  Module.uniformDim R M

/-- Definitional equality for `HasFiniteUniformDim`. -/
theorem hasFiniteUniformDim_def :
    HasFiniteUniformDim R M = Module.HasFiniteGoldieDim R M := rfl

/-- Explicit unfolding of `HasFiniteUniformDim`. -/
theorem hasFiniteUniformDim_iff :
    HasFiniteUniformDim R M ↔ ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f :=
  Module.hasFiniteGoldieDim_iff

/-- Definitional equality for `goldieUniformRank`. -/
theorem goldieUniformRank_def :
    goldieUniformRank R M = Module.uniformDim R M := rfl

/-- `goldieUniformRank R M = 0` if and only if `M` is subsingleton. -/
theorem goldieUniformRank_eq_zero_iff :
    goldieUniformRank R M = 0 ↔ Subsingleton M :=
  Module.uniformDim_eq_zero_iff R M

/-- `goldieUniformRank R M = 1` if and only if `M` is a uniform `R`-module. -/
theorem goldieUniformRank_eq_one_iff :
    goldieUniformRank R M = 1 ↔ Module.IsUniform R M :=
  Module.uniformDim_eq_one_iff R M

end GoldieUniformRank

/-- Every Noetherian `R`-module has finite Goldie uniform dimension. -/
theorem noetherian_implies_finiteUniformDim (R : Type*) (M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [IsNoetherian R M] :
    HasFiniteUniformDim R M :=
  Module.hasFiniteGoldieDim_of_isNoetherian

section EssentialInvarianceAndUniformExistence

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An essential submodule has the exact same Goldie uniform rank as the ambient module. -/
theorem goldieUniformRank_eq_of_isEssentialSubmodule {N : Submodule R M}
    (hN : IsEssentialSubmodule N) :
    goldieUniformRank R N = goldieUniformRank R M := by
  apply le_antisymm (Submodule.uniformDim_le N)
  rw [Module.uniformDim_le_iff]
  intro n ⟨U, hUne, hUind⟩
  apply Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
  refine ⟨fun i ↦ (U i).comap N.subtype, fun i hbot ↦ ?_, fun i ↦ ?_⟩
  · have hinf : N ⊓ U i = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x ⟨hxN, hxU⟩
      have : (⟨x, hxN⟩ : N) ∈ (U i).comap N.subtype := hxU
      dsimp only at hbot; rw [hbot] at this; exact congrArg Subtype.val this
    exact hUne i (isEssentialSubmodule_iff.mp hN (U i) hinf)
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    have hle : (⨆ j ≠ i, (U j).comap N.subtype).map N.subtype ≤ ⨆ j ≠ i, U j := by
      rw [Submodule.map_iSup]
      refine iSup_le fun j ↦ ?_
      rw [Submodule.map_iSup]
      exact iSup_le fun hji ↦ (Submodule.map_comap_le N.subtype (U j)).trans
        (le_iSup₂_of_le j hji le_rfl)
    have hxbot : (x : M) ∈ U i ⊓ ⨆ j ≠ i, U j := ⟨hx1, hle ⟨x, hx2, rfl⟩⟩
    rw [(hUind i).eq_bot] at hxbot
    exact Subtype.ext hxbot

/-- Every nonzero submodule of a module with finite uniform dimension contains a uniform
submodule. -/
theorem exists_isUniformSubmodule_of_hasFiniteUniformDim
    (hM : HasFiniteUniformDim R M) {N : Submodule R M} (hN : N ≠ ⊥) :
    ∃ U : Submodule R M, U ≤ N ∧ IsUniformSubmodule U := by
  by_contra hno
  push Not at hno
  have hsplit : ∀ K : Submodule R M, K ≤ N → K ≠ ⊥ →
      ∃ A B : Submodule R M, A ≤ K ∧ B ≤ K ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ Disjoint A B := by
    intro K hKN hK0
    have hnotU : ¬ IsUniformSubmodule K := hno K hKN
    rw [isUniformSubmodule_iff] at hnotU
    push Not at hnotU
    obtain ⟨A, B, hAK, hBK, hA0, hB0, hAB⟩ := hnotU hK0
    exact ⟨A, B, hAK, hBK, hA0, hB0, disjoint_iff.mpr hAB⟩
  let step : {K : Submodule R M // K ≤ N ∧ K ≠ ⊥} →
      Submodule R M × {K : Submodule R M // K ≤ N ∧ K ≠ ⊥} := fun K ↦
    let h := Classical.choose_spec (hsplit K.1 K.2.1 K.2.2)
    let A := Classical.choose (hsplit K.1 K.2.1 K.2.2)
    let B := Classical.choose h
    let hB := Classical.choose_spec h
    (A, ⟨B, hB.2.1.trans K.2.1, hB.2.2.2.1⟩)
  let seq : ℕ → {K : Submodule R M // K ≤ N ∧ K ≠ ⊥} :=
    Nat.rec ⟨N, le_rfl, hN⟩ (fun _ prev ↦ (step prev).2)
  let A : ℕ → Submodule R M := fun n ↦ (step (seq n)).1
  have hA_props : ∀ n, A n ≤ (seq n).1 ∧ (seq (n + 1)).1 ≤ (seq n).1 ∧
      A n ≠ ⊥ ∧ Disjoint (A n) (seq (n + 1)).1 := fun n ↦ by
    dsimp only [A, seq, step]
    have hB := Classical.choose_spec
      (Classical.choose_spec (hsplit (seq n).1 (seq n).2.1 (seq n).2.2))
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.2⟩
  have hdisj_biSup : ∀ n, Disjoint (⨆ k < n, A k) (seq n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplitSup : (⨆ k < n + 1, A k) = (⨆ k < n, A k) ⊔ A n := by
        apply le_antisymm
        · refine iSup₂_le fun k hk ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact le_sup_of_le_left (le_iSup₂_of_le k hlt le_rfl)
          · exact le_sup_right
        · exact sup_le (iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Nat.lt_succ_of_lt hk) le_rfl)
            (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
      rw [hsplitSup, disjoint_iff, eq_bot_iff]
      have hmod : ((⨆ k < n, A k) ⊔ A n) ⊓ (seq n).1 = A n := by
        calc ((⨆ k < n, A k) ⊔ A n) ⊓ (seq n).1
            = (A n ⊔ ⨆ k < n, A k) ⊓ (seq n).1 := by rw [sup_comm]
          _ = A n ⊔ ((⨆ k < n, A k) ⊓ (seq n).1) := sup_inf_assoc_of_le _ (hA_props n).1
          _ = A n := by rw [ih.eq_bot, sup_bot_eq]
      calc ((⨆ k < n, A k) ⊔ A n) ⊓ (seq (n + 1)).1
          ≤ (((⨆ k < n, A k) ⊔ A n) ⊓ (seq n).1) ⊓ (seq (n + 1)).1 :=
            le_inf (le_inf inf_le_left (inf_le_right.trans (hA_props n).2.1)) inf_le_right
        _ = A n ⊓ (seq (n + 1)).1 := by rw [hmod]
        _ = ⊥ := (hA_props n).2.2.2.eq_bot
  apply Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hM
  refine ⟨A, fun n ↦ (hA_props n).2.2.1, fun n ↦ ?_⟩
  rw [eq_bot_iff]
  calc A n ⊓ (⨆ k < n, A k)
      ≤ (seq n).1 ⊓ (⨆ k < n, A k) := inf_le_inf_right _ (hA_props n).1
    _ = (⨆ k < n, A k) ⊓ (seq n).1 := inf_comm _ _
    _ = ⊥ := (hdisj_biSup n).eq_bot

end EssentialInvarianceAndUniformExistence

section SteinitzGoldieReplacement

variable {R : Type*} {M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma iSupIndep_option_of_disjoint {ι : Type*} {U : ι → Submodule R M} {A : Submodule R M}
    (hU : iSupIndep U) (hAU : Disjoint A (⨆ i, U i)) :
    iSupIndep (Option.elim' A U) := by
  intro o
  cases o with
  | none =>
    refine hAU.mono_right (iSup₂_le fun j hj ↦ ?_)
    cases j with
    | none => exact (hj rfl).elim
    | some i => exact le_iSup U i
  | some i =>
    have hsup : (⨆ j ≠ some i, Option.elim' A U j) ≤ A ⊔ ⨆ k ≠ i, U k := by
      refine iSup₂_le fun j hj ↦ ?_
      cases j with
      | none => exact le_sup_left
      | some k =>
        exact le_sup_of_le_right (le_iSup₂_of_le k (fun h ↦ hj (congrArg some h)) le_rfl)
    refine Disjoint.mono_right hsup ?_
    rw [disjoint_iff, eq_bot_iff]
    have hrest_le : (⨆ k ≠ i, U k) ≤ ⨆ k, U k := iSup₂_le fun k _ ↦ le_iSup U k
    have hmod : (⨆ k, U k) ⊓ (A ⊔ ⨆ k ≠ i, U k) = ⨆ k ≠ i, U k := by
      calc (⨆ k, U k) ⊓ (A ⊔ ⨆ k ≠ i, U k)
          = ((⨆ k ≠ i, U k) ⊔ A) ⊓ (⨆ k, U k) := by rw [inf_comm, sup_comm]
        _ = (⨆ k ≠ i, U k) ⊔ (A ⊓ ⨆ k, U k) := sup_inf_assoc_of_le A hrest_le
        _ = ⨆ k ≠ i, U k := by rw [hAU.eq_bot, sup_bot_eq]
    calc U i ⊓ (A ⊔ ⨆ k ≠ i, U k)
        ≤ U i ⊓ ((⨆ k, U k) ⊓ (A ⊔ ⨆ k ≠ i, U k)) :=
          le_inf inf_le_left (le_inf (inf_le_left.trans (le_iSup U i)) inf_le_right)
      _ = U i ⊓ ⨆ k ≠ i, U k := by rw [hmod]
      _ = ⊥ := (hU i).eq_bot

private lemma iSupIndep_subtype {ι : Type*} {U : ι → Submodule R M}
    (hU : iSupIndep U) (S : Finset ι) :
    iSupIndep (fun i : S ↦ U i.1) := fun ⟨i, _⟩ ↦
  (hU i).mono_right (iSup₂_le fun ⟨j, _⟩ hji ↦
    le_iSup₂_of_le j (fun h ↦ hji (Subtype.ext h)) le_rfl)

/-- **Goldie--Steinitz replacement bound**: if `U : Fin n → Submodule R M` is an independent family
of uniform submodules with essential supremum, then any independent family
`V : Fin m → Submodule R M` of nonzero submodules satisfies `m ≤ n`. -/
theorem card_le_of_iSupIndep_of_essential_uniform {n m : ℕ}
    {U : Fin n → Submodule R M} (hU_unif : ∀ i, IsUniformSubmodule (U i))
    (hU_ind : iSupIndep U) (hU_ess : IsEssentialSubmodule (⨆ i, U i))
    {V : Fin m → Submodule R M} (hV_ne : ∀ j, V j ≠ ⊥) (hV_ind : iSupIndep V) :
    m ≤ n := by
  classical
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ S : Finset (Fin n),
        S.card + k ≤ n ∧
        Disjoint (⨆ (j : Fin m) (_ : j.1 < k), V j) (⨆ i ∈ S, U i) ∧
        IsEssentialSubmodule ((⨆ (j : Fin m) (_ : j.1 < k), V j) ⊔ ⨆ i ∈ S, U i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Finset.univ, by simp, ?_, ?_⟩
      · have hbot : (⨆ (j : Fin m) (_ : j.1 < 0), V j) = ⊥ := by simp
        rw [hbot]; exact disjoint_bot_left
      · have hbot : (⨆ (j : Fin m) (_ : j.1 < 0), V j) = ⊥ := by simp
        have htop : (⨆ i ∈ (Finset.univ : Finset (Fin n)), U i) = ⨆ i, U i := by simp
        rw [hbot, bot_sup_eq, htop]; exact hU_ess
    | succ k ih =>
      intro hkm
      obtain ⟨S, hScard, hSdisj, hSess⟩ := ih (Nat.le_of_succ_le hkm)
      let jk : Fin m := ⟨k, hkm⟩
      let A : Submodule R M := ⨆ (j : Fin m) (_ : j.1 < k), V j
      let B : Submodule R M := V jk ⊔ A
      have hB_eq : (⨆ (j : Fin m) (_ : j.1 < k + 1), V j) = B := by
        apply le_antisymm
        · refine iSup₂_le fun j hj ↦ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact le_sup_of_le_right (le_iSup₂_of_le j hlt le_rfl)
          · have hjjk : j = jk := Fin.ext heq
            rw [hjjk]; exact le_sup_left
        · exact sup_le (le_iSup₂_of_le jk (Nat.lt_succ_self k) le_rfl)
            (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl)
      have hVkA : Disjoint (V jk) A :=
        (hV_ind jk).mono_right (iSup₂_le fun j hj ↦
          le_iSup₂_of_le j (fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val h)) le_rfl)
      let good : Finset (Finset (Fin n)) := S.powerset.filter (fun T ↦ Disjoint B (⨆ i ∈ T, U i))
      have hgood_ne : good.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), by simp⟩⟩
      obtain ⟨T, hTgood, hTmax⟩ := good.exists_max_image Finset.card hgood_ne
      have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hTgood).1
      have hTdisj : Disjoint B (⨆ i ∈ T, U i) := (Finset.mem_filter.mp hTgood).2
      have hT_ssub : T ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun hTS_eq ↦ ?_⟩
        rw [hTS_eq] at hTdisj
        have hVk_disj : Disjoint (V jk) (A ⊔ ⨆ i ∈ S, U i) := by
          rw [disjoint_iff, Submodule.eq_bot_iff]
          intro x ⟨hxV, hxAS⟩
          obtain ⟨a, haA, u, huS, haux⟩ := Submodule.mem_sup.mp hxAS
          have huB : u ∈ B := by
            rw [eq_sub_of_add_eq' haux]
            exact B.sub_mem (Submodule.mem_sup_left hxV) (Submodule.mem_sup_right haA)
          have hu0 : u = 0 := by
            have hmem : u ∈ B ⊓ ⨆ i ∈ S, U i := ⟨huB, huS⟩
            rw [hTdisj.eq_bot] at hmem; exact hmem
          have hxVA : x ∈ V jk ⊓ A := ⟨hxV, (by simpa [hu0] using haux.symm : x = a) ▸ haA⟩
          rw [hVkA.eq_bot] at hxVA; exact hxVA
        exact hV_ne jk (isEssentialSubmodule_iff.mp hSess (V jk)
          (by rw [inf_comm]; exact hVk_disj.eq_bot))
      have hTcard : T.card + (k + 1) ≤ n := by
        have hlt : T.card < S.card := Finset.card_lt_card hT_ssub
        omega
      let W : Submodule R M := B ⊔ ⨆ i ∈ T, U i
      have hW_ess : IsEssentialSubmodule W := by
        have hUiW_ess : ∀ i : S, IsEssentialSubmodule (((U i.1) ⊓ W).comap (U i.1).subtype) := by
          intro ⟨i, hiS⟩
          by_cases hiT : i ∈ T
          · have hUi_le : U i ≤ W := le_sup_of_le_right (le_iSup₂_of_le i hiT le_rfl)
            have hcomap : (U i ⊓ W).comap (U i).subtype = ⊤ := by
              rw [inf_eq_left.mpr hUi_le]; ext x; simp
            rw [hcomap]; exact isEssentialSubmodule_top
          · have hnot_disj : ¬ Disjoint B (⨆ j ∈ insert i T, U j) := by
              intro hdisj'
              have hmem : insert i T ∈ good := Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiS hTS), hdisj'⟩
              have hle := hTmax (insert i T) hmem
              rw [Finset.card_insert_of_notMem hiT] at hle
              omega
            have hsup_ins : (⨆ j ∈ insert i T, U j) = U i ⊔ ⨆ j ∈ T, U j := by
              simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
            have hne_bot : B ⊓ (U i ⊔ ⨆ j ∈ T, U j) ≠ ⊥ := by
              rw [← hsup_ins]; exact (disjoint_iff.not.mp hnot_disj)
            have hUiW_ne : U i ⊓ W ≠ ⊥ := by
              intro hbot; apply hne_bot; rw [Submodule.eq_bot_iff]
              intro x ⟨hxB, hxUT⟩
              obtain ⟨u, huU, t, htT, hutx⟩ := Submodule.mem_sup.mp hxUT
              have huW : u ∈ W := by
                rw [eq_sub_of_add_eq hutx]
                exact W.sub_mem (Submodule.mem_sup_left hxB) (Submodule.mem_sup_right htT)
              have hu0 : u = 0 := by
                have hmem : u ∈ U i ⊓ W := ⟨huU, huW⟩
                rw [hbot] at hmem; exact hmem
              have hxBT : x ∈ B ⊓ ⨆ j ∈ T, U j :=
                ⟨hxB, (by simpa [hu0] using hutx.symm : x = t) ▸ htT⟩
              rw [hTdisj.eq_bot] at hxBT; exact hxBT
            exact (isUniformSubmodule_iff_essential.mp (hU_unif i)).2 inf_le_left hUiW_ne
        let FamU : Option S → Submodule R M := Option.elim' A (fun i : S ↦ U i.1)
        let FamV : Option S → Submodule R M := Option.elim' A (fun i : S ↦ U i.1 ⊓ W)
        have hFamU_ind : iSupIndep FamU := by
          refine iSupIndep_option_of_disjoint (iSupIndep_subtype hU_ind S) ?_
          have hEqS : (⨆ i : S, U i.1) = ⨆ i ∈ S, U i := le_antisymm
            (iSup_le fun i ↦ le_iSup₂_of_le i.1 i.2 le_rfl)
            (iSup₂_le fun i hi ↦ le_iSup (fun j : S ↦ U j.1) ⟨i, hi⟩)
          rw [hEqS]; exact hSdisj
        have hsup_ess := isEssentialSubmodule_iSup_of_iSupIndep (V := FamV) hFamU_ind
          (fun o ↦ by cases o <;> [exact le_rfl; exact inf_le_left])
          (fun o ↦ by
            cases o with
            | none =>
              change IsEssentialSubmodule (A.comap A.subtype)
              have htop : A.comap A.subtype = ⊤ := by ext x; simp
              rw [htop]; exact isEssentialSubmodule_top
            | some i => exact hUiW_ess i)
        have hSupFamU : (⨆ o, FamU o) = A ⊔ ⨆ i ∈ S, U i := by
          apply le_antisymm
          · refine iSup_le fun o ↦ ?_
            cases o with
            | none => exact le_sup_left
            | some i => exact le_sup_of_le_right (le_iSup₂_of_le i.1 i.2 le_rfl)
          · exact sup_le (le_iSup FamU none)
              (iSup₂_le fun i hi ↦ le_iSup FamU (some ⟨i, hi⟩))
        have hSupFamV_le : (⨆ o, FamV o) ≤ W := by
          refine iSup_le fun o ↦ ?_
          cases o with
          | none => exact (le_sup_right : A ≤ B).trans le_sup_left
          | some _ => exact inf_le_right
        have hSess' : IsEssentialSubmodule (⨆ o, FamU o) := hSupFamU.symm ▸ hSess
        exact (isEssentialSubmodule_trans hsup_ess hSess').mono hSupFamV_le
      exact ⟨T, hTcard, hB_eq ▸ hTdisj, hB_eq ▸ hW_ess⟩
  obtain ⟨S, hScard, -, -⟩ := hstep m le_rfl
  omega

/-- If `M` has an essential independent family of `n` uniform submodules, then
`goldieUniformRank R M = n`. -/
theorem goldieUniformRank_eq_of_essential_uniform {n : ℕ}
    {U : Fin n → Submodule R M} (hU_unif : ∀ i, IsUniformSubmodule (U i))
    (hU_ind : iSupIndep U) (hU_ess : IsEssentialSubmodule (⨆ i, U i)) :
    goldieUniformRank R M = (n : ℕ∞) := by
  apply le_antisymm
  · rw [goldieUniformRank_def, Module.uniformDim_le_iff]
    intro m ⟨V, hVne, hVind⟩
    exact Nat.cast_le.mpr
      (card_le_of_iSupIndep_of_essential_uniform hU_unif hU_ind hU_ess hVne hVind)
  · exact Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
      ⟨U, fun i ↦ (hU_unif i).ne_bot, hU_ind⟩

/-- **Goldie--Steinitz replacement theorem (invariance of uniform dimension)**: any two essential
finite independent sums of uniform submodules have the exact same cardinality, equal to
`goldieUniformRank R M`. -/
theorem goldieRank_wellDefined_steinitzReplacement {n m : ℕ}
    {U : Fin n → Submodule R M} (hU_unif : ∀ i, IsUniformSubmodule (U i))
    (hU_ind : iSupIndep U) (hU_ess : IsEssentialSubmodule (⨆ i, U i))
    {V : Fin m → Submodule R M} (hV_unif : ∀ j, IsUniformSubmodule (V j))
    (hV_ind : iSupIndep V) (hV_ess : IsEssentialSubmodule (⨆ j, V j)) :
    n = m ∧ goldieUniformRank R M = (n : ℕ∞) := by
  have h1 := goldieUniformRank_eq_of_essential_uniform hU_unif hU_ind hU_ess
  have h2 := goldieUniformRank_eq_of_essential_uniform hV_unif hV_ind hV_ess
  exact ⟨Nat.cast_injective (h1.symm.trans h2), h1⟩

/-- A module has finite uniform dimension if and only if it contains an essential finite direct sum
of uniform submodules. -/
theorem hasFiniteUniformDim_iff_exists_essential_uniform :
    HasFiniteUniformDim R M ↔
      ∃ (n : ℕ) (U : Fin n → Submodule R M),
        (∀ i, IsUniformSubmodule (U i)) ∧ iSupIndep U ∧ IsEssentialSubmodule (⨆ i, U i) := by
  constructor
  · intro hM
    by_contra hno
    push Not at hno
    have hnext : ∀ (n : ℕ) (f : Fin n → Submodule R M),
        (∀ i, IsUniformSubmodule (f i)) → iSupIndep f →
        ∃ W : Submodule R M, IsUniformSubmodule W ∧ Disjoint W (⨆ i, f i) := by
      intro n f hf_unif hf_ind
      have hnot_ess : ¬ IsEssentialSubmodule (⨆ i, f i) := hno n f hf_unif hf_ind
      rw [isEssentialSubmodule_iff] at hnot_ess
      push Not at hnot_ess
      obtain ⟨K, hKdisj, hKne⟩ := hnot_ess
      obtain ⟨W, hWK, hWunif⟩ := exists_isUniformSubmodule_of_hasFiniteUniformDim hM hKne
      exact ⟨W, hWunif, (disjoint_iff.mpr hKdisj).symm.mono_left hWK⟩
    let Prefix := fun n : ℕ ↦
      {f : Fin n → Submodule R M // (∀ i, IsUniformSubmodule (f i)) ∧ iSupIndep f}
    let hstep : ∀ n (p : Prefix n), Prefix (n + 1) := fun n p ↦ by
      let W := Classical.choose (hnext n p.1 p.2.1 p.2.2)
      have hW := Classical.choose_spec (hnext n p.1 p.2.1 p.2.2)
      refine ⟨Fin.snoc p.1 W, fun i ↦ Fin.lastCases (by simpa using hW.1)
        (fun j ↦ by simpa using p.2.1 j) i, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        refine hW.2.mono_right (iSup₂_le fun k hk ↦ ?_)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
        simpa using le_iSup p.1 j
      · simp only [Fin.snoc_castSucc]
        have hsup : (⨆ k ≠ j.castSucc, Fin.snoc p.1 W k) ≤ W ⊔ ⨆ l ≠ j, p.1 l := by
          refine iSup₂_le fun k ↦ ?_
          refine Fin.lastCases (fun _ ↦ by simp only [Fin.snoc_last]; exact le_sup_left)
            (fun l hl ↦ by
              simp only [Fin.snoc_castSucc]
              exact le_sup_of_le_right
                (le_iSup₂_of_le l (fun h ↦ hl (congrArg Fin.castSucc h)) le_rfl)) k
        refine Disjoint.mono_right hsup ?_
        rw [disjoint_iff, eq_bot_iff]
        have hrest_le : (⨆ l ≠ j, p.1 l) ≤ ⨆ l, p.1 l := iSup₂_le fun l _ ↦ le_iSup p.1 l
        have hmod : (⨆ l, p.1 l) ⊓ (W ⊔ ⨆ l ≠ j, p.1 l) = ⨆ l ≠ j, p.1 l := by
          calc (⨆ l, p.1 l) ⊓ (W ⊔ ⨆ l ≠ j, p.1 l)
              = ((⨆ l ≠ j, p.1 l) ⊔ W) ⊓ (⨆ l, p.1 l) := by rw [inf_comm, sup_comm]
            _ = (⨆ l ≠ j, p.1 l) ⊔ (W ⊓ ⨆ l, p.1 l) := sup_inf_assoc_of_le W hrest_le
            _ = ⨆ l ≠ j, p.1 l := by rw [hW.2.eq_bot, sup_bot_eq]
        calc p.1 j ⊓ (W ⊔ ⨆ l ≠ j, p.1 l)
            ≤ p.1 j ⊓ ((⨆ l, p.1 l) ⊓ (W ⊔ ⨆ l ≠ j, p.1 l)) :=
              le_inf inf_le_left (le_inf (inf_le_left.trans (le_iSup p.1 j)) inf_le_right)
          _ = p.1 j ⊓ ⨆ l ≠ j, p.1 l := by rw [hmod]
          _ = ⊥ := (p.2.2 j).eq_bot
    let pref : ∀ n, Prefix n := Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ hstep
    have hpref_agree : ∀ {k n : ℕ} (hk : k < n),
        (pref (n + 1)).1 ⟨k, Nat.lt_succ_of_lt hk⟩ = (pref n).1 ⟨k, hk⟩ := fun {k n} hk ↦ by
      have hfin : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = (⟨k, hk⟩ : Fin n).castSucc := rfl
      rw [hfin]
      exact Fin.snoc_castSucc (α := fun _ ↦ Submodule R M)
        (Classical.choose (hnext n (pref n).1 (pref n).2.1 (pref n).2.2)) (pref n).1 ⟨k, hk⟩
    have hpref_agree_le : ∀ {k n m : ℕ} (hkn : k < n) (hnm : n ≤ m),
        (pref m).1 ⟨k, lt_of_lt_of_le hkn hnm⟩ = (pref n).1 ⟨k, hkn⟩ := by
      intro k n m hkn hnm
      induction hnm with
      | refl => rfl
      | @step m hnm ih => exact (hpref_agree (lt_of_lt_of_le hkn hnm)).trans ih
    let seq : ℕ → Submodule R M := fun n ↦ (pref (n + 1)).1 (Fin.last n)
    apply Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hM
    refine ⟨seq, fun n ↦ ((pref (n + 1)).2.1 (Fin.last n)).ne_bot, fun n ↦ ?_⟩
    have hle : (⨆ k < n, seq k) ≤ ⨆ j ≠ Fin.last n, (pref (n + 1)).1 j := by
      refine iSup₂_le fun k hk ↦ ?_
      have hne : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) ≠ Fin.last n :=
        fun h ↦ Nat.ne_of_lt hk (congrArg Fin.val h)
      have heq : seq k = (pref (n + 1)).1 ⟨k, Nat.lt_succ_of_lt hk⟩ :=
        (hpref_agree_le (Nat.lt_succ_self k) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hk))).symm
      rw [heq]
      exact le_iSup₂_of_le ⟨k, Nat.lt_succ_of_lt hk⟩ hne le_rfl
    exact ((pref (n + 1)).2.2 (Fin.last n)).mono_right hle |>.eq_bot
  · rintro ⟨n, U, hU_unif, hU_ind, hU_ess⟩
    have hrank : goldieUniformRank R M = (n : ℕ∞) :=
      goldieUniformRank_eq_of_essential_uniform hU_unif hU_ind hU_ess
    exact Module.hasFiniteGoldieDim_of_uniformDim_lt_top
      (by rw [← goldieUniformRank_def, hrank]; simp)

/-- A module has finite uniform dimension if and only if its Goldie uniform rank is finite
(`goldieUniformRank R M < ⊤`). -/
theorem hasFiniteUniformDim_iff_goldieUniformRank_lt_top :
    HasFiniteUniformDim R M ↔ goldieUniformRank R M < ⊤ := by
  constructor
  · intro hM
    obtain ⟨n, U, hU_unif, hU_ind, hU_ess⟩ :=
      hasFiniteUniformDim_iff_exists_essential_uniform.mp hM
    rw [goldieUniformRank_eq_of_essential_uniform hU_unif hU_ind hU_ess]
    exact WithTop.coe_lt_top n
  · exact Module.hasFiniteGoldieDim_of_uniformDim_lt_top

/-- Every Noetherian module has finite Goldie uniform rank (`goldieUniformRank R M < ⊤`). -/
theorem noetherian_implies_goldieUniformRank_lt_top [IsNoetherian R M] :
    goldieUniformRank R M < ⊤ :=
  hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mp (noetherian_implies_finiteUniformDim R M)

/-- **Exact additivity of Goldie uniform rank on direct sums**:
`goldieUniformRank R (M₁ × M₂) = goldieUniformRank R M₁ + goldieUniformRank R M₂` holds
unconditionally in `ℕ∞` for all `R`-modules `M₁, M₂`. -/
theorem goldieRank_directSum_additive {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    goldieUniformRank R (M₁ × M₂) = goldieUniformRank R M₁ + goldieUniformRank R M₂ := by
  by_cases h1 : HasFiniteUniformDim R M₁
  · by_cases h2 : HasFiniteUniformDim R M₂
    · obtain ⟨m, U, hU_unif, hU_ind, hU_ess⟩ :=
        hasFiniteUniformDim_iff_exists_essential_uniform.mp h1
      obtain ⟨n, V, hV_unif, hV_ind, hV_ess⟩ :=
        hasFiniteUniformDim_iff_exists_essential_uniform.mp h2
      let W : Fin (m + n) → Submodule R (M₁ × M₂) :=
        Fin.addCases (fun i ↦ (U i).map (LinearMap.inl R M₁ M₂))
          (fun j ↦ (V j).map (LinearMap.inr R M₁ M₂))
      have hW_unif : ∀ k, IsUniformSubmodule (W k) := by
        intro k
        refine Fin.addCases (motive := fun k ↦ IsUniformSubmodule (W k)) (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [show W (Fin.castAdd n i) = (U i).map (LinearMap.inl R M₁ M₂) from
            Fin.addCases_left i]
          exact (hU_unif i).map_of_injective LinearMap.inl_injective
        · rw [show W (Fin.natAdd m j) = (V j).map (LinearMap.inr R M₁ M₂) from
            Fin.addCases_right j]
          exact (hV_unif j).map_of_injective LinearMap.inr_injective
      have hW_ind : iSupIndep W := by
        intro k
        rw [disjoint_iff, Submodule.eq_bot_iff]
        intro ⟨x, y⟩ ⟨hx1, hx2⟩
        revert hx1 hx2
        refine Fin.addCases (fun i hx1 hx2 ↦ ?_) (fun j hx1 hx2 ↦ ?_) k
        · rw [show W (Fin.castAdd n i) = (U i).map (LinearMap.inl R M₁ M₂) from
            Fin.addCases_left i] at hx1
          rcases hx1 with ⟨u, huU, huEq⟩
          cases huEq
          have hsup_le : (⨆ l ≠ Fin.castAdd n i, W l) ≤ (⨆ i' ≠ i, U i').prod ⊤ := by
            refine iSup₂_le fun l ↦ Fin.addCases (fun i' hl ↦ ?_) (fun _ _ ↦ ?_) l
            · have hi' : i' ≠ i := fun h ↦ hl (by simp [h])
              simp only [W, Fin.addCases_left]; rintro _ ⟨z, hz, rfl⟩
              exact ⟨Submodule.mem_iSup_of_mem i' (Submodule.mem_iSup_of_mem hi' hz), trivial⟩
            · simp only [W, Fin.addCases_right]; rintro _ ⟨_, -, rfl⟩
              exact ⟨Submodule.zero_mem _, trivial⟩
          have hmem : u ∈ U i ⊓ ⨆ i' ≠ i, U i' := ⟨huU, (hsup_le hx2).1⟩
          rw [(hU_ind i).eq_bot] at hmem
          exact Prod.ext hmem rfl
        · rw [show W (Fin.natAdd m j) = (V j).map (LinearMap.inr R M₁ M₂) from
            Fin.addCases_right j] at hx1
          rcases hx1 with ⟨v, hvV, hvEq⟩
          cases hvEq
          have hsup_le : (⨆ l ≠ Fin.natAdd m j, W l) ≤
              (⊤ : Submodule R M₁).prod (⨆ j' ≠ j, V j') := by
            refine iSup₂_le fun l ↦ Fin.addCases (fun _ _ ↦ ?_) (fun j' hl ↦ ?_) l
            · simp only [W, Fin.addCases_left]; rintro _ ⟨_, -, rfl⟩
              exact ⟨trivial, Submodule.zero_mem _⟩
            · have hj' : j' ≠ j := fun h ↦ hl (by simp [h])
              simp only [W, Fin.addCases_right]; rintro _ ⟨z, hz, rfl⟩
              exact ⟨trivial, Submodule.mem_iSup_of_mem j' (Submodule.mem_iSup_of_mem hj' hz)⟩
          have hmem : v ∈ V j ⊓ ⨆ j' ≠ j, V j' := ⟨hvV, (hsup_le hx2).2⟩
          rw [(hV_ind j).eq_bot] at hmem
          exact Prod.ext rfl hmem
      have hSupW : (⨆ k, W k) = (⨆ i, U i).prod (⨆ j, V j) := by
        apply le_antisymm
        · refine iSup_le fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp only [W, Fin.addCases_left]; rintro _ ⟨z, hz, rfl⟩
            exact ⟨Submodule.mem_iSup_of_mem i hz, Submodule.zero_mem _⟩
          · simp only [W, Fin.addCases_right]; rintro _ ⟨z, hz, rfl⟩
            exact ⟨Submodule.zero_mem _, Submodule.mem_iSup_of_mem j hz⟩
        · intro ⟨x, y⟩ ⟨hx, hy⟩
          have h1 : (x, (0 : M₂)) ∈ ⨆ k, W k := by
            have hle : (⨆ i, U i).map (LinearMap.inl R M₁ M₂) ≤ ⨆ k, W k := by
              rw [Submodule.map_iSup]
              exact iSup_le fun i ↦ le_iSup_of_le (Fin.castAdd n i) (by simp [W])
            exact hle ⟨x, hx, rfl⟩
          have h2 : ((0 : M₁), y) ∈ ⨆ k, W k := by
            have hle : (⨆ j, V j).map (LinearMap.inr R M₁ M₂) ≤ ⨆ k, W k := by
              rw [Submodule.map_iSup]
              exact iSup_le fun j ↦ le_iSup_of_le (Fin.natAdd m j) (by simp [W])
            exact hle ⟨y, hy, rfl⟩
          simpa using Submodule.add_mem _ h1 h2
      rw [goldieUniformRank_eq_of_essential_uniform hW_unif hW_ind (hSupW ▸ hU_ess.prod hV_ess),
        goldieUniformRank_eq_of_essential_uniform hU_unif hU_ind hU_ess,
        goldieUniformRank_eq_of_essential_uniform hV_unif hV_ind hV_ess, Nat.cast_add]
    · have h2top : goldieUniformRank R M₂ = ⊤ := by
        by_contra hne
        exact h2 (hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mpr (lt_top_iff_ne_top.mpr hne))
      have hprod_top : goldieUniformRank R (M₁ × M₂) = ⊤ := top_unique <| by
        rw [← h2top]
        exact Module.uniformDim_le_of_injective
          (LinearMap.inr_injective (R := R) (M := M₁) (M₂ := M₂))
      rw [hprod_top, h2top, add_top]
  · have h1top : goldieUniformRank R M₁ = ⊤ := by
      by_contra hne
      exact h1 (hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mpr (lt_top_iff_ne_top.mpr hne))
    have hprod_top : goldieUniformRank R (M₁ × M₂) = ⊤ := top_unique <| by
      rw [← h1top]
      exact Module.uniformDim_le_of_injective
        (LinearMap.inl_injective (R := R) (M := M₁) (M₂ := M₂))
    rw [hprod_top, h1top, top_add]

/-- Additivity of Goldie uniform rank on an internal direct sum `A ⊔ B` of disjoint submodules. -/
theorem goldieRank_sup_of_disjoint {A B : Submodule R M} (hAB : Disjoint A B) :
    goldieUniformRank R ↥(A ⊔ B) = goldieUniformRank R A + goldieUniformRank R B := by
  let f : (A × B) →ₗ[R] ↥(A ⊔ B) :=
    { toFun := fun p ↦ ⟨(p.1 : M) + (p.2 : M), Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_assoc, add_left_comm])
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add]) }
  let e : (A × B) ≃ₗ[R] ↥(A ⊔ B) := LinearEquiv.ofBijective f
    ⟨fun p q hpq ↦ by
      have h : (p.1 : M) + (p.2 : M) = (q.1 : M) + (q.2 : M) := congrArg Subtype.val hpq
      have hsub : ((p.1 : M) - (q.1 : M)) + ((p.2 : M) - (q.2 : M)) = 0 := by
        rw [← add_sub_add_comm, sub_eq_zero.mpr h]
      have h0 := eq_zero_of_add_eq_zero_of_disjoint hAB
        (A.sub_mem p.1.2 q.1.2) (B.sub_mem p.2.2 q.2.2) hsub
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0.1)) (Subtype.ext (sub_eq_zero.mp h0.2)),
    fun ⟨_, hx⟩ ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩
  rw [goldieUniformRank_def, ← e.uniformDim_eq, ← goldieUniformRank_def,
    goldieRank_directSum_additive]

/-- The Goldie uniform rank of a finite product `∀ i : Fin n, U i` of uniform modules is `n`. -/
theorem goldieRank_pi_fin {n : ℕ} (U : Fin n → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (hU : ∀ i, Module.IsUniform R (U i)) :
    goldieUniformRank R (∀ i : Fin n, U i) = (n : ℕ∞) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, goldieUniformRank_eq_zero_iff]
    infer_instance
  | succ n ih =>
    let e : (∀ i : Fin (n + 1), U i) ≃ₗ[R] (U (Fin.last n) × (∀ i : Fin n, U i.castSucc)) :=
      { toFun := fun f ↦ (f (Fin.last n), fun i ↦ f i.castSucc)
        invFun := fun p ↦ Fin.snoc p.2 p.1
        left_inv := fun f ↦ funext fun i ↦
          Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [goldieUniformRank_def, e.uniformDim_eq, ← goldieUniformRank_def,
      goldieRank_directSum_additive,
      (goldieUniformRank_eq_one_iff R (U (Fin.last n))).mpr (hU (Fin.last n)),
      ih (fun i ↦ U i.castSucc) (fun i ↦ hU i.castSucc), Nat.cast_succ, add_comm]

end SteinitzGoldieReplacement

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- `2ℤ` is a proper, nonzero, essential, and uniform submodule of `ℤ`. -/
theorem isEssential_and_isUniform_twoZ :
    let I : Submodule ℤ ℤ := Ideal.span {(2 : ℤ)}
    I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsEssentialSubmodule I ∧ IsUniformSubmodule I := by
  intro I
  have hne : I ≠ ⊥ := by
    intro h
    have h2 : (2 : ℤ) ∈ (⊥ : Submodule ℤ ℤ) := h ▸ Ideal.subset_span rfl
    norm_num at h2
  have hntop : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ℤ) ∈ I := h ▸ trivial
    rw [Ideal.mem_span_singleton] at h1
    omega
  have hess : IsEssentialSubmodule I := (Module.isUniform_iff.mp Int.isUniform).2 hne
  have hunif : IsUniformSubmodule I :=
    (isUniformSubmodule_top_iff.mpr Int.isUniform).mono_ne_bot le_top hne
  exact ⟨hne, hntop, hess, hunif⟩

/-- In `ℤ × ℤ`, the submodules `ℤ × {0}` and `{0} × ℤ` are mutual complements and essentially closed
proper nonzero submodules. -/
theorem isComplement_and_isClosed_int_prod_witness :
    let A : Submodule ℤ (ℤ × ℤ) := LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
    let B : Submodule ℤ (ℤ × ℤ) := LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
    A ≠ ⊥ ∧ A ≠ ⊤ ∧ IsComplementSubmodule B A ∧ IsClosedSubmodule A ∧ IsClosedSubmodule B := by
  intro A B
  have hAB_compl : IsCompl A B := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at ha hb
      exact Prod.ext hb.1.symm ha.2.symm
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, y⟩ _
      have h : (x, y) = (x, (0 : ℤ)) + ((0 : ℤ), y) := by simp
      rw [h]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨y, rfl⟩
  have hAne : A ≠ ⊥ := fun h ↦ by
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := h ▸ ⟨1, rfl⟩
    simp at h1
  have hAntop : A ≠ ⊤ := fun h ↦ by
    obtain ⟨_, ha⟩ : ((0 : ℤ), (1 : ℤ)) ∈ A := h ▸ trivial
    simp at ha
  have hBcomp : IsComplementSubmodule B A := by
    refine ⟨hAB_compl.disjoint, fun L hAL hBL ↦ ?_⟩
    have hmod : L = B ⊔ (A ⊓ L) := by
      calc L = (B ⊔ A) ⊓ L := by rw [sup_comm, hAB_compl.codisjoint.eq_top, top_inf_eq]
        _ = B ⊔ (A ⊓ L) := sup_inf_assoc_of_le A hBL
    rw [hmod, hAL.eq_bot, sup_bot_eq]
  exact ⟨hAne, hAntop, hBcomp, isClosedSubmodule_of_isCompl hAB_compl,
    isClosedSubmodule_of_isCompl hAB_compl.symm⟩

/-- Concrete rank witnesses: `u.dim(ℤ) = 1`, `u.dim(ℤ × ℤ) = 2`, and `u.dim(ℕ →₀ ℚ) = ⊤`. -/
theorem goldieUniformRank_concrete_witnesses :
    goldieUniformRank ℤ ℤ = 1 ∧
      goldieUniformRank ℤ (ℤ × ℤ) = 2 ∧
      ¬ HasFiniteUniformDim ℚ (ℕ →₀ ℚ) ∧
      goldieUniformRank ℚ (ℕ →₀ ℚ) = ⊤ := by
  have hZ : goldieUniformRank ℤ ℤ = 1 :=
    (goldieUniformRank_eq_one_iff ℤ ℤ).mpr Int.isUniform
  have hZ2 : goldieUniformRank ℤ (ℤ × ℤ) = 2 := by
    rw [goldieRank_directSum_additive, hZ]; norm_num
  have hinf : ¬ HasFiniteUniformDim ℚ (ℕ →₀ ℚ) := not_hasFiniteGoldieDim_finsupp_nat
  have htop : goldieUniformRank ℚ (ℕ →₀ ℚ) = ⊤ := by
    by_contra hne
    exact hinf (hasFiniteUniformDim_iff_goldieUniformRank_lt_top.mpr (lt_top_iff_ne_top.mpr hne))
  exact ⟨hZ, hZ2, hinf, htop⟩

end Witnesses

end RingTheory.GoldieUniformSingular
