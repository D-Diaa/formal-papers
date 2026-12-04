module

public import PaperLib.Order.Lattice.CongruenceQuotient
public import PaperLib.Order.Lattice.Neutral
public import PaperLib.Order.DistributiveLattice.BirkhoffMedian.PentagonDiamondMedian
public import
  PaperLib.Order.Ideal.GrilletStandardDistIdeal.StandardDistributiveNeutralLatticeIdealCongr

import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Ideal
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Congruence
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.TFAE
import PaperLib.Order.Lattice.IteratedOrdinalSum
import PaperLib.Order.Lattice.ModularHeightTwo
import PaperLib.Order.Lattice.ZeroOneCongruence
import PaperLib.Order.Semilattice.Subfit

/-!
# Grätzer–Schmidt Standard and Neutral Lattice Ideals and Hashimoto's Theorem

This module builds on the canonical lattice-ideal hierarchy
(`Order.DavisBekicPriestley.IsDistributiveLatticeIdeal`,
`Order.DavisBekicPriestley.IsStandardLatticeIdeal`,
`Order.DavisBekicPriestley.IsNeutralLatticeIdeal`, and
`Order.DavisBekicPriestley.standardIdealRel`) in an arbitrary lattice $L$ (without assuming a
bottom element except when identifying ideal congruence classes with bottom-element classes). It
establishes principal-ideal characterizations, meet closure of standard ideals, dual-distributive
ideals and the four-way neutral factorization characterization, the bundled `LatticeCon L`
congruence $\Theta_I$ with its injective kernel embedding, Hashimoto's characterization of
distributive lattices via ideal congruence kernels, and sharp finite separation witnesses on
$N_5$, $M_3$, and $\mathrm{Bool} \times \mathrm{Bool}$. All proofs use only standard Lean axioms.

## Main declarations

1. **Principal-ideal characterizations, dual-distributive ideals, and closure**:
   - `principal_inf`, `isDistributiveLatticeIdeal_iff_principal`,
     `isDistributiveLatticeIdeal_iff_elem`, `isDistributiveLatticeIdeal_principal_iff`,
     `isDistributiveLatticeIdeal_sup`, `IsDualDistributiveIdeal`,
     `isDualDistributiveIdeal_principal_iff`, `IsDualDistributiveIdeal.inf`,
     `isStandardLatticeIdeal_principal_iff`,
     `isStandardLatticeIdeal_iff_isDistributive_and_injectivePair`, `isStandardLatticeIdeal_inf`,
     `isNeutralLatticeIdeal_iff_isNeutral`, and `isNeutralLatticeIdeal_principal_iff`.
2. **Neutral ideals and triple-distributive factorization**:
   - `neutralFactorHom` and `isNeutralLatticeIdeal_tripleDist_embedFactor`.
3. **Bundled Grätzer–Schmidt congruence $\Theta_I$ and injective kernel embedding**:
   - `standardIdealRel_iff_exists`, `IsIdealCongrClass`, `IsCongruenceKernel`, `congrBotIdeal`,
     `standardCongr`, `standardCongr_iff_exists_sup_eq`,
     `isStandardLatticeIdeal_iff_exists_latticeCon_standardIdealRel`,
     `gratzerSchmidt_standardIdeal_uniqueCongrKernel`, and `standardIdealCongrEmbedding`.
4. **Hashimoto's theorem and congruence-lattice distributivity**:
   - `not_isCongruenceKernel_principal_of_isPentagonConfig`,
     `not_isCongruenceKernel_principal_of_isDiamondTuple`, `standardCongrHomOfDistrib`,
     `standardCongrEmbeddingOfDistrib`, `hashimoto_distributive_tfae`,
     `isDistributiveLattice_latticeCon`, and `distributiveLattice_allIdealsStandard_congrLat`.
5. **Sharp separation and non-vacuity witnesses**:
   - Strict separations on `PentagonN5`, `ModularM (Fin 3)`, and `Bool × Bool`.
-/

public section

namespace Order.LoomisGratzerEsakia

section IdealHierarchy

variable {L : Type*} [Lattice L]

/-- The principal ideal of `x ⊓ y` equals the meet of the principal ideals of `x` and `y`. -/
theorem principal_inf (x y : L) :
    Order.Ideal.principal (x ⊓ y) = Order.Ideal.principal x ⊓ Order.Ideal.principal y := by
  apply Order.Ideal.ext; ext z
  simp only [SetLike.mem_coe, Order.Ideal.mem_principal, Order.Ideal.mem_inf, le_inf_iff]

/-- Distributivity of an ideal reduces to `(I ⊔ J) ⊓ (I ⊔ K) ≤ I ⊔ (J ⊓ K)`. -/
theorem isDistributiveLatticeIdeal_iff_le (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ↔
      ∀ J K : Order.Ideal L, (I ⊔ J) ⊓ (I ⊔ K) ≤ I ⊔ (J ⊓ K) := by
  rw [Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff]
  exact ⟨fun h J K ↦ (h J K).ge, fun h J K ↦ le_antisymm
    (le_inf (sup_le_sup_left inf_le_left I) (sup_le_sup_left inf_le_right I)) (h J K)⟩

/-- An ideal `I` is distributive iff `I ⊔ ·` distributes over meets of principal ideals. -/
theorem isDistributiveLatticeIdeal_iff_principal (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ↔
      ∀ x y : L,
        I ⊔ (Order.Ideal.principal x ⊓ Order.Ideal.principal y) =
          (I ⊔ Order.Ideal.principal x) ⊓ (I ⊔ Order.Ideal.principal y) := by
  refine ⟨fun h x y ↦
    (Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff.mp h)
      (Order.Ideal.principal x) (Order.Ideal.principal y), fun h ↦ ?_⟩
  rw [isDistributiveLatticeIdeal_iff_le]
  intro J K z hz
  rw [Order.Ideal.mem_inf] at hz
  obtain ⟨i₁, hi₁, j, hj, hzj⟩ := Order.Ideal.mem_sup.mp hz.1
  obtain ⟨i₂, hi₂, k, hk, hzk⟩ := Order.Ideal.mem_sup.mp hz.2
  have hzjk : z ∈ I ⊔ (Order.Ideal.principal j ⊓ Order.Ideal.principal k) := by
    rw [h j k]
    exact Order.Ideal.mem_inf.mpr
      ⟨Order.Ideal.mem_sup.mpr ⟨i₁, hi₁, j, Order.Ideal.mem_principal_self, hzj⟩,
        Order.Ideal.mem_sup.mpr ⟨i₂, hi₂, k, Order.Ideal.mem_principal_self, hzk⟩⟩
  exact Order.Ideal.mem_of_mem_of_le hzjk <| sup_le_sup_left
    (inf_le_inf (Order.Ideal.principal_le_iff.mpr hj) (Order.Ideal.principal_le_iff.mpr hk)) I

/-- Elementwise characterization of distributive ideals in an arbitrary lattice. -/
theorem isDistributiveLatticeIdeal_iff_elem (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ↔
      ∀ x y z : L, ∀ i₁ ∈ I, ∀ i₂ ∈ I,
        z ≤ i₁ ⊔ x → z ≤ i₂ ⊔ y → ∃ i ∈ I, z ≤ i ⊔ (x ⊓ y) := by
  rw [isDistributiveLatticeIdeal_iff_principal]
  constructor
  · intro h x y z i₁ hi₁ i₂ hi₂ hzx hzy
    have hz : z ∈ I ⊔ (Order.Ideal.principal x ⊓ Order.Ideal.principal y) := by
      rw [h x y]
      exact Order.Ideal.mem_inf.mpr
        ⟨Order.Ideal.mem_sup.mpr ⟨i₁, hi₁, x, Order.Ideal.mem_principal_self, hzx⟩,
          Order.Ideal.mem_sup.mpr ⟨i₂, hi₂, y, Order.Ideal.mem_principal_self, hzy⟩⟩
    rw [← principal_inf, Order.Ideal.mem_sup] at hz
    obtain ⟨i, hi, w, hw, hzw⟩ := hz
    exact ⟨i, hi, hzw.trans (sup_le_sup_left (Order.Ideal.mem_principal.mp hw) i)⟩
  · intro h x y
    refine le_antisymm
      (le_inf (sup_le_sup_left inf_le_left I) (sup_le_sup_left inf_le_right I)) fun z hz ↦ ?_
    rw [Order.Ideal.mem_inf] at hz
    obtain ⟨i₁, hi₁, u, hu, hzu⟩ := Order.Ideal.mem_sup.mp hz.1
    obtain ⟨i₂, hi₂, v, hv, hzv⟩ := Order.Ideal.mem_sup.mp hz.2
    rw [Order.Ideal.mem_principal] at hu hv
    obtain ⟨i, hi, hzi⟩ := h x y z i₁ hi₁ i₂ hi₂
      (hzu.trans (sup_le_sup_left hu i₁)) (hzv.trans (sup_le_sup_left hv i₂))
    rw [← principal_inf, Order.Ideal.mem_sup]
    exact ⟨i, hi, x ⊓ y, Order.Ideal.mem_principal_self, hzi⟩

/-- A principal ideal `Order.Ideal.principal a` is distributive iff `a` is distributive in `L`. -/
theorem isDistributiveLatticeIdeal_principal_iff (a : L) :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal (Order.Ideal.principal a) ↔
      ∀ x y : L, a ⊔ (x ⊓ y) = (a ⊔ x) ⊓ (a ⊔ y) := by
  constructor
  · intro h x y
    have hEq := (Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff.mp h)
      (Order.Ideal.principal x) (Order.Ideal.principal y)
    rw [← principal_inf, PaperLib.Order.Ideal.principal_sup_principal,
      PaperLib.Order.Ideal.principal_sup_principal, PaperLib.Order.Ideal.principal_sup_principal,
      ← principal_inf] at hEq
    exact Order.Ideal.principal_injective hEq
  · intro h
    rw [isDistributiveLatticeIdeal_iff_elem]
    intro x y z i₁ hi₁ i₂ hi₂ hzx hzy
    rw [Order.Ideal.mem_principal] at hi₁ hi₂
    refine ⟨a, Order.Ideal.mem_principal_self, ?_⟩
    rw [h x y]
    exact le_inf (hzx.trans (sup_le_sup_right hi₁ x)) (hzy.trans (sup_le_sup_right hi₂ y))

/-- The join of two distributive ideals is distributive. -/
theorem isDistributiveLatticeIdeal_sup {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I₂) :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal (I₁ ⊔ I₂) := by
  rw [Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff] at h₁ h₂ ⊢
  intro J K
  rw [sup_assoc, h₂ J K, h₁ (I₂ ⊔ J) (I₂ ⊔ K), ← sup_assoc, ← sup_assoc]

/-- An ideal `I` of a lattice `L` is *dual-distributive* if `I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`
for all ideals `J, K : Order.Ideal L`. -/
def IsDualDistributiveIdeal (I : Order.Ideal L) : Prop :=
  ∀ J K : Order.Ideal L, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)

/-- Unapplied definitional equality for `IsDualDistributiveIdeal`. -/
theorem isDualDistributiveIdeal_def :
    (IsDualDistributiveIdeal : Order.Ideal L → Prop) =
      fun I ↦ ∀ J K : Order.Ideal L, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  funext I; rfl

/-- Characterization of `IsDualDistributiveIdeal` by distribution of `I ⊓ ·` over ideal joins. -/
theorem isDualDistributiveIdeal_iff (I : Order.Ideal L) :
    IsDualDistributiveIdeal I ↔ ∀ J K : Order.Ideal L, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := Iff.rfl

/-- Dual-distributivity of an ideal reduces to `I ⊓ (J ⊔ K) ≤ (I ⊓ J) ⊔ (I ⊓ K)`. -/
theorem isDualDistributiveIdeal_iff_le (I : Order.Ideal L) :
    IsDualDistributiveIdeal I ↔ ∀ J K : Order.Ideal L, I ⊓ (J ⊔ K) ≤ (I ⊓ J) ⊔ (I ⊓ K) :=
  ⟨fun h J K ↦ (h J K).le, fun h J K ↦ le_antisymm (h J K)
    (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))⟩

/-- A principal ideal `Order.Ideal.principal a` is dual-distributive iff `a` is dual-distributive
in `L`. -/
theorem isDualDistributiveIdeal_principal_iff (a : L) :
    IsDualDistributiveIdeal (Order.Ideal.principal a) ↔
      ∀ x y : L, a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y) := by
  constructor
  · intro h x y
    have hEq := h (Order.Ideal.principal x) (Order.Ideal.principal y)
    rw [PaperLib.Order.Ideal.principal_sup_principal, ← principal_inf, ← principal_inf,
      ← principal_inf, PaperLib.Order.Ideal.principal_sup_principal] at hEq
    exact Order.Ideal.principal_injective hEq
  · intro h
    rw [isDualDistributiveIdeal_iff_le]
    intro J K x hx
    rw [Order.Ideal.mem_inf, Order.Ideal.mem_principal] at hx
    obtain ⟨j, hj, k, hk, hxjk⟩ := Order.Ideal.mem_sup.mp hx.2
    rw [Order.Ideal.mem_sup]
    refine ⟨a ⊓ j, Order.Ideal.mem_inf.mpr ⟨Order.Ideal.mem_principal.mpr inf_le_left,
      J.lower inf_le_right hj⟩, a ⊓ k, Order.Ideal.mem_inf.mpr
      ⟨Order.Ideal.mem_principal.mpr inf_le_left, K.lower inf_le_right hk⟩, ?_⟩
    rw [← h j k]
    exact le_inf hx.1 hxjk

/-- The meet of two dual-distributive ideals is dual-distributive. -/
theorem IsDualDistributiveIdeal.inf {I₁ I₂ : Order.Ideal L} (h₁ : IsDualDistributiveIdeal I₁)
    (h₂ : IsDualDistributiveIdeal I₂) : IsDualDistributiveIdeal (I₁ ⊓ I₂) := by
  intro J K
  rw [inf_assoc, h₂ J K, h₁ (I₂ ⊓ J) (I₂ ⊓ K), ← inf_assoc, ← inf_assoc]

/-- Every neutral lattice ideal is dual-distributive. -/
theorem isDualDistributiveIdeal_of_isNeutralLatticeIdeal {I : Order.Ideal L}
    (hI : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) : IsDualDistributiveIdeal I :=
  fun J K ↦ hI.inf_sup J K

/-- Standardness of an ideal reduces to `J ⊓ (I ⊔ K) ≤ (J ⊓ I) ⊔ (J ⊓ K)`. -/
private theorem isStandardLatticeIdeal_iff_le (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal I ↔
      ∀ J K : Order.Ideal L, J ⊓ (I ⊔ K) ≤ (J ⊓ I) ⊔ (J ⊓ K) := by
  rw [Order.DavisBekicPriestley.isStandardLatticeIdeal_iff]
  exact ⟨fun h J K ↦ (h J K).le, fun h J K ↦ le_antisymm (h J K)
    (sup_le (inf_le_inf_left J le_sup_left) (inf_le_inf_left J le_sup_right))⟩

/-- Elementwise extraction for a standard ideal without assuming a bottom element. -/
private theorem isStandardLatticeIdeal_elem {I : Order.Ideal L}
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) {x y i : L}
    (hi : i ∈ I) (hxy : x ≤ i ⊔ y) : ∃ a ∈ I, a ≤ x ∧ x = a ⊔ (x ⊓ y) := by
  have h := Order.DavisBekicPriestley.isStandardLatticeIdeal_iff_elementwise.mp hI
    x y i hi (hxy.trans_eq (sup_comm i y))
  rcases h with hle | ⟨a, haI, hEq⟩
  · obtain ⟨i₀, hi₀⟩ := I.nonempty
    exact ⟨i₀ ⊓ x, I.lower inf_le_left hi₀, inf_le_right, by
      rw [inf_eq_left.mpr hle, sup_eq_right.mpr inf_le_right]⟩
  · exact ⟨a, haI, le_sup_right.trans hEq.ge, hEq.trans (sup_comm (x ⊓ y) a)⟩

/-- A principal ideal `Order.Ideal.principal a` is standard iff `a` is standard in `L`. -/
theorem isStandardLatticeIdeal_principal_iff (a : L) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal (Order.Ideal.principal a) ↔
      ∀ x y : L, x ⊓ (a ⊔ y) = (x ⊓ a) ⊔ (x ⊓ y) := by
  constructor
  · intro h x y
    have hEq := (Order.DavisBekicPriestley.isStandardLatticeIdeal_iff.mp h)
      (Order.Ideal.principal x) (Order.Ideal.principal y)
    rw [PaperLib.Order.Ideal.principal_sup_principal, ← principal_inf, ← principal_inf,
      ← principal_inf, PaperLib.Order.Ideal.principal_sup_principal] at hEq
    exact Order.Ideal.principal_injective hEq
  · intro h
    rw [Order.DavisBekicPriestley.isStandardLatticeIdeal_iff_elementwise]
    intro x y i hi hxy
    have hxay : x ≤ a ⊔ y :=
      hxy.trans ((sup_comm y i).le.trans (sup_le_sup_right (Order.Ideal.mem_principal.mp hi) y))
    refine Or.inr ⟨x ⊓ a, Order.Ideal.mem_principal.mpr inf_le_right, ?_⟩
    exact ((inf_eq_left.mpr hxay).symm.trans (h x y)).trans (sup_comm (x ⊓ a) (x ⊓ y))

/-- Grätzer–Schmidt characterization: `I` is standard iff `I` is distributive and
`J ↦ (I ⊓ J, I ⊔ J)` is injective. -/
theorem isStandardLatticeIdeal_iff_isDistributive_and_injectivePair (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal I ↔
      Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ∧
        Function.Injective (fun J : Order.Ideal L ↦ (I ⊓ J, I ⊔ J)) := by
  refine ⟨fun hI ↦ ⟨hI.isDistributive,
    fun _ _ hJK ↦ hI.cancel (congrArg Prod.fst hJK) (congrArg Prod.snd hJK)⟩, ?_⟩
  rintro ⟨hD, hInj⟩
  rw [Order.DavisBekicPriestley.isStandardLatticeIdeal_iff]
  rw [Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff] at hD
  intro J K
  apply hInj
  apply Prod.ext
  · dsimp only
    have h1 : I ⊓ (J ⊓ (I ⊔ K)) = I ⊓ J := by
      have hi : I ⊓ (I ⊔ K) = I := inf_eq_left.mpr le_sup_left
      calc I ⊓ (J ⊓ (I ⊔ K)) = (I ⊓ (I ⊔ K)) ⊓ J := by ac_rfl
        _ = I ⊓ J := by rw [hi]
    have h2 : I ⊓ ((J ⊓ I) ⊔ (J ⊓ K)) = I ⊓ J :=
      le_antisymm (le_inf inf_le_left (inf_le_right.trans (sup_le inf_le_left inf_le_left)))
        (le_inf inf_le_left (le_sup_of_le_left (by rw [inf_comm])))
    exact h1.trans h2.symm
  · dsimp only
    have hji : I ⊔ (J ⊓ I) = I := sup_eq_left.mpr inf_le_right
    rw [hD J (I ⊔ K), ← sup_assoc, sup_idem, ← sup_assoc, hji, hD J K]

/-- Helper identity for meets of two standard ideals: `(I₁ ⊓ I₂) ⊔ K = (I₁ ⊔ K) ⊓ (I₂ ⊔ K)`. -/
private theorem standard_inf_sup_eq {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) (K : Order.Ideal L) :
    (I₁ ⊓ I₂) ⊔ K = (I₁ ⊔ K) ⊓ (I₂ ⊔ K) := by
  rw [Order.DavisBekicPriestley.isStandardLatticeIdeal_iff] at h₁ h₂
  have hk1 : (I₂ ⊓ K) ⊔ K = K := sup_eq_right.mpr inf_le_right
  have hk2 : (I₁ ⊔ K) ⊓ K = K := inf_eq_right.mpr le_sup_right
  calc
    (I₁ ⊓ I₂) ⊔ K = (I₁ ⊓ I₂) ⊔ ((I₂ ⊓ K) ⊔ K) := by rw [hk1]
    _ = ((I₂ ⊓ I₁) ⊔ (I₂ ⊓ K)) ⊔ K := by rw [sup_assoc, inf_comm I₁ I₂]
    _ = ((I₁ ⊔ K) ⊓ I₂) ⊔ ((I₁ ⊔ K) ⊓ K) := by rw [← h₁ I₂ K, inf_comm I₂ (I₁ ⊔ K), hk2]
    _ = (I₁ ⊔ K) ⊓ (I₂ ⊔ K) := (h₂ (I₁ ⊔ K) K).symm

/-- The meet of two standard ideals is standard. -/
theorem isStandardLatticeIdeal_inf {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal (I₁ ⊓ I₂) := by
  have h₁' := Order.DavisBekicPriestley.isStandardLatticeIdeal_iff.mp h₁
  have h₂' := Order.DavisBekicPriestley.isStandardLatticeIdeal_iff.mp h₂
  rw [isStandardLatticeIdeal_iff_le]
  intro J K
  let M : Order.Ideal L := J ⊓ (I₁ ⊔ K)
  have hMI₂ : M ⊓ I₂ ≤ (J ⊓ (I₁ ⊓ I₂)) ⊔ (J ⊓ K) := by
    calc
      M ⊓ I₂ = (I₂ ⊓ J) ⊓ (I₁ ⊔ K) := by dsimp only [M]; ac_rfl
      _ = ((I₂ ⊓ J) ⊓ I₁) ⊔ ((I₂ ⊓ J) ⊓ K) := h₁' (I₂ ⊓ J) K
      _ = (J ⊓ (I₁ ⊓ I₂)) ⊔ (I₂ ⊓ (J ⊓ K)) := by congr 1 <;> ac_rfl
      _ ≤ (J ⊓ (I₁ ⊓ I₂)) ⊔ (J ⊓ K) := sup_le_sup_left inf_le_right _
  calc
    J ⊓ ((I₁ ⊓ I₂) ⊔ K) = M ⊓ (I₂ ⊔ K) := by
      rw [standard_inf_sup_eq h₁ h₂ K, ← inf_assoc]
    _ = (M ⊓ I₂) ⊔ (M ⊓ K) := h₂' M K
    _ ≤ (J ⊓ (I₁ ⊓ I₂)) ⊔ (J ⊓ K) :=
      sup_le hMI₂ ((inf_le_inf_right K inf_le_left).trans le_sup_right)

/-- `Order.DavisBekicPriestley.IsNeutralLatticeIdeal I` is equivalent to `Order.IsNeutral I` in
`Order.Ideal L`. -/
theorem isNeutralLatticeIdeal_iff_isNeutral (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal I ↔ Order.IsNeutral I := by
  rw [Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff, Order.isNeutral_iff_gratzer]
  constructor <;> intro h J K
  · calc (I ⊓ J) ⊔ (I ⊓ K) ⊔ (J ⊓ K) = (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) := by ac_rfl
      _ = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) := h J K
      _ = (I ⊔ J) ⊓ (I ⊔ K) ⊓ (J ⊔ K) := by ac_rfl
  · calc (I ⊓ J) ⊔ (J ⊓ K) ⊔ (K ⊓ I) = (I ⊓ J) ⊔ (I ⊓ K) ⊔ (J ⊓ K) := by ac_rfl
      _ = (I ⊔ J) ⊓ (I ⊔ K) ⊓ (J ⊔ K) := h J K
      _ = (I ⊔ J) ⊓ (J ⊔ K) ⊓ (K ⊔ I) := by ac_rfl

/-- A principal ideal `Order.Ideal.principal a` is neutral in `Order.Ideal L` iff `a` is neutral
in `L`. -/
theorem isNeutralLatticeIdeal_principal_iff (a : L) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal (Order.Ideal.principal a) ↔
      Order.IsNeutral a := by
  constructor
  · intro hN
    rw [Order.isNeutral_iff_distrib_and_injective]
    refine ⟨(isDualDistributiveIdeal_principal_iff a).mp
        (isDualDistributiveIdeal_of_isNeutralLatticeIdeal hN),
      (isDistributiveLatticeIdeal_principal_iff a).mp hN.isStandard.isDistributive,
      fun x y hxy ↦ ?_⟩
    have hinf : a ⊓ x = a ⊓ y := congrArg Prod.fst hxy
    have hsup : a ⊔ x = a ⊔ y := congrArg Prod.snd hxy
    apply Order.Ideal.principal_injective
    apply hN.injective_pair
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [← principal_inf, ← principal_inf, hinf]
    · dsimp only
      rw [PaperLib.Order.Ideal.principal_sup_principal,
        PaperLib.Order.Ideal.principal_sup_principal, hsup]
  · intro ha
    rw [Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff_distrib_and_injective]
    have hS : Order.DavisBekicPriestley.IsStandardLatticeIdeal (Order.Ideal.principal a) :=
      (isStandardLatticeIdeal_principal_iff a).mpr (fun x y ↦ Order.IsNeutral.distrib_inf ha x y)
    have hDD : IsDualDistributiveIdeal (Order.Ideal.principal a) :=
      (isDualDistributiveIdeal_principal_iff a).mpr (fun x y ↦ Order.IsNeutral.inf_sup ha x y)
    exact ⟨hDD,
      Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff.mp hS.isDistributive,
      fun _ _ hJK ↦ hS.cancel (congrArg Prod.fst hJK) (congrArg Prod.snd hJK)⟩

end IdealHierarchy

section NeutralFactorization

variable {L : Type*} [Lattice L]

/-- For a neutral ideal `I`, the canonical injective lattice homomorphism
`Order.Ideal L → Set.Iic I × Set.Ici I` sending `J` to `(I ⊓ J, I ⊔ J)`. -/
def neutralFactorHom (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) :
    LatticeHom (Order.Ideal L) (Set.Iic I × Set.Ici I) where
  toFun J := (⟨I ⊓ J, Set.mem_Iic.mpr inf_le_left⟩, ⟨I ⊔ J, Set.mem_Ici.mpr le_sup_left⟩)
  map_sup' J K := Prod.ext (Subtype.ext (hI.inf_sup J K)) <| Subtype.ext <| by
    change I ⊔ (J ⊔ K) = (I ⊔ J) ⊔ (I ⊔ K)
    calc I ⊔ (J ⊔ K) = (I ⊔ I) ⊔ (J ⊔ K) := by rw [sup_idem]
      _ = (I ⊔ J) ⊔ (I ⊔ K) := by ac_rfl
  map_inf' J K := Prod.ext
    (Subtype.ext <| by
      change I ⊓ (J ⊓ K) = (I ⊓ J) ⊓ (I ⊓ K)
      calc I ⊓ (J ⊓ K) = (I ⊓ I) ⊓ (J ⊓ K) := by rw [inf_idem]
        _ = (I ⊓ J) ⊓ (I ⊓ K) := by ac_rfl)
    (Subtype.ext (hI.sup_inf J K))

/-- Unapplied definitional equality for `neutralFactorHom`. -/
theorem neutralFactorHom_def (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) :
    (neutralFactorHom I hI : Order.Ideal L → Set.Iic I × Set.Ici I) =
      fun J ↦ (⟨I ⊓ J, Set.mem_Iic.mpr inf_le_left⟩, ⟨I ⊔ J, Set.mem_Ici.mpr le_sup_left⟩) := by
  funext J; rfl

/-- Evaluation formula for `neutralFactorHom`. -/
@[simp, grind =]
theorem neutralFactorHom_apply (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) (J : Order.Ideal L) :
    neutralFactorHom I hI J =
      (⟨I ⊓ J, Set.mem_Iic.mpr inf_le_left⟩, ⟨I ⊔ J, Set.mem_Ici.mpr le_sup_left⟩) := by
  exact congrFun (neutralFactorHom_def I hI) J

/-- `neutralFactorHom` is injective. -/
theorem neutralFactorHom_injective (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) :
    Function.Injective (neutralFactorHom I hI) := by
  intro J K hJK
  apply hI.injective_pair
  have h1 := congrArg (fun p ↦ p.1.1) hJK
  have h2 := congrArg (fun p ↦ p.2.1) hJK
  simp only [neutralFactorHom_apply] at h1 h2
  exact Prod.ext h1 h2

/-- Four-way characterization of neutral ideals in an arbitrary lattice `L`:
1. `I` is a neutral ideal (`Order.DavisBekicPriestley.IsNeutralLatticeIdeal I`);
2. Grätzer's symmetric triple-distributivity identity holds for all ideals `J, K`;
3. `I` is both standard and dual-distributive;
4. `J ↦ (⟨I ⊓ J, _⟩, ⟨I ⊔ J, _⟩)` is an injective lattice homomorphism
   `Order.Ideal L → Set.Iic I × Set.Ici I`. -/
theorem isNeutralLatticeIdeal_tripleDist_embedFactor (I : Order.Ideal L) :
    List.TFAE
      [ Order.DavisBekicPriestley.IsNeutralLatticeIdeal I,
        ∀ J K : Order.Ideal L,
          (I ⊓ J) ⊔ (I ⊓ K) ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) ⊓ (J ⊔ K),
        Order.DavisBekicPriestley.IsStandardLatticeIdeal I ∧ IsDualDistributiveIdeal I,
        ∃ f : LatticeHom (Order.Ideal L) (Set.Iic I × Set.Ici I),
          (∀ J : Order.Ideal L,
            f J = (⟨I ⊓ J, Set.mem_Iic.mpr inf_le_left⟩,
              ⟨I ⊔ J, Set.mem_Ici.mpr le_sup_left⟩)) ∧
            Function.Injective f ] := by
  tfae_have 1 ↔ 2 :=
    (isNeutralLatticeIdeal_iff_isNeutral I).trans Order.isNeutral_iff_gratzer
  tfae_have 1 → 3 := fun hI ↦
    ⟨hI.isStandard, isDualDistributiveIdeal_of_isNeutralLatticeIdeal hI⟩
  tfae_have 3 → 1 := by
    rintro ⟨hS, hDD⟩
    rw [Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff_distrib_and_injective]
    exact ⟨hDD,
      Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff.mp hS.isDistributive,
      fun _ _ hJK ↦ hS.cancel (congrArg Prod.fst hJK) (congrArg Prod.snd hJK)⟩
  tfae_have 1 → 4 := fun hI ↦
    ⟨neutralFactorHom I hI, fun J ↦ neutralFactorHom_apply I hI J,
      neutralFactorHom_injective I hI⟩
  tfae_have 4 → 1 := by
    rintro ⟨f, hf, hfInj⟩
    rw [Order.DavisBekicPriestley.isNeutralLatticeIdeal_iff_distrib_and_injective]
    refine ⟨fun J K ↦ ?_, fun J K ↦ ?_, fun J K hJK ↦ ?_⟩
    · have h := congrArg (fun p : Set.Iic I × Set.Ici I ↦ p.1.1) (map_sup f J K)
      rw [hf, hf, hf] at h
      exact h
    · have h := congrArg (fun p : Set.Iic I × Set.Ici I ↦ p.2.1) (map_inf f J K)
      rw [hf, hf, hf] at h
      exact h
    · apply hfInj
      rw [hf J, hf K]
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hJK)) (Subtype.ext (congrArg Prod.snd hJK))
  tfae_finish

/-- An ideal is neutral iff it is both standard and dual-distributive. -/
theorem isNeutralLatticeIdeal_iff_isStandard_and_isDualDistributive (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal I ↔
      Order.DavisBekicPriestley.IsStandardLatticeIdeal I ∧ IsDualDistributiveIdeal I :=
  (isNeutralLatticeIdeal_tripleDist_embedFactor I).out 1 3

/-- An ideal is neutral iff the pairing map into `Set.Iic I × Set.Ici I` is an injective lattice
homomorphism. -/
theorem isNeutralLatticeIdeal_iff_exists_factorHom (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal I ↔
      ∃ f : LatticeHom (Order.Ideal L) (Set.Iic I × Set.Ici I),
        (∀ J : Order.Ideal L,
          f J = (⟨I ⊓ J, Set.mem_Iic.mpr inf_le_left⟩,
            ⟨I ⊔ J, Set.mem_Ici.mpr le_sup_left⟩)) ∧
          Function.Injective f :=
  (isNeutralLatticeIdeal_tripleDist_embedFactor I).out 1 4

end NeutralFactorization

section StandardCongruence

variable {L : Type*} [Lattice L]

/-- On any lattice `L` (without assuming a bottom element), `standardIdealRel I x y` holds iff
`x ⊔ y = (x ⊓ y) ⊔ i` for some `i ∈ I`. -/
theorem standardIdealRel_iff_exists (I : Order.Ideal L) (x y : L) :
    Order.DavisBekicPriestley.standardIdealRel I x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i := by
  rw [Order.DavisBekicPriestley.standardIdealRel_iff]
  refine ⟨?_, Or.inr⟩
  rintro (rfl | h)
  · obtain ⟨i₀, hi₀⟩ := I.nonempty
    exact ⟨i₀ ⊓ x, I.lower inf_le_left hi₀, by
      rw [sup_idem, inf_idem, sup_eq_left.mpr inf_le_right]⟩
  · exact h

/-- An ideal `I` is an *ideal congruence class* (congruence kernel class) of a lattice congruence
`θ` if `I` is a single equivalence class of `θ`. -/
def IsIdealCongrClass (I : Order.Ideal L) (θ : LatticeCon L) : Prop :=
  (∀ x ∈ I, ∀ y ∈ I, θ x y) ∧ (∀ x ∈ I, ∀ y : L, θ x y → y ∈ I)

/-- Unapplied definitional equality for `IsIdealCongrClass`. -/
theorem isIdealCongrClass_def :
    (IsIdealCongrClass : Order.Ideal L → LatticeCon L → Prop) =
      fun I θ ↦ (∀ x ∈ I, ∀ y ∈ I, θ x y) ∧ (∀ x ∈ I, ∀ y : L, θ x y → y ∈ I) := by
  funext I θ; rfl

/-- Characterization of `IsIdealCongrClass I θ`. -/
theorem isIdealCongrClass_iff (I : Order.Ideal L) (θ : LatticeCon L) :
    IsIdealCongrClass I θ ↔
      (∀ x ∈ I, ∀ y ∈ I, θ x y) ∧ (∀ x ∈ I, ∀ y : L, θ x y → y ∈ I) := Iff.rfl

/-- A lattice congruence on any lattice `L` has at most one congruence class that is an ideal. -/
theorem IsIdealCongrClass.unique {I J : Order.Ideal L} {θ : LatticeCon L}
    (hI : IsIdealCongrClass I θ) (hJ : IsIdealCongrClass J θ) : I = J := by
  obtain ⟨a, ha⟩ := I.nonempty
  obtain ⟨b, hb⟩ := J.nonempty
  have hcI : a ⊓ b ∈ I := I.lower inf_le_left ha
  have hcJ : a ⊓ b ∈ J := J.lower inf_le_right hb
  apply Order.Ideal.ext; ext x
  exact ⟨fun hx ↦ hJ.2 (a ⊓ b) hcJ x (hI.1 (a ⊓ b) hcI x hx),
    fun hx ↦ hI.2 (a ⊓ b) hcI x (hJ.1 (a ⊓ b) hcJ x hx)⟩

/-- An ideal `I` of a lattice `L` is a *congruence kernel* if it occurs as an ideal congruence
class of some lattice congruence on `L`. -/
def IsCongruenceKernel (I : Order.Ideal L) : Prop :=
  ∃ θ : LatticeCon L, IsIdealCongrClass I θ

/-- Unapplied definitional equality for `IsCongruenceKernel`. -/
theorem isCongruenceKernel_def :
    (IsCongruenceKernel : Order.Ideal L → Prop) =
      fun I ↦ ∃ θ : LatticeCon L, IsIdealCongrClass I θ := by
  funext I; rfl

/-- Characterization of `IsCongruenceKernel I`. -/
theorem isCongruenceKernel_iff (I : Order.Ideal L) :
    IsCongruenceKernel I ↔ ∃ θ : LatticeCon L, IsIdealCongrClass I θ := Iff.rfl

/-- For any lattice with bottom element `⊥`, the `⊥`-congruence class `{x | θ x ⊥}` of a lattice
congruence `θ` is an `Order.Ideal L`. -/
def congrBotIdeal [OrderBot L] (θ : LatticeCon L) : Order.Ideal L where
  carrier := {x : L | θ x ⊥}
  lower' {x y} hxy (hx : θ x ⊥) := by
    have h1 := θ.inf (θ.refl y) hx
    rwa [inf_eq_left.mpr hxy, inf_bot_eq] at h1
  nonempty' := ⟨⊥, θ.refl ⊥⟩
  directed' x hx y hy := ⟨x ⊔ y, by simpa using θ.sup hx hy, le_sup_left, le_sup_right⟩

/-- Carrier set of `congrBotIdeal θ`. -/
theorem congrBotIdeal_def [OrderBot L] (θ : LatticeCon L) :
    (congrBotIdeal θ : Set L) = {x : L | θ x ⊥} := by
  ext x; rfl

/-- Membership characterization for `congrBotIdeal θ`. -/
@[simp, grind =]
theorem mem_congrBotIdeal_iff [OrderBot L] (θ : LatticeCon L) (x : L) :
    x ∈ congrBotIdeal θ ↔ θ x ⊥ := Iff.rfl

/-- In any lattice with bottom element, `I` is an ideal congruence class of `θ` iff
`congrBotIdeal θ = I`. -/
theorem isIdealCongrClass_iff_congrBotIdeal_eq [OrderBot L] (I : Order.Ideal L)
    (θ : LatticeCon L) : IsIdealCongrClass I θ ↔ congrBotIdeal θ = I := by
  constructor
  · intro h
    apply Order.Ideal.ext; ext x
    rw [SetLike.mem_coe, mem_congrBotIdeal_iff]
    exact ⟨fun hx ↦ h.2 ⊥ I.bot_mem x (θ.symm hx), fun hx ↦ h.1 x hx ⊥ I.bot_mem⟩
  · rintro rfl
    exact ⟨fun _ hx _ hy ↦ θ.trans hx (θ.symm hy), fun _ hx _ hxy ↦ θ.trans (θ.symm hxy) hx⟩

/-- On a bounded distributive lattice, `congrBotIdeal θ` agrees with `LatticeCon.botIdeal θ`. -/
theorem congrBotIdeal_eq_botIdeal {D : Type*} [DistribLattice D] [BoundedOrder D]
    (θ : LatticeCon D) : congrBotIdeal θ = LatticeCon.botIdeal θ := by
  apply Order.Ideal.ext; ext x
  simp only [SetLike.mem_coe, mem_congrBotIdeal_iff, LatticeCon.mem_botIdeal_iff]

/-- On a bounded distributive lattice, `IsIdealCongrClass I θ` holds iff
`LatticeCon.botIdeal θ = I`. -/
theorem isIdealCongrClass_iff_botIdeal_eq {D : Type*} [DistribLattice D] [BoundedOrder D]
    (I : Order.Ideal D) (θ : LatticeCon D) :
    IsIdealCongrClass I θ ↔ LatticeCon.botIdeal θ = I := by
  rw [isIdealCongrClass_iff_congrBotIdeal_eq, congrBotIdeal_eq_botIdeal]

/-- The bundled Grätzer–Schmidt lattice congruence `Θ_I` associated to a standard ideal `I`,
built directly from `Order.DavisBekicPriestley.grätzerSchmidt_standardIdeal_congrKernel`. -/
def standardCongr (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) : LatticeCon L :=
  let hC := Order.DavisBekicPriestley.isLatticeCongr_iff.mp
    ((Order.DavisBekicPriestley.grätzerSchmidt_standardIdeal_congrKernel I).mp hI)
  { r := Order.DavisBekicPriestley.standardIdealRel I
    iseqv := hC.1
    sup := fun h₁ h₂ ↦ hC.2.1 _ _ _ _ h₁ h₂
    inf := fun h₁ h₂ ↦ hC.2.2 _ _ _ _ h₁ h₂ }

/-- Underlying relation of `standardCongr I hI`. -/
theorem standardCongr_def (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    (standardCongr I hI : L → L → Prop) = Order.DavisBekicPriestley.standardIdealRel I := by
  funext x y; rfl

/-- Evaluation formula for `standardCongr I hI`. -/
@[simp, grind =]
theorem standardCongr_apply (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) (x y : L) :
    standardCongr I hI x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i := by
  rw [standardCongr_def, standardIdealRel_iff_exists]

/-- Equivalent join-equality characterization of `standardCongr I hI` for any standard ideal `I`:
`standardCongr I hI x y ↔ ∃ i ∈ I, x ⊔ i = y ⊔ i`. -/
theorem standardCongr_iff_exists_sup_eq (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) (x y : L) :
    standardCongr I hI x y ↔ ∃ i ∈ I, x ⊔ i = y ⊔ i := by
  rw [standardCongr_apply]
  constructor
  · rintro ⟨i, hi, hEq⟩
    refine ⟨i, hi, ?_⟩
    have hx : x ⊔ i = (x ⊓ y) ⊔ i := le_antisymm
      ((sup_le_sup_right le_sup_left i).trans (by rw [hEq, sup_assoc, sup_idem]))
      (sup_le_sup_right inf_le_left i)
    have hy : y ⊔ i = (x ⊓ y) ⊔ i := le_antisymm
      ((sup_le_sup_right le_sup_right i).trans (by rw [hEq, sup_assoc, sup_idem]))
      (sup_le_sup_right inf_le_right i)
    exact hx.trans hy.symm
  · rintro ⟨i, hi, hEq⟩
    obtain ⟨a, haI, _, hxEq⟩ := isStandardLatticeIdeal_elem hI hi
      (le_sup_left.trans (hEq.trans (sup_comm y i)).le)
    obtain ⟨b, hbI, _, hyEq⟩ := isStandardLatticeIdeal_elem hI hi
      (le_sup_left.trans (hEq.symm.trans (sup_comm x i)).le)
    rw [inf_comm y x] at hyEq
    refine ⟨a ⊔ b, I.sup_mem haI hbI, ?_⟩
    calc
      x ⊔ y = (a ⊔ (x ⊓ y)) ⊔ (b ⊔ (x ⊓ y)) := by rw [← hxEq, ← hyEq]
      _ = ((x ⊓ y) ⊔ (x ⊓ y)) ⊔ (a ⊔ b) := by ac_rfl
      _ = (x ⊓ y) ⊔ (a ⊔ b) := by rw [sup_idem]

/-- Grätzer–Schmidt theorem in bundled `LatticeCon L` form: an ideal `I` is standard iff
`Order.DavisBekicPriestley.standardIdealRel I` is the underlying relation of a `LatticeCon L`. -/
theorem isStandardLatticeIdeal_iff_exists_latticeCon_standardIdealRel (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal I ↔
      ∃ θ : LatticeCon L, ∀ x y : L, θ x y ↔ Order.DavisBekicPriestley.standardIdealRel I x y := by
  refine ⟨fun hI ↦ ⟨standardCongr I hI, fun x y ↦ by rw [standardCongr_def]⟩, ?_⟩
  rintro ⟨θ, hθ⟩
  rw [Order.DavisBekicPriestley.grätzerSchmidt_standardIdeal_congrKernel,
    Order.DavisBekicPriestley.isLatticeCongr_iff]
  refine ⟨⟨fun x ↦ (hθ x x).mp (θ.refl x),
    fun {x y} h ↦ (hθ y x).mp (θ.symm ((hθ x y).mpr h)),
    fun {x y z} h₁ h₂ ↦ (hθ x z).mp (θ.trans ((hθ x y).mpr h₁) ((hθ y z).mpr h₂))⟩,
    fun a b c d hab hcd ↦ (hθ _ _).mp (θ.sup ((hθ a b).mpr hab) ((hθ c d).mpr hcd)),
    fun a b c d hab hcd ↦ (hθ _ _).mp (θ.inf ((hθ a b).mpr hab) ((hθ c d).mpr hcd))⟩

/-- For any standard ideal `I`, `I` is an ideal congruence class of `standardCongr I hI`. -/
theorem standardCongr_isIdealCongrClass (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    IsIdealCongrClass I (standardCongr I hI) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hxy ↦ ?_⟩
  · have hcls := Order.DavisBekicPriestley.standardIdealRel_class_eq I hy
    have hmem : x ∈ {z : L | Order.DavisBekicPriestley.standardIdealRel I z y} := by
      rw [hcls]; exact hx
    exact (standardCongr_def I hI).symm ▸ hmem
  · have hcls := Order.DavisBekicPriestley.standardIdealRel_class_eq I hx
    have hrel : Order.DavisBekicPriestley.standardIdealRel I y x := by
      rw [← standardCongr_def I hI]
      exact (standardCongr I hI).symm hxy
    have hmem : y ∈ (I : Set L) := hcls ▸ hrel
    exact hmem

/-- Every standard ideal is a congruence kernel. -/
theorem isCongruenceKernel_of_isStandardLatticeIdeal {I : Order.Ideal L}
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) : IsCongruenceKernel I :=
  ⟨standardCongr I hI, standardCongr_isIdealCongrClass I hI⟩

/-- `I` is the unique ideal congruence class of `standardCongr I hI`. -/
theorem standardCongr_unique_idealCongrClass (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I)
    {J : Order.Ideal L} (hJ : IsIdealCongrClass J (standardCongr I hI)) : J = I :=
  hJ.unique (standardCongr_isIdealCongrClass I hI)

/-- In the quotient `L / standardCongr I hI`, the class of any `i₀ ∈ I` is the least element. -/
theorem standardCongr_mkQuotient_le (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I)
    {i₀ : L} (hi₀ : i₀ ∈ I) (x : L) :
    (standardCongr I hI).mkQuotient i₀ ≤ (standardCongr I hI).mkQuotient x := by
  rw [LatticeCon.mkQuotient_le_iff, standardCongr_apply]
  exact ⟨i₀, hi₀, by rw [sup_eq_left.mpr le_sup_right, inf_eq_right.mpr le_sup_right, sup_comm]⟩

/-- In `L / standardCongr I hI`, `x ∈ I` iff its quotient class equals that of any `i₀ ∈ I`. -/
theorem mem_iff_standardCongr_mkQuotient_eq (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I)
    {i₀ : L} (hi₀ : i₀ ∈ I) (x : L) :
    x ∈ I ↔ (standardCongr I hI).mkQuotient x = (standardCongr I hI).mkQuotient i₀ := by
  rw [LatticeCon.mkQuotient_eq_iff]
  exact ⟨fun hx ↦ (standardCongr_isIdealCongrClass I hI).1 x hx i₀ hi₀,
    fun hrel ↦ (standardCongr_isIdealCongrClass I hI).2 i₀ hi₀ x ((standardCongr I hI).symm hrel)⟩

/-- `standardCongr I hI` is the least lattice congruence on `L` collapsing `I`. -/
theorem standardCongr_le_of_collapse (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I)
    {θ : LatticeCon L} (hθ : ∀ x ∈ I, ∀ y ∈ I, θ x y) : standardCongr I hI ≤ θ := by
  have hθC : Order.DavisBekicPriestley.IsLatticeCongr (fun x y : L ↦ θ x y) :=
    Order.DavisBekicPriestley.isLatticeCongr_iff.mpr
      ⟨θ.iseqv, fun _ _ _ _ h₁ h₂ ↦ θ.sup h₁ h₂, fun _ _ _ _ h₁ h₂ ↦ θ.inf h₁ h₂⟩
  intro x y hxy
  exact Order.DavisBekicPriestley.standardIdealRel_le_of_isLatticeCongr I hθC hθ
    ((standardCongr_def I hI) ▸ hxy)

/-- On a lattice with bottom element, `standardCongr ⊥ _ = ⊥`. -/
theorem standardCongr_bot [OrderBot L] :
    standardCongr (⊥ : Order.Ideal L) Order.DavisBekicPriestley.isStandardLatticeIdeal_bot = ⊥ := by
  apply LatticeCon.ext; intro x y
  rw [standardCongr_apply, LatticeCon.bot_apply]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hi' : i = ⊥ :=
      le_bot_iff.mp (Order.Ideal.mem_principal.mp (by rwa [Order.Ideal.principal_bot]))
    rw [hi', sup_bot_eq] at hEq
    exact le_antisymm (le_sup_left.trans (hEq.le.trans inf_le_right))
      (le_sup_right.trans (hEq.le.trans inf_le_left))
  · rintro rfl
    exact ⟨⊥, Order.Ideal.bot_mem _, by rw [sup_idem, inf_idem, sup_bot_eq]⟩

/-- On a nonempty lattice, `standardCongr ⊤ _ = ⊤`. -/
theorem standardCongr_top [Nonempty L] :
    standardCongr (⊤ : Order.Ideal L) Order.DavisBekicPriestley.isStandardLatticeIdeal_top = ⊤ := by
  apply LatticeCon.ext; intro x y
  rw [standardCongr_apply, LatticeCon.top_apply]
  exact iff_of_true ⟨x ⊔ y, trivial, (sup_eq_right.mpr inf_le_sup).symm⟩ trivial

/-- On a distributive lattice `D`, `standardCongr (Order.Ideal.principal a) _` coincides with
`LatticeCon.supPrincipalCon a`. -/
theorem standardCongr_principal_eq_supPrincipalCon {D : Type*} [DistribLattice D] (a : D)
    (ha : Order.DavisBekicPriestley.IsStandardLatticeIdeal (Order.Ideal.principal a)) :
    standardCongr (Order.Ideal.principal a) ha = LatticeCon.supPrincipalCon a := by
  apply LatticeCon.ext; intro x y
  rw [standardCongr_iff_exists_sup_eq, LatticeCon.supPrincipalCon_apply]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ ?_, fun hEq ↦ ⟨a, Order.Ideal.mem_principal_self, hEq⟩⟩
  have hia : i ⊔ a = a := sup_eq_right.mpr (Order.Ideal.mem_principal.mp hi)
  calc x ⊔ a = x ⊔ (i ⊔ a) := by rw [hia]
    _ = (x ⊔ i) ⊔ a := (sup_assoc x i a).symm
    _ = (y ⊔ i) ⊔ a := by rw [hEq]
    _ = y ⊔ (i ⊔ a) := sup_assoc y i a
    _ = y ⊔ a := by rw [hia]

/-- Order-embedding property of `I ↦ standardCongr I hI` on standard ideals. -/
theorem standardCongr_le_iff {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) :
    standardCongr I₁ h₁ ≤ standardCongr I₂ h₂ ↔ I₁ ≤ I₂ := by
  constructor
  · intro hle x hx
    obtain ⟨a₁, ha₁⟩ := I₁.nonempty
    obtain ⟨a₂, ha₂⟩ := I₂.nonempty
    exact (standardCongr_isIdealCongrClass I₂ h₂).2 _ (I₂.lower inf_le_right ha₂) x
      (hle ((standardCongr_isIdealCongrClass I₁ h₁).1 _ (I₁.lower inf_le_left ha₁) x hx))
  · intro hle x y hxy
    obtain ⟨i, hi, hEq⟩ := (standardCongr_apply I₁ h₁ x y).mp hxy
    exact (standardCongr_apply I₂ h₂ x y).mpr ⟨i, hle hi, hEq⟩

/-- Injectivity of `I ↦ standardCongr I hI` on standard ideals. -/
theorem standardCongr_eq_iff {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) :
    standardCongr I₁ h₁ = standardCongr I₂ h₂ ↔ I₁ = I₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, standardCongr_le_iff, standardCongr_le_iff]

/-- `I ↦ standardCongr I hI` preserves binary meets of standard ideals. -/
theorem standardCongr_inf {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) :
    standardCongr (I₁ ⊓ I₂) (isStandardLatticeIdeal_inf h₁ h₂) =
      standardCongr I₁ h₁ ⊓ standardCongr I₂ h₂ := by
  refine le_antisymm
    (le_inf ((standardCongr_le_iff (isStandardLatticeIdeal_inf h₁ h₂) h₁).mpr inf_le_left)
      ((standardCongr_le_iff (isStandardLatticeIdeal_inf h₁ h₂) h₂).mpr inf_le_right))
    fun x y hxy ↦ ?_
  rw [LatticeCon.inf_rel, standardCongr_apply, standardCongr_apply] at hxy
  obtain ⟨⟨i₁, hi₁, hEq₁⟩, ⟨i₂, hi₂, hEq₂⟩⟩ := hxy
  have hi₁le : i₁ ≤ i₂ ⊔ (x ⊓ y) :=
    le_sup_right.trans (hEq₁.symm.trans (hEq₂.trans (sup_comm _ _))).le
  obtain ⟨a, haI₂, hai₁, hi₁Eq⟩ := isStandardLatticeIdeal_elem h₂ hi₂ hi₁le
  rw [standardCongr_apply]
  refine ⟨a, Order.Ideal.mem_inf.mpr ⟨I₁.lower hai₁ hi₁, haI₂⟩, le_antisymm ?_
    (sup_le inf_le_sup (hai₁.trans (le_sup_right.trans hEq₁.ge)))⟩
  calc
    x ⊔ y = (x ⊓ y) ⊔ i₁ := hEq₁
    _ = (x ⊓ y) ⊔ (a ⊔ (i₁ ⊓ (x ⊓ y))) := congrArg ((x ⊓ y) ⊔ ·) hi₁Eq
    _ ≤ (x ⊓ y) ⊔ (a ⊔ (x ⊓ y)) := sup_le_sup_left (sup_le_sup_left inf_le_right a) _
    _ = (x ⊓ y) ⊔ a := by rw [sup_comm a (x ⊓ y), ← sup_assoc, sup_idem]

/-- `I ↦ standardCongr I hI` preserves binary joins of standard ideals. -/
theorem standardCongr_sup {I₁ I₂ : Order.Ideal L}
    (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
    (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂) :
    standardCongr (I₁ ⊔ I₂) (h₁.sup h₂) = standardCongr I₁ h₁ ⊔ standardCongr I₂ h₂ := by
  refine le_antisymm ?_
    (sup_le ((standardCongr_le_iff h₁ (h₁.sup h₂)).mpr le_sup_left)
      ((standardCongr_le_iff h₂ (h₁.sup h₂)).mpr le_sup_right))
  apply standardCongr_le_of_collapse (I₁ ⊔ I₂) (h₁.sup h₂)
  let θ : LatticeCon L := standardCongr I₁ h₁ ⊔ standardCongr I₂ h₂
  obtain ⟨c₁, hc₁⟩ := I₁.nonempty
  obtain ⟨c₂, hc₂⟩ := I₂.nonempty
  let c : L := c₁ ⊓ c₂
  have hcI₁ : c ∈ I₁ := I₁.lower inf_le_left hc₁
  have hcI₂ : c ∈ I₂ := I₂.lower inf_le_right hc₂
  have hrel : ∀ z ∈ I₁ ⊔ I₂, θ c z := by
    intro z hz
    obtain ⟨i₁, hi₁, i₂, hi₂, hzi⟩ := Order.Ideal.mem_sup.mp hz
    have hθ1 : θ c i₁ := (le_sup_left : standardCongr I₁ h₁ ≤ θ)
      ((standardCongr_isIdealCongrClass I₁ h₁).1 c hcI₁ i₁ hi₁)
    have hθ2 : θ c i₂ := (le_sup_right : standardCongr I₂ h₂ ≤ θ)
      ((standardCongr_isIdealCongrClass I₂ h₂).1 c hcI₂ i₂ hi₂)
    have hθsup : θ c (i₁ ⊔ i₂) := by
      have htmp : θ (c ⊔ c) (i₁ ⊔ i₂) := θ.sup hθ1 hθ2
      rwa [sup_idem] at htmp
    have hθinf : θ (c ⊓ z) z := by
      have htmp : θ (c ⊓ z) ((i₁ ⊔ i₂) ⊓ z) := θ.inf hθsup (θ.refl z)
      rwa [inf_eq_right.mpr hzi] at htmp
    have hθcz : θ c (c ⊓ z) := (le_sup_left : standardCongr I₁ h₁ ≤ θ)
      ((standardCongr_isIdealCongrClass I₁ h₁).1 c hcI₁ (c ⊓ z) (I₁.lower inf_le_left hcI₁))
    exact θ.trans hθcz hθinf
  exact fun x hx y hy ↦ θ.trans (θ.symm (hrel x hx)) (hrel y hy)

/-- Grätzer–Schmidt theorem for standard ideals: for any standard ideal `I` (`hI`),
(i) `standardCongr I hI x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i`,
(ii) `I` is the unique ideal congruence class of `standardCongr I hI`,
(iii) `standardCongr I hI` is the least lattice congruence collapsing `I`, and
(iv) `I ↦ standardCongr I _` is order-reflecting, injective, and preserves binary meets and joins
of standard ideals. -/
theorem gratzerSchmidt_standardIdeal_uniqueCongrKernel (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    (∀ x y : L, standardCongr I hI x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i) ∧
    (IsIdealCongrClass I (standardCongr I hI) ∧
      ∀ J : Order.Ideal L, IsIdealCongrClass J (standardCongr I hI) → J = I) ∧
    (∀ θ : LatticeCon L, (∀ x ∈ I, ∀ y ∈ I, θ x y) → standardCongr I hI ≤ θ) ∧
    (∀ (I₁ I₂ : Order.Ideal L)
        (h₁ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₁)
        (h₂ : Order.DavisBekicPriestley.IsStandardLatticeIdeal I₂),
      (standardCongr I₁ h₁ ≤ standardCongr I₂ h₂ ↔ I₁ ≤ I₂) ∧
      (standardCongr I₁ h₁ = standardCongr I₂ h₂ ↔ I₁ = I₂) ∧
      standardCongr (I₁ ⊓ I₂) (isStandardLatticeIdeal_inf h₁ h₂) =
        standardCongr I₁ h₁ ⊓ standardCongr I₂ h₂ ∧
      standardCongr (I₁ ⊔ I₂) (h₁.sup h₂) = standardCongr I₁ h₁ ⊔ standardCongr I₂ h₂) :=
  ⟨fun x y ↦ standardCongr_apply I hI x y,
    ⟨standardCongr_isIdealCongrClass I hI,
      fun _ hJ ↦ standardCongr_unique_idealCongrClass I hI hJ⟩,
    fun _ hθ ↦ standardCongr_le_of_collapse I hI hθ,
    fun _ _ h₁ h₂ ↦
      ⟨standardCongr_le_iff h₁ h₂, standardCongr_eq_iff h₁ h₂,
        standardCongr_inf h₁ h₂, standardCongr_sup h₁ h₂⟩⟩

end StandardCongruence

section StandardIdealEmbedding

/-- Order embedding of the poset of standard ideals
`{I : Order.Ideal L // Order.DavisBekicPriestley.IsStandardLatticeIdeal I}` into the congruence
lattice `LatticeCon L`. -/
def standardIdealCongrEmbedding (L : Type*) [Lattice L] :
    {I : Order.Ideal L // Order.DavisBekicPriestley.IsStandardLatticeIdeal I} ↪o LatticeCon L where
  toFun I := standardCongr I.1 I.2
  inj' I₁ I₂ hEq := Subtype.ext ((standardCongr_eq_iff I₁.2 I₂.2).mp hEq)
  map_rel_iff' {I₁ I₂} := standardCongr_le_iff I₁.2 I₂.2

/-- Unapplied definitional equality for `standardIdealCongrEmbedding`. -/
theorem standardIdealCongrEmbedding_def (L : Type*) [Lattice L] :
    (standardIdealCongrEmbedding L :
        {I : Order.Ideal L // Order.DavisBekicPriestley.IsStandardLatticeIdeal I} → LatticeCon L) =
      fun I ↦ standardCongr I.1 I.2 := by
  funext I; rfl

/-- Evaluation formula for `standardIdealCongrEmbedding`. -/
@[simp, grind =]
theorem standardIdealCongrEmbedding_apply (L : Type*) [Lattice L]
    (I : {I : Order.Ideal L // Order.DavisBekicPriestley.IsStandardLatticeIdeal I}) :
    standardIdealCongrEmbedding L I = standardCongr I.1 I.2 := by
  exact congrFun (standardIdealCongrEmbedding_def L) I

end StandardIdealEmbedding

section HashimotoTheorem

variable {L : Type*} [Lattice L]

/-- Helper converting `Order.PriestleySikorski.IsDistributiveLattice L` into neutrality of every
ideal via `Order.DavisBekicPriestley.isNeutralLatticeIdeal_of_distribLattice`. -/
private theorem isNeutral_of_isDistributiveLattice
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal I := by
  let _ : DistribLattice L :=
    { (inferInstance : Lattice L) with le_sup_inf := hD }
  exact Order.DavisBekicPriestley.isNeutralLatticeIdeal_of_distribLattice I

/-- Helper converting `Order.PriestleySikorski.IsDistributiveLattice L` into standardness of every
ideal via `Order.DavisBekicPriestley.isStandardLatticeIdeal_of_distribLattice`. -/
private theorem isStandard_of_isDistributiveLattice
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I : Order.Ideal L) :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal I :=
  (isNeutral_of_isDistributiveLattice hD I).isStandard

/-- In a pentagon configuration `o < a < b < i`, `o < c < i`, `a ⊔ c = i`, `b ⊓ c = o`, the
principal ideal `Order.Ideal.principal a` is not a congruence kernel. -/
theorem not_isCongruenceKernel_principal_of_isPentagonConfig {o a b c i : L}
    (hP : Order.PriestleySikorski.IsPentagonConfig o a b c i) :
    ¬ IsCongruenceKernel (Order.Ideal.principal a) := by
  rw [Order.PriestleySikorski.isPentagonConfig_iff] at hP
  obtain ⟨hoa, hab, hbi, hoc, _, hac, hbc⟩ := hP
  rintro ⟨θ, hθ⟩
  have h1 : θ o a :=
    hθ.1 o (Order.Ideal.mem_principal.mpr hoa.le) a Order.Ideal.mem_principal_self
  have h2 : θ c i := by
    have htmp : θ (o ⊔ c) (a ⊔ c) := θ.sup h1 (θ.refl c)
    rwa [sup_eq_right.mpr hoc.le, hac] at htmp
  have h3 : θ o b := by
    have htmp : θ (b ⊓ c) (b ⊓ i) := θ.inf (θ.refl b) h2
    rwa [hbc, inf_eq_left.mpr hbi.le] at htmp
  exact hab.not_ge (Order.Ideal.mem_principal.mp
    (hθ.2 o (Order.Ideal.mem_principal.mpr hoa.le) b h3))

/-- In a diamond tuple `o < a, b, c < i`, `Order.Ideal.principal a` is not a congruence kernel. -/
theorem not_isCongruenceKernel_principal_of_isDiamondTuple {o a b c i : L}
    (hM : Order.PriestleySikorski.IsDiamondTuple o a b c i) :
    ¬ IsCongruenceKernel (Order.Ideal.principal a) := by
  rw [Order.PriestleySikorski.isDiamondTuple_iff] at hM
  obtain ⟨hoa, _, hob, _, hoc, hci, _, hbc, hca, hab, _, _⟩ := hM
  rintro ⟨θ, hθ⟩
  have h1 : θ o a :=
    hθ.1 o (Order.Ideal.mem_principal.mpr hoa.le) a Order.Ideal.mem_principal_self
  have h2 : θ b i := by
    have htmp : θ (o ⊔ b) (a ⊔ b) := θ.sup h1 (θ.refl b)
    rwa [sup_eq_right.mpr hob.le, hab] at htmp
  have h3 : θ o c := by
    have htmp : θ (b ⊓ c) (i ⊓ c) := θ.inf h2 (θ.refl c)
    rwa [hbc, inf_eq_right.mpr hci.le] at htmp
  have hc : c ≤ a := Order.Ideal.mem_principal.mp
    (hθ.2 o (Order.Ideal.mem_principal.mpr hoa.le) c h3)
  exact hoc.ne' (by rw [← hca, inf_eq_left.mpr hc])

/-- For a distributive lattice `L`, `I ↦ standardCongr I _` defines a lattice homomorphism
`Order.Ideal L → LatticeCon L`. -/
def standardCongrHomOfDistrib (hD : Order.PriestleySikorski.IsDistributiveLattice L) :
    LatticeHom (Order.Ideal L) (LatticeCon L) where
  toFun I := standardCongr I (isStandard_of_isDistributiveLattice hD I)
  map_sup' I₁ I₂ := standardCongr_sup (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)
  map_inf' I₁ I₂ := standardCongr_inf (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)

/-- Unapplied definitional equality for `standardCongrHomOfDistrib`. -/
theorem standardCongrHomOfDistrib_def (hD : Order.PriestleySikorski.IsDistributiveLattice L)
    (hS : ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    (standardCongrHomOfDistrib hD : Order.Ideal L → LatticeCon L) =
      fun I ↦ standardCongr I (hS I) := by
  funext I; rfl

/-- Evaluation formula for `standardCongrHomOfDistrib`. -/
theorem standardCongrHomOfDistrib_apply (hD : Order.PriestleySikorski.IsDistributiveLattice L)
    (I : Order.Ideal L) (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    standardCongrHomOfDistrib hD I = standardCongr I hI := by
  rfl

/-- Relation characterization for `standardCongrHomOfDistrib`. -/
@[simp, grind =]
theorem standardCongrHomOfDistrib_rel (hD : Order.PriestleySikorski.IsDistributiveLattice L)
    (I : Order.Ideal L) (x y : L) :
    standardCongrHomOfDistrib hD I x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i :=
  standardCongr_apply I (isStandard_of_isDistributiveLattice hD I) x y

/-- `standardCongrHomOfDistrib` is injective. -/
theorem standardCongrHomOfDistrib_injective
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) :
    Function.Injective (standardCongrHomOfDistrib hD) := fun I₁ I₂ hEq ↦
  (standardCongr_eq_iff (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)).mp hEq

/-- For a distributive lattice `L`, `I ↦ standardCongr I _` defines an order embedding
`Order.Ideal L ↪o LatticeCon L`. -/
def standardCongrEmbeddingOfDistrib (hD : Order.PriestleySikorski.IsDistributiveLattice L) :
    Order.Ideal L ↪o LatticeCon L where
  toFun I := standardCongr I (isStandard_of_isDistributiveLattice hD I)
  inj' := standardCongrHomOfDistrib_injective hD
  map_rel_iff' {I₁ I₂} := standardCongr_le_iff (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)

/-- Unapplied definitional equality for `standardCongrEmbeddingOfDistrib`. -/
theorem standardCongrEmbeddingOfDistrib_def
    (hD : Order.PriestleySikorski.IsDistributiveLattice L)
    (hS : ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    (standardCongrEmbeddingOfDistrib hD : Order.Ideal L → LatticeCon L) =
      fun I ↦ standardCongr I (hS I) := by
  funext I; rfl

/-- Evaluation formula for `standardCongrEmbeddingOfDistrib`. -/
theorem standardCongrEmbeddingOfDistrib_apply
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I : Order.Ideal L)
    (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I) :
    standardCongrEmbeddingOfDistrib hD I = standardCongr I hI := by
  rfl

/-- Relation characterization for `standardCongrEmbeddingOfDistrib`. -/
@[simp, grind =]
theorem standardCongrEmbeddingOfDistrib_rel
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I : Order.Ideal L) (x y : L) :
    standardCongrEmbeddingOfDistrib hD I x y ↔ ∃ i ∈ I, x ⊔ y = (x ⊓ y) ⊔ i :=
  standardCongr_apply I (isStandard_of_isDistributiveLattice hD I) x y

/-- `standardCongrEmbeddingOfDistrib` preserves binary meets. -/
theorem standardCongrEmbeddingOfDistrib_map_inf
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I₁ I₂ : Order.Ideal L) :
    standardCongrEmbeddingOfDistrib hD (I₁ ⊓ I₂) =
      standardCongrEmbeddingOfDistrib hD I₁ ⊓ standardCongrEmbeddingOfDistrib hD I₂ :=
  standardCongr_inf (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)

/-- `standardCongrEmbeddingOfDistrib` preserves binary joins. -/
theorem standardCongrEmbeddingOfDistrib_map_sup
    (hD : Order.PriestleySikorski.IsDistributiveLattice L) (I₁ I₂ : Order.Ideal L) :
    standardCongrEmbeddingOfDistrib hD (I₁ ⊔ I₂) =
      standardCongrEmbeddingOfDistrib hD I₁ ⊔ standardCongrEmbeddingOfDistrib hD I₂ :=
  standardCongr_sup (isStandard_of_isDistributiveLattice hD I₁)
    (isStandard_of_isDistributiveLattice hD I₂)

end HashimotoTheorem

section HashimotoMain

/-- Hashimoto's six-way characterization of distributive lattices via ideal neutrality,
standardness, distributivity, and congruence kernels. -/
theorem hashimoto_distributive_tfae (L : Type*) [Lattice L] :
    List.TFAE
      [ Order.PriestleySikorski.IsDistributiveLattice L,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsNeutralLatticeIdeal I,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsStandardLatticeIdeal I,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I,
        ∀ I : Order.Ideal L, IsCongruenceKernel I,
        ∀ x : L, IsCongruenceKernel (Order.Ideal.principal x) ] := by
  tfae_have 1 → 2 := fun hD I ↦ isNeutral_of_isDistributiveLattice hD I
  tfae_have 2 → 3 := fun h I ↦ (h I).isStandard
  tfae_have 3 → 4 := fun h I ↦ (h I).isDistributive
  tfae_have 4 → 1 := by
    intro h
    rw [Order.PriestleySikorski.isDistributiveLattice_iff]
    intro x y z
    have hpx := (Order.DavisBekicPriestley.isDistributiveLatticeIdeal_iff.mp
      (h (Order.Ideal.principal x))) (Order.Ideal.principal y) (Order.Ideal.principal z)
    rw [← principal_inf, PaperLib.Order.Ideal.principal_sup_principal,
      PaperLib.Order.Ideal.principal_sup_principal, PaperLib.Order.Ideal.principal_sup_principal,
      ← principal_inf] at hpx
    have hmem : (x ⊔ y) ⊓ (x ⊔ z) ∈ Order.Ideal.principal (x ⊔ (y ⊓ z)) := by
      rw [hpx]; exact Order.Ideal.mem_principal_self
    exact Order.Ideal.mem_principal.mp hmem
  tfae_have 3 → 5 := fun h I ↦ isCongruenceKernel_of_isStandardLatticeIdeal (h I)
  tfae_have 5 → 6 := fun h x ↦ h (Order.Ideal.principal x)
  tfae_have 6 → 1 := by
    intro h
    rw [Order.PriestleySikorski.distributive_iff_noPentagonTupleNoDiamondTuple]
    exact ⟨fun ⟨_, a, _, _, _, hP⟩ ↦ not_isCongruenceKernel_principal_of_isPentagonConfig hP (h a),
      fun ⟨_, a, _, _, _, hM⟩ ↦ not_isCongruenceKernel_principal_of_isDiamondTuple hM (h a)⟩
  tfae_finish

/-- For any lattice `L`, the congruence lattice `LatticeCon L` is distributive (since it is a
frame by Funayama–Nakayama). -/
theorem isDistributiveLattice_latticeCon (L : Type*) [Lattice L] :
    Order.PriestleySikorski.IsDistributiveLattice (LatticeCon L) :=
  Order.PriestleySikorski.isDistributiveLattice_of_distribLattice (LatticeCon L)

/-- Hashimoto's theorem and ideal-to-congruence lattice embedding:
1. Distributivity of `L` is equivalent to every ideal being neutral, standard, distributive, or a
   congruence kernel, and also to every principal ideal being a congruence kernel;
2. `LatticeCon L` is a distributive lattice (frame);
3. Whenever `L` is distributive, `I ↦ standardCongr I _` defines an order embedding and lattice
   homomorphism `Order.Ideal L ↪o LatticeCon L`. -/
theorem distributiveLattice_allIdealsStandard_congrLat (L : Type*) [Lattice L] :
    List.TFAE
      [ Order.PriestleySikorski.IsDistributiveLattice L,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsNeutralLatticeIdeal I,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsStandardLatticeIdeal I,
        ∀ I : Order.Ideal L, Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I,
        ∀ I : Order.Ideal L, IsCongruenceKernel I,
        ∀ x : L, IsCongruenceKernel (Order.Ideal.principal x) ] ∧
    Order.PriestleySikorski.IsDistributiveLattice (LatticeCon L) ∧
    (Order.PriestleySikorski.IsDistributiveLattice L →
      ∃ e : Order.Ideal L ↪o LatticeCon L,
        (∀ (I : Order.Ideal L) (hI : Order.DavisBekicPriestley.IsStandardLatticeIdeal I),
          e I = standardCongr I hI) ∧
        (∀ I J : Order.Ideal L, e (I ⊓ J) = e I ⊓ e J) ∧
        (∀ I J : Order.Ideal L, e (I ⊔ J) = e I ⊔ e J) ∧
        Function.Injective e) :=
  ⟨hashimoto_distributive_tfae L,
    isDistributiveLattice_latticeCon L,
    fun hD ↦
      ⟨standardCongrEmbeddingOfDistrib hD,
        fun _ _ ↦ LatticeCon.ext fun _ _ ↦ Iff.rfl,
        standardCongrEmbeddingOfDistrib_map_inf hD,
        standardCongrEmbeddingOfDistrib_map_sup hD,
        (standardCongrEmbeddingOfDistrib hD).injective⟩⟩

end HashimotoMain

section SeparationWitnesses

/-- Lattice homomorphism `PentagonN5 → Bool` with kernel class
`Order.Ideal.principal PentagonN5.c`. -/
private def pentagonN5ToBoolC : LatticeHom PentagonN5 Bool where
  toFun
    | .bot => false
    | .c => false
    | .a => true
    | .b => true
    | .top => true
  map_sup' x y := by cases x <;> cases y <;> decide
  map_inf' x y := by cases x <;> cases y <;> decide

/-- In `PentagonN5`, `Order.Ideal.principal PentagonN5.c` is both distributive and a congruence
kernel, yet is not standard. -/
theorem pentagonN5_principal_c_distributive_kernel_not_standard :
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal (Order.Ideal.principal PentagonN5.c) ∧
    IsCongruenceKernel (Order.Ideal.principal PentagonN5.c) ∧
    ¬ Order.DavisBekicPriestley.IsStandardLatticeIdeal (Order.Ideal.principal PentagonN5.c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isDistributiveLatticeIdeal_principal_iff]
    intro x y; cases x <;> cases y <;> decide
  · refine ⟨LatticeCon.ker pentagonN5ToBoolC, fun x hx y hy ↦ ?_, fun x hx y hxy ↦ ?_⟩
    · rw [Order.Ideal.mem_principal] at hx hy
      have hfx : pentagonN5ToBoolC x = false := by
        cases x <;> first | rfl | exact absurd hx (by decide)
      have hfy : pentagonN5ToBoolC y = false := by
        cases y <;> first | rfl | exact absurd hy (by decide)
      exact hfx.trans hfy.symm
    · rw [Order.Ideal.mem_principal] at hx ⊢
      have hfx : pentagonN5ToBoolC x = false := by
        cases x <;> first | rfl | exact absurd hx (by decide)
      have hfy : pentagonN5ToBoolC y = false := hxy.symm.trans hfx
      cases y <;> first | decide | exact absurd hfy (by decide)
  · intro hS
    exact absurd
      ((isStandardLatticeIdeal_principal_iff PentagonN5.c).mp hS PentagonN5.b PentagonN5.a)
      (by decide)

/-- In `PentagonN5`, `Order.Ideal.principal PentagonN5.b` is standard, yet not neutral. -/
theorem pentagonN5_principal_b_standard_not_neutral :
    Order.DavisBekicPriestley.IsStandardLatticeIdeal (Order.Ideal.principal PentagonN5.b) ∧
    ¬ Order.DavisBekicPriestley.IsNeutralLatticeIdeal (Order.Ideal.principal PentagonN5.b) := by
  refine ⟨?_, ?_⟩
  · rw [isStandardLatticeIdeal_principal_iff]
    intro x y; cases x <;> cases y <;> decide
  · rw [isNeutralLatticeIdeal_principal_iff]
    exact Order.not_isNeutral_pentagonN5_b

/-- In `PentagonN5`, `Order.Ideal.principal PentagonN5.a` is neither distributive nor a congruence
kernel. -/
theorem pentagonN5_principal_a_not_distributive_not_kernel :
    ¬ Order.DavisBekicPriestley.IsDistributiveLatticeIdeal (Order.Ideal.principal PentagonN5.a) ∧
    ¬ IsCongruenceKernel (Order.Ideal.principal PentagonN5.a) := by
  refine ⟨fun hD ↦ absurd
    ((isDistributiveLatticeIdeal_principal_iff PentagonN5.a).mp hD PentagonN5.b PentagonN5.c)
    (by decide), ?_⟩
  have hP : Order.PriestleySikorski.IsPentagonConfig
      PentagonN5.bot PentagonN5.a PentagonN5.b PentagonN5.c PentagonN5.top := by
    rw [Order.PriestleySikorski.isPentagonConfig_iff]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  exact not_isCongruenceKernel_principal_of_isPentagonConfig hP

/-- In `ModularM (Fin 3)`, `Order.Ideal.principal (ModularM.atom 0)` is not a congruence
kernel. -/
theorem modularM_fin_three_atom_not_kernel :
    ¬ IsCongruenceKernel (Order.Ideal.principal (ModularM.atom (0 : Fin 3))) := by
  have hM : Order.PriestleySikorski.IsDiamondTuple
      (ModularM.bot : ModularM (Fin 3)) (ModularM.atom 0) (ModularM.atom 1) (ModularM.atom 2)
      ModularM.top := by
    rw [Order.PriestleySikorski.isDiamondTuple_iff]
    exact ⟨lt_of_le_of_ne (by rw [ModularM.le_def]; left; rfl) (by decide),
      lt_of_le_of_ne (by rw [ModularM.le_def]; right; left; rfl) (by decide),
      lt_of_le_of_ne (by rw [ModularM.le_def]; left; rfl) (by decide),
      lt_of_le_of_ne (by rw [ModularM.le_def]; right; left; rfl) (by decide),
      lt_of_le_of_ne (by rw [ModularM.le_def]; left; rfl) (by decide),
      lt_of_le_of_ne (by rw [ModularM.le_def]; right; left; rfl) (by decide),
      ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_inf_atom_of_ne (by decide),
      ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide),
      ModularM.atom_sup_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide)⟩
  exact not_isCongruenceKernel_principal_of_isDiamondTuple hM

/-- On `Bool × Bool`, every ideal is neutral, standard, distributive, and a congruence kernel. -/
theorem boolProdBool_all_ideals_neutral_standard_kernel (I : Order.Ideal (Bool × Bool)) :
    Order.DavisBekicPriestley.IsNeutralLatticeIdeal I ∧
    Order.DavisBekicPriestley.IsStandardLatticeIdeal I ∧
    Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ∧
    IsCongruenceKernel I := by
  have hN : Order.DavisBekicPriestley.IsNeutralLatticeIdeal I :=
    Order.DavisBekicPriestley.isNeutralLatticeIdeal_of_distribLattice I
  exact ⟨hN, hN.isStandard, hN.isStandard.isDistributive,
    isCongruenceKernel_of_isStandardLatticeIdeal hN.isStandard⟩

/-- Summary witness demonstrating non-vacuity and strict separation of the ideal hierarchy across
`PentagonN5`, `ModularM (Fin 3)`, and `Bool × Bool`. -/
theorem exists_strict_hierarchy_separation_witnesses :
    (∃ I : Order.Ideal PentagonN5,
      Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ∧
      IsCongruenceKernel I ∧
      ¬ Order.DavisBekicPriestley.IsStandardLatticeIdeal I) ∧
    (∃ I : Order.Ideal PentagonN5,
      Order.DavisBekicPriestley.IsStandardLatticeIdeal I ∧
      ¬ Order.DavisBekicPriestley.IsNeutralLatticeIdeal I) ∧
    (∃ I : Order.Ideal PentagonN5,
      ¬ Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ∧
      ¬ IsCongruenceKernel I) ∧
    (∃ I : Order.Ideal (ModularM (Fin 3)), ¬ IsCongruenceKernel I) ∧
    (∀ I : Order.Ideal (Bool × Bool),
      Order.DavisBekicPriestley.IsNeutralLatticeIdeal I ∧
      Order.DavisBekicPriestley.IsStandardLatticeIdeal I ∧
      Order.DavisBekicPriestley.IsDistributiveLatticeIdeal I ∧
      IsCongruenceKernel I) :=
  ⟨⟨Order.Ideal.principal PentagonN5.c, pentagonN5_principal_c_distributive_kernel_not_standard⟩,
    ⟨Order.Ideal.principal PentagonN5.b, pentagonN5_principal_b_standard_not_neutral⟩,
    ⟨Order.Ideal.principal PentagonN5.a, pentagonN5_principal_a_not_distributive_not_kernel⟩,
    ⟨Order.Ideal.principal (ModularM.atom (0 : Fin 3)), modularM_fin_three_atom_not_kernel⟩,
    boolProdBool_all_ideals_neutral_standard_kernel⟩

end SeparationWitnesses

end Order.LoomisGratzerEsakia
