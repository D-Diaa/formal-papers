module

public import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Unitriangular Highest-Weight Characters, Root-Cone Dominance, and Basis Transition

This module develops the foundational formal-character and root-cone order infrastructure
underlying the Donkin–Steinberg theory in modular representation theory and the mod-`p` geometric
Satake equivalence:

1. **Unitriangular highest-weight characters**:
   `Finsupp.IsUnitriangularBelow` and `AddMonoidAlgebra.IsUnitriangularBelow` cut out finitely
   supported formal characters `χ` with coefficient `1` at a highest weight `lam` and support
   bounded above by `lam`, while `Finsupp.IsHighestWeightCharOn` and
   `AddMonoidAlgebra.IsHighestWeightCharOn` package indexed highest-weight character systems over a
   subset `Ω ⊆ Λ`.
2. **Linear independence and unitriangular basis transition**:
   for any partial order `Λ` and ring `R` (specializing to `ℤ`), any nonempty finite
   linear combination of a highest-weight character system achieves a nonzero leading coefficient at
   a maximal active weight, establishing `R`-linear independence (`ℤ`-linear independence) and
   existence and uniqueness of unitriangular basis transition coefficients between two
   highest-weight character systems with matching span.
3. **Root-cone dominance partial order**:
   on the weight lattice `M` of an integral root pairing `P : RootPairing ι ℤ M N` equipped with a
   base `b : P.Base`, `RootPairing.Base.DominanceLE` (`μ ≤ lam ↔ lam - μ ∈ Q⁺`) and the type
   synonym `RootPairing.DominanceWeight` equip `M` with its canonical translation-invariant
   cancellative root-cone dominance partial order (`TauCeti.posRootCone`).

## Main declarations

* `Finsupp.IsUnitriangularBelow`, `Finsupp.IsHighestWeightCharOn`,
  `AddMonoidAlgebra.IsUnitriangularBelow`, `AddMonoidAlgebra.IsHighestWeightCharOn`: unitriangular
  formal characters and highest-weight character systems.
* `Finsupp.apply_sum_eq_of_isUnitriangularBelow`,
  `Finsupp.exists_maximal_apply_sum_eq_of_isHighestWeightCharOn`,
  `Finsupp.linearIndependent_of_isHighestWeightCharOn`,
  `Finsupp.existsUnique_transition_of_isHighestWeightCharOn`,
  `AddMonoidAlgebra.exists_maximal_coeff_sum_eq_of_isHighestWeightCharOn`,
  `AddMonoidAlgebra.linearIndependent_of_isHighestWeightCharOn`,
  `AddMonoidAlgebra.linearIndependent_int_of_isHighestWeightCharOn`,
  `AddMonoidAlgebra.existsUnique_transition_of_isHighestWeightCharOn`,
  `AddMonoidAlgebra.existsUnique_transition_int_of_isHighestWeightCharOn`: maximal-weight leading
  term, linear independence, and unitriangular basis transition.
* `RootPairing.Base.DominanceLE`, `RootPairing.DominanceWeight`,
  `RootPairing.DominanceWeight.toDominance`, `RootPairing.DominanceWeight.ofDominance`: root-cone
  dominance relation and translation-invariant cancellative `PartialOrder` synonym on weights.
-/

@[expose] public section

/-! ### Unitriangular highest-weight characters and linear independence on `Finsupp` -/

namespace Finsupp

section UnitriangularDefs

variable {Λ R : Type*} [Zero R] [One R] [Preorder Λ]

/-- A finitely supported function `χ : Λ →₀ R` is **unitriangularly supported below `lam`** if
`χ lam = 1` and every `μ ∈ χ.support` satisfies `μ ≤ lam`. -/
def IsUnitriangularBelow (lam : Λ) (χ : Λ →₀ R) : Prop :=
  χ lam = 1 ∧ ∀ μ ∈ χ.support, μ ≤ lam

theorem isUnitriangularBelow_def (lam : Λ) (χ : Λ →₀ R) :
    IsUnitriangularBelow lam χ = (χ lam = 1 ∧ ∀ μ ∈ χ.support, μ ≤ lam) :=
  rfl

@[simp, grind =]
theorem isUnitriangularBelow_iff (lam : Λ) (χ : Λ →₀ R) :
    IsUnitriangularBelow lam χ ↔ χ lam = 1 ∧ ∀ μ ∈ χ.support, μ ≤ lam :=
  Iff.rfl

/-- Leading-weight coefficient `χ lam = 1` of a unitriangularly supported function. -/
theorem IsUnitriangularBelow.apply_self {lam : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) : χ lam = 1 :=
  h.1

/-- Support bound `μ ≤ lam` for any `μ ∈ χ.support` when `χ` is unitriangular below `lam`. -/
theorem IsUnitriangularBelow.le_of_mem_support {lam μ : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) (hμ : μ ∈ χ.support) : μ ≤ lam :=
  h.2 μ hμ

/-- Nonzero coefficient bound `χ μ ≠ 0 → μ ≤ lam` when `χ` is unitriangular below `lam`. -/
theorem IsUnitriangularBelow.le_of_ne_zero {lam μ : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) (hμ : χ μ ≠ 0) : μ ≤ lam :=
  h.2 μ (mem_support_iff.mpr hμ)

/-- Vanishing outside the downward cone: if `¬ μ ≤ lam`, then `χ μ = 0`. -/
theorem IsUnitriangularBelow.eq_zero_of_not_le {lam μ : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) (hμ : ¬ μ ≤ lam) : χ μ = 0 := by
  by_contra hne
  exact hμ (h.le_of_ne_zero hne)

/-- When `1 ≠ 0` in `R`, the highest weight `lam` lies in `χ.support`. -/
theorem IsUnitriangularBelow.mem_support_self [NeZero (1 : R)] {lam : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) : lam ∈ χ.support :=
  mem_support_iff.mpr (h.1.symm ▸ one_ne_zero)

/-- When `1 ≠ 0` in `R`, any function unitriangularly supported below `lam` is nonzero. -/
theorem IsUnitriangularBelow.ne_zero [NeZero (1 : R)] {lam : Λ} {χ : Λ →₀ R}
    (h : IsUnitriangularBelow lam χ) : χ ≠ 0 :=
  fun h0 ↦ one_ne_zero (h.1 ▸ (h0 ▸ zero_apply))

/-- The basis element `single lam 1` is unitriangularly supported below `lam`. -/
theorem isUnitriangularBelow_single_one (lam : Λ) :
    IsUnitriangularBelow lam (single lam (1 : R)) := by
  refine ⟨single_eq_same, fun μ hμ ↦ ?_⟩
  have h := support_single_subset hμ
  rw [Finset.mem_singleton] at h
  exact h.le

/-- Transporting `IsUnitriangularBelow` along an order embedding `e : Λ ↪o Λ₂` via
`embDomain e.toEmbedding`. -/
theorem IsUnitriangularBelow.embDomain {Λ₂ : Type*} [Preorder Λ₂] (e : Λ ↪o Λ₂)
    {lam : Λ} {χ : Λ →₀ R} (h : IsUnitriangularBelow lam χ) :
    IsUnitriangularBelow (e lam) (χ.embDomain e.toEmbedding) := by
  refine ⟨by
    change χ.embDomain e.toEmbedding (e.toEmbedding lam) = 1
    rw [embDomain_apply_self, h.1], fun ν hν ↦ ?_⟩
  rw [support_embDomain, Finset.mem_map] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  exact e.le_iff_le.mpr (h.2 μ hμ)

/-- A family `χ : Λ → Λ →₀ R` is a **highest-weight character system** over `Ω : Set Λ` if
`χ lam` is unitriangularly supported below `lam` for every `lam ∈ Ω`. -/
def IsHighestWeightCharOn (Ω : Set Λ) (χ : Λ → Λ →₀ R) : Prop :=
  ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam)

theorem isHighestWeightCharOn_def (Ω : Set Λ) (χ : Λ → Λ →₀ R) :
    IsHighestWeightCharOn Ω χ = ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam) :=
  rfl

@[simp, grind =]
theorem isHighestWeightCharOn_iff (Ω : Set Λ) (χ : Λ → Λ →₀ R) :
    IsHighestWeightCharOn Ω χ ↔ ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam) :=
  Iff.rfl

/-- Monotonicity of `IsHighestWeightCharOn` when restricting the indexing set `Ω₁ ⊆ Ω₂`. -/
theorem IsHighestWeightCharOn.mono {Ω₁ Ω₂ : Set Λ} {χ : Λ → Λ →₀ R}
    (hsub : Ω₁ ⊆ Ω₂) (h : IsHighestWeightCharOn Ω₂ χ) : IsHighestWeightCharOn Ω₁ χ :=
  fun lam hlam ↦ h lam (hsub hlam)

/-- Evaluating a finite `R`-linear combination of unitriangularly supported functions at a maximal
active weight `w i₀` extracts its coefficient `c i₀`. -/
theorem apply_sum_eq_of_isUnitriangularBelow {ι R : Type*} [Semiring R]
    {w : ι → Λ} {χ : ι → Λ →₀ R} {S : Finset ι}
    (hχ : ∀ i ∈ S, IsUnitriangularBelow (w i) (χ i)) (c : ι → R)
    {i₀ : ι} (hi₀ : i₀ ∈ S)
    (hmax : ∀ i ∈ S, c i ≠ 0 → w i₀ ≤ w i → i = i₀) :
    (∑ i ∈ S, c i • χ i) (w i₀) = c i₀ := by
  classical
  rw [finsetSum_apply, Finset.sum_eq_single i₀]
  · rw [smul_apply, (hχ i₀ hi₀).apply_self, smul_eq_mul, mul_one]
  · intro i hi hne
    rw [smul_apply]
    by_cases hci : c i = 0
    · rw [hci, zero_smul]
    · have hnot : ¬ w i₀ ≤ w i := fun hle ↦ hne (hmax i hi hci hle)
      rw [(hχ i hi).eq_zero_of_not_le hnot, smul_zero]
  · exact fun hn ↦ absurd hi₀ hn

end UnitriangularDefs

section UnitriangularPartialOrder

variable {Λ : Type*} [PartialOrder Λ]

/-- Over a partial order and `[NeZero (1 : R)]`, the highest weight `lam` of a unitriangularly
supported function is unique. -/
theorem IsUnitriangularBelow.eq_of_isUnitriangularBelow {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] {lam₁ lam₂ : Λ} {χ : Λ →₀ R}
    (h₁ : IsUnitriangularBelow lam₁ χ) (h₂ : IsUnitriangularBelow lam₂ χ) :
    lam₁ = lam₂ :=
  le_antisymm (h₂.le_of_mem_support h₁.mem_support_self)
    (h₁.le_of_mem_support h₂.mem_support_self)

/-- **Maximal-weight leading coefficient lemma** (`Finsupp` form): for a highest-weight character
system `χ` on `Ω`, a finite subset `S` with `↑S ⊆ Ω`, and coefficients `c : Λ → R` over any
semiring `R` with `{lam ∈ S | c lam ≠ 0}` nonempty, there exists a `≤`-maximal element `lam_max`
among `{lam ∈ S | c lam ≠ 0}` at which `(∑ lam ∈ S, c lam • χ lam) lam_max = c lam_max ≠ 0`. -/
theorem exists_maximal_apply_sum_eq_of_isHighestWeightCharOn {R : Type*} [Semiring R]
    {Ω : Set Λ} {χ : Λ → Λ →₀ R} (hχ : IsHighestWeightCharOn Ω χ) {S : Finset Λ}
    (hS : (S : Set Λ) ⊆ Ω) {c : Λ → R} (hne : ∃ lam ∈ S, c lam ≠ 0) :
    ∃ lam_max ∈ S,
      Maximal (fun lam ↦ lam ∈ S ∧ c lam ≠ 0) lam_max ∧
      (∑ lam ∈ S, c lam • χ lam) lam_max = c lam_max ∧
      c lam_max ≠ 0 := by
  classical
  set U := S.filter fun lam ↦ c lam ≠ 0
  obtain ⟨lam₀, hlam₀S, hc₀⟩ := hne
  obtain ⟨lam_max, hmax⟩ := U.exists_maximal ⟨lam₀, Finset.mem_filter.mpr ⟨hlam₀S, hc₀⟩⟩
  obtain ⟨hmemS, hc_ne⟩ := Finset.mem_filter.mp hmax.1
  refine ⟨lam_max, hmemS, ⟨⟨hmemS, hc_ne⟩, fun μ ⟨hμS, hcμ⟩ hle ↦
    hmax.2 (Finset.mem_filter.mpr ⟨hμS, hcμ⟩) hle⟩, ?_, hc_ne⟩
  exact apply_sum_eq_of_isUnitriangularBelow (w := fun y ↦ y) (fun μ hμ ↦ hχ μ (hS hμ)) c hmemS
    fun μ hμS hcμ hle ↦ (le_antisymm hle (hmax.2 (Finset.mem_filter.mpr ⟨hμS, hcμ⟩) hle)).symm

/-- **`R`-linear independence of a highest-weight character system** (`Finsupp` form) over any
ring `R` and partial order `Λ`. -/
theorem linearIndependent_of_isHighestWeightCharOn {R : Type*} [Ring R]
    {Ω : Set Λ} {χ : Λ → Λ →₀ R} (hχ : IsHighestWeightCharOn Ω χ) :
    LinearIndependent R (fun lam : Ω ↦ χ lam) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  obtain ⟨x_max, hmax⟩ := (s.filter fun x ↦ g x ≠ 0).exists_maximal
    ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨hx_s, hgx_ne⟩ := Finset.mem_filter.mp hmax.1
  have heval := apply_sum_eq_of_isUnitriangularBelow (w := Subtype.val)
    (fun x _ ↦ hχ x x.2) g hx_s fun y hy hgy hle ↦
      Subtype.ext (le_antisymm hle (hmax.2 (Finset.mem_filter.mpr ⟨hy, hgy⟩) hle)).symm
  rw [hsum, zero_apply] at heval
  exact hgx_ne heval.symm

/-- **Unitriangular basis transition** (`Finsupp` form): if `χ` and `η` are highest-weight
character systems on `Ω` over a ring `R` such that each `η lam` (`lam ∈ Ω`) lies in the
`R`-linear span of `(χ μ)_{μ ∈ Ω}`, then for every `lam ∈ Ω` there exist unique finitely supported
transition coefficients `a : Ω →₀ R` expanding `η lam = a.sum (fun μ c ↦ c • χ μ)`, and they
satisfy `a ⟨lam, hlam⟩ = 1` and `∀ μ ∈ a.support, (μ : Λ) ≤ lam`. -/
theorem existsUnique_transition_of_isHighestWeightCharOn {R : Type*} [Ring R]
    {Ω : Set Λ} {χ η : Λ → Λ →₀ R} (hχ : IsHighestWeightCharOn Ω χ)
    (hη : IsHighestWeightCharOn Ω η)
    (hspan : ∀ lam ∈ Ω, η lam ∈ Submodule.span R (Set.range fun μ : Ω ↦ χ μ))
    {lam : Λ} (hlam : lam ∈ Ω) :
    ∃! a : Ω →₀ R, (a.sum fun μ c ↦ c • χ μ) = η lam ∧
      a ⟨lam, hlam⟩ = 1 ∧ ∀ μ ∈ a.support, (μ : Λ) ≤ lam := by
  classical
  have hli := linearIndependent_of_isHighestWeightCharOn (R := R) hχ
  obtain ⟨a, ha⟩ := mem_span_range_iff_exists_finsupp.mp (hspan lam hlam)
  have hle_supp : ∀ μ ∈ a.support, (μ : Λ) ≤ lam := by
    intro μ hμ
    by_contra hnot_le
    set W := a.support.filter (fun x : Ω ↦ ¬ (x : Λ) ≤ lam)
    obtain ⟨μ_max, hmax⟩ := W.exists_maximal ⟨μ, Finset.mem_filter.mpr ⟨hμ, hnot_le⟩⟩
    obtain ⟨hμ_supp, hν_not_le⟩ := Finset.mem_filter.mp hmax.1
    have heval : (a.sum fun x c ↦ c • χ x) μ_max = a μ_max :=
      apply_sum_eq_of_isUnitriangularBelow (w := Subtype.val)
        (fun x _ ↦ hχ x x.2) a hμ_supp fun x hx _ hle_x ↦ by
          have hxW : x ∈ W :=
            Finset.mem_filter.mpr ⟨hx, fun hxlam ↦ hν_not_le (hle_x.trans hxlam)⟩
          exact Subtype.ext (le_antisymm hle_x (hmax.2 hxW hle_x)).symm
    rw [ha] at heval
    exact (mem_support_iff.mp hμ_supp)
      (heval.symm.trans ((hη lam hlam).eq_zero_of_not_le hν_not_le))
  have hself : a ⟨lam, hlam⟩ = 1 := by
    have heval : (∑ x ∈ insert ⟨lam, hlam⟩ a.support, a x • χ x) lam = a ⟨lam, hlam⟩ :=
      apply_sum_eq_of_isUnitriangularBelow (w := Subtype.val)
        (S := insert ⟨lam, hlam⟩ a.support) (fun x _ ↦ hχ x x.2) a
        (Finset.mem_insert_self _ _) fun x _ hax hlex ↦
          Subtype.ext (le_antisymm (hle_supp x (mem_support_iff.mpr hax)) hlex)
    have hsum_ins : (∑ x ∈ insert ⟨lam, hlam⟩ a.support, a x • χ x) =
        a.sum fun x c ↦ c • χ x :=
      (sum_of_support_subset a (Finset.subset_insert _ _) (fun x c ↦ c • χ x)
        fun x _ ↦ zero_smul R (χ x)).symm
    rw [hsum_ins, ha, (hη lam hlam).apply_self] at heval
    exact heval.symm
  refine ⟨a, ⟨ha, hself, hle_supp⟩, fun b hb ↦ ?_⟩
  have hsub : linearCombination R (fun μ : Ω ↦ χ μ) (b - a) = 0 := by
    rw [map_sub, sub_eq_zero, linearCombination_apply, linearCombination_apply, hb.1, ha]
  exact sub_eq_zero.mp (linearIndependent_iff.mp hli (b - a) hsub)

end UnitriangularPartialOrder

end Finsupp

/-! ### Root-cone dominance partial order on weight lattices -/

namespace RootPairing

section DominanceOrder

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
variable {P : RootPairing ι ℤ M N}

namespace Base

/-- The **root-cone dominance relation** `μ ≤ lam ↔ lam - μ ∈ Q⁺` on the weight lattice `M` of an
integral root pairing `P` relative to a base `b : P.Base`, where `Q⁺ = TauCeti.posRootCone P b` is
the nonnegative `ℕ`-span of the simple roots. -/
def DominanceLE (b : P.Base) (μ lam : M) : Prop :=
  lam - μ ∈ TauCeti.posRootCone P b

theorem dominanceLE_def (b : P.Base) (μ lam : M) :
    b.DominanceLE μ lam = (lam - μ ∈ TauCeti.posRootCone P b) :=
  rfl

@[simp, grind =]
theorem dominanceLE_iff (b : P.Base) (μ lam : M) :
    b.DominanceLE μ lam ↔ lam - μ ∈ TauCeti.posRootCone P b :=
  Iff.rfl

/-- Reflexivity of `b.DominanceLE`. -/
theorem dominanceLE_refl (b : P.Base) (lam : M) :
    b.DominanceLE lam lam := by
  rw [dominanceLE_iff, sub_self]
  exact zero_mem _

/-- Transitivity of `b.DominanceLE`. -/
theorem DominanceLE.trans {b : P.Base} {ν μ lam : M}
    (h₁ : b.DominanceLE ν μ) (h₂ : b.DominanceLE μ lam) :
    b.DominanceLE ν lam := by
  rw [dominanceLE_iff] at h₁ h₂ ⊢
  have hsum : (lam - μ) + (μ - ν) = lam - ν := by abel
  rw [← hsum]
  exact add_mem h₂ h₁

/-- Antisymmetry of `b.DominanceLE` via pointedness of `TauCeti.posRootCone P b`. -/
theorem DominanceLE.antisymm {b : P.Base} {μ lam : M}
    (h₁ : b.DominanceLE μ lam) (h₂ : b.DominanceLE lam μ) :
    μ = lam := by
  rw [dominanceLE_iff] at h₁ h₂
  have h0 : lam - μ = 0 :=
    TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b h₁ h₂ (by abel)
  exact (sub_eq_zero.mp h0).symm

/-- Translation invariance of `b.DominanceLE` on the right. -/
@[grind =]
theorem dominanceLE_add_iff_right (b : P.Base) (μ lam ν : M) :
    b.DominanceLE (μ + ν) (lam + ν) ↔ b.DominanceLE μ lam := by
  rw [dominanceLE_iff, dominanceLE_iff, add_sub_add_right_eq_sub]

/-- Translation invariance of `b.DominanceLE` on the left. -/
@[grind =]
theorem dominanceLE_add_iff_left (b : P.Base) (ν μ lam : M) :
    b.DominanceLE (ν + μ) (ν + lam) ↔ b.DominanceLE μ lam := by
  rw [dominanceLE_iff, dominanceLE_iff, add_sub_add_left_eq_sub]

/-- Adding a positive root `j` strictly dominates a weight in `b.DominanceLE`. -/
theorem dominanceLE_add_posRoot {b : P.Base} (lam : M) {j : ι} (hj : b.IsPos j) :
    b.DominanceLE lam (lam + P.root j) ∧ lam ≠ lam + P.root j := by
  refine ⟨?_, fun heq ↦ P.ne_zero j ?_⟩
  · rw [dominanceLE_iff, add_sub_cancel_left]
    exact TauCeti.root_mem_posRootCone_of_mem_posRoots P b ((TauCeti.mem_posRoots P b j).mpr hj)
  · have hsub : (lam + P.root j) - lam = 0 := sub_eq_zero.mpr heq.symm
    rwa [add_sub_cancel_left] at hsub

end Base

/-- Type synonym for the weight lattice `M` equipped with the root-cone dominance partial order
`μ ≤ lam ↔ lam - μ ∈ TauCeti.posRootCone P b` relative to `b : P.Base`. -/
def DominanceWeight (_b : P.Base) : Type _ :=
  M

namespace DominanceWeight

/-- Additive group structure on `DominanceWeight b` inherited from `M`. -/
instance instAddCommGroup (b : P.Base) : AddCommGroup (DominanceWeight b) :=
  inferInstanceAs (AddCommGroup M)

/-- Nontriviality of `DominanceWeight b` inherited from `M`. -/
instance instNontrivial [Nontrivial M] (b : P.Base) : Nontrivial (DominanceWeight b) :=
  inferInstanceAs (Nontrivial M)

/-- Additive torsion-freeness of `DominanceWeight b` inherited from `M`. -/
instance instIsAddTorsionFree [IsAddTorsionFree M] (b : P.Base) :
    IsAddTorsionFree (DominanceWeight b) :=
  inferInstanceAs (IsAddTorsionFree M)

/-- Canonical additive equivalence `M ≃+ DominanceWeight b`. -/
def toDominance (b : P.Base) : M ≃+ DominanceWeight b :=
  AddEquiv.refl M

/-- Canonical additive equivalence `DominanceWeight b ≃+ M`. -/
def ofDominance (b : P.Base) : DominanceWeight b ≃+ M :=
  AddEquiv.refl M

@[simp, grind =]
theorem toDominance_symm (b : P.Base) :
    (toDominance b).symm = ofDominance b :=
  rfl

@[simp, grind =]
theorem ofDominance_symm (b : P.Base) :
    (ofDominance b).symm = toDominance b :=
  rfl

@[simp, grind =]
theorem ofDominance_toDominance (b : P.Base) (lam : M) :
    ofDominance b (toDominance b lam) = lam :=
  rfl

@[simp, grind =]
theorem toDominance_ofDominance (b : P.Base) (x : DominanceWeight b) :
    toDominance b (ofDominance b x) = x :=
  rfl

/-- Root-cone dominance `PartialOrder` on `DominanceWeight b`:
`x ≤ y ↔ b.DominanceLE (ofDominance b x) (ofDominance b y)`. -/
instance instPartialOrder (b : P.Base) : PartialOrder (DominanceWeight b) where
  le x y := b.DominanceLE (ofDominance b x) (ofDominance b y)
  le_refl x := b.dominanceLE_refl (ofDominance b x)
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := h₁.antisymm h₂

@[simp, grind =]
theorem le_iff (b : P.Base) (x y : DominanceWeight b) :
    x ≤ y ↔ b.DominanceLE (ofDominance b x) (ofDominance b y) :=
  Iff.rfl

@[grind =]
theorem toDominance_le_toDominance_iff (b : P.Base) (μ lam : M) :
    toDominance b μ ≤ toDominance b lam ↔ b.DominanceLE μ lam :=
  Iff.rfl

theorem lt_iff (b : P.Base) (x y : DominanceWeight b) :
    x < y ↔ b.DominanceLE (ofDominance b x) (ofDominance b y) ∧ x ≠ y := by
  rw [lt_iff_le_and_ne, le_iff]

/-- Translation invariance of the root-cone dominance partial order on `DominanceWeight b`. -/
instance instIsOrderedAddMonoid (b : P.Base) : IsOrderedAddMonoid (DominanceWeight b) where
  add_le_add_left a c hac d := (b.dominanceLE_add_iff_right a c d).mpr hac

/-- Ordered cancellativity of `DominanceWeight b`. -/
instance instIsOrderedCancelAddMonoid (b : P.Base) :
    IsOrderedCancelAddMonoid (DominanceWeight b) :=
  inferInstance

end DominanceWeight

end DominanceOrder

end RootPairing

/-! ### Unitriangular formal characters and linear independence in `AddMonoidAlgebra` -/

namespace AddMonoidAlgebra

section UnitriangularDefs

variable {R Λ : Type*} [Semiring R] [Preorder Λ]

/-- An element `χ : AddMonoidAlgebra R Λ` is **unitriangularly supported below `lam`** if its
coefficient function `χ.coeff : Λ →₀ R` is unitriangularly supported below `lam`, i.e.,
`χ.coeff lam = 1` and `∀ μ ∈ χ.coeff.support, μ ≤ lam`. -/
def IsUnitriangularBelow (lam : Λ) (χ : AddMonoidAlgebra R Λ) : Prop :=
  Finsupp.IsUnitriangularBelow lam χ.coeff

theorem isUnitriangularBelow_def (lam : Λ) (χ : AddMonoidAlgebra R Λ) :
    IsUnitriangularBelow lam χ = Finsupp.IsUnitriangularBelow lam χ.coeff :=
  rfl

@[simp, grind =]
theorem isUnitriangularBelow_iff (lam : Λ) (χ : AddMonoidAlgebra R Λ) :
    IsUnitriangularBelow lam χ ↔ χ.coeff lam = 1 ∧ ∀ μ ∈ χ.coeff.support, μ ≤ lam :=
  Iff.rfl

/-- Equivalence between `AddMonoidAlgebra.IsUnitriangularBelow` and `Finsupp.IsUnitriangularBelow`
on `χ.coeff`. -/
theorem isUnitriangularBelow_coeff_iff (lam : Λ) (χ : AddMonoidAlgebra R Λ) :
    Finsupp.IsUnitriangularBelow lam χ.coeff ↔ IsUnitriangularBelow lam χ :=
  Iff.rfl

/-- Leading coefficient `χ.coeff lam = 1` of a unitriangular formal character. -/
theorem IsUnitriangularBelow.coeff_self {lam : Λ} {χ : AddMonoidAlgebra R Λ}
    (h : IsUnitriangularBelow lam χ) : χ.coeff lam = 1 :=
  h.1

/-- Support bound `μ ≤ lam` for any `μ ∈ χ.coeff.support`. -/
theorem IsUnitriangularBelow.le_of_mem_support {lam μ : Λ} {χ : AddMonoidAlgebra R Λ}
    (h : IsUnitriangularBelow lam χ) (hμ : μ ∈ χ.coeff.support) : μ ≤ lam :=
  h.2 μ hμ

/-- Nonzero coefficient bound `χ.coeff μ ≠ 0 → μ ≤ lam`. -/
theorem IsUnitriangularBelow.le_of_coeff_ne_zero {lam μ : Λ} {χ : AddMonoidAlgebra R Λ}
    (h : IsUnitriangularBelow lam χ) (hμ : χ.coeff μ ≠ 0) : μ ≤ lam :=
  Finsupp.IsUnitriangularBelow.le_of_ne_zero h hμ

/-- Vanishing outside the downward cone: `¬ μ ≤ lam → χ.coeff μ = 0`. -/
theorem IsUnitriangularBelow.coeff_eq_zero_of_not_le {lam μ : Λ} {χ : AddMonoidAlgebra R Λ}
    (h : IsUnitriangularBelow lam χ) (hμ : ¬ μ ≤ lam) : χ.coeff μ = 0 :=
  Finsupp.IsUnitriangularBelow.eq_zero_of_not_le h hμ

/-- Over a nontrivial semiring `R`, `lam ∈ χ.coeff.support` whenever `χ` is unitriangular below
`lam`. -/
theorem IsUnitriangularBelow.mem_support_self [Nontrivial R] {lam : Λ}
    {χ : AddMonoidAlgebra R Λ} (h : IsUnitriangularBelow lam χ) :
    lam ∈ χ.coeff.support :=
  Finsupp.IsUnitriangularBelow.mem_support_self h

/-- Over a nontrivial semiring `R`, any unitriangular formal character is nonzero. -/
theorem IsUnitriangularBelow.ne_zero [Nontrivial R] {lam : Λ}
    {χ : AddMonoidAlgebra R Λ} (h : IsUnitriangularBelow lam χ) : χ ≠ 0 :=
  fun h0 ↦ Finsupp.IsUnitriangularBelow.ne_zero h (by rw [h0, coeff_zero])

/-- Every basis monomial `single lam 1` in `AddMonoidAlgebra R Λ` is unitriangularly supported
below `lam`. -/
theorem isUnitriangularBelow_single_one (lam : Λ) :
    IsUnitriangularBelow lam (single lam (1 : R)) :=
  Finsupp.isUnitriangularBelow_single_one lam

/-- A family `χ : Λ → AddMonoidAlgebra R Λ` is a **highest-weight character system** over
`Ω : Set Λ` if `χ lam` is unitriangularly supported below `lam` for every `lam ∈ Ω`. -/
def IsHighestWeightCharOn (Ω : Set Λ) (χ : Λ → AddMonoidAlgebra R Λ) : Prop :=
  ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam)

theorem isHighestWeightCharOn_def (Ω : Set Λ) (χ : Λ → AddMonoidAlgebra R Λ) :
    IsHighestWeightCharOn Ω χ = ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam) :=
  rfl

@[simp, grind =]
theorem isHighestWeightCharOn_iff (Ω : Set Λ) (χ : Λ → AddMonoidAlgebra R Λ) :
    IsHighestWeightCharOn Ω χ ↔ ∀ lam ∈ Ω, IsUnitriangularBelow lam (χ lam) :=
  Iff.rfl

theorem isHighestWeightCharOn_coeff_iff (Ω : Set Λ) (χ : Λ → AddMonoidAlgebra R Λ) :
    Finsupp.IsHighestWeightCharOn Ω (fun lam ↦ (χ lam).coeff) ↔ IsHighestWeightCharOn Ω χ :=
  Iff.rfl

/-- Monotonicity of `IsHighestWeightCharOn` in the indexing set `Ω₁ ⊆ Ω₂`. -/
theorem IsHighestWeightCharOn.mono {Ω₁ Ω₂ : Set Λ} {χ : Λ → AddMonoidAlgebra R Λ}
    (hsub : Ω₁ ⊆ Ω₂) (h : IsHighestWeightCharOn Ω₂ χ) : IsHighestWeightCharOn Ω₁ χ :=
  fun lam hlam ↦ h lam (hsub hlam)

end UnitriangularDefs

section LinearIndependenceAndTransition

variable {Λ : Type*} [PartialOrder Λ]

/-- Uniqueness of the highest weight `lam` for `AddMonoidAlgebra.IsUnitriangularBelow` over a
nontrivial semiring `R`. -/
theorem IsUnitriangularBelow.eq_of_isUnitriangularBelow {R : Type*} [Semiring R] [Nontrivial R]
    {lam₁ lam₂ : Λ} {χ : AddMonoidAlgebra R Λ}
    (h₁ : IsUnitriangularBelow lam₁ χ) (h₂ : IsUnitriangularBelow lam₂ χ) :
    lam₁ = lam₂ :=
  Finsupp.IsUnitriangularBelow.eq_of_isUnitriangularBelow h₁ h₂

/-- **Maximal-weight leading coefficient theorem**: for a highest-weight character system `χ` on
`Ω ⊆ Λ` in `AddMonoidAlgebra R Λ` over a semiring `R`, any finite subset `S` with `↑S ⊆ Ω`, and
coefficients `c : Λ → R` with `{lam ∈ S | c lam ≠ 0}` nonempty, there exists a `≤`-maximal element
`lam_max` among `{lam ∈ S | c lam ≠ 0}` such that
`(∑ lam ∈ S, c lam • χ lam).coeff lam_max = c lam_max ≠ 0`. -/
theorem exists_maximal_coeff_sum_eq_of_isHighestWeightCharOn {R : Type*} [Semiring R]
    {Ω : Set Λ} {χ : Λ → AddMonoidAlgebra R Λ} (hχ : IsHighestWeightCharOn Ω χ)
    {S : Finset Λ} (hS : (S : Set Λ) ⊆ Ω) {c : Λ → R} (hne : ∃ lam ∈ S, c lam ≠ 0) :
    ∃ lam_max ∈ S,
      Maximal (fun lam ↦ lam ∈ S ∧ c lam ≠ 0) lam_max ∧
      (∑ lam ∈ S, c lam • χ lam).coeff lam_max = c lam_max ∧
      c lam_max ≠ 0 := by
  obtain ⟨lam_max, hmemS, hmax, heval, hc_ne⟩ :=
    Finsupp.exists_maximal_apply_sum_eq_of_isHighestWeightCharOn (χ := fun lam ↦ (χ lam).coeff)
      hχ hS hne
  refine ⟨lam_max, hmemS, hmax, ?_, hc_ne⟩
  rw [coeff_sum]
  simpa only [coeff_smul] using heval

/-- **`R`-linear independence of highest-weight formal characters** in `AddMonoidAlgebra R Λ` over
any ring `R` and partial order `Λ`. -/
theorem linearIndependent_of_isHighestWeightCharOn {R : Type*} [Ring R]
    {Ω : Set Λ} {χ : Λ → AddMonoidAlgebra R Λ} (hχ : IsHighestWeightCharOn Ω χ) :
    LinearIndependent R (fun lam : Ω ↦ χ lam) := by
  have hli := Finsupp.linearIndependent_of_isHighestWeightCharOn (R := R)
    (χ := fun lam ↦ (χ lam).coeff) hχ
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hsum i hi
  apply hli s g _ i hi
  have hcoeff := congrArg coeff hsum
  simpa only [coeff_sum, coeff_smul, coeff_zero] using hcoeff

/-- **`ℤ`-linear independence of highest-weight formal characters** in `AddMonoidAlgebra ℤ Λ`. -/
theorem linearIndependent_int_of_isHighestWeightCharOn {Ω : Set Λ}
    {χ : Λ → AddMonoidAlgebra ℤ Λ} (hχ : IsHighestWeightCharOn Ω χ) :
    LinearIndependent ℤ (fun lam : Ω ↦ χ lam) :=
  linearIndependent_of_isHighestWeightCharOn hχ

/-- **Unitriangular basis transition** in `AddMonoidAlgebra R Λ` over any ring `R`:
between two highest-weight character systems `χ` and `η` on `Ω` where each `η lam` lies in the
`R`-span of `(χ μ)_{μ ∈ Ω}`, the unique finitely supported expansion coefficients `a : Ω →₀ R` of
`η lam` satisfy `a ⟨lam, hlam⟩ = 1` and `∀ μ ∈ a.support, (μ : Λ) ≤ lam`. -/
theorem existsUnique_transition_of_isHighestWeightCharOn {R : Type*} [Ring R]
    {Ω : Set Λ} {χ η : Λ → AddMonoidAlgebra R Λ} (hχ : IsHighestWeightCharOn Ω χ)
    (hη : IsHighestWeightCharOn Ω η)
    (hspan : ∀ lam ∈ Ω, η lam ∈ Submodule.span R (Set.range fun μ : Ω ↦ χ μ))
    {lam : Λ} (hlam : lam ∈ Ω) :
    ∃! a : Ω →₀ R, (a.sum fun μ c ↦ c • χ μ) = η lam ∧
      a ⟨lam, hlam⟩ = 1 ∧ ∀ μ ∈ a.support, (μ : Λ) ≤ lam := by
  have hspan' : ∀ ν ∈ Ω, (η ν).coeff ∈
      Submodule.span R (Set.range fun μ : Ω ↦ (χ μ).coeff) := by
    intro ν hν
    obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ν hν)
    refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨b, ?_⟩
    have hc := congrArg coeff hb
    simpa only [coeff_finsuppSum, coeff_smul] using hc
  obtain ⟨a, ⟨ha, hself, hle⟩, huniq⟩ :=
    Finsupp.existsUnique_transition_of_isHighestWeightCharOn (R := R) hχ hη hspan' hlam
  have hexp : ∀ b : Ω →₀ R, (b.sum fun μ c ↦ c • χ μ) = η lam ↔
      (b.sum fun μ c ↦ c • (χ μ).coeff) = (η lam).coeff := by
    intro b
    rw [← coeff_inj, coeff_finsuppSum]
    simp only [coeff_smul]
  refine ⟨a, ⟨(hexp a).mpr ha, hself, hle⟩, fun b hb ↦ huniq b ⟨(hexp b).mp hb.1, hb.2.1, hb.2.2⟩⟩

/-- **`ℤ`-linear unitriangular basis transition** in `AddMonoidAlgebra ℤ Λ`. -/
theorem existsUnique_transition_int_of_isHighestWeightCharOn {Ω : Set Λ}
    {χ η : Λ → AddMonoidAlgebra ℤ Λ} (hχ : IsHighestWeightCharOn Ω χ)
    (hη : IsHighestWeightCharOn Ω η)
    (hspan : ∀ lam ∈ Ω, η lam ∈ Submodule.span ℤ (Set.range fun μ : Ω ↦ χ μ))
    {lam : Λ} (hlam : lam ∈ Ω) :
    ∃! a : Ω →₀ ℤ, (a.sum fun μ c ↦ c • χ μ) = η lam ∧
      a ⟨lam, hlam⟩ = 1 ∧ ∀ μ ∈ a.support, (μ : Λ) ≤ lam :=
  existsUnique_transition_of_isHighestWeightCharOn hχ hη hspan hlam

end LinearIndependenceAndTransition

end AddMonoidAlgebra
