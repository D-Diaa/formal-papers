module

public import PaperLib.Combinatorics.Enumerative.FriezePartition.Basic
public import PaperLib.Combinatorics.Enumerative.PartialPartition
public import Mathlib.Logic.Equiv.Fin.Rotate

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Order.Partition.Finpartition

/-!
# Permutation Actions and Stabilization Characterization via Friezes

Permutation actions on `PartialFinpartition`, characterization and enumeration of
permutation-stabilized and block-fixed partial partitions via cycle-quotient friezes, and concrete
non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`.

## Main declarations

- `PartialFinpartition.ofLE`, `PartialFinpartition.instMulActionPerm`,
  `PartialFinpartition.smul_parts`, `PartialFinpartition.mem_smul_parts_iff`,
  `PartialFinpartition.card_smul_parts`, `PartialFinpartition.smul_empty`,
  `PartialFinpartition.isBlockFixed_smul`, `PartialFinpartition.IsBlockFixed.smul_eq`,
  `PartialFinpartition.isSymm_prodCongr`: permutation action on partial finite partitions and
  equivariance of block-fixing and swap symmetry.
- `Equiv.Perm.frieze_stabilized`, `Equiv.Perm.frieze_isBlockFixed_iff`: stabilization and
  block-fixing characterization of friezes in `PartialFinpartition`.
- `PartialFinpartition.IsAdmissibleModuli`, `PartialFinpartition.stabilizedEquivFriezeData`,
  `PartialFinpartition.card_filter_smul_eq`,
  `PartialFinpartition.card_filter_smul_eq_and_card_parts_eq`,
  `PartialFinpartition.blockFixedEquivCycleQuotient`,
  `PartialFinpartition.card_filter_isBlockFixed_card_parts_eq`,
  `PartialFinpartition.card_filter_isBlockFixed`: exact frieze characterization and enumeration
  of stabilized and block-fixed partial partitions.
- `PartialFinpartition.friezePartition_witnesses`: concrete non-vacuity and sharpness witnesses on
  `Fin 2` and `Fin 3`.
-/

public section

open scoped Finset Equiv.Perm

/-! ### Permutation action on `PartialFinpartition` -/

namespace PartialFinpartition

section OfLE

variable {α : Type*} [DecidableEq α]

/-- Embed a partial finite partition of `s` into a partial finite partition of any superset `t ≥ s`
with the same blocks. -/
@[expose, simps]
def ofLE {s t : Finset α} (h : s ≤ t) (P : PartialFinpartition s) : PartialFinpartition t where
  parts := P.parts
  supIndep := P.supIndep
  sup_le := P.sup_le.trans h
  bot_notMem := P.bot_notMem

end OfLE

section PermAction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Left permutation action of `Equiv.Perm α` on partial finite partitions of `Finset.univ`,
transporting each block by `Finset.image π`. -/
instance instMulActionPerm :
    MulAction (Equiv.Perm α) (PartialFinpartition (Finset.univ : Finset α)) where
  smul π P :=
    { parts := P.parts.image (Finset.image π)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
        exact (Finset.disjoint_image π.injective).2
          (P.disjoint hB₁ hB₂ fun h ↦ hne (congrArg (Finset.image π) h))
      sup_le := Finset.subset_univ _
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]
        rintro ⟨B, hB, hBe⟩
        exact P.ne_empty hB (Finset.image_eq_empty.1 hBe) }
  one_smul P := ext_parts fun B ↦ by
    change B ∈ P.parts.image (Finset.image (1 : Equiv.Perm α)) ↔ B ∈ P.parts
    simp [Equiv.Perm.coe_one]
  mul_smul π σ P := ext_parts fun B ↦ by
    change B ∈ P.parts.image (Finset.image (π * σ)) ↔
      B ∈ (P.parts.image (Finset.image σ)).image (Finset.image π)
    simp only [Finset.mem_image, Equiv.Perm.coe_mul]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A.image σ, ⟨A, hA, rfl⟩, Finset.image_image⟩
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, Finset.image_image.symm⟩

/-- Definitional unfolding of the parts of `π • P`. -/
@[simp, grind =]
theorem smul_parts (π : Equiv.Perm α) (P : PartialFinpartition (Finset.univ : Finset α)) :
    (π • P).parts = P.parts.image (Finset.image π) := rfl

/-- Block membership in `π • P` means the inverse image lies in `P.parts`. -/
theorem mem_smul_parts_iff (π : Equiv.Perm α)
    (P : PartialFinpartition (Finset.univ : Finset α)) (B : Finset α) :
    B ∈ (π • P).parts ↔ B.image (π⁻¹ : Equiv.Perm α) ∈ P.parts := by
  rw [smul_parts, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨B.image (π⁻¹ : Equiv.Perm α), h, ?_⟩⟩
  · rintro ⟨A, hA, rfl⟩
    rw [Finset.image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
      Finset.image_id]
    exact hA
  · rw [Finset.image_image, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
      Finset.image_id]

/-- The permutation action preserves the number of blocks of a partial finite partition. -/
theorem card_smul_parts (π : Equiv.Perm α) (P : PartialFinpartition (Finset.univ : Finset α)) :
    #(π • P).parts = #P.parts := by
  rw [smul_parts]
  exact Finset.card_image_of_injective _ (Finset.image_injective π.injective)

/-- Every permutation fixes the empty partial partition. -/
@[simp]
theorem smul_empty (π : Equiv.Perm α) :
    π • PartialFinpartition.empty (Finset.univ : Finset α) =
      PartialFinpartition.empty Finset.univ :=
  ext_parts fun B ↦ by simp [smul_parts]

/-- A transported partition `π • P` is block-fixed under `σ` if and only if `P` is block-fixed
under the conjugate `π⁻¹ * σ * π`. -/
theorem isBlockFixed_smul (π σ : Equiv.Perm α)
    (P : PartialFinpartition (Finset.univ : Finset α)) :
    (π • P).IsBlockFixed σ ↔ P.IsBlockFixed (π⁻¹ * σ * π) := by
  simp only [isBlockFixed_iff, smul_parts, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun B _ ↦ ?_
  have hinj := Finset.image_injective π.injective
  have h1 : (B.image π).image σ = B.image (σ * π : Equiv.Perm α) := by
    rw [Finset.image_image]; rfl
  have h2 : (B.image (π⁻¹ * σ * π : Equiv.Perm α)).image π = B.image (σ * π : Equiv.Perm α) := by
    rw [Finset.image_image]; congr 1; ext x; simp
  rw [h1, ← h2]
  exact hinj.eq_iff

/-- Every block-fixed partial partition is stabilized by `π`. -/
theorem IsBlockFixed.smul_eq {π : Equiv.Perm α}
    {P : PartialFinpartition (Finset.univ : Finset α)} (h : P.IsBlockFixed π) :
    π • P = P := by
  ext B
  rw [smul_parts, Finset.mem_image]
  exact ⟨fun ⟨A, hA, hAB⟩ ↦ hAB ▸ (h A hA).symm ▸ hA, fun hB ↦ ⟨B, hB, h B hB⟩⟩

/-- Swap symmetry on `α × α` is invariant under the diagonal action `Equiv.prodCongr π π`. -/
theorem isSymm_prodCongr (π : Equiv.Perm α)
    (P : PartialFinpartition (Finset.univ : Finset (α × α))) :
    (Equiv.prodCongr π π • P).IsSymm ↔ P.IsSymm := by
  rw [isSymm_iff_isBlockFixed, isSymm_iff_isBlockFixed, isBlockFixed_smul]
  have hconj : (Equiv.prodCongr π π)⁻¹ * Equiv.prodComm α α * Equiv.prodCongr π π =
      Equiv.prodComm α α := by ext ⟨x, y⟩ <;> simp
  rw [hconj]

end PermAction

end PartialFinpartition

namespace Equiv.Perm

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Lifting a frieze partition to `PartialFinpartition Finset.univ` is fixed by `π • ·`. -/
theorem frieze_stabilized (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty)
    (d : ℕ) (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.1) :
    π • ((frieze π G hG d hd hdiv E hE).toPartialFinpartition.ofLE (Finset.subset_univ _)) =
      (frieze π G hG d hd hdiv E hE).toPartialFinpartition.ofLE (Finset.subset_univ _) := by
  ext B
  simp only [PartialFinpartition.smul_parts, PartialFinpartition.ofLE_parts,
    Finpartition.toPartialFinpartition_parts]
  rw [frieze_stabilized_parts]

/-- A frieze of modulus `d` is block-fixed under `π` if and only if `d = 1`. -/
theorem frieze_isBlockFixed_iff (π : Perm Y) (G : Finset (CycleQuotient π)) (hG : G.Nonempty)
    (d : ℕ) (hd : 0 < d) (hdiv : ∀ Γ ∈ G, d ∣ cycleLen π Γ) (E : G → Y)
    (hE : ∀ Γ : G, Quotient.mk (SameCycle.setoid π) (E Γ) = Γ.1) :
    ((frieze π G hG d hd hdiv E hE).toPartialFinpartition).IsBlockFixed π ↔ d = 1 := by
  rw [PartialFinpartition.isBlockFixed_iff]
  simp only [Finpartition.toPartialFinpartition_parts, frieze_parts, Finset.mem_image,
    Finset.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have h0 := h 0 hd
    rw [image_friezeBlock hd hdiv hE 0] at h0
    by_contra hd1
    have h1lt : 1 < d := by omega
    have h01 := friezeBlock_injOn hG hd hdiv hE
      (Finset.mem_coe.2 (Finset.mem_range.2 h1lt))
      (Finset.mem_coe.2 (Finset.mem_range.2 hd)) (by rwa [Nat.mod_eq_of_lt h1lt] at h0)
    omega
  · rintro rfl i hi
    have hi0 : i = 0 := by omega
    subst hi0; rw [image_friezeBlock hd hdiv hE 0, Nat.mod_one]

end Equiv.Perm

/-! ### Characterization and enumeration of permutation-stabilized partial partitions -/

namespace PartialFinpartition

section StabilizedCharacterization

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A modulus assignment `d : Finset (CycleQuotient π) → ℕ` is admissible for a partial partition
`G` of `CycleQuotient π` if `d B` is a positive common divisor of `{cycleLen π Γ | Γ ∈ B}` for
each `B ∈ G.parts` and `d B = 0` outside `G.parts`. -/
@[expose]
def IsAdmissibleModuli (π : Equiv.Perm Y)
    (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
    (d : Finset (Equiv.Perm.CycleQuotient π) → ℕ) : Prop :=
  (∀ B ∈ G.parts, 0 < d B ∧ ∀ Γ ∈ B, d B ∣ Equiv.Perm.cycleLen π Γ) ∧
    (∀ B, B ∉ G.parts → d B = 0)

/-- Definitional unfolding of `PartialFinpartition.IsAdmissibleModuli`. -/
theorem isAdmissibleModuli_def (π : Equiv.Perm Y)
    (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
    (d : Finset (Equiv.Perm.CycleQuotient π) → ℕ) :
    IsAdmissibleModuli π G d =
      ((∀ B ∈ G.parts, 0 < d B ∧ ∀ Γ ∈ B, d B ∣ Equiv.Perm.cycleLen π Γ) ∧
        (∀ B, B ∉ G.parts → d B = 0)) := rfl

/-- Fintype instance on admissible modulus assignments for `G`. -/
noncomputable instance instFintypeAdmissibleModuli (π : Equiv.Perm Y)
    (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))) :
    Fintype {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d} := by
  classical
  let bound (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d})
      (B : Finset (Equiv.Perm.CycleQuotient π)) : d.1 B < Fintype.card Y + 1 := by
    by_cases hB : B ∈ G.parts
    · obtain ⟨Γ, hΓ⟩ := G.nonempty_of_mem_parts hB
      exact ((Nat.le_of_dvd (Equiv.Perm.cycleLen_pos π Γ) ((d.2.1 B hB).2 Γ hΓ)).trans
        (Equiv.Perm.cycleLen_le_card π Γ)).trans_lt (Nat.lt_succ_self _)
    · rw [d.2.2 B hB]; exact Nat.zero_lt_succ _
  exact Fintype.ofInjective (fun d B ↦ (⟨d.1 B, bound d B⟩ : Fin (Fintype.card Y + 1)))
    fun _ _ h ↦ Subtype.ext (funext fun B ↦ congrArg Fin.val (congrFun h B))

private noncomputable def permOnParts {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P) : Equiv.Perm P.parts where
  toFun Q := ⟨Q.1.image π, by
    have hmem : Q.1.image π ∈ (π • P).parts := by
      rw [smul_parts]; exact Finset.mem_image_of_mem _ Q.2
    rwa [hP] at hmem⟩
  invFun Q := ⟨Q.1.image (π⁻¹ : Equiv.Perm Y), (mem_smul_parts_iff π P Q.1).1 (hP.symm ▸ Q.2)⟩
  left_inv Q := Subtype.ext <| by
    dsimp only; rw [Finset.image_image, ← Equiv.Perm.coe_mul, inv_mul_cancel,
      Equiv.Perm.coe_one, Finset.image_id]
  right_inv Q := Subtype.ext <| by
    dsimp only; rw [Finset.image_image, ← Equiv.Perm.coe_mul, mul_inv_cancel,
      Equiv.Perm.coe_one, Finset.image_id]

private lemma permOnParts_pow_coe {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Q : P.parts) (k : ℕ) : ((permOnParts hP ^ k) Q).1 = Q.1.image (π ^ k : Equiv.Perm Y) := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hstep : (permOnParts hP ((permOnParts hP ^ k) Q)).1 =
        ((permOnParts hP ^ k) Q).1.image π := rfl
    rw [hstep, ih, Finset.image_image]
    congr 1; ext x; simp [pow_succ']

private lemma cycleUnion_perm_inv {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Δ : Equiv.Perm.CycleQuotient (permOnParts hP)) :
    let R := (Equiv.Perm.cycleFinset (permOnParts hP) Δ).biUnion Subtype.val
    ∀ y : Y, π y ∈ R ↔ y ∈ R := by
  intro R y
  simp only [R, Finset.mem_biUnion, Equiv.Perm.mem_cycleFinset]
  constructor
  · rintro ⟨Q, hQ, hyQ⟩
    refine ⟨(permOnParts hP)⁻¹ Q, ?_, ?_⟩
    · rw [← hQ, Quotient.sound (Equiv.Perm.sameCycle_inv.1
        (Equiv.Perm.sameCycle_apply_left.2 (.refl (permOnParts hP)⁻¹ Q)))]
    · change y ∈ Q.1.image (π⁻¹ : Equiv.Perm Y)
      exact Finset.mem_image.2 ⟨π y, hyQ, by simp⟩
  · rintro ⟨Q, hQ, hyQ⟩
    refine ⟨permOnParts hP Q, ?_, Finset.mem_image_of_mem π hyQ⟩
    rw [← hQ, Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ Q))]

private noncomputable def orbitBlock {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Δ : Equiv.Perm.CycleQuotient (permOnParts hP)) : Finset (Equiv.Perm.CycleQuotient π) :=
  ((Equiv.Perm.cycleFinset (permOnParts hP) Δ).biUnion Subtype.val).image
    (Quotient.mk (Equiv.Perm.SameCycle.setoid π))

private lemma biUnion_orbitBlock {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Δ : Equiv.Perm.CycleQuotient (permOnParts hP)) :
    (orbitBlock hP Δ).biUnion (Equiv.Perm.cycleFinset π) =
      (Equiv.Perm.cycleFinset (permOnParts hP) Δ).biUnion Subtype.val := by
  let R := (Equiv.Perm.cycleFinset (permOnParts hP) Δ).biUnion Subtype.val
  have hR_inv : ∀ y : Y, π y ∈ R ↔ y ∈ R := cycleUnion_perm_inv hP Δ
  have hR_inv' : ∀ y : Y, π⁻¹ y ∈ R ↔ y ∈ R := fun y ↦ by
    simpa using (hR_inv (π⁻¹ y)).symm
  have hR_zpow : ∀ (k : ℤ) (y : Y), (π ^ k) y ∈ R ↔ y ∈ R := fun k y ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hR_inv, ih]
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, hR_inv', ih]
  ext y
  change y ∈ (R.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).biUnion
    (Equiv.Perm.cycleFinset π) ↔ y ∈ R
  simp only [Finset.mem_biUnion, Finset.mem_image, Equiv.Perm.mem_cycleFinset]
  constructor
  · rintro ⟨_, ⟨x, hxR, rfl⟩, hyx⟩
    obtain ⟨k, rfl⟩ := Quotient.exact hyx.symm
    exact (hR_zpow k x).2 hxR
  · intro hyR
    exact ⟨Quotient.mk _ y, ⟨y, hyR, rfl⟩, rfl⟩

private lemma orbitBlock_nonempty {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Δ : Equiv.Perm.CycleQuotient (permOnParts hP)) : (orbitBlock hP Δ).Nonempty := by
  obtain ⟨Q, hQ⟩ := Equiv.Perm.cycleFinset_nonempty (permOnParts hP) Δ
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts Q.2
  exact ⟨Quotient.mk _ y, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨Q, hQ, hy⟩)⟩

private lemma disjoint_orbitBlock_of_ne {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    {Δ₁ Δ₂ : Equiv.Perm.CycleQuotient (permOnParts hP)} (h : Δ₁ ≠ Δ₂) :
    Disjoint (orbitBlock hP Δ₁) (orbitBlock hP Δ₂) := by
  rw [Finset.disjoint_left]
  intro Γ h₁ h₂
  obtain ⟨y, hyΓ⟩ := Equiv.Perm.cycleFinset_nonempty π Γ
  have hy₁ : y ∈ (orbitBlock hP Δ₁).biUnion (Equiv.Perm.cycleFinset π) :=
    Finset.mem_biUnion.2 ⟨Γ, h₁, hyΓ⟩
  have hy₂ : y ∈ (orbitBlock hP Δ₂).biUnion (Equiv.Perm.cycleFinset π) :=
    Finset.mem_biUnion.2 ⟨Γ, h₂, hyΓ⟩
  rw [biUnion_orbitBlock] at hy₁ hy₂
  obtain ⟨Q₁, hQ₁, hyQ₁⟩ := Finset.mem_biUnion.1 hy₁
  obtain ⟨Q₂, hQ₂, hyQ₂⟩ := Finset.mem_biUnion.1 hy₂
  have hQeq : Q₁ = Q₂ := Subtype.ext (P.eq_of_mem_parts Q₁.2 Q₂.2 hyQ₁ hyQ₂)
  exact Finset.disjoint_left.1 (Equiv.Perm.disjoint_cycleFinset_of_ne h) hQ₁ (hQeq ▸ hQ₂)

private lemma orbitBlock_injective {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P) :
    Function.Injective (orbitBlock hP) := by
  intro Δ₁ Δ₂ hEq
  by_contra hne
  obtain ⟨Γ, hΓ⟩ := orbitBlock_nonempty hP Δ₁
  exact Finset.disjoint_left.1 (disjoint_orbitBlock_of_ne hP hne) hΓ (hEq ▸ hΓ)

private noncomputable def orbitFriezeOn {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (Δ : Equiv.Perm.CycleQuotient (permOnParts hP))
    (B : Finset (Equiv.Perm.CycleQuotient π)) (hB : orbitBlock hP Δ = B) :
    {F : Finpartition (B.biUnion (Equiv.Perm.cycleFinset π)) //
      F.parts = (Equiv.Perm.cycleFinset (permOnParts hP) Δ).image Subtype.val ∧
      Equiv.Perm.IsFriezeOf π B (Equiv.Perm.cycleLen (permOnParts hP) Δ) F} := by
  classical
  let σ := permOnParts hP
  let d := Equiv.Perm.cycleLen σ Δ
  have hBR : B.biUnion (Equiv.Perm.cycleFinset π) =
      (Equiv.Perm.cycleFinset σ Δ).biUnion Subtype.val := hB ▸ biUnion_orbitBlock hP Δ
  have hB_ne : B.Nonempty := hB ▸ orbitBlock_nonempty hP Δ
  have hd_pos : 0 < d := Equiv.Perm.cycleLen_pos σ Δ
  let Q₀ := (Equiv.Perm.cycleFinset_nonempty σ Δ).choose
  have hQ₀ : Q₀ ∈ Equiv.Perm.cycleFinset σ Δ := (Equiv.Perm.cycleFinset_nonempty σ Δ).choose_spec
  have hQ₀_cyc : ∀ Γ ∈ B, (Q₀.1 ∩ Equiv.Perm.cycleFinset π Γ).Nonempty := by
    intro Γ hΓ; rw [← hB] at hΓ
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.1 hΓ
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.1 hxR
    obtain ⟨i, ⟨_, hiQ⟩, -⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq hQ hQ₀
    have hmemQ₀ : (π ^ i) x ∈ Q₀.1 := by
      rw [← hiQ, permOnParts_pow_coe]; exact Finset.mem_image_of_mem _ hxQ
    exact ⟨(π ^ i) x, Finset.mem_inter.2 ⟨hmemQ₀,
      (Equiv.Perm.pow_apply_mem_cycleFinset_iff π _ i x).2 (Equiv.Perm.mem_cycleFinset.2 rfl)⟩⟩
  let E : B → Y := fun Γ ↦ (hQ₀_cyc Γ.1 Γ.2).choose
  have hEQ₀ : ∀ Γ : B, E Γ ∈ Q₀.1 := fun Γ ↦ (Finset.mem_inter.1 (hQ₀_cyc Γ.1 Γ.2).choose_spec).1
  have hE : ∀ Γ : B, Quotient.mk (Equiv.Perm.SameCycle.setoid π) (E Γ) = Γ.1 := fun Γ ↦
    Equiv.Perm.mem_cycleFinset.1 (Finset.mem_inter.1 (hQ₀_cyc Γ.1 Γ.2).choose_spec).2
  have hQ₀_div : ∀ Γ : B, ∀ k : ℕ, (π ^ k) (E Γ) ∈ Q₀.1 → d ∣ k := fun Γ k hkQ₀ ↦ by
    have hmem : (π ^ k) (E Γ) ∈ ((σ ^ k) Q₀).1 := by
      rw [permOnParts_pow_coe]; exact Finset.mem_image_of_mem _ (hEQ₀ Γ)
    exact ((Equiv.Perm.isCycleOn_cycleFinset σ Δ).pow_apply_eq hQ₀).1
      (Subtype.ext (P.eq_of_mem_parts ((σ ^ k) Q₀).2 Q₀.2 hmem hkQ₀))
  have hdiv : ∀ Γ ∈ B, d ∣ Equiv.Perm.cycleLen π Γ := fun Γ hΓ ↦ hQ₀_div ⟨Γ, hΓ⟩ _ <| by
    rw [Equiv.Perm.pow_cycleLen_apply (Equiv.Perm.mem_cycleFinset.2 (hE ⟨Γ, hΓ⟩))]; exact hEQ₀ _
  let F := Equiv.Perm.frieze π B hB_ne d hd_pos hdiv E hE
  have hpow_block : ∀ i : ℕ, ((σ ^ i) Q₀).1 = Equiv.Perm.friezeBlock π B d E i := fun i ↦ by
    rw [permOnParts_pow_coe]; ext y; constructor
    · intro hy
      obtain ⟨x, hxQ₀, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨Γ, hΓ, hxΓ⟩ := Finset.mem_biUnion.1
        (hBR.symm ▸ Finset.mem_biUnion.2 ⟨Q₀, hQ₀, hxQ₀⟩)
      obtain ⟨k, ⟨_, hkx⟩, -⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq
        (Equiv.Perm.mem_cycleFinset.2 (hE ⟨Γ, hΓ⟩)) hxΓ
      obtain ⟨q, rfl⟩ := hQ₀_div ⟨Γ, hΓ⟩ k (hkx ▸ hxQ₀)
      have hq_lt : q < Equiv.Perm.cycleLen π Γ / d :=
        Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_div_cancel' (hdiv Γ hΓ)])
      refine Finset.mem_biUnion.2 ⟨⟨Γ, hΓ⟩, Finset.mem_attach _ _,
        Finset.mem_image.2 ⟨q, Finset.mem_range.2 hq_lt, ?_⟩⟩
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hkx]
    · intro hy
      simp only [Equiv.Perm.friezeBlock_def, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_image, Finset.mem_range] at hy
      obtain ⟨Γ, q, -, rfl⟩ := hy
      have hmem_dq : (π ^ (d * q)) (E Γ) ∈ ((σ ^ (d * q)) Q₀).1 := by
        rw [permOnParts_pow_coe]; exact Finset.mem_image_of_mem _ (hEQ₀ Γ)
      have hfix : (σ ^ (d * q)) Q₀ = Q₀ :=
        ((Equiv.Perm.isCycleOn_cycleFinset σ Δ).pow_apply_eq hQ₀).2 (dvd_mul_right d q)
      rw [hfix] at hmem_dq
      exact Finset.mem_image.2 ⟨(π ^ (d * q)) (E Γ), hmem_dq, by
        rw [add_comm, pow_add, Equiv.Perm.mul_apply]⟩
  have hF_parts : F.parts = (Equiv.Perm.cycleFinset σ Δ).image Subtype.val := by
    ext A; simp only [F, Equiv.Perm.frieze_parts, Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨(σ ^ i) Q₀, (Equiv.Perm.pow_apply_mem_cycleFinset_iff σ Δ i Q₀).2 hQ₀, hpow_block i⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨i, ⟨hi, hiQ⟩, -⟩ := Equiv.Perm.existsUnique_lt_cycleLen_pow_eq hQ₀ hQ
      exact ⟨i, hi, (hpow_block i).symm.trans (congrArg Subtype.val hiQ)⟩
  exact ⟨F, hF_parts, ⟨hB_ne, hd_pos, hdiv, E, hE, rfl⟩⟩

private lemma biUnion_cycleFinset_inj {π : Equiv.Perm Y} :
    Function.Injective (fun B : Finset (Equiv.Perm.CycleQuotient π) ↦
      B.biUnion (Equiv.Perm.cycleFinset π)) := by
  intro B₁ B₂ hEq; dsimp only at hEq; ext Γ
  obtain ⟨y, hy⟩ := Equiv.Perm.cycleFinset_nonempty π Γ
  have hiff (B : Finset (Equiv.Perm.CycleQuotient π)) :
      Γ ∈ B ↔ y ∈ B.biUnion (Equiv.Perm.cycleFinset π) :=
    ⟨fun hΓ ↦ Finset.mem_biUnion.2 ⟨Γ, hΓ, hy⟩, fun hyB ↦ by
      obtain ⟨Γ', hΓ', hyΓ'⟩ := Finset.mem_biUnion.1 hyB
      have hΓeq : Γ' = Γ :=
        (Equiv.Perm.mem_cycleFinset.1 hyΓ').symm.trans (Equiv.Perm.mem_cycleFinset.1 hy)
      exact hΓeq ▸ hΓ'⟩
  rw [hiff B₁, hiff B₂, hEq]

private lemma image_pow_mem_frieze {π : Equiv.Perm Y} {B : Finset (Equiv.Perm.CycleQuotient π)}
    {d : ℕ} {F : Finpartition (B.biUnion (Equiv.Perm.cycleFinset π))}
    (hF : Equiv.Perm.IsFriezeOf π B d F) {A : Finset Y} (hA : A ∈ F.parts) (k : ℕ) :
    A.image (π ^ k : Equiv.Perm Y) ∈ F.parts := by
  obtain ⟨hBne, hdpos, hdiv, E, hE, rfl⟩ := hF
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    have hpow : ((π ^ (k + 1) : Equiv.Perm Y) : Y → Y) = π ∘ (π ^ k : Equiv.Perm Y) := by
      ext z; simp [pow_succ']
    rw [hpow, ← Finset.image_image,
      ← Equiv.Perm.frieze_stabilized_parts π B hBne d hdpos hdiv E hE]
    exact Finset.mem_image_of_mem _ ih

private lemma exists_pow_image_eq_of_mem_frieze {π : Equiv.Perm Y}
    {B : Finset (Equiv.Perm.CycleQuotient π)} {d : ℕ}
    {F : Finpartition (B.biUnion (Equiv.Perm.cycleFinset π))}
    (hF : Equiv.Perm.IsFriezeOf π B d F) {A₁ A₂ : Finset Y} (hA₁ : A₁ ∈ F.parts)
    (hA₂ : A₂ ∈ F.parts) : ∃ k : ℕ, A₁.image (π ^ k : Equiv.Perm Y) = A₂ := by
  obtain ⟨hBne, hdpos, hdiv, E, hE, rfl⟩ := hF
  obtain ⟨i₁, hi₁, rfl⟩ := by
    simpa only [Equiv.Perm.frieze_parts, Finset.mem_image, Finset.mem_range] using hA₁
  obtain ⟨i₂, hi₂, rfl⟩ := by
    simpa only [Equiv.Perm.frieze_parts, Finset.mem_image, Finset.mem_range] using hA₂
  let k := if i₁ ≤ i₂ then i₂ - i₁ else d + i₂ - i₁
  refine ⟨k, (Equiv.Perm.image_pow_friezeBlock hdpos hdiv hE i₁ k).trans ?_⟩
  have hmod : (i₁ + k) % d = i₂ := by
    dsimp [k]; split_ifs with h
    · rw [Nat.add_sub_cancel' h, Nat.mod_eq_of_lt hi₂]
    · rw [show i₁ + (d + i₂ - i₁) = d + i₂ by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hi₂]
  rw [hmod]

private lemma sigma_frieze_ext {π : Equiv.Perm Y}
    {G₁ G₂ : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))}
    {d₁ : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G₁ d}}
    {d₂ : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G₂ d}}
    {F₁ : ∀ B : G₁.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
      Equiv.Perm.IsFriezeOf π B.1 (d₁.1 B.1) F}}
    {F₂ : ∀ B : G₂.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
      Equiv.Perm.IsFriezeOf π B.1 (d₂.1 B.1) F}}
    (hG : G₁ = G₂) (hd : d₁.1 = d₂.1)
    (hF : ∀ (B : Finset (Equiv.Perm.CycleQuotient π)) (h₁ : B ∈ G₁.parts) (h₂ : B ∈ G₂.parts),
      (F₁ ⟨B, h₁⟩).1.parts = (F₂ ⟨B, h₂⟩).1.parts) :
    (⟨G₁, d₁, F₁⟩ :
      Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
        (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
        (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
          Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F})) = ⟨G₂, d₂, F₂⟩ := by
  subst hG; obtain rfl : d₁ = d₂ := Subtype.ext hd
  refine congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (funext fun B ↦ ?_))
  exact Subtype.ext (Finpartition.ext (hF B.1 B.2 B.2))

private lemma disjoint_of_mem_biUnion_cycleFinset {π : Equiv.Perm Y}
    {G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π))}
    {B₁ B₂ : G.parts} (hne : B₁ ≠ B₂) {A₁ A₂ : Finset Y}
    (hA₁ : A₁ ⊆ B₁.1.biUnion (Equiv.Perm.cycleFinset π))
    (hA₂ : A₂ ⊆ B₂.1.biUnion (Equiv.Perm.cycleFinset π)) : Disjoint A₁ A₂ := by
  refine Finset.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  obtain ⟨Γ₁, hΓ₁, hyΓ₁⟩ := Finset.mem_biUnion.1 (hA₁ hy₁)
  obtain ⟨Γ₂, hΓ₂, hyΓ₂⟩ := Finset.mem_biUnion.1 (hA₂ hy₂)
  have hΓeq : Γ₁ = Γ₂ :=
    (Equiv.Perm.mem_cycleFinset.1 hyΓ₁).symm.trans (Equiv.Perm.mem_cycleFinset.1 hyΓ₂)
  exact Finset.disjoint_left.1 (G.disjoint B₁.2 B₂.2 (Subtype.coe_injective.ne hne))
    hΓ₁ (hΓeq ▸ hΓ₂)

private noncomputable def stabilizedToFriezeG {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P) :
    PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)) where
  parts := (Finset.univ : Finset (Equiv.Perm.CycleQuotient (permOnParts hP))).image (orbitBlock hP)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨Δ₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨Δ₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    exact disjoint_orbitBlock_of_ne hP fun h ↦ hne (congrArg (orbitBlock hP) h)
  sup_le := Finset.subset_univ _
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_image]
    rintro ⟨Δ, -, hΔ⟩; exact (orbitBlock_nonempty hP Δ).ne_empty hΔ

private noncomputable def stabilizedToFriezeΔ {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (B : (stabilizedToFriezeG hP).parts) : Equiv.Perm.CycleQuotient (permOnParts hP) :=
  (Finset.mem_image.1 B.2).choose

private lemma stabilizedToFriezeΔ_spec {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P)
    (B : (stabilizedToFriezeG hP).parts) :
    orbitBlock hP (stabilizedToFriezeΔ hP B) = B.1 :=
  (Finset.mem_image.1 B.2).choose_spec.2

private noncomputable def stabilizedToFriezeModuli {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : π • P = P) :
    {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ //
      IsAdmissibleModuli π (stabilizedToFriezeG hP) d} := by
  classical
  refine ⟨fun B ↦ if h : B ∈ (stabilizedToFriezeG hP).parts then
      Equiv.Perm.cycleLen (permOnParts hP) (stabilizedToFriezeΔ hP ⟨B, h⟩) else 0, ?_⟩
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ dite_eq_right hB⟩
  dsimp only; rw [dite_eq_left hB]
  obtain ⟨_, hdpos, hdiv, _⟩ :=
    (orbitFriezeOn hP (stabilizedToFriezeΔ hP ⟨B, hB⟩) B (stabilizedToFriezeΔ_spec hP ⟨B, hB⟩)).2.2
  exact ⟨hdpos, hdiv⟩

private noncomputable def stabilizedToFriezeMap (π : Equiv.Perm Y)
    (P : {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P}) :
    Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
      (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}) := by
  classical
  refine ⟨stabilizedToFriezeG P.2, stabilizedToFriezeModuli P.2, fun B ↦ ?_⟩
  let res := orbitFriezeOn P.2 (stabilizedToFriezeΔ P.2 B) B.1 (stabilizedToFriezeΔ_spec P.2 B)
  have hd_eq : (stabilizedToFriezeModuli P.2).1 B.1 =
      Equiv.Perm.cycleLen (permOnParts P.2) (stabilizedToFriezeΔ P.2 B) := by
    simp [stabilizedToFriezeModuli, B.2]
  exact ⟨res.1, hd_eq.symm ▸ res.2.2⟩

private def friezeDataToStabilized (π : Equiv.Perm Y)
    (x : Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
      (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F})) :
    {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P} :=
  ⟨{ parts := x.1.parts.attach.biUnion fun B ↦ (x.2.2 B).1.parts
     supIndep := by
       rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A₁ hA₁ A₂ hA₂ hne
       obtain ⟨B₁, -, hA₁B⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hA₁)
       obtain ⟨B₂, -, hA₂B⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hA₂)
       by_cases hB : B₁ = B₂
       · subst hB; exact (x.2.2 B₁).1.disjoint hA₁B hA₂B hne
       · exact disjoint_of_mem_biUnion_cycleFinset hB ((x.2.2 B₁).1.le hA₁B) ((x.2.2 B₂).1.le hA₂B)
     sup_le := Finset.subset_univ _
     bot_notMem := by
       rw [Finset.bot_eq_empty, Finset.mem_biUnion]
       rintro ⟨B, -, hB⟩; exact (x.2.2 B).1.ne_empty hB rfl },
   by
     ext A; simp only [smul_parts, Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach,
       true_and]; constructor
     · rintro ⟨A', ⟨B, hA'B⟩, rfl⟩
       obtain ⟨hG', hd', hdiv', E, hE, hFB⟩ := (x.2.2 B).2
       have hstab := Equiv.Perm.frieze_stabilized_parts π B.1 hG' (x.2.1.1 B.1) hd' hdiv' E hE
       rw [← hFB] at hstab; exact ⟨B, hstab ▸ Finset.mem_image_of_mem _ hA'B⟩
     · rintro ⟨B, hAB⟩
       obtain ⟨hG', hd', hdiv', E, hE, hFB⟩ := (x.2.2 B).2
       have hstab := Equiv.Perm.frieze_stabilized_parts π B.1 hG' (x.2.1.1 B.1) hd' hdiv' E hE
       rw [← hFB] at hstab
       obtain ⟨A', hA'B, hA'⟩ := Finset.mem_image.1 (hstab.symm ▸ hAB)
       exact ⟨A', ⟨B, hA'B⟩, hA'⟩⟩

private lemma friezeDataToStabilized_left_inv (π : Equiv.Perm Y)
    (P : {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P}) :
    friezeDataToStabilized π (stabilizedToFriezeMap π P) = P := by
  refine Subtype.ext (ext_parts fun A ↦ ?_)
  simp only [friezeDataToStabilized, stabilizedToFriezeMap, Finset.mem_biUnion,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨B, hB, hAB⟩
    obtain ⟨Δ, -, hBΔ⟩ := Finset.mem_image.1 hB
    have hΔEq : stabilizedToFriezeΔ P.2 ⟨B, hB⟩ = Δ :=
      orbitBlock_injective P.2 ((stabilizedToFriezeΔ_spec P.2 ⟨B, hB⟩).trans hBΔ.symm)
    have hparts := (orbitFriezeOn P.2 (stabilizedToFriezeΔ P.2 ⟨B, hB⟩) B
      (stabilizedToFriezeΔ_spec P.2 ⟨B, hB⟩)).2.1
    rw [hparts, hΔEq, Finset.mem_image] at hAB
    obtain ⟨Q, -, rfl⟩ := hAB; exact Q.2
  · intro hAP
    let Q : P.1.parts := ⟨A, hAP⟩
    let Δ : Equiv.Perm.CycleQuotient (permOnParts P.2) := Quotient.mk _ Q
    have hBG : orbitBlock P.2 Δ ∈ (stabilizedToFriezeG P.2).parts :=
      Finset.mem_image_of_mem _ (Finset.mem_univ Δ)
    refine ⟨orbitBlock P.2 Δ, hBG, ?_⟩
    have hΔEq : stabilizedToFriezeΔ P.2 ⟨orbitBlock P.2 Δ, hBG⟩ = Δ :=
      orbitBlock_injective P.2 (stabilizedToFriezeΔ_spec P.2 ⟨orbitBlock P.2 Δ, hBG⟩)
    have hparts := (orbitFriezeOn P.2 (stabilizedToFriezeΔ P.2 ⟨orbitBlock P.2 Δ, hBG⟩)
      (orbitBlock P.2 Δ) (stabilizedToFriezeΔ_spec P.2 ⟨orbitBlock P.2 Δ, hBG⟩)).2.1
    rw [hparts, hΔEq]
    exact Finset.mem_image.2 ⟨Q, Equiv.Perm.mem_cycleFinset.2 rfl, rfl⟩

private lemma friezeDataToStabilized_right_inv (π : Equiv.Perm Y)
    (x : Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
      (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F})) :
    stabilizedToFriezeMap π (friezeDataToStabilized π x) = x := by
  classical
  obtain ⟨G, d, F⟩ := x
  let P := friezeDataToStabilized π ⟨G, d, F⟩
  have hcyc_eq : ∀ (Δ : Equiv.Perm.CycleQuotient (permOnParts P.2)) (B₀ : G.parts)
      (Q₀ : P.1.parts), Q₀ ∈ Equiv.Perm.cycleFinset (permOnParts P.2) Δ →
      Q₀.1 ∈ (F B₀).1.parts →
      (Equiv.Perm.cycleFinset (permOnParts P.2) Δ).image Subtype.val = (F B₀).1.parts := by
    intro Δ B₀ Q₀ hQ₀ hQ₀B; ext A; simp only [Finset.mem_image]; constructor
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨k, hk⟩ := ((Equiv.Perm.isCycleOn_cycleFinset (permOnParts P.2) Δ).2
        hQ₀ hQ).exists_nat_pow_eq
      exact (by rw [← hk, permOnParts_pow_coe] : Q.1 = Q₀.1.image (π ^ k : Equiv.Perm Y)) ▸
        image_pow_mem_frieze (F B₀).2 hQ₀B k
    · intro hA
      obtain ⟨k, hk⟩ := exists_pow_image_eq_of_mem_frieze (F B₀).2 hQ₀B hA
      exact ⟨(permOnParts P.2 ^ k) Q₀,
        (Equiv.Perm.pow_apply_mem_cycleFinset_iff (permOnParts P.2) Δ k Q₀).2 hQ₀,
        (permOnParts_pow_coe P.2 Q₀ k).trans hk⟩
  have h_match : ∀ (Δ : Equiv.Perm.CycleQuotient (permOnParts P.2)),
      ∃ B₀ : G.parts, orbitBlock P.2 Δ = B₀.1 ∧
        (Equiv.Perm.cycleFinset (permOnParts P.2) Δ).image Subtype.val = (F B₀).1.parts := by
    intro Δ
    obtain ⟨Q₀, hQ₀⟩ := Equiv.Perm.cycleFinset_nonempty (permOnParts P.2) Δ
    obtain ⟨B₀, -, hQ₀B⟩ := Finset.mem_biUnion.1 Q₀.2
    refine ⟨B₀, biUnion_cycleFinset_inj ?_, hcyc_eq Δ B₀ Q₀ hQ₀ hQ₀B⟩
    dsimp only; rw [biUnion_orbitBlock, ← (F B₀).1.biUnion_parts, ← hcyc_eq Δ B₀ Q₀ hQ₀ hQ₀B]
    ext y; simp
  have hG_eq : stabilizedToFriezeG P.2 = G := ext_parts fun B ↦ by
    simp only [stabilizedToFriezeG, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨Δ, rfl⟩; obtain ⟨B₀, hB₀, _⟩ := h_match Δ; exact hB₀ ▸ B₀.2
    · intro hBG
      let B₀ : G.parts := ⟨B, hBG⟩
      obtain ⟨hBne, hdpos, hdiv, E, hE, hF⟩ := (F B₀).2
      obtain ⟨A₀, hA₀⟩ : (F B₀).1.parts.Nonempty := by
        rw [hF, Equiv.Perm.frieze_parts]
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 hdpos)⟩
      let Q₀ : P.1.parts := ⟨A₀, Finset.mem_biUnion.2 ⟨B₀, Finset.mem_attach _ _, hA₀⟩⟩
      let Δ : Equiv.Perm.CycleQuotient (permOnParts P.2) := Quotient.mk _ Q₀
      obtain ⟨B₁, hB₁, hparts₁⟩ := h_match Δ
      have hB01 : B₁ = B₀ := Subtype.ext <| biUnion_cycleFinset_inj <| by
        dsimp only; rw [← (F B₁).1.biUnion_parts, ← hparts₁,
          hcyc_eq Δ B₀ Q₀ (Equiv.Perm.mem_cycleFinset.2 rfl) hA₀, (F B₀).1.biUnion_parts]
      exact ⟨Δ, hB₁.trans (congrArg Subtype.val hB01)⟩
  have hd_eq : (stabilizedToFriezeModuli P.2).1 = d.1 := funext fun B ↦ by
    by_cases hB : B ∈ G.parts
    · have hB' : B ∈ (stabilizedToFriezeG P.2).parts := hG_eq ▸ hB
      simp only [stabilizedToFriezeModuli, dite_eq_left hB']
      let Δ := stabilizedToFriezeΔ P.2 ⟨B, hB'⟩
      have hΔB : orbitBlock P.2 Δ = B := stabilizedToFriezeΔ_spec P.2 ⟨B, hB'⟩
      obtain ⟨B₀, hB₀, hparts⟩ := h_match Δ
      have hB₀' : B₀ = ⟨B, hB⟩ := Subtype.ext (hB₀.symm.trans hΔB)
      obtain ⟨hBne, hdpos, hdiv, E, hE, hF⟩ := (F B₀).2
      have hcard1 : Equiv.Perm.cycleLen (permOnParts P.2) Δ =
          ((Equiv.Perm.cycleFinset (permOnParts P.2) Δ).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.coe_injective).symm
      have hcard2 : (F B₀).1.parts.card = d.1 B₀.1 := by
        rw [hF]; exact Equiv.Perm.frieze_card_parts π B₀.1 hBne (d.1 B₀.1) hdpos hdiv E hE
      rw [hcard1, hparts, hcard2, hB₀']
    · have hB' : B ∉ (stabilizedToFriezeG P.2).parts := hG_eq ▸ hB
      simp only [stabilizedToFriezeModuli, dite_eq_right hB', d.2.2 B hB]
  refine sigma_frieze_ext hG_eq hd_eq fun B h₁ h₂ ↦ ?_
  let Δ := stabilizedToFriezeΔ P.2 ⟨B, h₁⟩
  have hΔB : orbitBlock P.2 Δ = B := stabilizedToFriezeΔ_spec P.2 ⟨B, h₁⟩
  obtain ⟨B₀, hB₀, hparts⟩ := h_match Δ
  have hB₀' : B₀ = ⟨B, h₂⟩ := Subtype.ext (hB₀.symm.trans hΔB)
  exact ((orbitFriezeOn P.2 Δ B hΔB).2.1).trans
    (hparts.trans (congrArg (fun x ↦ (F x).1.parts) hB₀'))

/-- Exact characterization of `π`-stabilized partial partitions of `Finset.univ : Finset Y` in
terms of a partial partition `G` of `CycleQuotient π`, an admissible modulus `d B` for each
`B ∈ G.parts`, and a frieze `F B` of modulus `d B` on `B`. -/
noncomputable def stabilizedEquivFriezeData (π : Equiv.Perm Y) :
    {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P} ≃
      Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
        (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
        (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
          Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}) where
  toFun := stabilizedToFriezeMap π
  invFun := friezeDataToStabilized π
  left_inv := friezeDataToStabilized_left_inv π
  right_inv := friezeDataToStabilized_right_inv π

private lemma card_parts_stabilizedEquivFriezeData (π : Equiv.Perm Y)
    (P : {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P}) :
    #P.1.parts = ∑ B ∈ (stabilizedEquivFriezeData π P).1.parts,
      (stabilizedEquivFriezeData π P).2.1.1 B := by
  classical
  let x := stabilizedEquivFriezeData π P
  have hP : P = friezeDataToStabilized π x :=
    ((stabilizedEquivFriezeData π).symm_apply_apply P).symm
  have hparts : P.1.parts = x.1.parts.attach.biUnion fun B ↦ (x.2.2 B).1.parts :=
    congrArg (fun q ↦ q.1.parts) hP
  have hdisj : (x.1.parts.attach : Set x.1.parts).PairwiseDisjoint (fun B ↦ (x.2.2 B).1.parts) := by
    intro B₁ _ B₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro A hA₁ hA₂
    obtain ⟨y, hy⟩ := (x.2.2 B₁).1.nonempty_of_mem_parts hA₁
    exact Finset.disjoint_left.1
      (disjoint_of_mem_biUnion_cycleFinset hne ((x.2.2 B₁).1.le hA₁) ((x.2.2 B₂).1.le hA₂)) hy hy
  rw [hparts, Finset.card_biUnion hdisj]
  have hterm : ∀ B : x.1.parts, #(x.2.2 B).1.parts = x.2.1.1 B.1 := fun B ↦ by
    obtain ⟨hBne, hdpos, hdiv, E, hE, hF⟩ := (x.2.2 B).2
    rw [hF]; exact Equiv.Perm.frieze_card_parts π B.1 hBne (x.2.1.1 B.1) hdpos hdiv E hE
  calc ∑ B ∈ x.1.parts.attach, #(x.2.2 B).1.parts
      = ∑ B ∈ x.1.parts.attach, x.2.1.1 B.1 := Finset.sum_congr rfl fun B _ ↦ hterm B
    _ = ∑ B ∈ x.1.parts, x.2.1.1 B := Finset.sum_attach x.1.parts (fun B ↦ x.2.1.1 B)

private lemma card_frieze_pi (π : Equiv.Perm Y)
    (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
    (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}) :
    Fintype.card (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}) =
      ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) := by
  classical
  rw [Fintype.card_pi]
  have hterm : ∀ B : G.parts,
      Fintype.card {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F} = d.1 B.1 ^ (B.1.card - 1) := fun B ↦ by
    rw [Fintype.card_subtype]
    exact Equiv.Perm.card_filter_isFriezeOf (G.nonempty_of_mem_parts B.2)
      (d.2.1 B.1 B.2).1 (d.2.1 B.1 B.2).2
  simp_rw [hterm]
  exact Finset.prod_coe_sort G.parts (fun B ↦ d.1 B ^ (B.card - 1))

/-- Exact enumeration of all `π`-stabilized partial partitions of `Finset.univ : Finset Y` via
friezes over cycle-quotient partial partitions. -/
theorem card_filter_smul_eq (π : Equiv.Perm Y) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | π • P = P} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)),
        ∑ d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d},
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (stabilizedEquivFriezeData π),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun d _ ↦ card_frieze_pi π G d

/-- Rank-`k` enumeration of `π`-stabilized partial partitions of `Finset.univ : Finset Y` with
exactly `k` blocks. -/
theorem card_filter_smul_eq_and_card_parts_eq (π : Equiv.Perm Y) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | π • P = P ∧ #P.parts = k} =
      ∑ G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)),
        ∑ d ∈ (Finset.univ : Finset {d // IsAdmissibleModuli π G d}).filter
            (fun d ↦ ∑ B ∈ G.parts, d.1 B = k),
          ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) := by
  classical
  let LHS := {P : {P : PartialFinpartition (Finset.univ : Finset Y) // π • P = P} // #P.1.parts = k}
  let RHS := Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d ∈ (Finset.univ : Finset {d // IsAdmissibleModuli π G d}) |
        ∑ B ∈ G.parts, d.1 B = k}),
      (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1.1 B.1) F})
  have heq1 : #{P : PartialFinpartition (Finset.univ : Finset Y) | π • P = P ∧ #P.parts = k} =
      Fintype.card LHS := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun ⟨P, h1, h2⟩ ↦ ⟨⟨P, h1⟩, h2⟩, fun ⟨⟨P, h1⟩, h2⟩ ↦ ⟨P, h1, h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  let Mid :=
    {x : Σ (G : PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)))
      (d : {d : Finset (Equiv.Perm.CycleQuotient π) → ℕ // IsAdmissibleModuli π G d}),
      (∀ B : G.parts, {F : Finpartition (B.1.biUnion (Equiv.Perm.cycleFinset π)) //
        Equiv.Perm.IsFriezeOf π B.1 (d.1 B.1) F}) //
      ∑ B ∈ x.1.parts, x.2.1.1 B = k}
  have eLM : LHS ≃ Mid :=
    Equiv.subtypeEquiv (stabilizedEquivFriezeData π) fun P ↦ by
      rw [card_parts_stabilizedEquivFriezeData π P]
  have eMR : Mid ≃ RHS :=
    ⟨fun ⟨⟨G, d, F⟩, h⟩ ↦ ⟨G, ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, F⟩,
     fun ⟨G, d, F⟩ ↦ ⟨⟨G, d.1, F⟩, (Finset.mem_filter.1 d.2).2⟩,
     fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [heq1, Fintype.card_congr (eLM.trans eMR), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Fintype.card_sigma]
  let s := (Finset.univ : Finset {d // IsAdmissibleModuli π G d}).filter
    (fun d ↦ ∑ B ∈ G.parts, d.1 B = k)
  calc ∑ d : s, Fintype.card _ = ∑ d : s, ∏ B ∈ G.parts, d.1.1 B ^ (B.card - 1) :=
        Finset.sum_congr rfl fun d _ ↦ card_frieze_pi π G d.1
    _ = ∑ d ∈ s, ∏ B ∈ G.parts, d.1 B ^ (B.card - 1) :=
        Finset.sum_coe_sort s (fun d ↦ ∏ B ∈ G.parts, d.1 B ^ (B.card - 1))

private lemma image_pow_eq_self_of_isBlockFixed {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : P.IsBlockFixed π)
    {A : Finset Y} (hA : A ∈ P.parts) (m : ℕ) : A.image (π ^ m : Equiv.Perm Y) = A := by
  induction m with
  | zero => simp
  | succ m hm =>
    have hpow : ((π ^ (m + 1) : Equiv.Perm Y) : Y → Y) = π ∘ (π ^ m : Equiv.Perm Y) := by
      ext z; simp [pow_succ']
    rw [hpow, ← Finset.image_image, hm, hP A hA]

private lemma biUnion_cycleFinset_image_mk {π : Equiv.Perm Y}
    {P : PartialFinpartition (Finset.univ : Finset Y)} (hP : P.IsBlockFixed π)
    {A : Finset Y} (hA : A ∈ P.parts) :
    (A.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))).biUnion
      (Equiv.Perm.cycleFinset π) = A := by
  ext y; simp only [Finset.mem_biUnion, Finset.mem_image, Equiv.Perm.mem_cycleFinset]; constructor
  · rintro ⟨_, ⟨x, hxA, rfl⟩, hyx⟩
    obtain ⟨k, hky⟩ := (Quotient.exact hyx).symm.exists_nat_pow_eq
    rw [← image_pow_eq_self_of_isBlockFixed hP hA k, ← hky]
    exact Finset.mem_image_of_mem _ hxA
  · intro hy; exact ⟨Quotient.mk _ y, ⟨y, hy, rfl⟩, rfl⟩

/-- Canonical equivalence between `π`-block-fixed partial partitions of `Finset.univ : Finset Y`
and partial partitions of `CycleQuotient π`. -/
def blockFixedEquivCycleQuotient (π : Equiv.Perm Y) :
    {P : PartialFinpartition (Finset.univ : Finset Y) // P.IsBlockFixed π} ≃
      PartialFinpartition (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)) where
  toFun P :=
    { parts := P.1.parts.image (Finset.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π)))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
        refine Finset.disjoint_left.2 fun Γ hΓ₁ hΓ₂ ↦ hne ?_
        obtain ⟨y₁, hy₁, hmk₁⟩ := Finset.mem_image.1 hΓ₁
        obtain ⟨y₂, hy₂, hmk₂⟩ := Finset.mem_image.1 hΓ₂
        obtain ⟨k, hky⟩ := (Quotient.exact (hmk₁.trans hmk₂.symm)).exists_nat_pow_eq
        have hy₂A₁ : y₂ ∈ A₁ := by
          rw [← image_pow_eq_self_of_isBlockFixed P.2 hA₁ k, ← hky]
          exact Finset.mem_image_of_mem _ hy₁
        exact congrArg (Finset.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π)))
          (P.1.eq_of_mem_parts hA₁ hA₂ hy₂A₁ hy₂)
      sup_le := Finset.subset_univ _
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]
        rintro ⟨A, hA, hAe⟩; exact P.1.ne_empty hA (Finset.image_eq_empty.1 hAe) }
  invFun G :=
    ⟨{ parts := G.parts.image fun B ↦ B.biUnion (Equiv.Perm.cycleFinset π)
       supIndep := by
         rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A₁ hA₁ A₂ hA₂ hne
         obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₁)
         obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA₂)
         have hdisj := G.disjoint hB₁ hB₂ fun h ↦
           hne (congrArg (fun B ↦ B.biUnion (Equiv.Perm.cycleFinset π)) h)
         refine Finset.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
         obtain ⟨Γ₁, hΓ₁, hyΓ₁⟩ := Finset.mem_biUnion.1 hy₁
         obtain ⟨Γ₂, hΓ₂, hyΓ₂⟩ := Finset.mem_biUnion.1 hy₂
         have hΓeq : Γ₁ = Γ₂ :=
           (Equiv.Perm.mem_cycleFinset.1 hyΓ₁).symm.trans (Equiv.Perm.mem_cycleFinset.1 hyΓ₂)
         exact Finset.disjoint_left.1 hdisj hΓ₁ (hΓeq ▸ hΓ₂)
       sup_le := Finset.subset_univ _
       bot_notMem := by
         rw [Finset.bot_eq_empty, Finset.mem_image]
         rintro ⟨B, hB, hBe⟩
         obtain ⟨Γ, hΓ⟩ := G.nonempty_of_mem_parts hB
         obtain ⟨y, hy⟩ := Equiv.Perm.cycleFinset_nonempty π Γ
         exact Finset.notMem_empty y (hBe ▸ Finset.mem_biUnion.2 ⟨Γ, hΓ, hy⟩) },
     fun A hA ↦ by
       obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hA
       ext y; simp only [Finset.mem_image, Finset.mem_biUnion]; constructor
       · rintro ⟨x, ⟨Γ, hΓ, hx⟩, rfl⟩
         exact ⟨Γ, hΓ, (Equiv.Perm.apply_mem_cycleFinset_iff π Γ x).2 hx⟩
       · rintro ⟨Γ, hΓ, hy⟩
         exact ⟨π⁻¹ y, ⟨Γ, hΓ, (Equiv.Perm.apply_mem_cycleFinset_iff π Γ (π⁻¹ y)).1
           (by simpa using hy)⟩, by simp⟩⟩
  left_inv P := Subtype.ext <| ext_parts fun A ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]; simp only [Function.comp_apply]
    exact ⟨fun ⟨A₀, hA₀, hEq⟩ ↦ (biUnion_cycleFinset_image_mk P.2 hA₀ ▸ hEq) ▸ hA₀,
      fun hA ↦ ⟨A, hA, biUnion_cycleFinset_image_mk P.2 hA⟩⟩
  right_inv G := ext_parts fun B ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]; simp only [Function.comp_apply]
    have hcomp : ∀ B₀ ∈ G.parts,
        (B₀.biUnion (Equiv.Perm.cycleFinset π)).image
          (Quotient.mk (Equiv.Perm.SameCycle.setoid π)) = B₀ := fun B₀ hB₀ ↦ by
      ext Γ; simp only [Finset.mem_image, Finset.mem_biUnion]; constructor
      · rintro ⟨y, ⟨Γ', hΓ', hyΓ'⟩, rfl⟩
        exact (Equiv.Perm.mem_cycleFinset.1 hyΓ') ▸ hΓ'
      · intro hΓ
        obtain ⟨y, hy⟩ := Equiv.Perm.cycleFinset_nonempty π Γ
        exact ⟨y, ⟨Γ, hΓ, hy⟩, Equiv.Perm.mem_cycleFinset.1 hy⟩
    exact ⟨fun ⟨B₀, hB₀, hEq⟩ ↦ (hcomp B₀ hB₀ ▸ hEq) ▸ hB₀, fun hB ↦ ⟨B, hB, hcomp B hB⟩⟩

private lemma card_parts_blockFixedEquivCycleQuotient (π : Equiv.Perm Y)
    (P : {P : PartialFinpartition (Finset.univ : Finset Y) // P.IsBlockFixed π}) :
    #(blockFixedEquivCycleQuotient π P).parts = #P.1.parts := by
  dsimp [blockFixedEquivCycleQuotient]
  refine Finset.card_image_of_injOn fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_
  have h1 := congrArg (fun B ↦ B.biUnion (Equiv.Perm.cycleFinset π)) hEq
  rwa [biUnion_cycleFinset_image_mk P.2 hA₁, biUnion_cycleFinset_image_mk P.2 hA₂] at h1

/-- The number of `π`-block-fixed partial partitions of `Finset.univ : Finset Y` with `k`
blocks equals `(TauCeti.orbitCount π + 1).stirlingSecond (k + 1)`. -/
theorem card_filter_isBlockFixed_card_parts_eq (π : Equiv.Perm Y) (k : ℕ) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | P.IsBlockFixed π ∧ #P.parts = k} =
      (TauCeti.orbitCount π + 1).stirlingSecond (k + 1) := by
  classical
  rw [← Equiv.Perm.card_cycleQuotient π, ← Finset.card_univ,
    ← card_filter_card_parts_eq (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)) k,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  have he1 :
      {P : PartialFinpartition (Finset.univ : Finset Y) // P.IsBlockFixed π ∧ #P.parts = k} ≃
        {P : {P : PartialFinpartition (Finset.univ : Finset Y) // P.IsBlockFixed π} //
          #P.1.parts = k} :=
    ⟨fun ⟨P, h1, h2⟩ ↦ ⟨⟨P, h1⟩, h2⟩, fun ⟨⟨P, h1⟩, h2⟩ ↦ ⟨P, h1, h2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact he1.trans (Equiv.subtypeEquiv (blockFixedEquivCycleQuotient π) fun P ↦ by
    rw [card_parts_blockFixedEquivCycleQuotient])

/-- The total number of `π`-block-fixed partial partitions of `Finset.univ : Finset Y` equals
`(TauCeti.orbitCount π + 1).bell`. -/
theorem card_filter_isBlockFixed (π : Equiv.Perm Y) :
    #{P : PartialFinpartition (Finset.univ : Finset Y) | P.IsBlockFixed π} =
      (TauCeti.orbitCount π + 1).bell := by
  classical
  rw [← Equiv.Perm.card_cycleQuotient π, ← Finset.card_univ,
    ← card_eq_bell (Finset.univ : Finset (Equiv.Perm.CycleQuotient π)), ← Fintype.card_subtype]
  exact Fintype.card_congr (blockFixedEquivCycleQuotient π)

end StabilizedCharacterization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3`
(`\label{ex:enum-frieze-stabilized-small}`).
-/
theorem friezePartition_witnesses :
    let π₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let ρ₃ : Equiv.Perm (Fin 3) := finRotate 3
    TauCeti.orbitCount (Equiv.prodCongr π₂ π₂) = 2 ∧
      π₂.partition.weight = 2 ∧
      π₂.partition.beta = 2 ∧
      π₂.partition.betaD 2 = 2 ∧
      π₂.partition.delta = 2 ∧
      π₂.partition.gamma = 2 ∧
      π₂.partition.eta = 2 ∧
      π₂.partition.zeta = 1 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          P.IsBlockFixed (Equiv.prodCongr π₂ π₂)} = 5 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)) |
          P.IsBlockFixed (Equiv.prodCongr π₂ π₂) ∧ #P.parts = 1} = 3 ∧
      (∃ P : PartialFinpartition (Finset.univ : Finset (Fin 2 × Fin 2)),
        (Equiv.prodCongr π₂ π₂ : Equiv.Perm (Fin 2 × Fin 2)) • P = P ∧
          ¬ P.IsBlockFixed (Equiv.prodCongr π₂ π₂) ∧ #P.parts = 2) ∧
      σ₃.partition.weight = 2 ∧
      σ₃.partition.beta = 5 ∧
      σ₃.partition.betaD 2 = 4 ∧
      σ₃.partition.delta = 3 ∧
      σ₃.partition.gamma = 4 ∧
      σ₃.partition.eta = 3 ∧
      σ₃.partition.zeta = 3 ∧
      #{τ : Equiv.Perm (Fin 3) | τ.partition.parts = σ₃.partition.parts} = 3 ∧
      2 * σ₃.partition.beta + 2 * σ₃.support.card * 3 = 2 * 3 ^ 2 + σ₃.support.card ^ 2 ∧
      ρ₃.partition.weight = 3 ∧
      ρ₃.partition.beta = 3 ∧
      ρ₃.partition.betaD 3 = 3 ∧
      ρ₃.partition.delta = 1 ∧
      ρ₃.partition.gamma = 2 ∧
      ρ₃.partition.eta = 1 ∧
      ρ₃.partition.zeta = 1 ∧
      #{τ : Equiv.Perm (Fin 3) | τ.partition.parts = ρ₃.partition.parts} = 2 ∧
      #{P : PartialFinpartition (Finset.univ : Finset (Fin 3 × Fin 3)) |
          P.IsBlockFixed (Equiv.prodCongr ρ₃ ρ₃)} = 15 := by
  dsimp only
  have hπ₂_parts : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)).partition.parts = {2} := by
    rw [Equiv.Perm.parts_partition_swap (by decide), Fintype.card_fin]
    rfl
  have hσ₃_parts : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).partition.parts = {2, 1} := by
    rw [Equiv.Perm.parts_partition_swap (by decide), Fintype.card_fin]
    rfl
  have hρ₃_parts : (finRotate 3).partition.parts = {3} := by
    rw [← Equiv.Perm.fullCycleType_def]
    have hsc : ∀ y : Fin 3, (finRotate 3).SameCycle 0 y := by
      intro y; fin_cases y
      · exact ⟨(0 : ℕ), rfl⟩
      · exact ⟨(1 : ℕ), rfl⟩
      · exact ⟨(2 : ℕ), rfl⟩
    simpa [Fintype.card_fin] using Equiv.Perm.fullCycleType_of_forall_sameCycle (finRotate 3) hsc
  have hπ₂_beta : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)).partition.beta = 2 := by
    rw [Nat.Partition.beta_eq_sum, hπ₂_parts]; decide
  have hσ₃_w : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).partition.weight = 2 := by
    rw [Nat.Partition.weight_def, hσ₃_parts]; decide
  have hσ₃_beta : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).partition.beta = 5 := by
    rw [Nat.Partition.beta_eq_sum, hσ₃_parts]; decide
  have hρ₃_w : (finRotate 3).partition.weight = 3 := by
    rw [Nat.Partition.weight_def, hρ₃_parts]; decide
  have hρ₃_beta : (finRotate 3).partition.beta = 3 := by
    rw [Nat.Partition.beta_eq_sum, hρ₃_parts]; decide
  refine ⟨?_, ?_, hπ₂_beta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hσ₃_w, hσ₃_beta, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hρ₃_w, hρ₃_beta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.orbitCount_prodCongr_self]; exact hπ₂_beta
  · rw [Nat.Partition.weight_def, hπ₂_parts]; decide
  · rw [Nat.Partition.betaD_def, hπ₂_parts]; decide
  · rw [Nat.Partition.delta_def, hπ₂_parts]; decide
  · rw [Nat.Partition.gamma_def, hπ₂_beta, Nat.Partition.delta_def, hπ₂_parts]; decide
  · rw [Nat.Partition.eta_def, hπ₂_parts]; decide
  · rw [Nat.Partition.zeta_def, hπ₂_parts]; decide
  · rw [card_filter_isBlockFixed, Equiv.Perm.orbitCount_prodCongr_self, hπ₂_beta,
      Nat.bell_eq_sum_stirlingSecond]; decide
  · rw [card_filter_isBlockFixed_card_parts_eq, Equiv.Perm.orbitCount_prodCongr_self, hπ₂_beta]
    decide
  · refine ⟨⟨{{((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))},
        {((1 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}},
        by decide, Finset.subset_univ _, by decide⟩, ?_, ?_, by decide⟩
    · ext B; decide +revert
    · intro h
      have hmem := h {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} (by decide)
      exact absurd hmem (by decide)
  · rw [Nat.Partition.betaD_def, hσ₃_parts]; decide
  · rw [Nat.Partition.delta_def, hσ₃_parts]; decide
  · rw [Nat.Partition.gamma_def, hσ₃_beta, Nat.Partition.delta_def, hσ₃_parts]; decide
  · rw [Nat.Partition.eta_def, hσ₃_parts]; decide
  · rw [Nat.Partition.zeta_def, hσ₃_parts]; decide
  · let p21 : Nat.Partition 3 := ⟨{2, 1}, by decide, by decide⟩
    have hflt : Finset.univ.filter
        (fun τ : Equiv.Perm (Fin 3) ↦ τ.partition.parts =
          (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).partition.parts) =
        Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.partition.parts = p21.parts) :=
      Finset.filter_congr fun τ _ ↦ by rw [hσ₃_parts]
    rw [hflt, Equiv.Perm.card_filter_partition_eq p21]
    have hw : p21.weight = 2 := by rw [Nat.Partition.weight_def]; decide
    rw [hw]; decide
  · have hsupp : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)).support.card = 2 := by decide
    rw [hσ₃_beta, hsupp]; decide
  · rw [Nat.Partition.betaD_def, hρ₃_parts]; decide
  · rw [Nat.Partition.delta_def, hρ₃_parts]; decide
  · rw [Nat.Partition.gamma_def, hρ₃_beta, Nat.Partition.delta_def, hρ₃_parts]; decide
  · rw [Nat.Partition.eta_def, hρ₃_parts]; decide
  · rw [Nat.Partition.zeta_def, hρ₃_parts]; decide
  · let p3 : Nat.Partition 3 := ⟨{3}, by decide, by decide⟩
    have hflt : Finset.univ.filter
        (fun τ : Equiv.Perm (Fin 3) ↦ τ.partition.parts = (finRotate 3).partition.parts) =
        Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ τ.partition.parts = p3.parts) :=
      Finset.filter_congr fun τ _ ↦ by rw [hρ₃_parts]
    rw [hflt, Equiv.Perm.card_filter_partition_eq p3]
    have hw : p3.weight = 3 := by rw [Nat.Partition.weight_def]; decide
    rw [hw]; decide
  · rw [card_filter_isBlockFixed, Equiv.Perm.orbitCount_prodCongr_self, hρ₃_beta,
      Nat.bell_eq_sum_stirlingSecond]; decide

end Witnesses

end PartialFinpartition
