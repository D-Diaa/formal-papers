module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.Sofic.Permanence
public import PaperLib.GroupTheory.Torsion.CoHopfian
public import TauCeti.GroupTheory.LimitGroup.Characterization

import PaperLib.GroupTheory.LimitGroup.Magnus
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.FreeGroup.TwoGenerator

/-!
# Bi-Orderability, Indicability, Residual $p$-Finiteness, and Hopficity of Limit Groups

This module establishes indexed direct product closure for left-orderable and bi-orderable groups,
deduces bi-orderability, indicability, infinite abelianization, and local indicability for
residually free and limit groups, and proves residual $p$-finiteness, residual finiteness, LEF,
soficity, and Mal'cev Hopficity alongside non-co-Hopficity witnesses on `Multiplicative ℤ` and
`FreeGroup (Fin 2)`.

## Main declarations

- `Group.IsLeftOrderable.pi`, `Group.IsBiOrderable.pi`: indexed direct product closure for
  left-orderable and bi-orderable groups.
- `TauCeti.LimitGroup.IsResiduallyFree.isBiOrderable`,
  `TauCeti.LimitGroup.IsResiduallyFree.isLeftOrderable`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.isBiOrderable`,
  `TauCeti.LimitGroup.IsLimitGroup.isBiOrderable`,
  `TauCeti.LimitGroup.IsResiduallyFree.isIndicable`,
  `TauCeti.LimitGroup.IsResiduallyFree.infinite_abelianization`,
  `TauCeti.LimitGroup.IsLimitGroup.isIndicable`,
  `TauCeti.LimitGroup.IsLimitGroup.infinite_abelianization`,
  `TauCeti.LimitGroup.IsResiduallyFree.isLocallyIndicable`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.isLocallyIndicable`,
  `TauCeti.LimitGroup.IsLimitGroup.isLocallyIndicable`: bi-orderability and Nielsen–Schreier
  indicability and local indicability of residually free and limit groups.
- `TauCeti.LimitGroup.IsResiduallyFree.exists_normal_isPGroup_quotient_notMem`,
  `TauCeti.LimitGroup.IsResiduallyFree.exists_normal_isPGroup_quotient_notMem_of_fact`,
  `TauCeti.LimitGroup.IsResiduallyFree.residuallyFinite`,
  `TauCeti.LimitGroup.IsResiduallyFree.isLEF`, `TauCeti.LimitGroup.IsResiduallyFree.isSofic`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.residuallyFinite`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.isLEF`,
  `TauCeti.LimitGroup.IsFullyResiduallyFree.isSofic`,
  `TauCeti.LimitGroup.IsLimitGroup.residuallyFinite`, `TauCeti.LimitGroup.IsLimitGroup.isLEF`,
  `TauCeti.LimitGroup.IsLimitGroup.isSofic`, `TauCeti.LimitGroup.IsResiduallyFree.isHopfian`,
  `TauCeti.LimitGroup.IsLimitGroup.isHopfian`,
  `TauCeti.LimitGroup.isLimitGroup_multiplicative_int`, `Group.not_isCoHopfian_multiplicative_int`,
  `FreeGroup.sanovEndoFinTwo`, `FreeGroup.sanovEndoFinTwo_injective`,
  `FreeGroup.not_surjective_sanovEndoFinTwo`, `FreeGroup.not_isCoHopfian_fin_two`: residual
  $p$-finiteness, residual finiteness, LEF, soficity, Mal'cev Hopficity, and non-co-Hopficity.
-/

public section

/-! ### 1. Direct Products, Bi-Orderability, and Indicability of Residually Free Groups -/

namespace Group

private noncomputable def piLeftPositiveCone {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (P : ∀ i, LeftPositiveCone (G i)) : LeftPositiveCone (∀ i, G i) where
  carrier := {x | ∃ i₀ : ι, (∀ j, WellOrderingRel j i₀ → x j = 1) ∧ x i₀ ∈ P i₀}
  one_notMem' := by rintro ⟨i₀, _, hmem⟩; exact (P i₀).one_notMem hmem
  mul_mem' {x y} := by
    rintro ⟨i₁, hmin₁, hx₁⟩ ⟨i₂, hmin₂, hy₂⟩
    have : Std.Trichotomous (WellOrderingRel (α := ι)) := inferInstance
    have : IsTrans ι (WellOrderingRel (α := ι)) := inferInstance
    rcases trichotomous_of WellOrderingRel i₁ i₂ with h12 | rfl | h21
    · exact ⟨i₁, fun j hj ↦ by simp [hmin₁ j hj, hmin₂ j (_root_.trans hj h12)],
        by simp [hmin₂ i₁ h12, hx₁]⟩
    · exact ⟨i₁, fun j hj ↦ by simp [hmin₁ j hj, hmin₂ j hj],
        (P i₁).mul_mem hx₁ hy₂⟩
    · exact ⟨i₂, fun j hj ↦ by simp [hmin₁ j (_root_.trans hj h21), hmin₂ j hj],
        by simp [hmin₁ i₂ h21, hy₂]⟩
  trichotomy' x := by
    by_cases hx1 : x = 1; · exact Or.inl hx1
    right
    have hwf : WellFounded (WellOrderingRel (α := ι)) := WellOrderingRel.isWellOrder.wf
    have hne : ({i : ι | x i ≠ 1}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hx1 (funext fun i ↦ by_contra fun hxi ↦ by
        have hi : i ∈ ({i : ι | x i ≠ 1}) := hxi; rw [hemp] at hi; exact hi)
    let i₀ : ι := hwf.min {i : ι | x i ≠ 1} hne
    have hi₀_mem : x i₀ ≠ 1 := hwf.min_mem {i : ι | x i ≠ 1} hne
    have hi₀_min : ∀ j, WellOrderingRel j i₀ → x j = 1 := fun j hj ↦
      by_contra fun hxj ↦ hwf.not_lt_min {i : ι | x i ≠ 1} hxj hj
    rcases (P i₀).trichotomy (x i₀) with h1 | hpos | hneg
    · exact (hi₀_mem h1).elim
    · exact Or.inl ⟨i₀, hi₀_min, hpos⟩
    · exact Or.inr ⟨i₀, fun j hj ↦ by simp [hi₀_min j hj], hneg⟩

/-- Left-orderability is closed under arbitrary indexed direct products
$\prod_{i \in \iota} G_i$. -/
theorem IsLeftOrderable.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsLeftOrderable (G i)) : IsLeftOrderable (∀ i, G i) :=
  isLeftOrderable_iff_nonempty_leftPositiveCone.mpr
    ⟨piLeftPositiveCone fun i ↦
      (isLeftOrderable_iff_nonempty_leftPositiveCone.mp (hG i)).some⟩

/-- Bi-orderability is closed under arbitrary indexed direct products $\prod_{i \in \iota} G_i$. -/
theorem IsBiOrderable.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, IsBiOrderable (G i)) : IsBiOrderable (∀ i, G i) := by
  let B : ∀ i, BiPositiveCone (G i) := fun i ↦
    (isBiOrderable_iff_nonempty_biPositiveCone.mp (hG i)).some
  exact isBiOrderable_iff_nonempty_biPositiveCone.mpr
    ⟨{ toLeftPositiveCone := piLeftPositiveCone fun i ↦ (B i).toLeftPositiveCone
       conj_mem' := fun g {x} ⟨i₀, hmin, hx⟩ ↦
         ⟨i₀, fun j hj ↦ by simp [hmin j hj], (B i₀).conj_mem (g i₀) hx⟩ }⟩

end Group

namespace TauCeti.LimitGroup

section BiOrderAndIndicability
variable {G : Type*} [Group G]

/-- Every residually free group embeds into a Cartesian power of $F_2$ and is therefore
bi-orderable. -/
theorem IsResiduallyFree.isBiOrderable (hG : IsResiduallyFree G) : Group.IsBiOrderable G := by
  choose φ hφ using fun x : {g : G // g ≠ 1} ↦ isResiduallyFree_iff_fin_two.mp hG x.1 x.2
  let Φ : G →* ∀ _ : {g : G // g ≠ 1}, FreeGroup (Fin 2) := MonoidHom.pi φ
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_one Φ).mpr fun g hg ↦
    by_contra fun hne ↦ hφ ⟨g, hne⟩ (congrFun hg ⟨g, hne⟩)
  exact (Group.IsBiOrderable.pi fun _ ↦ FreeGroup.isBiOrderable (Fin 2)).of_injective Φ hΦ_inj

/-- Every residually free group is left-orderable. -/
theorem IsResiduallyFree.isLeftOrderable (hG : IsResiduallyFree G) : Group.IsLeftOrderable G :=
  hG.isBiOrderable.isLeftOrderable

/-- Every fully residually free group is bi-orderable. -/
theorem IsFullyResiduallyFree.isBiOrderable (hG : IsFullyResiduallyFree G) :
    Group.IsBiOrderable G := hG.isResiduallyFree.isBiOrderable

/-- Every limit group is bi-orderable. -/
theorem IsLimitGroup.isBiOrderable (hG : IsLimitGroup G) : Group.IsBiOrderable G :=
  hG.isFullyResiduallyFree.isBiOrderable

/-- Every nontrivial residually free group (and in particular every nontrivial finitely generated
residually free group) is indicable: it surjects onto `Multiplicative ℤ`. -/
theorem IsResiduallyFree.isIndicable [Nontrivial G] (hG : IsResiduallyFree G) :
    Group.IsIndicable G := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨φ, hφ⟩ := isResiduallyFree_iff_fin_two.mp hG g hg
  have : IsFreeGroup φ.range := inferInstance
  let x : φ.range := ⟨φ g, g, rfl⟩
  have hx : x ≠ 1 := fun h ↦ hφ (congrArg Subtype.val h)
  have hgen_ne : Nonempty (IsFreeGroup.Generators φ.range) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Subsingleton φ.range := (IsFreeGroup.toFreeGroup φ.range).toEquiv.subsingleton
    exact hx (Subsingleton.elim x 1)
  obtain ⟨b₀⟩ := hgen_ne
  let π : φ.range →* Multiplicative ℤ :=
    IsFreeGroup.lift fun b ↦ if b = b₀ then Multiplicative.ofAdd 1 else 1
  have hπ_b₀ : π (IsFreeGroup.of b₀) = Multiplicative.ofAdd 1 := by simp [π]
  have hπ_surj : Function.Surjective π := fun z ↦
    ⟨IsFreeGroup.of b₀ ^ Multiplicative.toAdd z, by
      rw [map_zpow, hπ_b₀, ← ofAdd_zsmul, zsmul_one]; exact ofAdd_toAdd z⟩
  exact Group.isIndicable_iff.mpr
    ⟨π.comp φ.rangeRestrict, hπ_surj.comp φ.rangeRestrict_surjective⟩

/-- Every nontrivial residually free group has infinite abelianization. -/
theorem IsResiduallyFree.infinite_abelianization [Nontrivial G] (hG : IsResiduallyFree G) :
    Infinite (Group.Abelianization G) := by
  obtain ⟨ψ, hψ⟩ := Group.isIndicable_iff.mp hG.isIndicable
  have hsurj : Function.Surjective (Group.Abelianization.lift ψ) := fun z ↦ by
    obtain ⟨g, rfl⟩ := hψ z; exact ⟨Group.Abelianization.of g, by simp⟩
  have : Infinite (Multiplicative ℤ) := Multiplicative.ofAdd.symm.infinite_iff.mpr inferInstance
  exact Infinite.of_surjective (Group.Abelianization.lift ψ) hsurj

/-- Every nontrivial limit group is indicable. -/
theorem IsLimitGroup.isIndicable [Nontrivial G] (hG : IsLimitGroup G) : Group.IsIndicable G :=
  hG.isFullyResiduallyFree.isResiduallyFree.isIndicable

/-- Every nontrivial limit group has infinite abelianization. -/
theorem IsLimitGroup.infinite_abelianization [Nontrivial G] (hG : IsLimitGroup G) :
    Infinite (Group.Abelianization G) :=
  hG.isFullyResiduallyFree.isResiduallyFree.infinite_abelianization

/-- Every residually free group is locally indicable. -/
theorem IsResiduallyFree.isLocallyIndicable (hG : IsResiduallyFree G) :
    Group.IsLocallyIndicable G :=
  Group.isLocallyIndicable_iff_fg_nontrivial.mpr fun K _ _ ↦
    (hG.of_injective K.subtype_injective).isIndicable

/-- Every fully residually free group is locally indicable. -/
theorem IsFullyResiduallyFree.isLocallyIndicable (hG : IsFullyResiduallyFree G) :
    Group.IsLocallyIndicable G := hG.isResiduallyFree.isLocallyIndicable

/-- Every limit group is locally indicable. -/
theorem IsLimitGroup.isLocallyIndicable (hG : IsLimitGroup G) : Group.IsLocallyIndicable G :=
  hG.isFullyResiduallyFree.isLocallyIndicable
end BiOrderAndIndicability

/-! ### 2. Residual $p$-Finiteness, Residual Finiteness, Mal'cev Hopficity, and Co-Hopficity -/

section ResidualPAndHopfian
variable {G : Type*} [Group G]

/-- **Residual $p$-finiteness of residually free groups**: for every residually free group $G$,
prime $p$, and $g \in G \setminus \{1\}$, there exists a finite-index normal subgroup
$N \trianglelefteq G$ such that $G / N$ is a finite $p$-group and $g \notin N$. -/
theorem IsResiduallyFree.exists_normal_isPGroup_quotient_notMem (hG : IsResiduallyFree G)
    {p : ℕ} (hp : p.Prime) {g : G} (hg : g ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ⟩ := isResiduallyFree_iff_fin_two.mp hG g hg
  obtain ⟨M, _, _, hM_p, hgM⟩ := FreeGroup.exists_normal_isPGroup_quotient_notMem (p := p) hφ
  let π : G →* FreeGroup (Fin 2) ⧸ M := (QuotientGroup.mk' M).comp φ
  have : Finite (FreeGroup (Fin 2) ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
  have : π.ker.FiniteIndex := Subgroup.finiteIndex_ker π
  refine ⟨π.ker, inferInstance, inferInstance,
    hM_p.of_injective _ (QuotientGroup.kerLift_injective π), fun hmem ↦ hgM ?_⟩
  rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hmem

/-- Variant of `TauCeti.LimitGroup.IsResiduallyFree.exists_normal_isPGroup_quotient_notMem`
taking `[Fact p.Prime]` via typeclass synthesis. -/
theorem IsResiduallyFree.exists_normal_isPGroup_quotient_notMem_of_fact (hG : IsResiduallyFree G)
    (p : ℕ) [hp : Fact p.Prime] {g : G} (hg : g ≠ 1) :
    ∃ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N) ∧ g ∉ N :=
  hG.exists_normal_isPGroup_quotient_notMem hp.out hg

/-- Every residually free group is residually finite. -/
theorem IsResiduallyFree.residuallyFinite (hG : IsResiduallyFree G) :
    Group.ResiduallyFinite G :=
  Group.residuallyFinite_iff_exists_finiteIndex.mpr fun _ hg ↦
    let ⟨N, _, hfin, _, hgN⟩ := hG.exists_normal_isPGroup_quotient_notMem Nat.prime_two hg
    ⟨N, hfin, hgN⟩

/-- Every residually free group is locally embeddable into finite groups (`Group.IsLEF`). -/
theorem IsResiduallyFree.isLEF (hG : IsResiduallyFree G) : Group.IsLEF G :=
  @Group.ResiduallyFinite.isLEF G _ hG.residuallyFinite

/-- Every residually free group is sofic (`Group.IsSofic`). -/
theorem IsResiduallyFree.isSofic (hG : IsResiduallyFree G) : Group.IsSofic G :=
  @Group.isSofic_of_residuallyFinite G _ hG.residuallyFinite

/-- Every fully residually free group is residually finite. -/
theorem IsFullyResiduallyFree.residuallyFinite (hG : IsFullyResiduallyFree G) :
    Group.ResiduallyFinite G := hG.isResiduallyFree.residuallyFinite

/-- Every fully residually free group is locally embeddable into finite groups (`Group.IsLEF`). -/
theorem IsFullyResiduallyFree.isLEF (hG : IsFullyResiduallyFree G) : Group.IsLEF G :=
  hG.isResiduallyFree.isLEF

/-- Every fully residually free group is sofic (`Group.IsSofic`). -/
theorem IsFullyResiduallyFree.isSofic (hG : IsFullyResiduallyFree G) : Group.IsSofic G :=
  hG.isResiduallyFree.isSofic

/-- Every limit group is residually finite. -/
theorem IsLimitGroup.residuallyFinite (hG : IsLimitGroup G) : Group.ResiduallyFinite G :=
  hG.isFullyResiduallyFree.residuallyFinite

/-- Every limit group is locally embeddable into finite groups (`Group.IsLEF`). -/
theorem IsLimitGroup.isLEF (hG : IsLimitGroup G) : Group.IsLEF G :=
  hG.isFullyResiduallyFree.isLEF

/-- Every limit group is sofic (`Group.IsSofic`). -/
theorem IsLimitGroup.isSofic (hG : IsLimitGroup G) : Group.IsSofic G :=
  hG.isFullyResiduallyFree.isSofic

/-- **Mal'cev Hopficity for residually free groups**: every finitely generated residually free
group is Hopfian. -/
theorem IsResiduallyFree.isHopfian [Group.FG G] (hG : IsResiduallyFree G) : Group.IsHopfian G :=
  Group.ResiduallyFinite.isHopfian hG.residuallyFinite

/-- Every limit group is Hopfian. -/
theorem IsLimitGroup.isHopfian (hG : IsLimitGroup G) : Group.IsHopfian G :=
  have : Group.FG G := hG.fg; hG.isFullyResiduallyFree.isResiduallyFree.isHopfian

/-- The infinite cyclic group `Multiplicative ℤ` is a limit group. -/
theorem isLimitGroup_multiplicative_int : IsLimitGroup (Multiplicative ℤ) := by
  have : IsFreeGroup (Multiplicative ℤ) :=
    IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))
  have : Group.FG (Multiplicative ℤ) :=
    Group.fg_iff_exists_fin_generating_family.mpr
      ⟨1, fun _ ↦ Multiplicative.ofAdd 1, by
        rw [Subgroup.eq_top_iff']; intro z
        refine Subgroup.mem_closure.mpr fun K hK ↦ ?_
        simpa [← ofAdd_zsmul] using K.zpow_mem (hK ⟨0, rfl⟩) (Multiplicative.toAdd z)⟩
  exact IsLimitGroup.of_isFreeGroup
end ResidualPAndHopfian

end TauCeti.LimitGroup

namespace Group

/-- The infinite cyclic group `Multiplicative ℤ` is not co-Hopfian (witnessed by doubling). -/
theorem not_isCoHopfian_multiplicative_int : ¬ Group.IsCoHopfian (Multiplicative ℤ) :=
  fun h ↦ AddGroup.not_isCoHopfian_int
    ⟨fun f hf ↦ h.surjective_of_injective (AddMonoidHom.toMultiplicative f) hf⟩

end Group

namespace FreeGroup

/-- Explicit non-surjective injective endomorphism of `FreeGroup (Fin 2)` sending generator $0$
to $a = \mathrm{of}(0)$ and generator $1$ to $b a b^{-1}$ where $b = \mathrm{of}(1)$. -/
def sanovEndoFinTwo : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹]

/-- Definitional formula for `FreeGroup.sanovEndoFinTwo`. -/
theorem sanovEndoFinTwo_def : sanovEndoFinTwo =
    FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹] := by
  rfl

/-- `FreeGroup.sanovEndoFinTwo` fixes generator `0`. -/
@[simp, grind =] theorem sanovEndoFinTwo_of_zero :
    sanovEndoFinTwo (FreeGroup.of 0) = FreeGroup.of 0 := by simp [sanovEndoFinTwo]

/-- `FreeGroup.sanovEndoFinTwo` maps generator `1` to `of 1 * of 0 * (of 1)⁻¹`. -/
@[simp, grind =] theorem sanovEndoFinTwo_of_one :
    sanovEndoFinTwo (FreeGroup.of 1) = FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  simp [sanovEndoFinTwo]

/-- The endomorphism `FreeGroup.sanovEndoFinTwo` on $F_2$ is injective because $a$ and $b a b^{-1}$
do not commute in the CSA group $F_2$. -/
theorem sanovEndoFinTwo_injective : Function.Injective sanovEndoFinTwo := by
  refine IsFreeGroup.injective_lift_of_not_commute fun hc ↦ ?_
  have hab : ¬ Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (FreeGroup.eq_of_commute_of_of h)
  have ha1 : (FreeGroup.of (0 : Fin 2)) ≠ 1 := fun h1 ↦ hab (h1 ▸ Commute.one_left _)
  exact hab ((Group.isCSA_iff_isCommTransitive_and_commute_conj.mp IsFreeGroup.isCSA).2
    (FreeGroup.of 0) (FreeGroup.of 1) ha1 hc)

/-- The endomorphism `FreeGroup.sanovEndoFinTwo` on $F_2$ is not surjective because projecting
$0 \mapsto 0$ and $1 \mapsto 1$ onto $\mathbb{Z}$ kills its entire image while sending
$\mathrm{of}(1)$ to $1$. -/
theorem not_surjective_sanovEndoFinTwo : ¬ Function.Surjective sanovEndoFinTwo := by
  intro hsurj
  let π : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift ![1, Multiplicative.ofAdd 1]
  have hπ_comp : π.comp sanovEndoFinTwo = 1 :=
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp [π]
  obtain ⟨w, hw⟩ := hsurj (FreeGroup.of 1)
  have h1 : π (sanovEndoFinTwo w) = 1 := DFunLike.congr_fun hπ_comp w
  rw [hw] at h1
  have hπ1 : π (FreeGroup.of 1) = Multiplicative.ofAdd 1 := by simp [π]
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) (hπ1.symm.trans h1)

/-- The rank-$2$ free group `FreeGroup (Fin 2)` (a nonabelian limit group) is not co-Hopfian. -/
theorem not_isCoHopfian_fin_two : ¬ Group.IsCoHopfian (FreeGroup (Fin 2)) :=
  fun h ↦ not_surjective_sanovEndoFinTwo (h.surjective_of_injective sanovEndoFinTwo
    sanovEndoFinTwo_injective)

end FreeGroup

end
