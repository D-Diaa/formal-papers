module

public import PaperLib.RepresentationTheory.Spin.PureSpinor

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Rank-Four Chiral Impurity vs. Low-Rank Automatic Chiral Purity

For a commutative ring `K` and a polarized quadratic `K`-module `(V, Q)` with polarization
`P : TauCeti.SpinPolarizationData Q`, this module establishes the sharp rank-four Cartan–Chevalley
separation between pure spinors and general chiral half-spinors:

1. **Rank-four chiral impurity (`Spin(8)`)**:
   the even half-spinor `rankFourImpureSpinor P b = 1 + b.ExteriorAlgebra Finset.univ`
   (`b : Module.Basis (Fin 4) K P.W`) belongs to `spinPlus Q P` (bundled as
   `rankFourImpureSpinorPlus P b : spinPlus Q P`), is nonzero over every nontrivial ring `K`, has
   trivial spinor null space `P.spinorNullSpace (rankFourImpureSpinor P b) = ⊥` when `P.line = ⊥`,
   and has Chevalley self-pairing `2` under both `P.chevalleyRevForm b` and
   `P.chevalleyStarForm b`; hence over any field `K` it is **not** a pure spinor.
2. **Characteristic-free automatic chiral purity in ranks `r ≤ 3`**:
   over an arbitrary field `K` (including characteristic `2`), whenever `P.line = ⊥` and
   `finrank K P.W ≤ 3` (equivalently `Fintype.card ι ≤ 3` for a basis `b : Module.Basis ι K P.W`),
   every nonzero homogeneous chiral half-spinor `s ∈ spinPlus Q P ∨ s ∈ spinMinus Q P` (`s ≠ 0`)
   — as well as every nonzero element `s : spinPlus Q P` or `s : spinMinus Q P` — is
   automatically a pure spinor.
3. **Concrete non-vacuity and separation witnesses**:
   explicit witnesses over `ℚ` on `splitEvenPolarization ℚ 4` (`Spin(8)`) and
   `splitEvenPolarization ℚ 3` (`Spin(6)`).

## Main declarations

- `SpinPolarizationData.rankFourImpureSpinor`,
  `SpinPolarizationData.rankFourImpureSpinor_mem_spinPlus`,
  `SpinPolarizationData.rankFourImpureSpinor_ne_zero`,
  `SpinPolarizationData.spinorNullSpace_rankFourImpureSpinor`,
  `SpinPolarizationData.chevalleyRevForm_rankFourImpureSpinor_self`,
  `SpinPolarizationData.chevalleyStarForm_rankFourImpureSpinor_self`,
  `SpinPolarizationData.not_isPureSpinor_rankFourImpureSpinor`
- `SpinPolarizationData.rankFourImpureSpinorPlus`,
  `SpinPolarizationData.coe_rankFourImpureSpinorPlus`,
  `SpinPolarizationData.rankFourImpureSpinorPlus_ne_zero`
- `SpinPolarizationData.isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three`,
  `SpinPolarizationData.isPureSpinor_of_mem_spinPlus_or_spinMinus_of_card_le_three`,
  `SpinPolarizationData.isPureSpinor_coe_spinPlus_of_finrank_le_three`,
  `SpinPolarizationData.isPureSpinor_coe_spinMinus_of_finrank_le_three`
- `SpinPolarizationData.splitEvenPolarization_four_pure_and_impure_witness`,
  `SpinPolarizationData.splitEvenPolarization_three_nonmonomial_pure_witness`
-/

public section

open CliffordAlgebra Module TauCeti
open TauCeti.SpinPolarizationData

namespace SpinPolarizationData

private lemma finiteDimensional_V_of_W' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [FiniteDimensional K P.W] :
    FiniteDimensional K V := by
  have : Module.Finite K P.W' := .equiv P.pairingEquiv.symm
  have : Module.Finite K P.line := .of_injective P.lineCoordinate P.lineCoordinate_injective
  exact .equiv P.decompositionEquiv

private lemma disjoint_W_W'' {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) : Disjoint P.W P.W' := by
  rw [Submodule.disjoint_def]
  intro v hvW hvW'
  have hsymm : P.decompositionEquiv.symm (((⟨v, hvW⟩ : P.W) : V) + ((0 : P.W') : V) +
      ((0 : P.line) : V)) =
      P.decompositionEquiv.symm (((0 : P.W) : V) + ((⟨v, hvW'⟩ : P.W') : V) +
      ((0 : P.line) : V)) := by simp
  rw [P.decompositionEquiv_symm_apply, P.decompositionEquiv_symm_apply] at hsymm
  exact congrArg Subtype.val (congrArg (Prod.fst ∘ Prod.fst) hsymm)

/-! ### 4. Rank-Four Chiral Impurity vs. Low-Rank Automatic Chiral Purity -/

section RankFourImpurity

section CommRingRankFour

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) (b : Module.Basis (Fin 4) K P.W)

/-- The **Cartan–Chevalley rank-four impure even half-spinor**
`ψ = 1 + w_0 ∧ w_1 ∧ w_2 ∧ w_3 : ExteriorAlgebra K P.W` associated with a rank-`4` basis
`b : Module.Basis (Fin 4) K P.W`. -/
noncomputable def rankFourImpureSpinor : ExteriorAlgebra K P.W :=
  1 + b.ExteriorAlgebra Finset.univ

/-- Defining formula for `SpinPolarizationData.rankFourImpureSpinor`. -/
theorem rankFourImpureSpinor_def :
    rankFourImpureSpinor P b = 1 + b.ExteriorAlgebra Finset.univ :=
  (rfl)

/-- `rankFourImpureSpinor P b` belongs to the even half-spin summand `spinPlus Q P`. -/
theorem rankFourImpureSpinor_mem_spinPlus :
    rankFourImpureSpinor P b ∈ spinPlus Q P := by
  rw [rankFourImpureSpinor_def, mem_spinPlus]
  have h1 : (1 : ExteriorAlgebra K P.W) ∈ evenOdd (0 : QuadraticForm K P.W) 0 :=
    SetLike.one_mem_graded _
  have huniv : b.ExteriorAlgebra Finset.univ ∈ evenOdd (0 : QuadraticForm K P.W) 0 := by
    have h := b.exteriorAlgebra_mem_evenOdd_card Finset.univ
    rwa [show ((Finset.univ : Finset (Fin 4)).card : ZMod 2) = 0 by decide] at h
  exact add_mem h1 huniv

/-- The **Cartan–Chevalley rank-four impure even half-spinor** viewed directly in the even
half-spin submodule `spinPlus Q P`. -/
noncomputable def rankFourImpureSpinorPlus : spinPlus Q P :=
  ⟨rankFourImpureSpinor P b, rankFourImpureSpinor_mem_spinPlus P b⟩

/-- Coercing `SpinPolarizationData.rankFourImpureSpinorPlus P b` to `ExteriorAlgebra K P.W`
recovers `SpinPolarizationData.rankFourImpureSpinor P b`. -/
@[simp, grind =]
theorem coe_rankFourImpureSpinorPlus :
    (rankFourImpureSpinorPlus P b : ExteriorAlgebra K P.W) = rankFourImpureSpinor P b :=
  (rfl)

/-- Over a nontrivial commutative ring `K`, `rankFourImpureSpinor P b` is nonzero. -/
theorem rankFourImpureSpinor_ne_zero [Nontrivial K] :
    rankFourImpureSpinor P b ≠ 0 := by
  intro h0
  have hcoord := congrArg b.topIntegral h0
  have h1 : b.topIntegral (1 : ExteriorAlgebra K P.W) = 0 := by
    have hmem : (1 : ExteriorAlgebra K P.W) ∈ ⋀[K]^0 P.W := SetLike.one_mem_graded _
    exact b.topIntegral_eq_zero_of_mem_exteriorPower_ne hmem (by decide)
  rw [rankFourImpureSpinor_def, map_add, h1, b.topIntegral_basis_univ, zero_add, map_zero] at hcoord
  exact one_ne_zero hcoord

/-- Over a nontrivial commutative ring `K`, `rankFourImpureSpinorPlus P b` is nonzero in
`spinPlus Q P`. -/
theorem rankFourImpureSpinorPlus_ne_zero [Nontrivial K] :
    rankFourImpureSpinorPlus P b ≠ 0 :=
  fun h0 ↦ rankFourImpureSpinor_ne_zero P b (congrArg Subtype.val h0)

/-- **Trivial null space of `rankFourImpureSpinor`**: for any even polarization (`P.line = ⊥`) over
a commutative ring `K`, `P.spinorNullSpace (rankFourImpureSpinor P b) = ⊥`. -/
@[simp]
theorem spinorNullSpace_rankFourImpureSpinor (hline : P.line = ⊥) :
    P.spinorNullSpace (rankFourImpureSpinor P b) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
  have hz : (z : V) = 0 := Submodule.mem_bot K |>.mp (hline ▸ z.2)
  rw [P.decompositionEquiv_apply, hz, add_zero] at hv ⊢
  rw [mem_spinorNullSpace_iff, rankFourImpureSpinor_def, map_add (CliffordAlgebra.ι Q),
    map_add (spinAction Q P), LinearMap.add_apply, map_add, map_add, spinAction_ι, spinAction_ι,
    P.cliffordOperator_coe_W, P.cliffordOperator_coe_W', P.wedge_apply, mul_one,
    P.contract_apply,
    show (1 : ExteriorAlgebra K P.W) = algebraMap K (ExteriorAlgebra K P.W) 1 from
      (map_one _).symm,
    contractLeft_algebraMap] at hv
  have htop0 : P.wedge x (b.ExteriorAlgebra Finset.univ) = 0 := by
    have : Module.Free K P.W := .of_basis b
    have : Module.Finite K P.W := .of_basis b
    rcases subsingleton_or_nontrivial K with _ | _
    · have : Subsingleton (ExteriorAlgebra K P.W) := Module.subsingleton K _
      exact Subsingleton.elim _ _
    · have hmem : P.wedge x (b.ExteriorAlgebra Finset.univ) ∈ ⋀[K]^5 P.W := by
        rw [P.wedge_apply]
        have hu : b.ExteriorAlgebra Finset.univ ∈ ⋀[K]^4 P.W := by
          have h := (b.exteriorPower 4
            (⟨Finset.univ, Finset.card_fin 4⟩ : Set.powersetCard (Fin 4) 4)).2
          rwa [← _root_.ExteriorAlgebra.basis_eq_coe_basis] at h
        exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower x hu
      have hfin : finrank K P.W = 4 := by rw [finrank_eq_card_basis b, Fintype.card_fin]
      exact ZeroMemClass.coe_eq_zero.mpr
        (exteriorPower.eq_zero_of_finrank_lt 5 (by omega) ⟨_, hmem⟩)
  rw [htop0] at hv
  have hv' : ExteriorAlgebra.ι K x + P.contract y (b.ExteriorAlgebra Finset.univ) = 0 := by
    simpa only [add_zero, zero_add] using hv
  have hxmem : ExteriorAlgebra.ι K x ∈ ⋀[K]^1 P.W :=
    TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one x
  have hymem : P.contract y (b.ExteriorAlgebra Finset.univ) ∈ ⋀[K]^3 P.W := by
    rw [P.contract_apply]
    have hu : b.ExteriorAlgebra Finset.univ ∈ ⋀[K]^4 P.W := by
      have h := (b.exteriorPower 4
        (⟨Finset.univ, Finset.card_fin 4⟩ : Set.powersetCard (Fin 4) 4)).2
      rwa [← _root_.ExteriorAlgebra.basis_eq_coe_basis] at h
    exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hu
  have hdisj : Disjoint (⋀[K]^1 P.W) (⋀[K]^3 P.W) :=
    DirectSum.Decomposition.isInternal (fun n ↦ ⋀[K]^n P.W) |>.submodule_iSupIndep 1
      |>.mono_right (le_iSup₂_of_le 3 (by decide) le_rfl)
  have hx0 : ExteriorAlgebra.ι K x = 0 :=
    Submodule.disjoint_def.mp hdisj _ hxmem (eq_neg_of_add_eq_zero_left hv' ▸ neg_mem hymem)
  rw [hx0, zero_add] at hv'
  have hx_eq : x = 0 := (_root_.ExteriorAlgebra.ι_eq_zero_iff x).mp hx0
  have hy_null : ((0 : P.W) : V) + (y : V) ∈ P.spinorNullSpace (b.ExteriorAlgebra Finset.univ) := by
    rw [mem_spinorNullSpace_iff, Submodule.coe_zero, zero_add, spinAction_ι,
      P.cliffordOperator_coe_W']
    exact hv'
  have hy_span : y ∈ Submodule.span K
      (P.dualBasis b '' (((Finset.univ : Finset (Fin 4))ᶜ : Finset (Fin 4)) : Set (Fin 4))) :=
    (P.mem_spinorNullSpace_exteriorAlgebra_iff b Finset.univ 0 y).mp hy_null |>.2
  simp only [Finset.compl_univ, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
    Submodule.mem_bot] at hy_span
  simp [hx_eq, hy_span]

/-- **Self-pairing of `rankFourImpureSpinor` under `chevalleyRevForm` equals `2`**. -/
theorem chevalleyRevForm_rankFourImpureSpinor_self :
    P.chevalleyRevForm b (rankFourImpureSpinor P b) (rankFourImpureSpinor P b) = 2 := by
  have hempty : b.ExteriorAlgebra (∅ : Finset (Fin 4)) = 1 := by
    simp [b.exteriorAlgebra_eq_prod_map_sort]
  have h11 : P.chevalleyRevForm b 1 1 = 0 := by
    rw [← hempty]
    exact P.chevalleyRevForm_basis_eq_zero_of_ne_compl b (by decide)
  have huu : P.chevalleyRevForm b (b.ExteriorAlgebra Finset.univ)
      (b.ExteriorAlgebra Finset.univ) = 0 :=
    P.chevalleyRevForm_basis_eq_zero_of_ne_compl b (by decide)
  have h1u : P.chevalleyRevForm b 1 (b.ExteriorAlgebra Finset.univ) = 1 := by
    rw [chevalleyRevForm_apply, reverse.map_one, one_mul, b.topIntegral_basis_univ]
  have hu1 : P.chevalleyRevForm b (b.ExteriorAlgebra Finset.univ) 1 = 1 := by
    rw [P.chevalleyRevForm_swap b 1 (b.ExteriorAlgebra Finset.univ), h1u]
    have hc : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
    rw [hc]; norm_num
  rw [rankFourImpureSpinor_def, map_add (P.chevalleyRevForm b), LinearMap.add_apply,
    map_add ((P.chevalleyRevForm b) 1),
    map_add ((P.chevalleyRevForm b) (b.ExteriorAlgebra Finset.univ)), h11, h1u, hu1, huu]
  ring

/-- **Self-pairing of `rankFourImpureSpinor` under `chevalleyStarForm` equals `2`**. -/
theorem chevalleyStarForm_rankFourImpureSpinor_self :
    P.chevalleyStarForm b (rankFourImpureSpinor P b) (rankFourImpureSpinor P b) = 2 := by
  rw [chevalleyStarForm_eq_chevalleyRevForm_involute,
    involute_eq_of_mem_even ((mem_spinPlus P).mp (rankFourImpureSpinor_mem_spinPlus P b)),
    chevalleyRevForm_rankFourImpureSpinor_self P b]

end CommRingRankFour

/-- Over any field `K`, `rankFourImpureSpinor P b` is **not** a pure spinor. -/
theorem not_isPureSpinor_rankFourImpureSpinor {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) (b : Module.Basis (Fin 4) K P.W)
    (hline : P.line = ⊥) : ¬ P.IsPureSpinor (rankFourImpureSpinor P b) := by
  intro hpure
  have hfin := hpure.finrank_spinorNullSpace
  rw [spinorNullSpace_rankFourImpureSpinor P b hline, finrank_bot, finrank_eq_card_basis b,
    Fintype.card_fin] at hfin
  omega

end RankFourImpurity

section LowRankAutomaticPurity

private lemma graph_subspace_finrank_eq_finrank_W {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)
    [FiniteDimensional K P.W] (L : P.W' →ₗ[K] P.W) :
    finrank K (LinearMap.range (P.W.subtype ∘ₗ L + P.W'.subtype)) = finrank K P.W := by
  have : FiniteDimensional K P.W' := .equiv P.pairingEquiv.symm
  have hinj : Function.Injective (P.W.subtype ∘ₗ L + P.W'.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_subtype] at hy
    have hval : ((L y : P.W) : V) + (y : V) + ((0 : P.line) : V) =
        ((0 : P.W) : V) + ((0 : P.W') : V) + ((0 : P.line) : V) := by simpa using hy
    have hsymm := congrArg P.decompositionEquiv.symm hval
    rw [P.decompositionEquiv_symm_apply, P.decompositionEquiv_symm_apply] at hsymm
    exact Submodule.mem_bot K |>.mpr (congrArg (Prod.snd ∘ Prod.fst) hsymm)
  rw [LinearMap.finrank_range_of_inj hinj, P.finrank_W'_eq_finrank_W]

private lemma isPureSpinor_of_mem_exteriorPower_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)
    [FiniteDimensional K P.W] (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W} (hs : s ≠ 0)
    (hs1 : s ∈ ⋀[K]^1 P.W) : P.IsPureSpinor s := by
  have hs_eq : s = ExteriorAlgebra.ι K (ExteriorAlgebra.ιInv s) :=
    (TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hs1).symm
  set w : P.W := ExteriorAlgebra.ιInv s
  have hw : w ≠ 0 := fun hw0 ↦ hs (by rw [hs_eq, hw0, map_zero])
  have hli : LinearIndepOn K id ({w} : Set P.W) :=
    (linearIndepOn_singleton_iff (R := K) (v := id)).mpr hw
  let bBasis : Module.Basis (hli.extend (Set.subset_univ _)) K P.W := Module.Basis.extend hli
  let idx : hli.extend (Set.subset_univ _) := ⟨w, Module.Basis.subset_extend hli rfl⟩
  have : Fintype (hli.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let _ : LinearOrder (hli.extend (Set.subset_univ _)) := WellOrderingRel.isWellOrder.linearOrder
  have hb_idx : bBasis idx = w := Module.Basis.extend_apply_self hli idx
  have hs_basis : s = bBasis.ExteriorAlgebra {idx} := by
    rw [TauCeti.ExteriorAlgebra.basis_singleton, hb_idx, hs_eq]
  rw [hs_basis]
  exact P.isPureSpinor_exteriorAlgebra bBasis hline {idx}

private lemma even_fin_one_eq {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (b : Module.Basis (Fin 1) K M) {s : ExteriorAlgebra K M}
    (hs : s ∈ evenOdd (0 : QuadraticForm K M) 0) :
    s = (b.ExteriorAlgebra.repr s ∅) • (1 : ExteriorAlgebra K M) := by
  have h0 : ∀ S : Finset (Fin 1), (S.card : ZMod 2) ≠ 0 → b.ExteriorAlgebra.repr s S = 0 :=
    b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hs
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr s]
  rw [Finset.sum_eq_single ∅]
  · simp [b.exteriorAlgebra_eq_prod_map_sort]
  · intro S _ hS
    have hcard : (S.card : ZMod 2) ≠ 0 := by revert S; decide
    rw [h0 S hcard, zero_smul]
  · simp

private lemma even_fin_two_eq {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (b : Module.Basis (Fin 2) K M) {s : ExteriorAlgebra K M}
    (hs : s ∈ evenOdd (0 : QuadraticForm K M) 0) :
    s = (b.ExteriorAlgebra.repr s ∅) • (1 : ExteriorAlgebra K M) +
      (b.ExteriorAlgebra.repr s Finset.univ) • b.ExteriorAlgebra Finset.univ := by
  have h0 : ∀ S : Finset (Fin 2), (S.card : ZMod 2) ≠ 0 → b.ExteriorAlgebra.repr s S = 0 :=
    b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hs
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr s]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
      ({∅, Finset.univ} : Finset (Finset (Fin 2))) ∪
        ((Finset.univ : Finset (Finset (Fin 2))) \ {∅, Finset.univ}) := by decide
  rw [huniv, Finset.sum_union (by decide), Finset.sum_pair (by decide)]
  have hrest : ∑ x ∈ (Finset.univ : Finset (Finset (Fin 2))) \ {∅, Finset.univ},
      b.ExteriorAlgebra.repr s x • b.ExteriorAlgebra x = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : (S.card : ZMod 2) ≠ 0 := by revert S; decide
    rw [h0 S hcard, zero_smul]
  rw [hrest, add_zero, show b.ExteriorAlgebra (∅ : Finset (Fin 2)) = 1 by
    simp [b.exteriorAlgebra_eq_prod_map_sort]]

private lemma even_fin_three_eq {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (b : Module.Basis (Fin 3) K M) {s : ExteriorAlgebra K M}
    (hs : s ∈ evenOdd (0 : QuadraticForm K M) 0) :
    ∃ (a c01 c02 c12 : K),
      s = a • (1 : ExteriorAlgebra K M) +
        (c01 • b.ExteriorAlgebra {0, 1} + c02 • b.ExteriorAlgebra {0, 2} +
          c12 • b.ExteriorAlgebra {1, 2}) := by
  have h0 : ∀ S : Finset (Fin 3), (S.card : ZMod 2) ≠ 0 → b.ExteriorAlgebra.repr s S = 0 :=
    b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hs
  refine ⟨b.ExteriorAlgebra.repr s ∅, b.ExteriorAlgebra.repr s {0, 1},
    b.ExteriorAlgebra.repr s {0, 2}, b.ExteriorAlgebra.repr s {1, 2}, ?_⟩
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr s]
  let evens : Finset (Finset (Fin 3)) := {∅, {0, 1}, {0, 2}, {1, 2}}
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      evens ∪ ((Finset.univ : Finset (Finset (Fin 3))) \ evens) := by decide
  rw [huniv, Finset.sum_union (by decide)]
  have hrest : ∑ x ∈ (Finset.univ : Finset (Finset (Fin 3))) \ evens,
      b.ExteriorAlgebra.repr s x • b.ExteriorAlgebra x = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : (S.card : ZMod 2) ≠ 0 := by revert S; decide
    rw [h0 S hcard, zero_smul]
  rw [hrest, add_zero]
  have hevens : ∑ x ∈ evens, b.ExteriorAlgebra.repr s x • b.ExteriorAlgebra x =
      b.ExteriorAlgebra.repr s ∅ • b.ExteriorAlgebra ∅ +
        (b.ExteriorAlgebra.repr s {0, 1} • b.ExteriorAlgebra {0, 1} +
          b.ExteriorAlgebra.repr s {0, 2} • b.ExteriorAlgebra {0, 2} +
          b.ExteriorAlgebra.repr s {1, 2} • b.ExteriorAlgebra {1, 2}) := by
    simp only [evens,
      Finset.sum_insert (by decide :
        (∅ : Finset (Fin 3)) ∉ ({ {0, 1}, {0, 2}, {1, 2} } : Finset _)),
      Finset.sum_insert (by decide : ({0, 1} : Finset (Fin 3)) ∉ ({ {0, 2}, {1, 2} } : Finset _)),
      Finset.sum_insert (by decide : ({0, 2} : Finset (Fin 3)) ∉ ({ {1, 2} } : Finset _)),
      Finset.sum_singleton]
    abel
  rw [hevens, show b.ExteriorAlgebra (∅ : Finset (Fin 3)) = 1 by
    simp [b.exteriorAlgebra_eq_prod_map_sort]]

private lemma contractLeft_ι_mul_ι {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (d : Module.Dual K M) (x y : M) :
    contractLeft (Q := (0 : QuadraticForm K M)) d
        (ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) =
      d x • ExteriorAlgebra.ι K y - d y • ExteriorAlgebra.ι K x := by
  have hy1 : ExteriorAlgebra.ι K y = ExteriorAlgebra.ι K y * 1 := (mul_one _).symm
  conv_lhs => rw [hy1]
  change contractLeft (Q := (0 : QuadraticForm K M)) d
      (CliffordAlgebra.ι _ x * (CliffordAlgebra.ι _ y * 1)) = _
  rw [contractLeft_ι_mul, contractLeft_ι_mul,
    show (1 : ExteriorAlgebra K M) = algebraMap K (ExteriorAlgebra K M) 1 from (map_one _).symm,
    contractLeft_algebraMap, mul_zero, sub_zero, map_one, mul_one, mul_smul_comm, mul_one]

private lemma wedge_contract_self_twoForm_fin_three {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] (b : Module.Basis (Fin 3) K M) (d : Module.Dual K M)
    (c01 c02 c12 : K) :
    let ω : ExteriorAlgebra K M :=
      c01 • b.ExteriorAlgebra {0, 1} + c02 • b.ExteriorAlgebra {0, 2} +
        c12 • b.ExteriorAlgebra {1, 2}
    contractLeft (Q := (0 : QuadraticForm K M)) d ω * ω = 0 := by
  intro ω
  set e0 : ExteriorAlgebra K M := ExteriorAlgebra.ι K (b 0)
  set e1 : ExteriorAlgebra K M := ExteriorAlgebra.ι K (b 1)
  set e2 : ExteriorAlgebra K M := ExteriorAlgebra.ι K (b 2)
  have hp01 : b.ExteriorAlgebra {0, 1} = e0 * e1 := TauCeti.ExteriorAlgebra.basis_pair b (by decide)
  have hp02 : b.ExteriorAlgebra {0, 2} = e0 * e2 := TauCeti.ExteriorAlgebra.basis_pair b (by decide)
  have hp12 : b.ExteriorAlgebra {1, 2} = e1 * e2 := TauCeti.ExteriorAlgebra.basis_pair b (by decide)
  have hsq (x : M) : ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K x = 0 :=
    ExteriorAlgebra.ι_sq_zero x
  have hswap (x y : M) : ExteriorAlgebra.ι K y * ExteriorAlgebra.ι K x =
      -(ExteriorAlgebra.ι K x * ExteriorAlgebra.ι K y) :=
    eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap x y)
  have h001 : e0 * (e0 * e1) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h101 : e1 * (e0 * e1) = 0 := by
    rw [← mul_assoc, hswap (b 0) (b 1), neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h002 : e0 * (e0 * e2) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h202 : e2 * (e0 * e2) = 0 := by
    rw [← mul_assoc, hswap (b 0) (b 2), neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h112 : e1 * (e1 * e2) = 0 := by rw [← mul_assoc, hsq, zero_mul]
  have h212 : e2 * (e1 * e2) = 0 := by
    rw [← mul_assoc, hswap (b 1) (b 2), neg_mul, mul_assoc, hsq, mul_zero, neg_zero]
  have h201 : e2 * (e0 * e1) = e0 * (e1 * e2) := by
    rw [← mul_assoc, hswap (b 0) (b 2), neg_mul, mul_assoc, hswap (b 1) (b 2), mul_neg, neg_neg]
  have h102 : e1 * (e0 * e2) = -(e0 * (e1 * e2)) := by
    rw [← mul_assoc, hswap (b 0) (b 1), neg_mul, mul_assoc]
  have hω_eq : ω = c01 • (e0 * e1) + c02 • (e0 * e2) + c12 • (e1 * e2) := by
    simp only [ω, hp01, hp02, hp12]
  have hcontract : contractLeft (Q := (0 : QuadraticForm K M)) d ω =
      (-(c01 * d (b 1) + c02 * d (b 2))) • e0 +
        (c01 * d (b 0) - c12 * d (b 2)) • e1 +
        (c02 * d (b 0) + c12 * d (b 1)) • e2 := by
    rw [hω_eq, map_add, map_add, map_smul, map_smul, map_smul,
      contractLeft_ι_mul_ι, contractLeft_ι_mul_ι, contractLeft_ι_mul_ι]
    module
  have hm0 : e0 * ω = c12 • (e0 * (e1 * e2)) := by
    rw [hω_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, h001, h002]
    module
  have hm1 : e1 * ω = (-c02) • (e0 * (e1 * e2)) := by
    rw [hω_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, h101, h102, h112]
    module
  have hm2 : e2 * ω = c01 • (e0 * (e1 * e2)) := by
    rw [hω_eq, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, h201, h202, h212]
    module
  rw [hcontract, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, hm0, hm1, hm2,
    smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
  have hcoef : -(c01 * d (b 1) + c02 * d (b 2)) * c12 +
      (c01 * d (b 0) - c12 * d (b 2)) * -c02 +
      (c02 * d (b 0) + c12 * d (b 1)) * c01 = 0 := by ring
  rw [hcoef, zero_smul]

private lemma isPureSpinor_of_one_add_twoForm {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)
    [FiniteDimensional K P.W] (hline : P.line = ⊥) {a : K} (ha : a ≠ 0)
    {ω : ExteriorAlgebra K P.W} (hω : ω ∈ ⋀[K]^2 P.W)
    (hsq : ∀ y : P.W', contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) ω * ω = 0)
    (hne : a • (1 : ExteriorAlgebra K P.W) + ω ≠ 0) :
    P.IsPureSpinor (a • (1 : ExteriorAlgebra K P.W) + ω) := by
  have : FiniteDimensional K V := finiteDimensional_V_of_W' P
  let L : P.W' →ₗ[K] P.W := -(a⁻¹ • (ExteriorAlgebra.ιInv ∘ₗ (P.contract.flip ω)))
  refine (P.isPureSpinor_iff_finrank_le hline hne).mpr ?_
  rw [← graph_subspace_finrank_eq_finrank_W P L]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_subtype,
    mem_spinorNullSpace_iff, map_add (CliffordAlgebra.ι Q), map_add (spinAction Q P),
    LinearMap.add_apply, spinAction_ι, spinAction_ι, P.cliffordOperator_coe_W,
    P.cliffordOperator_coe_W', map_add, map_add, map_smul, map_smul, P.wedge_apply, mul_one,
    P.contract_apply,
    show (1 : ExteriorAlgebra K P.W) = algebraMap K (ExteriorAlgebra K P.W) 1 from
      (map_one _).symm,
    contractLeft_algebraMap, smul_zero, zero_add]
  have hιL : ExteriorAlgebra.ι K (L y) = -(a⁻¹ • P.contract y ω) := by
    simp only [L, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, map_neg, map_smul]
    rw [P.contract_apply, TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
      (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hω)]
  have hwω : P.wedge (L y) ω = 0 := by
    rw [P.wedge_apply, hιL, neg_mul, smul_mul_assoc, P.contract_apply, hsq y, smul_zero, neg_zero]
  rw [hwω, add_zero, hιL, smul_neg, smul_inv_smul₀ ha, P.contract_apply, neg_add_cancel]

private lemma basis_mem_exteriorPower {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [LinearOrder ι] (b : Module.Basis ι K M) (S : Finset ι) {k : ℕ} (hk : S.card = k) :
    b.ExteriorAlgebra S ∈ ⋀[K]^k M := by
  subst hk
  have h := (b.exteriorPower S.card (⟨S, rfl⟩ : Set.powersetCard ι S.card)).2
  rwa [← _root_.ExteriorAlgebra.basis_eq_coe_basis] at h

private lemma isPureSpinor_of_mem_spinPlus_fin_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)
    (b : Module.Basis (Fin 2) K P.W) (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W}
    (hs : s ≠ 0) (heven : s ∈ spinPlus Q P) : P.IsPureSpinor s := by
  have : FiniteDimensional K P.W := .of_basis b
  have hs_eq := even_fin_two_eq b ((mem_spinPlus P).mp heven)
  set a : K := b.ExteriorAlgebra.repr s ∅
  set c : K := b.ExteriorAlgebra.repr s Finset.univ
  by_cases ha : a = 0
  · have hc : c ≠ 0 := fun hc0 ↦ hs (by rw [hs_eq, ha, hc0, zero_smul, zero_smul, add_zero])
    rw [hs_eq, ha, zero_smul, zero_add]
    exact (P.isPureSpinor_exteriorAlgebra b hline Finset.univ).smul hc
  · have hω2 : c • b.ExteriorAlgebra Finset.univ ∈ ⋀[K]^2 P.W :=
      Submodule.smul_mem _ _ (basis_mem_exteriorPower b Finset.univ (Finset.card_fin 2))
    have hsq (y : P.W') :
        contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
          (c • b.ExteriorAlgebra Finset.univ) * (c • b.ExteriorAlgebra Finset.univ) = 0 := by
      have : Module.Free K P.W := .of_basis b
      have hm1 : contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
          (c • b.ExteriorAlgebra Finset.univ) ∈ ⋀[K]^1 P.W :=
        TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hω2
      have hm3 : contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
          (c • b.ExteriorAlgebra Finset.univ) * (c • b.ExteriorAlgebra Finset.univ) ∈
          ⋀[K]^(1 + 2) P.W :=
        SetLike.mul_mem_graded hm1 hω2
      have hfin : finrank K P.W = 2 := by rw [finrank_eq_card_basis b, Fintype.card_fin]
      exact ZeroMemClass.coe_eq_zero.mpr
        (exteriorPower.eq_zero_of_finrank_lt (1 + 2) (by omega) ⟨_, hm3⟩)
    rw [hs_eq]
    exact isPureSpinor_of_one_add_twoForm P hline ha hω2 hsq (hs_eq ▸ hs)

private lemma isPureSpinor_of_mem_spinPlus_fin_three {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q)
    (b : Module.Basis (Fin 3) K P.W) (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W}
    (hs : s ≠ 0) (heven : s ∈ spinPlus Q P) : P.IsPureSpinor s := by
  have : FiniteDimensional K P.W := .of_basis b
  have : FiniteDimensional K V := finiteDimensional_V_of_W' P
  obtain ⟨a, c01, c02, c12, hs_eq⟩ := even_fin_three_eq b ((mem_spinPlus P).mp heven)
  set ω : ExteriorAlgebra K P.W :=
    c01 • b.ExteriorAlgebra {0, 1} + c02 • b.ExteriorAlgebra {0, 2} +
      c12 • b.ExteriorAlgebra {1, 2}
  have hω2 : ω ∈ ⋀[K]^2 P.W :=
    add_mem
      (add_mem (Submodule.smul_mem _ _ (basis_mem_exteriorPower b {0, 1} (by decide)))
        (Submodule.smul_mem _ _ (basis_mem_exteriorPower b {0, 2} (by decide))))
      (Submodule.smul_mem _ _ (basis_mem_exteriorPower b {1, 2} (by decide)))
  by_cases ha : a ≠ 0
  · rw [hs_eq]
    exact isPureSpinor_of_one_add_twoForm P hline ha hω2
      (fun y ↦ wedge_contract_self_twoForm_fin_three b (P.pairingEquiv y) c01 c02 c12)
      (hs_eq ▸ hs)
  · push Not at ha
    have hω_ne : ω ≠ 0 := fun h0 ↦ hs (by rw [hs_eq, ha, zero_smul, zero_add, h0])
    let C : P.W' →ₗ[K] P.W := ExteriorAlgebra.ιInv ∘ₗ P.contract.flip ω
    have : FiniteDimensional K P.W' := .equiv P.pairingEquiv.symm
    have h_eq : s = ω := by rw [hs_eq, ha, zero_smul, zero_add]
    rw [h_eq]
    refine (P.isPureSpinor_iff_finrank_le hline hω_ne).mpr ?_
    let U₁ : Submodule K V := (LinearMap.range C).map P.W.subtype
    let U₂ : Submodule K V := (LinearMap.ker C).map P.W'.subtype
    have hle₁ : U₁ ≤ P.spinorNullSpace ω := by
      rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
      rw [mem_spinorNullSpace_iff, Submodule.coe_subtype, spinAction_ι, P.cliffordOperator_coe_W,
        P.wedge_apply]
      have hCy : ExteriorAlgebra.ι K (C y) =
          contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) ω := by
        simp only [C, LinearMap.comp_apply, LinearMap.flip_apply, P.contract_apply]
        exact TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
          (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hω2)
      rw [hCy]
      exact wedge_contract_self_twoForm_fin_three b (P.pairingEquiv y) c01 c02 c12
    have hle₂ : U₂ ≤ P.spinorNullSpace ω := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_spinorNullSpace_iff, Submodule.coe_subtype, spinAction_ι, P.cliffordOperator_coe_W']
      have h0 : ExteriorAlgebra.ι K (C y) = 0 := by rw [LinearMap.mem_ker.mp hy, map_zero]
      have hCy : ExteriorAlgebra.ι K (C y) = P.contract y ω := by
        simp only [C, LinearMap.comp_apply, LinearMap.flip_apply, P.contract_apply]
        exact TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
          (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hω2)
      exact hCy.symm.trans h0
    have hdisj : Disjoint U₁ U₂ :=
      (disjoint_W_W'' P).mono (Submodule.map_subtype_le P.W _) (Submodule.map_subtype_le P.W' _)
    have hdim : finrank K ↥(U₁ ⊔ U₂) = finrank K P.W := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
      rw [hdisj.eq_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
        Submodule.finrank_map_subtype_eq, LinearMap.finrank_range_add_finrank_ker,
        P.finrank_W'_eq_finrank_W] at hsup
      exact hsup
    rw [← hdim]
    exact Submodule.finrank_mono (sup_le hle₁ hle₂)

private lemma odd_fin_three_reduce {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) (b : Module.Basis (Fin 3) K P.W)
    (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W} (hs : s ≠ 0) (hodd : s ∈ spinMinus Q P) :
    P.IsPureSpinor s := by
  have : FiniteDimensional K P.W := .of_basis b
  have : FiniteDimensional K V := finiteDimensional_V_of_W' P
  let v₀ : V := (b 0 : V) - (P.dualVector b 0 : V)
  have hQv₀ : Q v₀ = -1 := by
    have hv₀_eq : v₀ = (b 0 : V) + ((-P.dualVector b 0 : P.W') : V) + ((0 : P.line) : V) := by
      simp [v₀, sub_eq_add_neg]
    rw [hv₀_eq, P.quadraticForm_coe_add_coe_add_coe, Submodule.coe_zero, map_zero Q, add_zero,
      Submodule.coe_neg, QuadraticMap.polar_neg_right, P.polar_dualVector_self b 0]
  let A := spinAction Q P (CliffordAlgebra.ι Q v₀)
  have hA_sq (x : ExteriorAlgebra K P.W) : A (A x) = -x := by
    change (A * A) x = -x
    rw [← map_mul, ι_sq_scalar, hQv₀, AlgHom.commutes, Module.algebraMap_end_apply, neg_one_smul]
  have hA_inj : Function.Injective A := fun x y hxy ↦
    neg_injective (by rw [← hA_sq x, ← hA_sq y, hxy])
  have hAs_ne : A s ≠ 0 := fun h0 ↦ hs (hA_inj (h0.trans (map_zero A).symm))
  have hAs_even : A s ∈ spinPlus Q P :=
    (map_spinAction_spinMinus_le_spinPlus P hline (ι_mem_evenOdd_one Q v₀)) ⟨s, hodd, rfl⟩
  have hpure_As : P.IsPureSpinor (A s) :=
    isPureSpinor_of_mem_spinPlus_fin_three P b hline hAs_ne hAs_even
  let Rlin : V →ₗ[K] V := LinearMap.id + (Q.polarBilin.flip v₀).smulRight v₀
  have hR_inv (u : V) : Rlin (Rlin u) = u := by
    simp only [Rlin, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.flip_apply, QuadraticMap.polarBilin_apply_apply]
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hQv₀]
    module
  let R : V ≃ₗ[K] V := LinearEquiv.ofInvolutive Rlin hR_inv
  have hR_apply (u : V) : R u = u + QuadraticMap.polar Q u v₀ • v₀ := rfl
  have hconj (u : V) : A (spinAction Q P (CliffordAlgebra.ι Q u) (A s)) =
      spinAction Q P (CliffordAlgebra.ι Q (R u)) s := by
    have h3 : CliffordAlgebra.ι Q v₀ * (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v₀) =
        CliffordAlgebra.ι Q (R u) := by
      have hsub : CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v₀ =
          algebraMap K (CliffordAlgebra Q) (QuadraticMap.polar Q u v₀) -
            CliffordAlgebra.ι Q v₀ * CliffordAlgebra.ι Q u :=
        eq_sub_of_add_eq (ι_mul_ι_add_swap (Q := Q) u v₀)
      rw [hsub, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, ← mul_assoc, ι_sq_scalar,
        hQv₀, map_neg, map_one, neg_one_mul, sub_neg_eq_add, hR_apply, map_add, map_smul,
        add_comm]
    change (spinAction Q P (CliffordAlgebra.ι Q v₀) *
      (spinAction Q P (CliffordAlgebra.ι Q u) * spinAction Q P (CliffordAlgebra.ι Q v₀))) s = _
    rw [← map_mul, ← map_mul, h3]
  have hnull : P.spinorNullSpace s = (P.spinorNullSpace (A s)).map R.toLinearMap := by
    ext w
    rw [Submodule.mem_map]
    refine ⟨fun hw ↦ ⟨R.symm w, ?_, R.apply_symm_apply w⟩, ?_⟩
    · rw [mem_spinorNullSpace_iff]
      apply hA_inj
      rw [map_zero, hconj (R.symm w), R.apply_symm_apply, (P.mem_spinorNullSpace_iff).mp hw]
    · rintro ⟨u, hu, rfl⟩
      rw [LinearEquiv.coe_coe, mem_spinorNullSpace_iff, ← hconj u,
        (P.mem_spinorNullSpace_iff).mp hu, map_zero]
  rw [isPureSpinor_iff]
  refine ⟨hs, inferInstance, ?_⟩
  rw [hnull, LinearEquiv.finrank_map_eq, hpure_As.finrank_spinorNullSpace]

private lemma odd_fin_le_two_mem_exteriorPower_one {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {n : ℕ} (hn : n ≤ 2) (b : Module.Basis (Fin n) K M) {s : ExteriorAlgebra K M}
    (hs : s ∈ evenOdd (0 : QuadraticForm K M) 1) : s ∈ ⋀[K]^1 M := by
  have h0 : ∀ S : Finset (Fin n), (S.card : ZMod 2) ≠ 1 → b.ExteriorAlgebra.repr s S = 0 :=
    b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hs
  rw [← b.ExteriorAlgebra.sum_repr s]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  by_cases hc : b.ExteriorAlgebra.repr s S = 0
  · rw [hc, zero_smul]; exact zero_mem _
  · have hcard_mod : (S.card : ZMod 2) = 1 := by_contra fun hne ↦ hc (h0 S hne)
    have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
    have hcard : S.card = 1 := by
      have hodd : S.card % 2 = 1 := by
        have h1 : ((S.card % 2 : ℕ) : ZMod 2) = 1 := by rwa [ZMod.natCast_mod]
        rcases Nat.mod_two_eq_zero_or_one S.card with hmod | hmod
        · rw [hmod, Nat.cast_zero] at h1; exact absurd h1 (by decide)
        · exact hmod
      omega
    exact Submodule.smul_mem _ _ (basis_mem_exteriorPower b S hcard)

/-- **Low-rank automatic chiral purity (`finrank ≤ 3`)**: over any field `K` (including
characteristic `2`), for any even polarization (`P.line = ⊥`) with `P.W` finite-dimensional of
dimension `finrank K P.W ≤ 3`, every nonzero homogeneous chiral spinor
`s ∈ spinPlus Q P ∨ s ∈ spinMinus Q P` (`s ≠ 0`) is automatically a pure spinor. -/
theorem isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [FiniteDimensional K P.W]
    (hline : P.line = ⊥) (hrank : finrank K P.W ≤ 3) {s : ExteriorAlgebra K P.W} (hs : s ≠ 0)
    (hchiral : s ∈ spinPlus Q P ∨ s ∈ spinMinus Q P) :
    P.IsPureSpinor s := by
  have : FiniteDimensional K V := finiteDimensional_V_of_W' P
  obtain ⟨r, hr_le, hr⟩ : ∃ r ≤ 3, finrank K P.W = r := ⟨finrank K P.W, hrank, rfl⟩
  let b : Module.Basis (Fin r) K P.W := (Module.finBasis K P.W).reindex (finCongr hr)
  interval_cases r
  · exact (P.isPureSpinor_iff_finrank_le hline hs).mpr (by rw [hr]; exact Nat.zero_le _)
  · rcases hchiral with heven | hodd
    · have hs_eq := even_fin_one_eq b ((mem_spinPlus P).mp heven)
      have ha : b.ExteriorAlgebra.repr s ∅ ≠ 0 :=
        fun ha0 ↦ hs (by rw [hs_eq, ha0, zero_smul])
      rw [hs_eq]
      exact (P.isPureSpinor_one hline).smul ha
    · exact isPureSpinor_of_mem_exteriorPower_one P hline hs
        (odd_fin_le_two_mem_exteriorPower_one (by decide) b ((mem_spinMinus P).mp hodd))
  · rcases hchiral with heven | hodd
    · exact isPureSpinor_of_mem_spinPlus_fin_two P b hline hs heven
    · exact isPureSpinor_of_mem_exteriorPower_one P hline hs
        (odd_fin_le_two_mem_exteriorPower_one (by decide) b ((mem_spinMinus P).mp hodd))
  · rcases hchiral with heven | hodd
    · exact isPureSpinor_of_mem_spinPlus_fin_three P b hline hs heven
    · exact odd_fin_three_reduce P b hline hs hodd

/-- **Low-rank automatic chiral purity (`Fintype.card ι ≤ 3`)**: basis-indexed formulation of
`SpinPolarizationData.isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three`. -/
theorem isPureSpinor_of_mem_spinPlus_or_spinMinus_of_card_le_three
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [Fintype ι]
    (b : Module.Basis ι K P.W) (hline : P.line = ⊥) (hcard : Fintype.card ι ≤ 3)
    {s : ExteriorAlgebra K P.W} (hs : s ≠ 0)
    (hchiral : s ∈ spinPlus Q P ∨ s ∈ spinMinus Q P) :
    P.IsPureSpinor s := by
  have : FiniteDimensional K P.W := .of_basis b
  exact isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three P hline
    (by rwa [finrank_eq_card_basis b]) hs hchiral

/-- **Low-rank automatic purity on `spinPlus Q P` (`finrank ≤ 3`)**: over any field `K` (including
characteristic `2`), when `P.line = ⊥` and `finrank K P.W ≤ 3`, every nonzero element of the
even half-spin submodule `spinPlus Q P` coerces to a pure spinor. -/
theorem isPureSpinor_coe_spinPlus_of_finrank_le_three
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [FiniteDimensional K P.W]
    (hline : P.line = ⊥) (hrank : finrank K P.W ≤ 3) {s : spinPlus Q P} (hs : s ≠ 0) :
    P.IsPureSpinor (s : ExteriorAlgebra K P.W) :=
  isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three P hline hrank
    (fun h0 ↦ hs (Subtype.ext h0)) (Or.inl s.2)

/-- **Low-rank automatic purity on `spinMinus Q P` (`finrank ≤ 3`)**: over any field `K` (including
characteristic `2`), when `P.line = ⊥` and `finrank K P.W ≤ 3`, every nonzero element of the
odd half-spin submodule `spinMinus Q P` coerces to a pure spinor. -/
theorem isPureSpinor_coe_spinMinus_of_finrank_le_three
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : TauCeti.SpinPolarizationData Q) [FiniteDimensional K P.W]
    (hline : P.line = ⊥) (hrank : finrank K P.W ≤ 3) {s : spinMinus Q P} (hs : s ≠ 0) :
    P.IsPureSpinor (s : ExteriorAlgebra K P.W) :=
  isPureSpinor_of_mem_spinPlus_or_spinMinus_of_finrank_le_three P hline hrank
    (fun h0 ↦ hs (Subtype.ext h0)) (Or.inr s.2)

end LowRankAutomaticPurity

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Concrete rank-four (`Spin(8)`) witness over `ℚ` on `splitEvenPolarization ℚ 4` exhibiting both
positive and negative chiral witnesses for `IsPureSpinor`, Chevalley self-isotropy of pure spinors,
and non-isotropy (`= 2`) and trivial null space (`= ⊥`) of `rankFourImpureSpinor`. -/
theorem splitEvenPolarization_four_pure_and_impure_witness :
    let P := splitEvenPolarization ℚ 4
    let b := splitEvenBasis ℚ 4
    P.IsPureSpinor (1 : ExteriorAlgebra ℚ P.W) ∧
      P.IsPureSpinor (b.ExteriorAlgebra Finset.univ) ∧
      P.chevalleyRevForm b 1 1 = 0 ∧
      rankFourImpureSpinor P b ∈ spinPlus (splitEvenForm ℚ 4) P ∧
      rankFourImpureSpinor P b ≠ 0 ∧
      P.spinorNullSpace (rankFourImpureSpinor P b) = ⊥ ∧
      P.chevalleyRevForm b (rankFourImpureSpinor P b) (rankFourImpureSpinor P b) = 2 ∧
      ¬ P.IsPureSpinor (rankFourImpureSpinor P b) := by
  let P := splitEvenPolarization ℚ 4
  let b := splitEvenBasis ℚ 4
  have hline : P.line = ⊥ := splitEvenPolarization_line ℚ 4
  have hp1 : P.IsPureSpinor (1 : ExteriorAlgebra ℚ P.W) := P.isPureSpinor_one hline
  exact ⟨hp1, P.isPureSpinor_exteriorAlgebra b hline Finset.univ,
    hp1.chevalleyRevForm_self_eq_zero b hline, rankFourImpureSpinor_mem_spinPlus P b,
    rankFourImpureSpinor_ne_zero P b, spinorNullSpace_rankFourImpureSpinor P b hline,
    chevalleyRevForm_rankFourImpureSpinor_self P b,
    not_isPureSpinor_rankFourImpureSpinor P b hline⟩

/-- Concrete rank-three (`Spin(6)`) witness over `ℚ` on `splitEvenPolarization ℚ 3` confirming
automatic purity of non-monomial chiral superpositions such as `1 + w_0 ∧ w_1 + w_1 ∧ w_2`. -/
theorem splitEvenPolarization_three_nonmonomial_pure_witness :
    let P := splitEvenPolarization ℚ 3
    let b := splitEvenBasis ℚ 3
    let s : ExteriorAlgebra ℚ P.W :=
      1 + b.ExteriorAlgebra {0, 1} + b.ExteriorAlgebra {1, 2}
    s ∈ spinPlus (splitEvenForm ℚ 3) P ∧ P.IsPureSpinor s ∧ P.chevalleyStarForm b s s = 0 := by
  let P := splitEvenPolarization ℚ 3
  let b := splitEvenBasis ℚ 3
  have hline : P.line = ⊥ := splitEvenPolarization_line ℚ 3
  let s : ExteriorAlgebra ℚ P.W := 1 + b.ExteriorAlgebra {0, 1} + b.ExteriorAlgebra {1, 2}
  have hs_even : s ∈ spinPlus (splitEvenForm ℚ 3) P := by
    rw [mem_spinPlus]
    have h1 : (1 : ExteriorAlgebra ℚ P.W) ∈ evenOdd (0 : QuadraticForm ℚ P.W) 0 :=
      SetLike.one_mem_graded _
    have h01 : b.ExteriorAlgebra {0, 1} ∈ evenOdd (0 : QuadraticForm ℚ P.W) 0 := by
      have h := b.exteriorAlgebra_mem_evenOdd_card ({0, 1} : Finset (Fin 3))
      rwa [show (({0, 1} : Finset (Fin 3)).card : ZMod 2) = 0 by decide] at h
    have h12 : b.ExteriorAlgebra {1, 2} ∈ evenOdd (0 : QuadraticForm ℚ P.W) 0 := by
      have h := b.exteriorAlgebra_mem_evenOdd_card ({1, 2} : Finset (Fin 3))
      rwa [show (({1, 2} : Finset (Fin 3)).card : ZMod 2) = 0 by decide] at h
    exact add_mem (add_mem h1 h01) h12
  have hs_ne : s ≠ 0 := by
    intro h0
    have hc := congrArg (b.ExteriorAlgebra.coord ∅) h0
    have hempty : (1 : ExteriorAlgebra ℚ P.W) = b.ExteriorAlgebra ∅ := by
      simp [b.exteriorAlgebra_eq_prod_map_sort]
    rw [map_zero] at hc
    simp only [s, hempty, map_add, Module.Basis.coord_apply, Module.Basis.repr_self] at hc
    have s0 : (Finsupp.single (∅ : Finset (Fin 3)) (1 : ℚ)) ∅ = 1 := Finsupp.single_eq_same
    have s1 : (Finsupp.single ({0, 1} : Finset (Fin 3)) (1 : ℚ)) ∅ = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    have s2 : (Finsupp.single ({1, 2} : Finset (Fin 3)) (1 : ℚ)) ∅ = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    simp only [s0, s1, s2, add_zero] at hc
    exact one_ne_zero hc
  have hpure : P.IsPureSpinor s :=
    isPureSpinor_of_mem_spinPlus_or_spinMinus_of_card_le_three P b hline (by decide) hs_ne
      (Or.inl hs_even)
  exact ⟨hs_even, hpure, hpure.chevalleyStarForm_self_eq_zero b hline⟩

end Witnesses

end SpinPolarizationData
