module

public import PaperLib.LinearAlgebra.CliffordAlgebra.PureSpinor
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.Basic
public import PaperLib.LinearAlgebra.ExteriorAlgebra.PluckerQuadric.SelfDual

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# The Rank-`8` Cartan–Plücker Quadric and the Chevalley–Cartan Spinor Bilinear Form

Given a quadratic module `(V, Q)` over a commutative ring `K` and a polarization
`P : TauCeti.SpinPolarizationData Q`, this module establishes:

1. **Rank-`8` Cartan–Plücker quadric (`b : Module.Basis (Fin 4) K P.W`)**: the quadratic form
   `cartanQuadric`, its explicit `8`-coordinate formula, the characteristic-free Cartan–Plücker
   purity theorem `IsPureSpinor P ψ ↔ ψ ≠ 0 ∧ P.cartanQuadric b ψ = 0` for `ψ ∈ spinPlus Q P` over
   every field `K` (`P.line = ⊥`), and the explicit impure nonzero even half-spinor
   `1 + b.ExteriorAlgebra Finset.univ` (`spinorNullSpace = ⊥`).
2. **Chevalley–Cartan spinor bilinear form (`b : Module.Basis (Fin l) K P.W`)**: the unimodular
   bilinear pairing `chevalleySpinorBilin` (`IsPerfPair` / `SeparatingLeft`) over *any* commutative
   ring `K`, exact reversal transposition under `spinAction Q P` (`P.line = ⊥`), unconditional
   `spinGroup Q`-invariance, `(-1) ^ l.choose 2` symmetry, and Weyl half-spinor orthogonality
   (`Even l`) and total isotropy (`Odd l`).

## Main declarations

- `TauCeti.SpinPolarizationData.cartanQuadric`,
  `TauCeti.SpinPolarizationData.cartanQuadric_eq_coords`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_one_add_basis_univ`,
  `TauCeti.SpinPolarizationData.isPureSpinor_iff_cartanQuadric_eq_zero`,
  `TauCeti.SpinPolarizationData.not_isPureSpinor_one_add_basis_univ`
- `TauCeti.SpinPolarizationData.chevalleySpinorBilin`,
  `TauCeti.SpinPolarizationData.isPerfPair_chevalleySpinorBilin`,
  `TauCeti.SpinPolarizationData.separatingLeft_chevalleySpinorBilin`,
  `TauCeti.SpinPolarizationData.chevalleySpinorBilin_spinAction`,
  `TauCeti.SpinPolarizationData.chevalleySpinorBilin_spinRep`,
  `TauCeti.SpinPolarizationData.chevalleySpinorBilin_swap`,
  `TauCeti.SpinPolarizationData.chevalleySpinorBilin_eq_zero_of_even`,
  `TauCeti.SpinPolarizationData.chevalleySpinorBilin_eq_zero_of_odd`
-/

@[expose] public section

open CliffordAlgebra

namespace TauCeti.SpinPolarizationData

/-! ### 1. The Rank-`8` Cartan–Plücker Quadric and Impure Witness -/

section CartanQuadricRankEight

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- **The rank-`8` Cartan–Plücker quadratic form** `cartanQuadric P b` on `ExteriorAlgebra K P.W`
attached to an ordered `4`-element basis `b : Module.Basis (Fin 4) K P.W`, sending `ψ` to
`c_∅(ψ) * c_{0123}(ψ) - b.pluckerQuadraticForm (proj_2 ψ)`. -/
noncomputable def cartanQuadric (b : Module.Basis (Fin 4) K P.W) :
    QuadraticForm K (ExteriorAlgebra K P.W) :=
  QuadraticMap.linMulLin ExteriorAlgebra.algebraMapInv.toLinearMap b.topIntegral -
    b.pluckerQuadraticForm.comp (TauCeti.exteriorPower.proj K P.W 2)

/-- Defining formula for `cartanQuadric`. -/
theorem cartanQuadric_def (b : Module.Basis (Fin 4) K P.W) :
    P.cartanQuadric b =
      QuadraticMap.linMulLin ExteriorAlgebra.algebraMapInv.toLinearMap b.topIntegral -
        b.pluckerQuadraticForm.comp (TauCeti.exteriorPower.proj K P.W 2) := rfl

/-- Evaluation formula for `cartanQuadric P b` on a spinor `ψ`. -/
@[simp, grind =]
theorem cartanQuadric_apply (b : Module.Basis (Fin 4) K P.W) (ψ : ExteriorAlgebra K P.W) :
    P.cartanQuadric b ψ =
      ExteriorAlgebra.algebraMapInv ψ * b.topIntegral ψ -
        b.pluckerQuadraticForm (TauCeti.exteriorPower.proj K P.W 2 ψ) := rfl

/-- Explicit coordinate formula for `cartanQuadric P b ψ` in the basis `b.ExteriorAlgebra`. -/
theorem cartanQuadric_eq_coords (b : Module.Basis (Fin 4) K P.W) (ψ : ExteriorAlgebra K P.W) :
    P.cartanQuadric b ψ =
      b.ExteriorAlgebra.coord ∅ ψ * b.ExteriorAlgebra.coord Finset.univ ψ -
        b.ExteriorAlgebra.coord {0, 1} ψ * b.ExteriorAlgebra.coord {2, 3} ψ +
        b.ExteriorAlgebra.coord {0, 2} ψ * b.ExteriorAlgebra.coord {1, 3} ψ -
        b.ExteriorAlgebra.coord {0, 3} ψ * b.ExteriorAlgebra.coord {1, 2} ψ := by
  have hpair_coord {i j : Fin 4} (h : i < j) :
      b.bivectorCoord i j h (TauCeti.exteriorPower.proj K P.W 2 ψ) =
        b.ExteriorAlgebra.coord {i, j} ψ := by
    change (b.bivectorCoord i j h ∘ₗ TauCeti.exteriorPower.proj K P.W 2) ψ =
      b.ExteriorAlgebra.coord {i, j} ψ
    exact LinearMap.congr_fun (b.ExteriorAlgebra.ext fun s ↦ by
      simp only [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hs_mem := basis_mem_exteriorPower_card b s
      by_cases hs2 : s.card = 2
      · have hproj : TauCeti.exteriorPower.proj K P.W 2 (b.ExteriorAlgebra s) =
            b.exteriorPower 2 ⟨s, Set.powersetCard.mem_iff.mpr hs2⟩ := Subtype.ext <| by
          rw [TauCeti.exteriorPower.coe_proj_of_mem hs_mem, ite_eq_left hs2,
            ← _root_.ExteriorAlgebra.basis_eq_coe_basis b ⟨s, Set.powersetCard.mem_iff.mpr hs2⟩]
        rw [hproj, b.bivectorCoord_def, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, Finsupp.single_apply]
        by_cases hij : s = {i, j}
        · subst hij; simp
        · rw [ite_eq_right fun hc ↦ hij (congrArg Subtype.val hc), ite_eq_right hij]
      · have hproj : TauCeti.exteriorPower.proj K P.W 2 (b.ExteriorAlgebra s) = 0 :=
          Subtype.ext <| by
            rw [TauCeti.exteriorPower.coe_proj_of_mem hs_mem, ite_eq_right hs2,
              ZeroMemClass.coe_zero]
        rw [hproj, map_zero, Finsupp.single_eq_of_ne fun hij ↦
          hs2 (by rw [← hij, Finset.card_pair h.ne])]) ψ
  rw [P.cartanQuadric_apply, ← b.exteriorAlgebra_repr_empty, ← Module.Basis.coord_apply,
    b.topIntegral_def, b.pluckerQuadraticForm_apply,
    hpair_coord (by decide), hpair_coord (by decide), hpair_coord (by decide),
    hpair_coord (by decide), hpair_coord (by decide), hpair_coord (by decide)]
  ring

private lemma basis_univ_fin_four_eq {R' W : Type*} [CommRing R'] [AddCommGroup W] [Module R' W]
    (b : Module.Basis (Fin 4) R' W) :
    b.ExteriorAlgebra Finset.univ =
      ExteriorAlgebra.ι R' (b 0) * ExteriorAlgebra.ι R' (b 1) *
        ExteriorAlgebra.ι R' (b 2) * ExteriorAlgebra.ι R' (b 3) := by
  have h23 := TauCeti.ExteriorAlgebra.basis_pair b (i := 2) (j := 3) (by decide)
  let s123 : Finset (Fin 4) := insert 1 ({2, 3} : Finset (Fin 4))
  have h123 := TauCeti.ExteriorAlgebra.ι_mul_basis b 1 ({2, 3} : Finset (Fin 4))
  have hnot1 : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have hsgn1 : TauCeti.ExteriorAlgebra.basisEraseSign (1 : Fin 4) s123 = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]; decide
  rw [ite_eq_right hnot1, show insert (1 : Fin 4) {2, 3} = s123 from rfl, hsgn1, one_smul,
    h23] at h123
  have h0123 := TauCeti.ExteriorAlgebra.ι_mul_basis b 0 s123
  have hnot0 : (0 : Fin 4) ∉ s123 := by decide
  have hins0 : insert (0 : Fin 4) s123 = Finset.univ := by decide
  have hsgn0 : TauCeti.ExteriorAlgebra.basisEraseSign (0 : Fin 4) Finset.univ = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]; decide
  rw [ite_eq_right hnot0, hins0, hsgn0, one_smul, ← h123] at h0123
  simpa only [mul_assoc] using h0123.symm

private lemma bivectorExp_rank_four_eq [Module.Free K P.W] [Module.Finite K P.W]
    (b : Module.Basis (Fin 4) K P.W) (β : ⋀[K]^2 P.W) :
    ExteriorAlgebra.bivectorExp β =
      1 + (β : ExteriorAlgebra K P.W) +
        b.pluckerQuadraticForm β • b.ExteriorAlgebra Finset.univ := by
  let s01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let s02 : Set.powersetCard (Fin 4) 2 := ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let s03 : Set.powersetCard (Fin 4) 2 := ⟨{0, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let s12 : Set.powersetCard (Fin 4) 2 := ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let s13 : Set.powersetCard (Fin 4) 2 := ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let s23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
  let L : List (Set.powersetCard (Fin 4) 2) := [s01, s02, s03, s12, s13, s23]
  have hnodup : L.Nodup := by decide
  have hmem (s : Set.powersetCard (Fin 4) 2) : s ∈ L := by
    obtain ⟨i, j, hij, hs_eq⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
    have hcases : s.1 = {0, 1} ∨ s.1 = {0, 2} ∨ s.1 = {0, 3} ∨
        s.1 = {1, 2} ∨ s.1 = {1, 3} ∨ s.1 = {2, 3} := by
      rw [hs_eq]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | simp
      · rw [Finset.pair_comm]
        fin_cases j <;> fin_cases i <;> first | exact absurd hgt (by decide) | simp
    rcases hcases with h | h | h | h | h | h <;>
      · have hs : s = ⟨_, Set.powersetCard.mem_iff.mpr (h ▸ Set.powersetCard.mem_iff.mp s.2)⟩ :=
          Subtype.ext h
        rw [hs]; simp [L, s01, s02, s03, s12, s13, s23]
  rw [← ExteriorAlgebra.bivectorExp_basis_prod b L hnodup hmem β]
  have hcoe_biv (i j : Fin 4) (h : i < j) :
      b.ExteriorAlgebra ({i, j} : Finset (Fin 4)) = (b.bivector i j : ExteriorAlgebra K P.W) :=
    (TauCeti.ExteriorAlgebra.basis_pair b h).trans (b.coe_bivector i j).symm
  have hw (i j k l : Fin 4) :
      (b.bivector i j : ExteriorAlgebra K P.W) * (b.bivector k l : ExteriorAlgebra K P.W) =
        b.exteriorPowerTopEquiv (_root_.exteriorPower.wedge K P.W 2 2 (b.bivector i j)
          (b.bivector k l)) • b.ExteriorAlgebra Finset.univ := by
    have huniv : b.ExteriorAlgebra Finset.univ =
        (_root_.exteriorPower.ιMulti K 4 ⇑b : ExteriorAlgebra K P.W) := by
      rw [basis_univ_fin_four_eq b, _root_.exteriorPower.ιMulti_apply_coe]
      simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, mul_assoc]
    rw [← _root_.exteriorPower.coe_wedge, huniv, ← Submodule.coe_smul_of_tower]
    congr 1; apply b.exteriorPowerTopEquiv.injective
    rw [map_smul, b.exteriorPowerTopEquiv_apply_ιMulti, b.det_self, smul_eq_mul, mul_one]
  have hmul_top (i j : Fin 4) :
      (b.bivector i j : ExteriorAlgebra K P.W) * b.ExteriorAlgebra Finset.univ = 0 := by
    rw [b.coe_bivector, mul_assoc, ι_mul_basis_univ_eq_zero P b (b j), mul_zero]
  have h0102 : (b.bivector 0 1 : ExteriorAlgebra K P.W) * b.bivector 0 2 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0103 : (b.bivector 0 1 : ExteriorAlgebra K P.W) * b.bivector 0 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0112 : (b.bivector 0 1 : ExteriorAlgebra K P.W) * b.bivector 1 2 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0113 : (b.bivector 0 1 : ExteriorAlgebra K P.W) * b.bivector 1 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0123 : (b.bivector 0 1 : ExteriorAlgebra K P.W) * b.bivector 2 3 =
      b.ExteriorAlgebra Finset.univ := by rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0203 : (b.bivector 0 2 : ExteriorAlgebra K P.W) * b.bivector 0 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0212 : (b.bivector 0 2 : ExteriorAlgebra K P.W) * b.bivector 1 2 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0213 : (b.bivector 0 2 : ExteriorAlgebra K P.W) * b.bivector 1 3 =
      -b.ExteriorAlgebra Finset.univ := by rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0223 : (b.bivector 0 2 : ExteriorAlgebra K P.W) * b.bivector 2 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0312 : (b.bivector 0 3 : ExteriorAlgebra K P.W) * b.bivector 1 2 =
      b.ExteriorAlgebra Finset.univ := by rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0313 : (b.bivector 0 3 : ExteriorAlgebra K P.W) * b.bivector 1 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h0323 : (b.bivector 0 3 : ExteriorAlgebra K P.W) * b.bivector 2 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h1213 : (b.bivector 1 2 : ExteriorAlgebra K P.W) * b.bivector 1 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h1223 : (b.bivector 1 2 : ExteriorAlgebra K P.W) * b.bivector 2 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have h1323 : (b.bivector 1 3 : ExteriorAlgebra K P.W) * b.bivector 2 3 = 0 := by
    rw [hw, b.exteriorPowerTopEquiv_wedge]; simp
  have hrc (i j : Fin 4) (h : i < j) :
      (b.exteriorPower 2).repr β ⟨{i, j}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h.ne)⟩ =
        b.bivectorCoord i j h β := rfl
  simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    s01, s02, s03, s12, s13, s23, hcoe_biv 0 1 (by decide), hcoe_biv 0 2 (by decide),
    hcoe_biv 0 3 (by decide), hcoe_biv 1 2 (by decide), hcoe_biv 1 3 (by decide),
    hcoe_biv 2 3 (by decide), hrc 0 1 (by decide), hrc 0 2 (by decide), hrc 0 3 (by decide),
    hrc 1 2 (by decide), hrc 1 3 (by decide), hrc 2 3 (by decide)]
  have hβ := congrArg (Subtype.val : ⋀[K]^2 P.W → ExteriorAlgebra K P.W)
    (b.eq_sum_bivectorCoord_smul_bivector β)
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower] at hβ
  rw [hβ, b.pluckerQuadraticForm_apply]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_neg,
    h0102, h0103, h0112, h0113, h0123, h0203, h0212, h0213, h0223,
    h0312, h0313, h0323, h1213, h1223, h1323, hmul_top,
    smul_neg, smul_zero, add_zero]
  module

private lemma pluckerQuadraticForm_mul_coord_eq_zero_of_ι_mul_eq_zero
    (b : Module.Basis (Fin 4) K P.W) {w : P.W} {x : ⋀[K]^2 P.W}
    (hwx : ExteriorAlgebra.ι K w * (x : ExteriorAlgebra K P.W) = 0) (i : Fin 4) :
    b.pluckerQuadraticForm x * b.coord i w = 0 := by
  have hw (k : Fin 4) : b.exteriorPowerTopEquiv
      (_root_.exteriorPower.wedge K P.W 2 2
        (_root_.exteriorPower.ιMulti K 2 ![w, b k]) x) = 0 := by
    suffices _root_.exteriorPower.wedge K P.W 2 2
        (_root_.exteriorPower.ιMulti K 2 ![w, b k]) x = 0 by rw [this, map_zero]
    apply Subtype.ext
    rw [_root_.exteriorPower.coe_wedge, ZeroMemClass.coe_zero,
      _root_.exteriorPower.ιMulti_apply_coe]
    simp only [_root_.ExteriorAlgebra.ιMulti_succ_apply, Matrix.cons_val_zero, Matrix.vecTail,
      Function.comp_def, Matrix.cons_val_succ, _root_.ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w (b k)), neg_mul, mul_assoc,
      hwx, mul_zero, neg_zero]
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
  simp only [b.exteriorPowerTopEquiv_wedge, b.bivectorCoord_ιMulti, Matrix.cons_val_zero,
    Matrix.cons_val_one, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub] at h0 h1 h2 h3
  rw [b.pluckerQuadraticForm_apply, Module.Basis.coord_apply]
  fin_cases i
  · change _ * (b.repr w) 0 = 0
    linear_combination b.bivectorCoord 0 3 (by decide) x * h3 +
      b.bivectorCoord 0 2 (by decide) x * h2 + b.bivectorCoord 0 1 (by decide) x * h1
  · change _ * (b.repr w) 1 = 0
    linear_combination b.bivectorCoord 1 3 (by decide) x * h3 +
      b.bivectorCoord 1 2 (by decide) x * h2 - b.bivectorCoord 0 1 (by decide) x * h0
  · change _ * (b.repr w) 2 = 0
    linear_combination b.bivectorCoord 2 3 (by decide) x * h3 -
      b.bivectorCoord 1 2 (by decide) x * h1 - b.bivectorCoord 0 2 (by decide) x * h0
  · change _ * (b.repr w) 3 = 0
    linear_combination -b.bivectorCoord 2 3 (by decide) x * h2 -
      b.bivectorCoord 1 3 (by decide) x * h1 - b.bivectorCoord 0 3 (by decide) x * h0

/-- Over *any* commutative ring `K` (`P.line = ⊥`), `1 + b.ExteriorAlgebra Finset.univ`
(`b : Module.Basis (Fin 4) K P.W`) has trivial nullity submodule. -/
@[simp, grind =]
theorem spinorNullSpace_one_add_basis_univ (hline : P.line = ⊥)
    (b : Module.Basis (Fin 4) K P.W) :
    P.spinorNullSpace (1 + b.ExteriorAlgebra Finset.univ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨w, y, rfl⟩ := decompose_of_line_eq_bot P hline v
  rw [mem_spinorNullSpace_iff, spinAction_ι_add_coe, mul_add, mul_one,
    ι_mul_basis_univ_eq_zero P b w, add_zero, map_add, contractLeft_one, zero_add] at hv
  have h1 : ExteriorAlgebra.ι K w ∈ ⋀[K]^1 P.W := TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one w
  have h3 : contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra Finset.univ) ∈
      ⋀[K]^3 P.W := by
    have hu := basis_mem_exteriorPower_card b Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hu
    exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (P.pairingEquiv y) hu
  have hw0_proj :=
    congrArg (fun z ↦ (TauCeti.exteriorPower.proj K P.W 1 z : ExteriorAlgebra K P.W)) hv
  rw [map_add, Submodule.coe_add, TauCeti.exteriorPower.coe_proj_of_mem h1, ite_eq_left rfl,
    TauCeti.exteriorPower.coe_proj_of_mem h3, ite_eq_right (by decide), add_zero, map_zero,
    ZeroMemClass.coe_zero] at hw0_proj
  have hw0 : w = 0 := by
    simpa [ExteriorAlgebra.ι_leftInverse w] using congrArg ExteriorAlgebra.ιInv hw0_proj
  rw [hw0, map_zero, zero_add] at hv
  have hy_mem : ((0 : P.W) : V) + (y : V) ∈ P.spinorNullSpace (b.ExteriorAlgebra Finset.univ) := by
    rw [mem_spinorNullSpace_iff, spinAction_ι_add_coe, map_zero, zero_mul, zero_add]; exact hv
  rw [P.spinorNullSpace_basis_univ hline b, ZeroMemClass.coe_zero, zero_add] at hy_mem
  simp [hw0, eq_zero_of_coe_W'_mem_W P hy_mem]

end CartanQuadricRankEight

section CartanQuadricField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- **Rank-`8` Cartan–Plücker quadric purity theorem**: over *any* field `K` (`P.line = ⊥`), for a
`4`-element basis `b : Module.Basis (Fin 4) K P.W` and any even half-spinor `ψ ∈ spinPlus Q P`,
`P.IsPureSpinor ψ ↔ ψ ≠ 0 ∧ P.cartanQuadric b ψ = 0`. -/
theorem isPureSpinor_iff_cartanQuadric_eq_zero (hline : P.line = ⊥)
    (b : Module.Basis (Fin 4) K P.W) {ψ : ExteriorAlgebra K P.W} (hψ : ψ ∈ spinPlus Q P) :
    P.IsPureSpinor ψ ↔ ψ ≠ 0 ∧ P.cartanQuadric b ψ = 0 := by
  have hfin4 : Module.finrank K P.W = 4 := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hev := (mem_spinPlus P).mp hψ
  have hdec := eq_sum_proj_of_finrank_le hfin4.le ψ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ExteriorAlgebra.coe_proj_zero,
    proj_eq_zero_of_mem_evenOdd hev (d := 1) (by decide),
    proj_eq_zero_of_mem_evenOdd hev (d := 3) (by decide)] at hdec
  simp only [ZeroMemClass.coe_zero, add_zero] at hdec
  set c₀ := ExteriorAlgebra.algebraMapInv ψ
  set β := TauCeti.exteriorPower.proj K P.W 2 ψ
  set ω₄ := TauCeti.exteriorPower.proj K P.W 4 ψ
  have hω₄ : (ω₄ : ExteriorAlgebra K P.W) = b.topIntegral ψ • b.ExteriorAlgebra Finset.univ := by
    have htop_ψ : b.topIntegral ψ = b.topIntegral (ω₄ : ExteriorAlgebra K P.W) := by
      conv_lhs => rw [hdec]
      have hc0_mem := SetLike.algebraMap_mem_graded (fun i ↦ ⋀[K]^i P.W) c₀
      rw [map_add, map_add, b.topIntegral_eq_zero_of_mem_exteriorPower_ne hc0_mem (by decide),
        b.topIntegral_eq_zero_of_mem_exteriorPower_ne β.2 (by decide), add_zero, zero_add]
    rw [htop_ψ, ← coe_eq_topIntegral_smul_basis_univ b ω₄]
  rw [hω₄] at hdec
  set c₄ := b.topIntegral ψ
  by_cases hc₀ : c₀ ≠ 0
  · have h0_inv : ExteriorAlgebra.algebraMapInv (c₀⁻¹ • ψ) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc₀]
    rw [← P.isPureSpinor_smul_iff (inv_ne_zero hc₀),
      P.isPureSpinor_iff_exists_bivectorExp hline h0_inv]
    refine ⟨fun ⟨β', hβ'⟩ ↦ ⟨fun h0 ↦ hc₀ (by simp [c₀, h0]), ?_⟩, fun ⟨_, hQ⟩ ↦ ⟨c₀⁻¹ • β, ?_⟩⟩
    · have hβ'_eq : β' = c₀⁻¹ • β := by
        simpa [map_smul] using (congrArg (TauCeti.exteriorPower.proj K P.W 2) hβ').symm
      rw [hβ'_eq, bivectorExp_rank_four_eq P b] at hβ'
      have htop_eq := congrArg b.topIntegral hβ'
      have h1_mem := SetLike.one_mem_graded (fun i ↦ ⋀[K]^i P.W)
      rw [map_smul, smul_eq_mul, map_add, map_add, map_smul, smul_eq_mul, b.topIntegral_basis_univ,
        mul_one, b.topIntegral_eq_zero_of_mem_exteriorPower_ne h1_mem (by decide),
        b.topIntegral_eq_zero_of_mem_exteriorPower_ne (c₀⁻¹ • β).2 (by decide),
        add_zero, zero_add, QuadraticMap.map_smul, smul_eq_mul] at htop_eq
      rw [P.cartanQuadric_apply]
      change c₀ * c₄ - b.pluckerQuadraticForm β = 0
      have hc4 : c₄ = c₀⁻¹ * b.pluckerQuadraticForm β := by
        simpa [← mul_assoc, hc₀] using congrArg (c₀ * ·) htop_eq
      rw [hc4, ← mul_assoc, mul_inv_cancel₀ hc₀, one_mul, sub_self]
    · rw [P.cartanQuadric_apply] at hQ
      change c₀ * c₄ - b.pluckerQuadraticForm β = 0 at hQ
      have hc4 : b.pluckerQuadraticForm β = c₀ * c₄ := (sub_eq_zero.mp hQ).symm
      rw [bivectorExp_rank_four_eq P b, QuadraticMap.map_smul, smul_eq_mul, hc4,
        show c₀⁻¹ * c₀⁻¹ * (c₀ * c₄) = c₀⁻¹ * c₄ by
          rw [mul_assoc c₀⁻¹, ← mul_assoc c₀⁻¹ c₀, inv_mul_cancel₀ hc₀, one_mul]]
      conv_lhs => rw [hdec]
      simp [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, inv_mul_cancel₀ hc₀]
  · push Not at hc₀
    rw [hc₀, map_zero, zero_add] at hdec
    rw [show P.cartanQuadric b ψ = -b.pluckerQuadraticForm β by
      rw [P.cartanQuadric_apply, show ExteriorAlgebra.algebraMapInv ψ = c₀ from rfl, hc₀,
        zero_mul, zero_sub], neg_eq_zero]
    refine ⟨fun hpure ↦ ⟨hpure.ne_zero, ?_⟩, fun ⟨hne, hPf0⟩ ↦ ?_⟩
    · by_contra hPf
      have hbot : P.spinorNullSpace ψ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        obtain ⟨w, y, rfl⟩ := decompose_of_line_eq_bot P hline v
        rw [mem_spinorNullSpace_iff, hdec, spinAction_ι_add_coe, mul_add, mul_smul_comm,
          ι_mul_basis_univ_eq_zero P b w, smul_zero, add_zero, map_add, map_smul] at hv
        have h1 := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (P.pairingEquiv y) β.2
        have hsum3 : ExteriorAlgebra.ι K w * (β : ExteriorAlgebra K P.W) +
            c₄ • contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra Finset.univ) ∈
            ⋀[K]^3 P.W := by
          have hu := basis_mem_exteriorPower_card b Finset.univ
          simp only [Finset.card_univ, Fintype.card_fin] at hu
          exact add_mem (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower w β.2)
            (Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hu))
        have hp1' : (TauCeti.exteriorPower.proj K P.W 1
            ((ExteriorAlgebra.ι K w * (β : ExteriorAlgebra K P.W) +
              c₄ • contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra Finset.univ)) +
              contractLeft (Q := 0) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W)) :
            ExteriorAlgebra K P.W) = 0 := by
          have hrearr : (ExteriorAlgebra.ι K w * (β : ExteriorAlgebra K P.W) +
              c₄ • contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra Finset.univ)) +
              contractLeft (Q := 0) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W) = 0 := by
            abel_nf at hv ⊢; exact hv
          rw [hrearr, map_zero, ZeroMemClass.coe_zero]
        rw [map_add, Submodule.coe_add, TauCeti.exteriorPower.coe_proj_of_mem hsum3,
          ite_eq_right (by decide), zero_add, TauCeti.exteriorPower.coe_proj_of_mem h1,
          ite_eq_left rfl] at hp1'
        have hy_zero : P.pairingEquiv y = 0 := by
          by_contra hy_ne
          exact hPf (b.pluckerQuadraticForm_eq_zero_of_mem_betaPlane hy_ne
            (_root_.ExteriorAlgebra.mem_betaPlane_iff_contractLeft_eq_zero.mpr hp1'))
        have hy0 : y = 0 := P.pairingEquiv.injective (hy_zero.trans (map_zero _).symm)
        rw [hy0] at hv
        simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero] at hv
        have hw0 : w = 0 := b.ext_elem fun i ↦ by
          rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply]
          exact (mul_eq_zero.mp
            (pluckerQuadraticForm_mul_coord_eq_zero_of_ι_mul_eq_zero P b hv i)).resolve_left hPf
        simp [hw0, hy0]
      have hrank := hpure.finrank_spinorNullSpace
      rw [hbot, finrank_bot, hfin4] at hrank; omega
    · by_cases hβ0 : β = 0
      · rw [hβ0, ZeroMemClass.coe_zero, zero_add] at hdec
        rw [hdec]
        exact (P.isPureSpinor_basis_univ hline b).smul fun hc0 ↦ hne (by simp [hdec, hc0])
      · obtain ⟨u₀, u₁, huv⟩ := (b.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero β).mpr hPf0
        have hli := (_root_.exteriorPower.ιMulti_ne_zero_iff ![u₀, u₁]).mp (huv.symm ▸ hβ0)
        let U₀ := Submodule.span K (Set.range ![u₀, u₁])
        let hU := (Submodule.exists_isCompl U₀).choose_spec
        let b0 := (((Module.Basis.span hli).prod (Module.finBasis K _)).map
          (U₀.prodEquivOfIsCompl _ hU)).reindex finSumFinEquiv
        have hm4 : 2 + Module.finrank K ↥(Submodule.exists_isCompl U₀).choose = 4 := by
          simpa [hfin4] using (Module.finrank_eq_card_basis b0).symm
        let b' : Module.Basis (Fin 4) K P.W := b0.reindex (finCongr hm4)
        have hb'0 : b' 0 = u₀ := by
          rw [Module.Basis.reindex_apply, show (finCongr hm4).symm 0 = Fin.castAdd _ 0 by ext; rfl]
          simp [b0, Module.Basis.prod_apply]
        have hb'1 : b' 1 = u₁ := by
          rw [Module.Basis.reindex_apply, show (finCongr hm4).symm 1 = Fin.castAdd _ 1 by ext; rfl]
          simp [b0, Module.Basis.prod_apply]
        let z : ⋀[K]^4 P.W := ⟨b.ExteriorAlgebra Finset.univ, by
          simpa using basis_mem_exteriorPower_card b Finset.univ⟩
        let d := b'.topIntegral (z : ExteriorAlgebra K P.W)
        have h_univ_rel : b.ExteriorAlgebra Finset.univ = d • b'.ExteriorAlgebra Finset.univ :=
          coe_eq_topIntegral_smul_basis_univ b' z
        have hb'_univ : b'.ExteriorAlgebra Finset.univ =
            b'.ExteriorAlgebra {0, 1} *
              (ExteriorAlgebra.ι K (b' 2) * ExteriorAlgebra.ι K (b' 3)) := by
          rw [TauCeti.ExteriorAlgebra.basis_pair b' (by decide), basis_univ_fin_four_eq b']
          simp [mul_assoc]
        let γ : ⋀[K]^2 P.W := (c₄ * d) • b'.bivector 2 3
        have hexp_γ : b'.ExteriorAlgebra {0, 1} * ExteriorAlgebra.bivectorExp γ = ψ := by
          rw [bivectorExp_rank_four_eq P b', QuadraticMap.map_smul,
            b'.pluckerQuadraticForm_bivector, smul_zero, zero_smul, add_zero, mul_add, mul_one,
            Submodule.coe_smul_of_tower, b'.coe_bivector, mul_smul_comm, ← hb'_univ, mul_smul,
            ← h_univ_rel]
          have hβ_coe : (β : ExteriorAlgebra K P.W) = b'.ExteriorAlgebra {0, 1} := by
            rw [← huv, _root_.exteriorPower.ιMulti_apply_coe,
              TauCeti.ExteriorAlgebra.basis_pair b' (i := 0) (j := 1) (by decide)]
            simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, hb'0, hb'1]
          rw [hdec, hβ_coe]
        rw [← hexp_γ]; exact P.isPureSpinor_basis_mul_bivectorExp hline b' {0, 1} γ

omit [FiniteDimensional K V] in
/-- **Explicit impure rank-`8` Weyl half-spinor over every field `K`**: for any `4`-element basis
`b : Module.Basis (Fin 4) K P.W` (`P.line = ⊥`), `1 + b.ExteriorAlgebra Finset.univ` is a nonzero
even half-spinor (`∈ spinPlus Q P`) that is *not* a Cartan pure spinor. -/
theorem not_isPureSpinor_one_add_basis_univ (hline : P.line = ⊥)
    (b : Module.Basis (Fin 4) K P.W) :
    1 + b.ExteriorAlgebra Finset.univ ∈ spinPlus Q P ∧
      1 + b.ExteriorAlgebra Finset.univ ≠ 0 ∧
      ¬ P.IsPureSpinor (1 + b.ExteriorAlgebra Finset.univ) := by
  have hmem_plus : 1 + b.ExteriorAlgebra Finset.univ ∈ spinPlus Q P := by
    rw [mem_spinPlus]
    refine add_mem (SetLike.one_mem_graded _) ?_
    have hp := basis_mem_evenOdd_parity b Finset.univ
    have hev4 : Even (Finset.univ : Finset (Fin 4)).card := by decide
    rwa [ite_eq_left hev4] at hp
  have hne : (1 : ExteriorAlgebra K P.W) + b.ExteriorAlgebra Finset.univ ≠ 0 := fun h0 ↦ by
    have := congrArg b.topIntegral h0
    rw [map_add, b.topIntegral_basis_univ,
      b.topIntegral_eq_zero_of_mem_exteriorPower_ne (SetLike.one_mem_graded _) (by decide),
      zero_add, map_zero] at this
    exact one_ne_zero this
  refine ⟨hmem_plus, hne, fun hpure ↦ ?_⟩
  have hrank := hpure.finrank_spinorNullSpace
  rw [P.spinorNullSpace_one_add_basis_univ hline b, finrank_bot,
    Module.finrank_eq_card_basis b, Fintype.card_fin] at hrank
  omega

end CartanQuadricField

/-! ### 2. The Chevalley–Cartan Spinor Bilinear Form -/

section ChevalleySpinorBilin

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- The **Chevalley–Cartan spinor bilinear form** on the full algebraic spinor module
`ExteriorAlgebra K P.W` associated to an ordered finite basis `b : Module.Basis (Fin l) K P.W`,
defined over *any* commutative ring `K` by `(φ, ψ) ↦ b.topIntegral (reverse φ * ψ)`. -/
noncomputable def chevalleySpinorBilin {l : ℕ} (b : Module.Basis (Fin l) K P.W) :
    LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
  LinearMap.mk₂ K (fun φ ψ ↦ b.topIntegral (CliffordAlgebra.reverse φ * ψ))
    (fun φ₁ φ₂ ψ ↦ by simp [map_add, add_mul])
    (fun c φ ψ ↦ by simp [map_smul])
    (fun φ ψ₁ ψ₂ ↦ by simp [mul_add, map_add])
    (fun c φ ψ ↦ by simp [map_smul])

/-- Defining formula for `chevalleySpinorBilin`. -/
theorem chevalleySpinorBilin_def {l : ℕ} (b : Module.Basis (Fin l) K P.W) :
    P.chevalleySpinorBilin b =
      LinearMap.mk₂ K (fun φ ψ ↦ b.topIntegral (CliffordAlgebra.reverse φ * ψ))
        (fun φ₁ φ₂ ψ ↦ by simp [map_add, add_mul])
        (fun c φ ψ ↦ by simp [map_smul])
        (fun φ ψ₁ ψ₂ ↦ by simp [mul_add, map_add])
        (fun c φ ψ ↦ by simp [map_smul]) := rfl

/-- Evaluation formula `chevalleySpinorBilin b φ ψ = b.topIntegral (reverse φ * ψ)`. -/
@[simp, grind =]
theorem chevalleySpinorBilin_apply {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b φ ψ = b.topIntegral (CliffordAlgebra.reverse φ * ψ) := rfl

private lemma reverse_of_mem_exteriorPower {W : Type*} [AddCommGroup W] [Module K W]
    {a : ℕ} {x : ExteriorAlgebra K W} (hx : x ∈ ⋀[K]^a W) :
    CliffordAlgebra.reverse x = (-1 : K) ^ a.choose 2 • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x₁ x₂ i _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add]
  | mem_mul m hm i z hz ih =>
    obtain ⟨v, rfl⟩ := hm
    have hv_mem : ExteriorAlgebra.ι K v ∈ ⋀[K]^1 W :=
      TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one v
    change CliffordAlgebra.reverse (ExteriorAlgebra.ι K v * z) = (-1 : K) ^ (i + 1).choose 2 • _
    rw [reverse.map_mul, reverse_ι, ih, smul_mul_assoc,
      ExteriorAlgebra.mul_comm_of_mem_exteriorPower hz hv_mem, mul_one, smul_smul, ← pow_add,
      Nat.choose_succ_succ i 1, Nat.choose_one_right, add_comm (i.choose 2) i]

/-- The Chevalley–Cartan spinor bilinear form `P.chevalleySpinorBilin b` is unimodular (a perfect
pairing `LinearMap.IsPerfPair`) over *any* commutative ring `K`. -/
theorem isPerfPair_chevalleySpinorBilin {l : ℕ} (b : Module.Basis (Fin l) K P.W) :
    (P.chevalleySpinorBilin b).IsPerfPair := by
  have _ : Module.Free K P.W := Module.Free.of_basis b
  have _ : Module.Finite K P.W := Module.Finite.of_basis b
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun φ₁ φ₂ h ↦ ?_, fun f ↦ ?_⟩
  · have h0 : ∀ ψ, b.topIntegral (CliffordAlgebra.reverse (φ₁ - φ₂) * ψ) = 0 := fun ψ ↦ by
      have hψ := LinearMap.congr_fun h ψ
      rw [chevalleySpinorBilin_apply, chevalleySpinorBilin_apply] at hψ
      rw [map_sub, sub_mul, map_sub, sub_eq_zero.mpr hψ]
    have hrev0 : CliffordAlgebra.reverse (φ₁ - φ₂) = 0 :=
      b.ExteriorAlgebra.ext_elem fun s ↦ by
        rw [map_zero, Finsupp.zero_apply]
        have hpair := h0 (b.ExteriorAlgebra sᶜ)
        have hexp : CliffordAlgebra.reverse (φ₁ - φ₂) =
            ∑ t : Finset (Fin l), (b.ExteriorAlgebra.repr
              (CliffordAlgebra.reverse (φ₁ - φ₂)) t) • b.ExteriorAlgebra t :=
          (b.ExteriorAlgebra.sum_repr _).symm
        rw [hexp, Finset.sum_mul, map_sum, Finset.sum_eq_single s] at hpair
        · rw [smul_mul_assoc, map_smul, smul_eq_mul] at hpair
          have hsq := b.topIntegral_basis_mul_compl_sq s
          have hzero : b.ExteriorAlgebra.repr (CliffordAlgebra.reverse (φ₁ - φ₂)) s =
              b.ExteriorAlgebra.repr (CliffordAlgebra.reverse (φ₁ - φ₂)) s *
                (b.topIntegral (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ)) ^ 2 := by
            rw [hsq, mul_one]
          rw [hzero]
          linear_combination b.topIntegral (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ) * hpair
        · intro t _ hts
          have hne : sᶜ ≠ tᶜ := fun hc ↦ hts (compl_inj_iff.mp hc.symm)
          rw [smul_mul_assoc, map_smul, b.topIntegral_basis_mul_eq_zero_of_ne_compl hne, smul_zero]
        · intro hs; exact False.elim (hs (Finset.mem_univ s))
    exact sub_eq_zero.mp (by simpa [reverse_reverse] using congrArg CliffordAlgebra.reverse hrev0)
  · let φ : ExteriorAlgebra K P.W :=
      ∑ s : Finset (Fin l),
        ((-1 : K) ^ s.card.choose 2 *
          b.topIntegral (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ) *
          f (b.ExteriorAlgebra sᶜ)) • b.ExteriorAlgebra s
    refine ⟨φ, b.ExteriorAlgebra.ext fun t ↦ ?_⟩
    change P.chevalleySpinorBilin b φ (b.ExteriorAlgebra t) = f (b.ExteriorAlgebra t)
    rw [chevalleySpinorBilin_apply]
    have hrev_φ : CliffordAlgebra.reverse φ =
        ∑ s : Finset (Fin l),
          (b.topIntegral (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ) *
            f (b.ExteriorAlgebra sᶜ)) • b.ExteriorAlgebra s := by
      simp only [φ, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [reverse_of_mem_exteriorPower (basis_mem_exteriorPower_card b s), smul_smul]
      congr 1
      have hsq : (-1 : K) ^ s.card.choose 2 * (-1 : K) ^ s.card.choose 2 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination b.topIntegral (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ) *
        f (b.ExteriorAlgebra sᶜ) * hsq
    rw [hrev_φ, Finset.sum_mul, map_sum, Finset.sum_eq_single tᶜ]
    · rw [compl_compl, smul_mul_assoc, map_smul, smul_eq_mul]
      have hsq := b.topIntegral_basis_mul_compl_sq tᶜ
      rw [compl_compl] at hsq
      linear_combination f (b.ExteriorAlgebra t) * hsq
    · intro s _ hst
      have hne : t ≠ sᶜ := fun hc ↦ hst (by rw [hc, compl_compl])
      rw [smul_mul_assoc, map_smul, b.topIntegral_basis_mul_eq_zero_of_ne_compl hne, smul_zero]
    · intro ht; exact False.elim (ht (Finset.mem_univ tᶜ))

/-- Left nondegeneracy (`SeparatingLeft`) of the Chevalley–Cartan spinor bilinear form over any
commutative ring `K`. -/
theorem separatingLeft_chevalleySpinorBilin {l : ℕ} (b : Module.Basis (Fin l) K P.W) :
    (P.chevalleySpinorBilin b).SeparatingLeft :=
  (P.isPerfPair_chevalleySpinorBilin b).separatingLeft

/-- **Reversal transposition identity** for the Chevalley–Cartan spinor bilinear form: when
`P.line = ⊥`, every `x : CliffordAlgebra Q` satisfies
`(x · φ, ψ) = (φ, x^rev · ψ)` over *any* commutative ring `K`. -/
theorem chevalleySpinorBilin_spinAction (hline : P.line = ⊥)
    {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (x : CliffordAlgebra Q) (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b (spinAction Q P x φ) ψ =
      P.chevalleySpinorBilin b φ (spinAction Q P (CliffordAlgebra.reverse x) ψ) := by
  have hgen (v : V) (φ' ψ' : ExteriorAlgebra K P.W) :
      P.chevalleySpinorBilin b (spinAction Q P (ι Q v) φ') ψ' =
        P.chevalleySpinorBilin b φ' (spinAction Q P (ι Q v) ψ') := by
    obtain ⟨w, y, rfl⟩ := decompose_of_line_eq_bot P hline v
    rw [chevalleySpinorBilin_apply, chevalleySpinorBilin_apply,
      spinAction_ι_add_coe, spinAction_ι_add_coe, map_add, add_mul, mul_add, map_add, map_add]
    congr 1
    · rw [reverse.map_mul, reverse_ι, mul_assoc]
    · let B₁ : LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
        LinearMap.mk₂ K
          (fun a c ↦ b.topIntegral (CliffordAlgebra.reverse
            (contractLeft (Q := 0) (P.pairingEquiv y) a) * c))
          (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [mul_add, map_add]) (fun _ _ _ ↦ by simp [map_smul])
      let B₂ : LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
        LinearMap.mk₂ K
          (fun a c ↦ b.topIntegral (CliffordAlgebra.reverse a *
            contractLeft (Q := 0) (P.pairingEquiv y) c))
          (fun _ _ _ ↦ by simp [map_add, add_mul]) (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [mul_add, map_add]) (fun _ _ _ ↦ by simp [map_smul])
      change B₁ φ' ψ' = B₂ φ' ψ'
      have hB : B₁ = B₂ := LinearMap.BilinForm.ext_basis b.ExteriorAlgebra
        fun s t ↦ by
          change b.topIntegral (CliffordAlgebra.reverse
              (contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra s)) *
                b.ExteriorAlgebra t) =
            b.topIntegral (CliffordAlgebra.reverse (b.ExteriorAlgebra s) *
              contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra t))
          have hs := basis_mem_exteriorPower_card b s
          have ht := basis_mem_exteriorPower_card b t
          by_cases hcard : s.card + t.card = l + 1
          · cases s.eq_empty_or_nonempty with
            | inl hs0 =>
              subst hs0; simp only [Finset.card_empty, zero_add] at hcard
              have h0 := t.card_le_univ; simp only [Fintype.card_fin] at h0; omega
            | inr hne =>
              obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
              cases t.eq_empty_or_nonempty with
              | inl ht0 =>
                subst ht0; simp only [Finset.card_empty, add_zero] at hcard
                have h0 := s.card_le_univ; simp only [Fintype.card_fin] at h0; omega
              | inr htne =>
                obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr htne).ne'
                rw [hp] at hs; rw [hq] at ht
                have hcs := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
                  (P.pairingEquiv y) hs
                rw [reverse_of_mem_exteriorPower hcs, reverse_of_mem_exteriorPower hs,
                  smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
                have hder : contractLeft (Q := 0) (P.pairingEquiv y)
                    (b.ExteriorAlgebra s * b.ExteriorAlgebra t) = 0 := by
                  have hprod : b.ExteriorAlgebra s * b.ExteriorAlgebra t ∈ ⋀[K]^(l + 1) P.W := by
                    have := SetLike.mul_mem_graded hs ht
                    rwa [show p + 1 + (q + 1) = l + 1 by omega] at this
                  have hempty : IsEmpty (Set.powersetCard (Fin l) (l + 1)) :=
                    ⟨fun u ↦ by
                      have hle := u.1.card_le_univ
                      have hcu := Set.powersetCard.mem_iff.mp u.2
                      simp only [Fintype.card_fin] at hle; omega⟩
                  have hsub : Subsingleton (⋀[K]^(l + 1) P.W) :=
                    (b.exteriorPower (l + 1)).repr.toEquiv.subsingleton
                  have h0 : (⟨b.ExteriorAlgebra s * b.ExteriorAlgebra t, hprod⟩ :
                      ⋀[K]^(l + 1) P.W) = 0 := Subsingleton.elim _ _
                  rw [show b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 from
                    congrArg Subtype.val h0, map_zero]
                rw [contractLeft_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hs,
                  smul_mul_assoc, add_eq_zero_iff_eq_neg] at hder
                have htop_der := congrArg b.topIntegral hder
                rw [map_neg, map_smul] at htop_der
                rw [htop_der]; simp only [smul_eq_mul, mul_neg]
                have hsign : (-1 : K) ^ p.choose 2 * (-((-1 : K) ^ p.succ)) =
                    (-1 : K) ^ p.succ.choose 2 := by
                  rw [Nat.choose_succ_succ p 1, Nat.choose_one_right,
                    show p.choose (1 + 1) = p.choose 2 from rfl, pow_add,
                    show p.succ = p + 1 from rfl, pow_add ((-1 : K)) p 1, pow_one]
                  ring
                linear_combination b.topIntegral
                  (b.ExteriorAlgebra s *
                    contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra t)) * hsign
          · have hlhs : b.topIntegral (CliffordAlgebra.reverse
                (contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra s)) *
                b.ExteriorAlgebra t) = 0 := by
              cases s.eq_empty_or_nonempty with
              | inl hs0 =>
                subst hs0
                rw [_root_.ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty,
                  ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply,
                  contractLeft_one, map_zero, zero_mul, map_zero]
              | inr hne =>
                obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
                rw [hp] at hs
                have hcs := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
                  (P.pairingEquiv y) hs
                rw [reverse_of_mem_exteriorPower hcs, smul_mul_assoc, map_smul,
                  b.topIntegral_eq_zero_of_mem_exteriorPower_ne (SetLike.mul_mem_graded hcs ht)
                    (by simp; omega), smul_zero]
            have hrhs : b.topIntegral (CliffordAlgebra.reverse (b.ExteriorAlgebra s) *
                contractLeft (Q := 0) (P.pairingEquiv y) (b.ExteriorAlgebra t)) = 0 := by
              cases t.eq_empty_or_nonempty with
              | inl ht0 =>
                subst ht0
                rw [_root_.ExteriorAlgebra.basis_apply_ofCard b Finset.card_empty,
                  ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply,
                  contractLeft_one, mul_zero, map_zero]
              | inr htne =>
                obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr htne).ne'
                rw [hq] at ht
                have hct := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower
                  (P.pairingEquiv y) ht
                rw [reverse_of_mem_exteriorPower hs, smul_mul_assoc, map_smul,
                  b.topIntegral_eq_zero_of_mem_exteriorPower_ne (SetLike.mul_mem_graded hs hct)
                    (by simp; omega), smul_zero]
            rw [hlhs, hrhs]
      rw [hB]
  induction x using CliffordAlgebra.induction generalizing φ ψ with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | ι v => simpa [reverse_ι] using hgen v φ ψ
  | mul x y ihx ihy =>
    rw [map_mul, mul_apply_eq_comp, ihx, ihy, ← mul_apply_eq_comp, ← map_mul, reverse.map_mul]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

/-- **Unconditional `spinGroup Q`-invariance** of the Chevalley–Cartan spinor bilinear form over
*any* commutative ring `K` when `P.line = ⊥`. -/
theorem chevalleySpinorBilin_spinRep (hline : P.line = ⊥)
    {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (g : spinGroup Q) (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b (spinRep Q P g φ) (spinRep Q P g ψ) =
      P.chevalleySpinorBilin b φ ψ := by
  simp only [spinRep_apply]
  rw [P.chevalleySpinorBilin_spinAction hline b (g : CliffordAlgebra Q) φ _,
    ← mul_apply_eq_comp, ← map_mul]
  have hrev_g : CliffordAlgebra.reverse (g : CliffordAlgebra Q) * (g : CliffordAlgebra Q) = 1 := by
    rw [← star_mul_self_eq_reverse_mul_self_of_mem_even g.2.2]
    exact spinGroup.coe_star_mul_self g
  rw [hrev_g, map_one, one_apply_eq_self]

private lemma add_choose_two_eq (a c : ℕ) :
    (a + c).choose 2 = a.choose 2 + c.choose 2 + a * c := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_succ_succ m 1, Nat.choose_one_right, show m.choose (1 + 1) = m.choose 2 from rfl,
      ih, Nat.succ_mul]
    omega

/-- **Symmetry sign** of the Chevalley–Cartan spinor bilinear form: over *any* commutative ring `K`,
`P.chevalleySpinorBilin b ψ φ = (-1 : K) ^ l.choose 2 * P.chevalleySpinorBilin b φ ψ`. -/
theorem chevalleySpinorBilin_swap {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    (φ ψ : ExteriorAlgebra K P.W) :
    P.chevalleySpinorBilin b ψ φ =
      (-1 : K) ^ l.choose 2 * P.chevalleySpinorBilin b φ ψ := by
  let B₁ : LinearMap.BilinForm K (ExteriorAlgebra K P.W) := (P.chevalleySpinorBilin b).flip
  let B₂ : LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
    (-1 : K) ^ l.choose 2 • P.chevalleySpinorBilin b
  change B₁ φ ψ = B₂ φ ψ
  have hB : B₁ = B₂ := LinearMap.BilinForm.ext_basis b.ExteriorAlgebra
    fun s t ↦ by
      change b.topIntegral (CliffordAlgebra.reverse (b.ExteriorAlgebra t) * b.ExteriorAlgebra s) =
        (-1 : K) ^ l.choose 2 *
          b.topIntegral (CliffordAlgebra.reverse (b.ExteriorAlgebra s) * b.ExteriorAlgebra t)
      have hs := basis_mem_exteriorPower_card b s
      have ht := basis_mem_exteriorPower_card b t
      by_cases hcard : s.card + t.card = l
      · rw [reverse_of_mem_exteriorPower ht, reverse_of_mem_exteriorPower hs,
          smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
          ExteriorAlgebra.mul_comm_of_mem_exteriorPower ht hs, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← mul_assoc, ← pow_add ((-1 : K)), ← pow_add ((-1 : K))]
        congr 1
        have hl_ch : l.choose 2 = s.card.choose 2 + t.card.choose 2 + s.card * t.card := by
          simpa only [hcard] using add_choose_two_eq s.card t.card
        have hsum : l.choose 2 + s.card.choose 2 =
            (t.card.choose 2 + t.card * s.card) + 2 * s.card.choose 2 := by
          rw [mul_comm t.card s.card]; omega
        rw [hsum, pow_add ((-1 : K)) (t.card.choose 2 + t.card * s.card), pow_mul ((-1 : K)) 2]
        norm_num
      · rw [reverse_of_mem_exteriorPower ht, reverse_of_mem_exteriorPower hs,
          smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
          b.topIntegral_eq_zero_of_mem_exteriorPower_ne (SetLike.mul_mem_graded ht hs)
            (by simp; omega),
          b.topIntegral_eq_zero_of_mem_exteriorPower_ne (SetLike.mul_mem_graded hs ht)
            (by simp; omega),
          smul_zero, smul_zero, mul_zero]
  rw [hB]

private lemma topIntegral_eq_zero_of_mem_evenOdd {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    {k : ZMod 2} {x : ExteriorAlgebra K P.W} (hx : x ∈ evenOdd 0 k) (hne : (l : ZMod 2) ≠ k) :
    b.topIntegral x = 0 := by
  have _ : Module.Free K P.W := Module.Free.of_basis b
  have _ : Module.Finite K P.W := Module.Finite.of_basis b
  have hproj0 : TauCeti.exteriorPower.proj K P.W l x = 0 := proj_eq_zero_of_mem_evenOdd hx hne
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
  rw [map_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_smul, b.topIntegral_basis_univ, smul_eq_mul, mul_one]
    have hpr_univ : (TauCeti.exteriorPower.proj K P.W l x : ExteriorAlgebra K P.W) =
        (b.ExteriorAlgebra.repr x Finset.univ) • b.ExteriorAlgebra Finset.univ := by
      conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
      rw [map_sum, Submodule.coe_sum, Finset.sum_eq_single Finset.univ]
      · rw [map_smul, Submodule.coe_smul_of_tower,
          TauCeti.exteriorPower.coe_proj_of_mem
            (by simpa using basis_mem_exteriorPower_card b Finset.univ),
          ite_eq_left rfl]
      · intro s _ hs
        have hlt : s.card < l := lt_of_le_of_ne (by simpa using s.card_le_univ)
          fun hc ↦ hs (Finset.eq_univ_of_card s (by simpa using hc))
        rw [map_smul, Submodule.coe_smul_of_tower,
          TauCeti.exteriorPower.coe_proj_of_mem (basis_mem_exteriorPower_card b s),
          ite_eq_right hlt.ne, smul_zero]
      · intro hu; exact False.elim (hu (Finset.mem_univ _))
    rw [hproj0, ZeroMemClass.coe_zero] at hpr_univ
    simpa [b.topIntegral_basis_univ] using congrArg b.topIntegral hpr_univ.symm
  · intro s _ hs
    have hlt : s.card < l := lt_of_le_of_ne (by simpa using s.card_le_univ)
      fun hc ↦ hs (Finset.eq_univ_of_card s (by simpa using hc))
    rw [map_smul, b.topIntegral_eq_zero_of_mem_exteriorPower_ne
      (basis_mem_exteriorPower_card b s) (by simp [hlt.ne]), smul_zero]
  · intro hu; exact False.elim (hu (Finset.mem_univ _))

private lemma chevalleySpinorBilin_eq_zero_of_mem_evenOdd {l : ℕ} (b : Module.Basis (Fin l) K P.W)
    {i j : ZMod 2} {φ ψ : ExteriorAlgebra K P.W}
    (hφ : φ ∈ evenOdd 0 i) (hψ : ψ ∈ evenOdd 0 j) (hne : (l : ZMod 2) ≠ i + j) :
    P.chevalleySpinorBilin b φ ψ = 0 :=
  topIntegral_eq_zero_of_mem_evenOdd P b
    (SetLike.mul_mem_graded ((reverse_mem_evenOdd_iff 0).mpr hφ) hψ) hne

/-- When `Even l`, the Weyl half-spinor submodules `spinPlus Q P` and `spinMinus Q P` are mutually
orthogonal under `P.chevalleySpinorBilin b` over *any* commutative ring `K`. -/
theorem chevalleySpinorBilin_eq_zero_of_even {l : ℕ} (hl : Even l)
    (b : Module.Basis (Fin l) K P.W) :
    (∀ φ ∈ spinPlus Q P, ∀ ψ ∈ spinMinus Q P, P.chevalleySpinorBilin b φ ψ = 0) ∧
      (∀ φ ∈ spinMinus Q P, ∀ ψ ∈ spinPlus Q P, P.chevalleySpinorBilin b φ ψ = 0) := by
  have hl0 : (l : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hl
  refine ⟨fun φ hφ ψ hψ ↦ ?_, fun φ hφ ψ hψ ↦ ?_⟩
  · exact chevalleySpinorBilin_eq_zero_of_mem_evenOdd P b ((mem_spinPlus P).mp hφ)
      ((mem_spinMinus P).mp hψ) (by rw [hl0]; decide)
  · exact chevalleySpinorBilin_eq_zero_of_mem_evenOdd P b ((mem_spinMinus P).mp hφ)
      ((mem_spinPlus P).mp hψ) (by rw [hl0]; decide)

/-- When `Odd l`, each Weyl half-spinor submodule `spinPlus Q P` and `spinMinus Q P` is totally
isotropic under `P.chevalleySpinorBilin b` over *any* commutative ring `K`. -/
theorem chevalleySpinorBilin_eq_zero_of_odd {l : ℕ} (hl : Odd l)
    (b : Module.Basis (Fin l) K P.W) :
    (∀ φ ∈ spinPlus Q P, ∀ ψ ∈ spinPlus Q P, P.chevalleySpinorBilin b φ ψ = 0) ∧
      (∀ φ ∈ spinMinus Q P, ∀ ψ ∈ spinMinus Q P, P.chevalleySpinorBilin b φ ψ = 0) := by
  have hl1 : (l : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hl
    have h2m : ((2 * m : ℕ) : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ⟨m, two_mul m⟩
    rw [Nat.cast_add, h2m, Nat.cast_one, zero_add]
  refine ⟨fun φ hφ ψ hψ ↦ ?_, fun φ hφ ψ hψ ↦ ?_⟩
  · exact chevalleySpinorBilin_eq_zero_of_mem_evenOdd P b ((mem_spinPlus P).mp hφ)
      ((mem_spinPlus P).mp hψ) (by rw [hl1]; decide)
  · exact chevalleySpinorBilin_eq_zero_of_mem_evenOdd P b ((mem_spinMinus P).mp hφ)
      ((mem_spinMinus P).mp hψ) (by rw [hl1]; decide)

end ChevalleySpinorBilin

end TauCeti.SpinPolarizationData
