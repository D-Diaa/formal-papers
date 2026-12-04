module

public import PaperLib.RepresentationTheory.Spin.PureSpinor
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.Projection
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Spinor Annihilators, Divided Bivector Exponentials, and the Cartan Big-Cell Theorem

Given a quadratic module `(V, Q)` over a commutative ring `K` and a polarization
`P : TauCeti.SpinPolarizationData Q` (with even specialization `P.line = ⊥`), this module defines
spinor annihilators `spinorAnnihilator` dual to `spinorNullSpace`, constructs the intrinsic
characteristic-free divided exterior exponential `ExteriorAlgebra.bivectorExp` of a bivector
`β : ⋀[K]^2 W` together with its isotropic graph `bivectorGraph`, and proves the characteristic-free
Cartan big-cell theorem for `IsPureSpinor` over arbitrary fields.

## Main declarations

- `TauCeti.SpinPolarizationData.spinorAnnihilator`,
  `TauCeti.SpinPolarizationData.le_spinorNullSpace_iff_mem_spinorAnnihilator`
- `TauCeti.SpinPolarizationData.spinorNullSpace_basis_univ`,
  `TauCeti.SpinPolarizationData.isPureSpinor_basis_univ`
- `ExteriorAlgebra.bivectorExp`, `ExteriorAlgebra.contractLeft_bivectorExp`,
  `ExteriorAlgebra.eq_bivectorExp_of_algebraMapInv_of_contractLeft`,
  `ExteriorAlgebra.bivectorExp_basis_prod`, `ExteriorAlgebra.bivectorExp_add`,
  `ExteriorAlgebra.proj_two_bivectorExp`
- `TauCeti.SpinPolarizationData.bivectorGraph`, `TauCeti.SpinPolarizationData.bivectorGraphEquiv`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_bivectorExp`,
  `TauCeti.SpinPolarizationData.isTotallyIsotropic_bivectorGraph`
- `TauCeti.SpinPolarizationData.isPureSpinor_bivectorExp`,
  `TauCeti.SpinPolarizationData.isPureSpinor_iff_exists_bivectorExp`,
  `TauCeti.SpinPolarizationData.existsUnique_bivectorExp_of_isPureSpinor`
-/

@[expose] public section

open CliffordAlgebra

/-! ### 1. Spinor Annihilators and Top Exterior Monomials -/

namespace TauCeti.SpinPolarizationData

section NullSpaceCommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- **The spinor annihilator** `Ann_P(L) ≤ ExteriorAlgebra K P.W` of a submodule `L ≤ V`, consisting
of all spinors annihilated by `spinAction Q P (ι Q v)` for every `v ∈ L`. -/
noncomputable def spinorAnnihilator (L : Submodule K V) : Submodule K (ExteriorAlgebra K P.W) :=
  ⨅ v ∈ L, LinearMap.ker (spinAction Q P (ι Q v))

/-- Defining formula for `spinorAnnihilator`. -/
theorem spinorAnnihilator_def (L : Submodule K V) :
    P.spinorAnnihilator L = ⨅ v ∈ L, LinearMap.ker (spinAction Q P (ι Q v)) := rfl

/-- Membership criterion for `spinorAnnihilator L`: `ψ ∈ Ann_P(L)` iff every `v ∈ L` annihilates
`ψ` under `spinAction Q P`. -/
@[simp, grind =]
theorem mem_spinorAnnihilator_iff {L : Submodule K V} {ψ : ExteriorAlgebra K P.W} :
    ψ ∈ P.spinorAnnihilator L ↔ ∀ v ∈ L, spinAction Q P (ι Q v) ψ = 0 := by
  simp [spinorAnnihilator_def]

/-- The spinor annihilator of `⊥` is `⊤`. -/
@[simp, grind =]
theorem spinorAnnihilator_bot : P.spinorAnnihilator ⊥ = ⊤ := by ext ψ; simp

/-- **Galois connection** between `spinorNullSpace` and `spinorAnnihilator`: `L ≤ N_P(ψ)` if and
only if `ψ ∈ Ann_P(L)`. -/
theorem le_spinorNullSpace_iff_mem_spinorAnnihilator {L : Submodule K V}
    {ψ : ExteriorAlgebra K P.W} :
    L ≤ P.spinorNullSpace ψ ↔ ψ ∈ P.spinorAnnihilator L := by
  rw [P.mem_spinorAnnihilator_iff]
  exact ⟨fun h v hv ↦ (P.mem_spinorNullSpace_iff).mp (h hv),
    fun h v hv ↦ (P.mem_spinorNullSpace_iff).mpr (h v hv)⟩

/-- Antitone law for `spinorAnnihilator`: `L₁ ≤ L₂` implies `Ann_P(L₂) ≤ Ann_P(L₁)`. -/
theorem spinorAnnihilator_anti {L₁ L₂ : Submodule K V} (h : L₁ ≤ L₂) :
    P.spinorAnnihilator L₂ ≤ P.spinorAnnihilator L₁ :=
  fun _ hψ ↦ P.mem_spinorAnnihilator_iff.mpr fun v hv ↦ P.mem_spinorAnnihilator_iff.mp hψ v (h hv)

/-- **Parity splitting of the spinor nullity submodule**: when `P.line = ⊥`, a vector `v : V`
annihilates `ψ0 + ψ1` (`ψ0 ∈ S⁺`, `ψ1 ∈ S⁻`) if and only if it annihilates both `ψ0` and `ψ1`. -/
theorem mem_spinorNullSpace_add_iff_of_even_of_odd (hline : P.line = ⊥)
    {ψ0 ψ1 : ExteriorAlgebra K P.W} (h0 : ψ0 ∈ spinPlus Q P) (h1 : ψ1 ∈ spinMinus Q P) {v : V} :
    v ∈ P.spinorNullSpace (ψ0 + ψ1) ↔
      v ∈ P.spinorNullSpace ψ0 ∧ v ∈ P.spinorNullSpace ψ1 := by
  refine ⟨fun hv ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  swap
  · rw [mem_spinorNullSpace_iff] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, add_zero]
  rw [mem_spinorNullSpace_iff, map_add] at hv
  have hv1 := map_spinAction_spinPlus_le_spinMinus P hline (ι_mem_evenOdd_one Q v) ⟨ψ0, h0, rfl⟩
  have hv2 := map_spinAction_spinMinus_le_spinPlus P hline (ι_mem_evenOdd_one Q v) ⟨ψ1, h1, rfl⟩
  have hmem : spinAction Q P (ι Q v) ψ0 ∈ spinPlus Q P ⊓ spinMinus Q P :=
    ⟨eq_neg_of_add_eq_zero_left hv ▸ neg_mem hv2, hv1⟩
  rw [spinPlus_inf_spinMinus P, Submodule.mem_bot] at hmem
  exact ⟨(mem_spinorNullSpace_iff P).mpr hmem,
    (mem_spinorNullSpace_iff P).mpr (by rwa [hmem, zero_add] at hv)⟩

/-- When `P.line = ⊥`, every `v : V` decomposes as `(w : V) + (y : V)` (`w : P.W`, `y : P.W'`). -/
theorem decompose_of_line_eq_bot (hline : P.line = ⊥) (v : V) :
    ∃ (w : P.W) (y : P.W'), v = (w : V) + (y : V) := by
  obtain ⟨⟨⟨w, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
  have hz : (z : V) = 0 := (Submodule.mem_bot K).mp (hline ▸ z.2)
  exact ⟨w, y, by rw [P.decompositionEquiv_apply, hz, add_zero]⟩

/-- Action of `(w : V) + (y : V)` (`w : P.W`, `y : P.W'`) on a spinor `ψ` splits as exterior
left multiplication by `w` plus interior contraction by `P.pairingEquiv y`. -/
theorem spinAction_ι_add_coe (w : P.W) (y : P.W') (ψ : ExteriorAlgebra K P.W) :
    spinAction Q P (ι Q ((w : V) + (y : V))) ψ =
      ExteriorAlgebra.ι K w * ψ + contractLeft (Q := 0) (P.pairingEquiv y) ψ := by
  rw [map_add, map_add, LinearMap.add_apply, spinAction_ι_wedge, spinAction_ι_contract]

/-- Any `y : P.W'` lying in `P.W` vanishes. -/
theorem eq_zero_of_coe_W'_mem_W {y : P.W'} (hy : (y : V) ∈ P.W) : y = 0 :=
  congrArg (·.1.2)
    ((P.decompositionEquiv_symm_coe_W' y).symm.trans (P.decompositionEquiv_symm_coe_W ⟨y, hy⟩))

/-- Left exterior multiplication by any `w : P.W` annihilates `b.ExteriorAlgebra Finset.univ`. -/
theorem ι_mul_basis_univ_eq_zero {κ : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ K P.W) (w : P.W) :
    ExteriorAlgebra.ι K w * b.ExteriorAlgebra Finset.univ = 0 := by
  rw [← b.sum_repr w, map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_mul_assoc, TauCeti.ExteriorAlgebra.ι_mul_basis,
    ite_eq_left (Finset.mem_univ i), smul_zero]

/-- **Nullity of a top exterior basis wedge**: for any finite linearly ordered basis
`b : Module.Basis κ K P.W` and even polarization (`P.line = ⊥`), the nullity submodule of
`b.ExteriorAlgebra Finset.univ` is `P.W`. -/
@[grind =]
theorem spinorNullSpace_basis_univ {κ : Type*} [Fintype κ] [LinearOrder κ]
    (hline : P.line = ⊥) (b : Module.Basis κ K P.W) :
    P.spinorNullSpace (b.ExteriorAlgebra Finset.univ) = P.W :=
  P.spinorNullSpace_exteriorAlgebra_univ b hline

end NullSpaceCommRing
section PureSpinorDefs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- Over a field, scaling a spinor by a nonzero scalar preserves its nullity subspace. -/
theorem spinorNullSpace_smul_of_ne_zero {c : K} (hc : c ≠ 0) (ψ : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (c • ψ) = P.spinorNullSpace ψ :=
  P.spinorNullSpace_smul hc ψ

/-- Every top exterior basis wedge `b.ExteriorAlgebra Finset.univ` is a Cartan pure spinor when
`P.line = ⊥`. -/
theorem isPureSpinor_basis_univ {κ : Type*} [Fintype κ] [LinearOrder κ]
    (hline : P.line = ⊥) (b : Module.Basis κ K P.W) :
    P.IsPureSpinor (b.ExteriorAlgebra Finset.univ) :=
  P.isPureSpinor_iff.mpr ⟨b.ExteriorAlgebra.ne_zero Finset.univ, .of_basis b,
    by rw [P.spinorNullSpace_basis_univ hline b]⟩

end PureSpinorDefs
end TauCeti.SpinPolarizationData

/-! ### 2. Divided Bivector Exponentials, Bivector Graphs, and the Cartan Big-Cell Theorem -/

namespace ExteriorAlgebra

section BivectorExp

variable {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]

private lemma contractLeft_basis_pair_mul_self {I : Type*} [LinearOrder I]
    (b : Module.Basis I K W) (s : Set.powersetCard I 2) (ξ : Module.Dual K W) :
    contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val) * b.ExteriorAlgebra s.val = 0 := by
  have hpair (u v : W) : contractLeft (Q := 0) ξ (ι K u * ι K v) * (ι K u * ι K v) = 0 := by
    have hc : contractLeft (Q := 0) ξ (ι K u * ι K v) = ξ u • ι K v - ξ v • ι K u := by
      change contractLeft (Q := 0) ξ (CliffordAlgebra.ι 0 u * CliffordAlgebra.ι 0 v) =
        ξ u • CliffordAlgebra.ι 0 v - ξ v • CliffordAlgebra.ι 0 u
      rw [contractLeft_ι_mul, contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def]
    have h1 : ι K v * ι K u * ι K v = 0 := by
      rw [eq_neg_of_add_eq_zero_left (ι_add_mul_swap (R := K) v u), neg_mul, mul_assoc,
        ι_sq_zero, mul_zero, neg_zero]
    rw [hc, sub_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, ← mul_assoc, h1,
      ι_sq_zero, zero_mul, smul_zero, smul_zero, sub_self]
  obtain ⟨i, j, hij, hval⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [hval, TauCeti.ExteriorAlgebra.basis_pair b hlt]; exact hpair (b i) (b j)
  · rw [Finset.pair_comm] at hval; rw [hval, TauCeti.ExteriorAlgebra.basis_pair b hgt]
    exact hpair (b j) (b i)

/-- Degree-`0` exterior power projection coincides with `algebraMap (algebraMapInv x)`. -/
@[simp, grind =]
theorem coe_proj_zero (x : ExteriorAlgebra K W) :
    (TauCeti.exteriorPower.proj K W 0 x : ExteriorAlgebra K W) =
      algebraMap K (ExteriorAlgebra K W) (algebraMapInv x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i W) with
  | zero => simp
  | homogeneous hx =>
    rename_i i
    rw [TauCeti.exteriorPower.coe_proj_of_mem hx.2]
    rcases i with _ | i
    · obtain ⟨r, hr⟩ := Submodule.mem_one.mp (by simpa only [pow_zero] using hx.2)
      rw [← hr]; simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hx' : hx.1 ∈ LinearMap.range (ι K) * ⋀[K]^i W := by simpa only [pow_succ'] using hx.2
      have halg : ∀ y ∈ LinearMap.range (ι K) * ⋀[K]^i W, algebraMapInv y = 0 := fun y hy ↦
        Submodule.mul_induction_on hy (by rintro _ ⟨w, rfl⟩ _ _; simp)
          (fun _ _ ha hb ↦ by simp [ha, hb])
      rw [halg hx.1 hx', map_zero]
  | add a b iha ihb => simp [iha, ihb]

/-- Degree-`d` projection of an interior contraction equals the contraction of degree `d + 1`. -/
theorem coe_proj_contractLeft (ξ : Module.Dual K W) (d : ℕ) (x : ExteriorAlgebra K W) :
    (TauCeti.exteriorPower.proj K W d (contractLeft (Q := 0) ξ x) : ExteriorAlgebra K W) =
      contractLeft (Q := 0) ξ (TauCeti.exteriorPower.proj K W (d + 1) x : ExteriorAlgebra K W) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i W) with
  | zero => simp
  | homogeneous hx =>
    rename_i i
    rw [TauCeti.exteriorPower.coe_proj_of_mem hx.2]
    rcases i with _ | i
    · rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero ξ hx.2]; simp
    · rw [TauCeti.exteriorPower.coe_proj_of_mem
        (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ hx.2)]
      by_cases hid : i = d <;> simp [hid]
  | add a b iha ihb => simp [iha, ihb]

/-- Degree-`d` projection of `ι K w * x` shifts degree by `1`. -/
theorem coe_proj_ι_mul (w : W) (d : ℕ) (x : ExteriorAlgebra K W) :
    (TauCeti.exteriorPower.proj K W d (ι K w * x) : ExteriorAlgebra K W) =
      if d = 0 then 0
      else ι K w * (TauCeti.exteriorPower.proj K W (d - 1) x : ExteriorAlgebra K W) := by
  induction x using DirectSum.Decomposition.inductionOn (fun i ↦ ⋀[K]^i W) with
  | zero => simp
  | homogeneous hx =>
    rename_i i
    rw [TauCeti.exteriorPower.coe_proj_of_mem
        (TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower w hx.2),
      TauCeti.exteriorPower.coe_proj_of_mem hx.2]
    rcases d with _ | d'
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hi : i = d' <;> simp [hi]
  | add a b iha ihb =>
    rw [mul_add, map_add, Submodule.coe_add, iha, ihb]
    rcases d with _ | d' <;> simp [mul_add]

private lemma eq_zero_of_pos_mem_of_contractLeft_eq_zero [Module.Free K W] {d : ℕ} (hd : d ≠ 0)
    (x : ⋀[K]^d W)
    (hx : ∀ ξ : Module.Dual K W, contractLeft (Q := 0) ξ (x : ExteriorAlgebra K W) = 0) :
    x = 0 := by
  obtain ⟨r, hr⟩ := CliffordAlgebra.exists_eq_algebraMap_of_contractLeft_eq_zero
    (0 : QuadraticForm K W) (x : ExteriorAlgebra K W) hx
  have h0eq : algebraMap K (ExteriorAlgebra K W) r = 0 := by
    have := (TauCeti.exteriorPower.coe_proj_of_mem (i := 0)
      (SetLike.algebraMap_mem_graded (fun i ↦ ⋀[K]^i W) r)).symm.trans
      (TauCeti.exteriorPower.coe_proj_of_mem (i := 0) (hr ▸ x.2))
    simpa [hd] using this
  exact Subtype.ext (by rw [hr, h0eq, ZeroMemClass.coe_zero])

/-- **Intrinsic uniqueness for the contraction differential equation**: over a commutative ring `K`
with `W` free, if `δ : ExteriorAlgebra K W` has constant term `algebraMapInv δ = 0` and satisfies
`contractLeft ξ δ = contractLeft ξ β * δ` for all `ξ : Module.Dual K W`, then `δ = 0`. -/
theorem eq_zero_of_algebraMapInv_eq_zero_of_contractLeft_eq [Module.Free K W]
    {β : ⋀[K]^2 W} {δ : ExteriorAlgebra K W}
    (h0 : algebraMapInv δ = 0)
    (hcontract : ∀ ξ : Module.Dual K W,
      contractLeft (Q := 0) ξ δ = contractLeft (Q := 0) ξ (β : ExteriorAlgebra K W) * δ) :
    δ = 0 := by
  have hdeg : ∀ d : ℕ, TauCeti.exteriorPower.proj K W d δ = 0 := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | d
      · exact Subtype.ext (by rw [coe_proj_zero, h0, map_zero, ZeroMemClass.coe_zero])
      · refine eq_zero_of_pos_mem_of_contractLeft_eq_zero (Nat.succ_ne_zero _) _ fun ξ ↦ ?_
        rw [← coe_proj_contractLeft ξ d δ, hcontract ξ,
          ← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
            (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ β.2), coe_proj_ι_mul]
        rcases d with _ | d'
        · simp
        · rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, ih d' (by omega),
            ZeroMemClass.coe_zero, mul_zero]
  apply (DirectSum.decompose (fun i ↦ ⋀[K]^i W)).injective
  ext d
  rw [← TauCeti.exteriorPower.proj_apply, hdeg d, DirectSum.decompose_zero, DirectSum.zero_apply,
    ZeroMemClass.coe_zero]

private lemma basis_pair_mem_evenOdd_zero {I : Type*} [LinearOrder I]
    (b : Module.Basis I K W) (s : Set.powersetCard I 2) :
    b.ExteriorAlgebra s.val ∈ evenOdd (0 : QuadraticForm K W) 0 := by
  have h := b.exteriorAlgebra_mem_evenOdd_card s.val
  rwa [Set.powersetCard.mem_iff.mp s.2, ZMod.natCast_self] at h

private lemma algebraMapInv_basisBivectorExpList {I : Type*} [LinearOrder I]
    (b : Module.Basis I K W) (L : List (Set.powersetCard I 2)) (β : ⋀[K]^2 W) :
    algebraMapInv
      ((L.map fun s ↦ 1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod) =
      1 := by
  rw [map_list_prod, List.map_map]
  have hall : L.map (algebraMapInv ∘ fun s : Set.powersetCard I 2 ↦
      1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val) = List.replicate L.length 1 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, fun r hr ↦ ?_⟩
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    simp only [Function.comp_apply, map_add, map_one, map_smul]
    rw [← b.exteriorAlgebra_repr_empty, Module.Basis.repr_self]
    have hne : s.val ≠ ∅ := fun h ↦ by
      have hs := Set.powersetCard.mem_iff.mp s.2; rw [h] at hs; simp at hs
    rw [Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero, add_zero]
  rw [hall, List.prod_replicate, one_pow]

private lemma basisBivectorExpList_mem_evenOdd_zero {I : Type*} [LinearOrder I]
    (b : Module.Basis I K W) (L : List (Set.powersetCard I 2)) (β : ⋀[K]^2 W) :
    (L.map fun s ↦ 1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod ∈
      evenOdd (0 : QuadraticForm K W) 0 := by
  rw [← even_toSubmodule, Subalgebra.mem_toSubmodule]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  refine Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.smul_mem _ ?_ _)
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  exact basis_pair_mem_evenOdd_zero b s

private lemma contractLeft_basisBivectorExpList {I : Type*} [LinearOrder I]
    (b : Module.Basis I K W) (L : List (Set.powersetCard I 2)) (β : ⋀[K]^2 W)
    (ξ : Module.Dual K W) :
    contractLeft (Q := 0) ξ
        ((L.map fun s ↦ 1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod) =
      (L.map fun s ↦
        (b.exteriorPower 2).repr β s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val)).sum *
        (L.map fun s ↦ 1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod := by
  let c (s : Set.powersetCard I 2) : K := (b.exteriorPower 2).repr β s
  let u (s : Set.powersetCard I 2) : ExteriorAlgebra K W := 1 + c s • b.ExteriorAlgebra s.val
  change contractLeft (Q := 0) ξ (L.map u).prod =
    (L.map fun s ↦ c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val)).sum * (L.map u).prod
  induction L with
  | nil => simp
  | cons s L ih =>
    have hu_even : u s ∈ evenOdd (0 : QuadraticForm K W) 0 :=
      add_mem (SetLike.one_mem_graded _) (Submodule.smul_mem _ _ (basis_pair_mem_evenOdd_zero b s))
    have hu_inv : involute (Q := 0) (u s) = u s := involute_eq_of_mem_even hu_even
    have hcu : contractLeft (Q := 0) ξ (u s) =
        c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val) := by simp [u]
    have hus : contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val) * u s =
        contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val) := by
      simp [u, mul_add, contractLeft_basis_pair_mul_self b s ξ]
    have hterm1 : c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val) * (L.map u).prod =
        (c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val)) * (u s * (L.map u).prod) := by
      rw [smul_mul_assoc, smul_mul_assoc, ← mul_assoc, hus]
    have hterm2 : u s *
        ((L.map fun s ↦ c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val)).sum *
        (L.map u).prod) =
        (L.map fun s ↦ c s • contractLeft (Q := 0) ξ (b.ExteriorAlgebra s.val)).sum *
          (u s * (L.map u).prod) := by
      rw [← mul_assoc, (commute_of_mem_evenOdd_zero hu_even _).eq, mul_assoc]
    rw [List.map_cons, List.prod_cons, contractLeft_mul (Q := 0) ξ (u s) (L.map u).prod,
      ih, hcu, List.map_cons, List.sum_cons, add_mul, hterm1]
    congr 1; rw [hu_inv, hterm2]

/-- **The divided exterior exponential** `bivectorExp β : ExteriorAlgebra K W` of a bivector
`β : ⋀[K]^2 W` on a finite free `K`-module `W`, characterized basis-independently by constant term
`1` and `contractLeft ξ (bivectorExp β) = contractLeft ξ β * bivectorExp β` for all `ξ ∈ W*`. -/
noncomputable def bivectorExp [Module.Free K W] [Module.Finite K W] (β : ⋀[K]^2 W) :
    ExteriorAlgebra K W :=
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K W)
  let b := (Module.Free.chooseBasis K W).reindex (Fintype.equivFin _)
  ((Finset.univ : Finset (Set.powersetCard _ 2)).toList.map fun s ↦
    1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod

/-- Defining formula for `ExteriorAlgebra.bivectorExp`. -/
theorem bivectorExp_def [Module.Free K W] [Module.Finite K W] (β : ⋀[K]^2 W) :
    bivectorExp β =
      let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K W)
      let b := (Module.Free.chooseBasis K W).reindex (Fintype.equivFin _)
      ((Finset.univ : Finset (Set.powersetCard _ 2)).toList.map fun s ↦
        1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod := rfl

section FreeFiniteBivectorExp

variable [Module.Free K W] [Module.Finite K W]

/-- Constant-term normalization `algebraMapInv (bivectorExp β) = 1`. -/
@[simp, grind =]
theorem algebraMapInv_bivectorExp (β : ⋀[K]^2 W) : algebraMapInv (bivectorExp β) = 1 :=
  algebraMapInv_basisBivectorExpList _ _ β

/-- `bivectorExp β` has even exterior parity (`∈ evenOdd 0 0`). -/
theorem bivectorExp_mem_evenOdd_zero (β : ⋀[K]^2 W) :
    bivectorExp β ∈ evenOdd (0 : QuadraticForm K W) 0 :=
  basisBivectorExpList_mem_evenOdd_zero _ _ β

/-- Grade involution fixes `bivectorExp β`. -/
@[simp, grind =]
theorem involute_bivectorExp (β : ⋀[K]^2 W) : involute (Q := 0) (bivectorExp β) = bivectorExp β :=
  involute_eq_of_mem_even (bivectorExp_mem_evenOdd_zero β)

/-- `bivectorExp β` is central in `ExteriorAlgebra K W`. -/
theorem bivectorExp_mul_comm (β : ⋀[K]^2 W) (x : ExteriorAlgebra K W) :
    bivectorExp β * x = x * bivectorExp β :=
  (commute_of_mem_evenOdd_zero (bivectorExp_mem_evenOdd_zero β) x).eq

/-- **Contraction differential equation for `bivectorExp`**: for every `ξ : Module.Dual K W`,
`contractLeft ξ (bivectorExp β) = contractLeft ξ β * bivectorExp β`. -/
@[simp, grind =]
theorem contractLeft_bivectorExp (ξ : Module.Dual K W) (β : ⋀[K]^2 W) :
    contractLeft (Q := 0) ξ (bivectorExp β) =
      contractLeft (Q := 0) ξ (β : ExteriorAlgebra K W) * bivectorExp β := by
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K W)
  let b := (Module.Free.chooseBasis K W).reindex (Fintype.equivFin _)
  rw [bivectorExp_def, contractLeft_basisBivectorExpList, Finset.sum_map_toList]
  congr 1
  conv_rhs => rw [← (b.exteriorPower 2).sum_repr β]
  rw [Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, map_smul, ExteriorAlgebra.basis_eq_coe_basis b s]

/-- **Intrinsic characterization of `bivectorExp`**: a spinor `ψ : ExteriorAlgebra K W` equals
`bivectorExp β` if and only if `algebraMapInv ψ = 1` and
`∀ ξ, contractLeft ξ ψ = contractLeft ξ β * ψ`. -/
theorem eq_bivectorExp_of_algebraMapInv_of_contractLeft {β : ⋀[K]^2 W} {ψ : ExteriorAlgebra K W}
    (h0 : algebraMapInv ψ = 1)
    (hc : ∀ ξ : Module.Dual K W,
      contractLeft (Q := 0) ξ ψ = contractLeft (Q := 0) ξ (β : ExteriorAlgebra K W) * ψ) :
    ψ = bivectorExp β := by
  refine sub_eq_zero.mp (eq_zero_of_algebraMapInv_eq_zero_of_contractLeft_eq (β := β) ?_ fun ξ ↦ ?_)
  · rw [map_sub, h0, algebraMapInv_bivectorExp, sub_self]
  · rw [map_sub, hc ξ, contractLeft_bivectorExp, mul_sub]

/-- **Basis-product formula for `bivectorExp`**: for *any* finite linearly ordered basis
`b : Module.Basis I K W` and any duplicate-free enumeration `L` of `Set.powersetCard I 2`, the
ordered product of `1 + coord_s(β) • b_s` along `L` equals `bivectorExp β`. -/
theorem bivectorExp_basis_prod {I : Type*} [Finite I] [LinearOrder I]
    (b : Module.Basis I K W) (L : List (Set.powersetCard I 2))
    (hnodup : L.Nodup) (hmem : ∀ s, s ∈ L) (β : ⋀[K]^2 W) :
    (L.map fun s ↦ 1 + (b.exteriorPower 2).repr β s • b.ExteriorAlgebra s.val).prod =
      bivectorExp β := by
  classical
  let _ := Fintype.ofFinite I
  refine eq_bivectorExp_of_algebraMapInv_of_contractLeft
    (algebraMapInv_basisBivectorExpList b L β) fun ξ ↦ ?_
  rw [contractLeft_basisBivectorExpList]
  congr 1
  have htoFinset : L.toFinset = Finset.univ := Finset.ext fun s ↦ by simp [hmem s]
  rw [← List.sum_toFinset _ hnodup, htoFinset]
  conv_rhs => rw [← (b.exteriorPower 2).sum_repr β]
  rw [Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, map_smul, ExteriorAlgebra.basis_eq_coe_basis b s]

/-- Exponential identity at `0`: `bivectorExp 0 = 1`. -/
@[simp, grind =]
theorem bivectorExp_zero : bivectorExp (0 : ⋀[K]^2 W) = 1 :=
  (eq_bivectorExp_of_algebraMapInv_of_contractLeft (map_one _) fun _ ↦ by simp).symm

/-- **Exponential law**: `bivectorExp (β₁ + β₂) = bivectorExp β₁ * bivectorExp β₂`. -/
@[simp, grind =]
theorem bivectorExp_add (β₁ β₂ : ⋀[K]^2 W) :
    bivectorExp (β₁ + β₂) = bivectorExp β₁ * bivectorExp β₂ := by
  symm
  refine eq_bivectorExp_of_algebraMapInv_of_contractLeft ?_ fun ξ ↦ ?_
  · rw [map_mul, algebraMapInv_bivectorExp, algebraMapInv_bivectorExp, mul_one]
  · rw [contractLeft_mul, involute_bivectorExp, contractLeft_bivectorExp, contractLeft_bivectorExp,
      Submodule.coe_add, map_add, add_mul, mul_assoc]
    congr 1; rw [← mul_assoc, bivectorExp_mul_comm, mul_assoc]

/-- Right inverse identity `bivectorExp β * bivectorExp (-β) = 1`. -/
@[simp, grind =]
theorem bivectorExp_mul_neg (β : ⋀[K]^2 W) : bivectorExp β * bivectorExp (-β) = 1 := by
  rw [← bivectorExp_add, add_neg_cancel, bivectorExp_zero]

/-- Left inverse identity `bivectorExp (-β) * bivectorExp β = 1`. -/
@[simp, grind =]
theorem bivectorExp_neg_mul (β : ⋀[K]^2 W) : bivectorExp (-β) * bivectorExp β = 1 := by
  rw [← bivectorExp_add, neg_add_cancel, bivectorExp_zero]

/-- `bivectorExp β` is a unit in `ExteriorAlgebra K W`, with explicit inverse `bivectorExp (-β)`. -/
theorem isUnit_bivectorExp (β : ⋀[K]^2 W) : IsUnit (bivectorExp β) :=
  ⟨⟨bivectorExp β, bivectorExp (-β), bivectorExp_mul_neg β, bivectorExp_neg_mul β⟩, rfl⟩

/-- `bivectorExp β` has vanishing degree-`1` projection. -/
@[simp, grind =]
theorem proj_one_bivectorExp (β : ⋀[K]^2 W) :
    TauCeti.exteriorPower.proj K W 1 (bivectorExp β) = 0 := by
  refine eq_zero_of_pos_mem_of_contractLeft_eq_zero Nat.one_ne_zero _ fun ξ ↦ ?_
  rw [← coe_proj_contractLeft ξ 0 (bivectorExp β), contractLeft_bivectorExp,
    ← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
      (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ β.2), coe_proj_ι_mul]
  simp

/-- **Degree-`2` recovery of `bivectorExp`**: projecting `bivectorExp β` onto `⋀[K]^2 W` recovers
`β` identically over every commutative ring `K`. -/
@[simp, grind =]
theorem proj_two_bivectorExp (β : ⋀[K]^2 W) :
    TauCeti.exteriorPower.proj K W 2 (bivectorExp β) = β := by
  refine sub_eq_zero.mp (eq_zero_of_pos_mem_of_contractLeft_eq_zero (by decide) _ fun ξ ↦ ?_)
  have hβ1 := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ β.2
  rw [Submodule.coe_sub, map_sub, ← coe_proj_contractLeft ξ 1 (bivectorExp β),
    contractLeft_bivectorExp, ← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hβ1,
    coe_proj_ι_mul, ite_eq_right Nat.one_ne_zero, Nat.sub_self, coe_proj_zero,
    algebraMapInv_bivectorExp, map_one, mul_one,
    TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one hβ1, sub_self]

/-- Injectivity of `ExteriorAlgebra.bivectorExp` on `⋀[K]^2 W`. -/
@[simp]
theorem bivectorExp_inj {β₁ β₂ : ⋀[K]^2 W} : bivectorExp β₁ = bivectorExp β₂ ↔ β₁ = β₂ :=
  ⟨fun h ↦ by simpa using congrArg (TauCeti.exteriorPower.proj K W 2) h, congrArg bivectorExp⟩

end FreeFiniteBivectorExp
end BivectorExp
end ExteriorAlgebra

namespace TauCeti.SpinPolarizationData

section BivectorGraphCommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- The `K`-linear map `P.W' →ₗ[K] V` sending `y : P.W'` to
`-(ExteriorAlgebra.ιInv (contractLeft (P.pairingEquiv y) β) : V) + (y : V)`. -/
noncomputable def bivectorGraphMap (β : ⋀[K]^2 P.W) : P.W' →ₗ[K] V :=
  -P.W.subtype.comp (ExteriorAlgebra.ιInv.comp
    ((contractLeft (Q := (0 : QuadraticForm K P.W))).flip (β : ExteriorAlgebra K P.W) ∘ₗ
      P.pairingEquiv.toLinearMap)) + P.W'.subtype

/-- Defining formula for `bivectorGraphMap`. -/
theorem bivectorGraphMap_def (β : ⋀[K]^2 P.W) :
    P.bivectorGraphMap β =
      -P.W.subtype.comp (ExteriorAlgebra.ιInv.comp
        ((contractLeft (Q := (0 : QuadraticForm K P.W))).flip (β : ExteriorAlgebra K P.W) ∘ₗ
          P.pairingEquiv.toLinearMap)) + P.W'.subtype := rfl

/-- Evaluation of `bivectorGraphMap β` on `y : P.W'`. -/
@[simp, grind =]
theorem bivectorGraphMap_apply (β : ⋀[K]^2 P.W) (y : P.W') :
    P.bivectorGraphMap β y =
      -((ExteriorAlgebra.ιInv (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
        (β : ExteriorAlgebra K P.W)) : P.W) : V) + (y : V) := rfl

/-- **The bivector graph submodule** `Γ_P(β) ≤ V` attached to `β : ⋀[K]^2 P.W`, defined as the range
of `P.bivectorGraphMap β`. -/
noncomputable def bivectorGraph (β : ⋀[K]^2 P.W) : Submodule K V :=
  LinearMap.range (P.bivectorGraphMap β)

/-- Defining formula for `bivectorGraph`. -/
theorem bivectorGraph_def (β : ⋀[K]^2 P.W) :
    P.bivectorGraph β = LinearMap.range (P.bivectorGraphMap β) := rfl

/-- Membership criterion for `bivectorGraph β`. -/
@[simp, grind =]
theorem mem_bivectorGraph_iff {β : ⋀[K]^2 P.W} {v : V} :
    v ∈ P.bivectorGraph β ↔
      ∃ y : P.W',
        -((ExteriorAlgebra.ιInv (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y)
          (β : ExteriorAlgebra K P.W)) : P.W) : V) + (y : V) = v := Iff.rfl

/-- The bivector graph at `β = 0` is `P.W'`. -/
@[simp, grind =]
theorem bivectorGraph_zero : P.bivectorGraph 0 = P.W' := by
  ext v
  simp only [P.mem_bivectorGraph_iff, ZeroMemClass.coe_zero, map_zero, neg_zero, zero_add]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

private lemma apply_ιInv_contractLeft_self {W : Type*} [AddCommGroup W] [Module K W]
    (ξ : Module.Dual K W) (β : ⋀[K]^2 W) :
    ξ (ExteriorAlgebra.ιInv
      (contractLeft (Q := (0 : QuadraticForm K W)) ξ (β : ExteriorAlgebra K W))) = 0 := by
  have h1 := TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower ξ β.2
  have h0 := contractLeft_contractLeft ξ (β : ExteriorAlgebra K W)
  rw [← TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one h1] at h0
  change contractLeft (Q := (0 : QuadraticForm K W)) ξ (CliffordAlgebra.ι 0 _) = 0 at h0
  rw [contractLeft_ι] at h0
  exact (ExteriorAlgebra.algebraMap_inj W _ 0).mp (by simpa using h0)

/-- **Total `Q`-isotropy of `bivectorGraph`**: over every commutative ring `K`, `P.bivectorGraph β`
is totally `Q`-isotropic. -/
theorem isTotallyIsotropic_bivectorGraph (β : ⋀[K]^2 P.W) :
    Q.IsTotallyIsotropic (P.bivectorGraph β) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  rintro v ⟨y, rfl⟩
  set w : P.W := -ExteriorAlgebra.ιInv
    (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W))
  have hwy : P.bivectorGraphMap β y = (w : V) + (y : V) + (0 : P.line) := by
    simp [P.bivectorGraphMap_apply, w]
  rw [hwy, P.quadraticForm_coe_add_coe_add_coe, ZeroMemClass.coe_zero, map_zero, add_zero,
    ← P.pairingEquiv_apply, map_neg, apply_ιInv_contractLeft_self, neg_zero]

/-- Injectivity of `P.bivectorGraphMap β`. -/
theorem bivectorGraphMap_injective (β : ⋀[K]^2 P.W) :
    Function.Injective (P.bivectorGraphMap β) := by
  refine Function.LeftInverse.injective (g := fun v ↦ (P.decompositionEquiv.symm v).1.2) fun y ↦ ?_
  set w : P.W := -ExteriorAlgebra.ιInv
    (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W))
  have h := P.decompositionEquiv_symm_apply w y 0
  rw [ZeroMemClass.coe_zero, add_zero] at h
  have hbg : P.bivectorGraphMap β y = (w : V) + (y : V) := by simp [P.bivectorGraphMap_apply, w]
  change (P.decompositionEquiv.symm (P.bivectorGraphMap β y)).1.2 = y
  rw [hbg, h]

/-- **Linear equivalence `P.W' ≃ₗ[K] P.bivectorGraph β`** inverse to the `P.W'`-coordinate
projection along `P.decompositionEquiv`. -/
noncomputable def bivectorGraphEquiv (β : ⋀[K]^2 P.W) : P.W' ≃ₗ[K] P.bivectorGraph β :=
  LinearEquiv.ofInjective (P.bivectorGraphMap β) (P.bivectorGraphMap_injective β)

/-- Coercion of `P.bivectorGraphEquiv β y` to `V` equals `P.bivectorGraphMap β y`. -/
@[simp, grind =]
theorem coe_bivectorGraphEquiv_apply (β : ⋀[K]^2 P.W) (y : P.W') :
    (P.bivectorGraphEquiv β y : V) = P.bivectorGraphMap β y := rfl

/-- Explicit inverse formula for `P.bivectorGraphEquiv β`. -/
@[simp, grind =]
theorem bivectorGraphEquiv_symm_apply (β : ⋀[K]^2 P.W) (v : P.bivectorGraph β) :
    (P.bivectorGraphEquiv β).symm v = (P.decompositionEquiv.symm (v : V)).1.2 := by
  obtain ⟨y, hy⟩ := v.2
  rw [show v = P.bivectorGraphEquiv β y from Subtype.ext hy.symm, LinearEquiv.symm_apply_apply]
  set w : P.W := -ExteriorAlgebra.ιInv
    (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W))
  have h := P.decompositionEquiv_symm_apply w y 0
  rw [ZeroMemClass.coe_zero, add_zero] at h
  rw [P.coe_bivectorGraphEquiv_apply,
    show P.bivectorGraphMap β y = (w : V) + (y : V) by simp [P.bivectorGraphMap_apply, w], h]

/-- `ExteriorAlgebra.bivectorExp β` belongs to the even half-spin summand `spinPlus Q P`. -/
theorem bivectorExp_mem_spinPlus [Module.Free K P.W] [Module.Finite K P.W] (β : ⋀[K]^2 P.W) :
    ExteriorAlgebra.bivectorExp β ∈ spinPlus Q P :=
  (mem_spinPlus P).mpr (ExteriorAlgebra.bivectorExp_mem_evenOdd_zero β)

/-- **Nullity submodule of `bivectorExp β`**: for any even polarization (`P.line = ⊥`) with `P.W`
finite free over a commutative ring `K`, `N_P(bivectorExp β) = Γ_P(β)`. -/
@[simp, grind =]
theorem spinorNullSpace_bivectorExp [Module.Free K P.W] [Module.Finite K P.W]
    (hline : P.line = ⊥) (β : ⋀[K]^2 P.W) :
    P.spinorNullSpace (ExteriorAlgebra.bivectorExp β) = P.bivectorGraph β := by
  ext v
  obtain ⟨w, y, rfl⟩ := decompose_of_line_eq_bot P hline v
  set u : P.W := ExteriorAlgebra.ιInv
    (contractLeft (Q := 0) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W))
  have hu : ExteriorAlgebra.ι K u =
      contractLeft (Q := 0) (P.pairingEquiv y) (β : ExteriorAlgebra K P.W) :=
    TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
      (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower (P.pairingEquiv y) β.2)
  rw [mem_spinorNullSpace_iff, spinAction_ι_add_coe, ExteriorAlgebra.contractLeft_bivectorExp,
    ← hu, ← add_mul, ← map_add]
  refine ⟨fun hmul ↦ ?_, fun ⟨y', hy'⟩ ↦ ?_⟩
  · have hmul' := congrArg (· * ExteriorAlgebra.bivectorExp (-β)) hmul
    rw [mul_assoc, ExteriorAlgebra.bivectorExp_mul_neg, mul_one, zero_mul] at hmul'
    have hw_eq : w = -u := eq_neg_of_add_eq_zero_left
      (by simpa [← map_add, ExteriorAlgebra.ι_leftInverse (w + u)] using
        congrArg ExteriorAlgebra.ιInv hmul')
    exact ⟨y, by simp [P.bivectorGraphMap_apply, hw_eq, u]⟩
  · have hsymm : (-ExteriorAlgebra.ιInv (contractLeft (Q := (0 : QuadraticForm K P.W))
        (P.pairingEquiv y') (β : ExteriorAlgebra K P.W)), y') = (w, y) := by
      have h1 := P.decompositionEquiv_symm_apply
        (-ExteriorAlgebra.ιInv (contractLeft (Q := (0 : QuadraticForm K P.W)) (P.pairingEquiv y')
          (β : ExteriorAlgebra K P.W))) y' 0
      have h2 := P.decompositionEquiv_symm_apply w y 0
      rw [ZeroMemClass.coe_zero, add_zero] at h1 h2
      rw [P.bivectorGraphMap_apply, ← NegMemClass.coe_neg] at hy'
      rw [hy'] at h1
      exact congrArg Prod.fst (h1.symm.trans h2)
    obtain ⟨hw_eq, rfl⟩ := Prod.mk.inj hsymm
    rw [← hw_eq, neg_add_cancel, map_zero, zero_mul]

/-- Every alternating linear map `F : Dual K P.W →ₗ[K] P.W` on a finite free `P.W` is represented by
interior contraction against a bivector `β : ⋀[K]^2 P.W`. -/
theorem exists_bivector_of_alternating_dual [Module.Free K P.W] [Module.Finite K P.W]
    (F : Module.Dual K P.W →ₗ[K] P.W) (hF : ∀ ξ : Module.Dual K P.W, ξ (F ξ) = 0) :
    ∃ β : ⋀[K]^2 P.W, ∀ ξ : Module.Dual K P.W,
      ExteriorAlgebra.ι K (F ξ) = contractLeft (Q := 0) ξ (β : ExteriorAlgebra K P.W) := by
  classical
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex K P.W)
  let n := Fintype.card (Module.Free.ChooseBasisIndex K P.W)
  let b : Module.Basis (Fin n) K P.W :=
    (Module.Free.chooseBasis K P.W).reindex (Fintype.equivFin _)
  have hdiag (k : Fin n) : b.coord k (F (b.coord k)) = 0 := hF (b.coord k)
  have hskew (k m : Fin n) : b.coord m (F (b.coord k)) + b.coord k (F (b.coord m)) = 0 := by
    have h1 := hF (b.coord k + b.coord m)
    simp only [map_add, LinearMap.add_apply, hdiag, zero_add, add_zero] at h1; exact h1
  let β : ⋀[K]^2 P.W := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
    b.coord j (F (b.coord i)) • _root_.exteriorPower.ιMulti K 2 ![b i, b j]
  refine ⟨β, fun ξ ↦ ?_⟩
  rw [show ξ = ∑ k : Fin n, ξ (b k) • b.coord k from b.ext fun m ↦ by simp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (ξ (b k) • ·) ?_
  have hβ_coe : (β : ExteriorAlgebra K P.W) = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      b.coord j (F (b.coord i)) • (ExteriorAlgebra.ι K (b i) * ExteriorAlgebra.ι K (b j)) := by
    simp only [β, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  rw [hβ_coe, map_sum]
  conv_lhs => rw [← b.sum_repr (F (b.coord k)), map_sum]
  have hpair (i j : Fin n) : contractLeft (Q := 0) (b.coord k)
      (ExteriorAlgebra.ι K (b i) * ExteriorAlgebra.ι K (b j)) =
      (if i = k then (1 : K) else 0) • ExteriorAlgebra.ι K (b j) -
        (if j = k then (1 : K) else 0) • ExteriorAlgebra.ι K (b i) := by
    change contractLeft (Q := 0) (b.coord k)
      (CliffordAlgebra.ι 0 (b i) * CliffordAlgebra.ι 0 (b j)) = _
    rw [contractLeft_ι_mul, contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  simp_rw [map_sum, map_smul, hpair, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (i < ·),
      (b.coord x (F (b.coord i)) * if i = k then 1 else 0) • ExteriorAlgebra.ι K (b x)) =
      ∑ m ∈ Finset.univ.filter (k < ·), b.coord m (F (b.coord k)) • ExteriorAlgebra.ι K (b m) := by
    rw [Finset.sum_eq_single k]; · simp
    · intro i _ hik; simp [hik]
    · simp
  have hs2 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (i < ·),
      (b.coord x (F (b.coord i)) * if x = k then 1 else 0) • ExteriorAlgebra.ι K (b i)) =
      ∑ m ∈ Finset.univ.filter (· < k), b.coord k (F (b.coord m)) • ExteriorAlgebra.ι K (b m) := by
    calc _ = ∑ i : Fin n,
          if i < k then b.coord k (F (b.coord i)) • ExteriorAlgebra.ι K (b i) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hik : i < k
            · rw [ite_eq_left hik, Finset.sum_eq_single k]; · simp
              · intro x _ hxk; simp [hxk]
              · intro hk; simp [hik] at hk
            · rw [ite_eq_right hik]
              exact Finset.sum_eq_zero fun x hx ↦ by
                have hxk : x ≠ k := fun h ↦ hik (h ▸ (Finset.mem_filter.mp hx).2); simp [hxk]
      _ = _ := (Finset.sum_filter _ _).symm
  rw [hs1, hs2]
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (k < ·) ∪ insert k (Finset.univ.filter (· < k)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      true_and, true_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (k < ·)) (insert k (Finset.univ.filter (· < k))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx1 hx2; omega
  conv_lhs => rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
  simp only [← Module.Basis.coord_apply, hdiag k, zero_smul, zero_add]
  have hneg : ∑ m ∈ Finset.univ.filter (· < k),
        b.coord k (F (b.coord m)) • ExteriorAlgebra.ι K (b m) =
      -∑ m ∈ Finset.univ.filter (· < k), b.coord m (F (b.coord k)) • ExteriorAlgebra.ι K (b m) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eq_neg_of_add_eq_zero_right (hskew k m), neg_smul]
  rw [hneg, sub_neg_eq_add]

/-- Projection of a submodule `L ≤ V` onto `P.W'` along `P.decompositionEquiv`. -/
noncomputable def subProjW' (L : Submodule K V) : L →ₗ[K] P.W' :=
  LinearMap.snd K P.W P.W' ∘ₗ LinearMap.fst K (P.W × P.W') P.line ∘ₗ
    P.decompositionEquiv.symm.toLinearMap ∘ₗ L.subtype

/-- Defining formula for `subProjW'`. -/
theorem subProjW'_def (L : Submodule K V) :
    P.subProjW' L =
      LinearMap.snd K P.W P.W' ∘ₗ LinearMap.fst K (P.W × P.W') P.line ∘ₗ
        P.decompositionEquiv.symm.toLinearMap ∘ₗ L.subtype := rfl

/-- Evaluating `P.subProjW' L` on `x = w + y` (`w : P.W`, `y : P.W'`) extracts `y`. -/
theorem subProjW'_apply_of_add_coe {L : Submodule K V} {x : L} {w : P.W} {y : P.W'}
    (hx : (x : V) = (w : V) + (y : V)) : P.subProjW' L x = y := by
  have hsymm := P.decompositionEquiv_symm_apply w y 0
  rw [ZeroMemClass.coe_zero, add_zero, ← hx] at hsymm
  simp [subProjW', hsymm]

/-- When `P.line = ⊥`, `ker (P.subProjW' L) = (L ⊓ P.W).comap L.subtype`. -/
theorem ker_subProjW' (hline : P.line = ⊥) (L : Submodule K V) :
    LinearMap.ker (P.subProjW' L) = (L ⊓ P.W).comap L.subtype := by
  ext x
  obtain ⟨w, y, hx_eq⟩ := decompose_of_line_eq_bot P hline (x : V)
  rw [LinearMap.mem_ker, P.subProjW'_apply_of_add_coe hx_eq, Submodule.mem_comap,
    Submodule.mem_inf, Submodule.coe_subtype, and_iff_right x.2]
  exact ⟨fun hy0 ↦ by rw [hx_eq, hy0, ZeroMemClass.coe_zero, add_zero]; exact w.2,
    fun hxW ↦ eq_zero_of_coe_W'_mem_W P (by simpa [hx_eq] using sub_mem hxW w.2)⟩

end BivectorGraphCommRing
section BigCellField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- Every `bivectorExp β` is a Cartan pure spinor over any field `K` (`P.line = ⊥`). -/
theorem isPureSpinor_bivectorExp (hline : P.line = ⊥) (β : ⋀[K]^2 P.W) :
    P.IsPureSpinor (ExteriorAlgebra.bivectorExp β) := by
  refine P.isPureSpinor_iff.mpr ⟨fun hzero ↦ (one_ne_zero (α := K)) ?_, inferInstance, ?_⟩
  · have := congrArg ExteriorAlgebra.algebraMapInv hzero
    rwa [ExteriorAlgebra.algebraMapInv_bivectorExp, map_zero] at this
  · rw [P.spinorNullSpace_bivectorExp hline β, ← (P.bivectorGraphEquiv β).finrank_eq,
      P.finrank_W'_eq_finrank_W]

/-- **Characteristic-free Cartan Big-Cell Theorem**: over *any* field `K` with `P.line = ⊥` and `V`
finite-dimensional, a spinor `ψ : ExteriorAlgebra K P.W` with constant term
`ExteriorAlgebra.algebraMapInv ψ = 1` is a Cartan pure spinor if and only if
`ψ = ExteriorAlgebra.bivectorExp β` for some bivector `β : ⋀[K]^2 P.W`. -/
theorem isPureSpinor_iff_exists_bivectorExp (hline : P.line = ⊥)
    {ψ : ExteriorAlgebra K P.W} (h0 : ExteriorAlgebra.algebraMapInv ψ = 1) :
    P.IsPureSpinor ψ ↔ ∃ β : ⋀[K]^2 P.W, ψ = ExteriorAlgebra.bivectorExp β := by
  refine ⟨fun hpure ↦ ?_, fun ⟨β, hβ⟩ ↦ hβ ▸ P.isPureSpinor_bivectorExp hline β⟩
  let projW' := P.subProjW' (P.spinorNullSpace ψ)
  have hinj : Function.Injective projW' := by
    rw [← LinearMap.ker_eq_bot, P.ker_subProjW' hline, Submodule.eq_bot_iff]
    intro x ⟨hxNull, hxW⟩
    let w : P.W := ⟨x, hxW⟩
    have hnull : ExteriorAlgebra.ι K w * ψ = 0 := by
      rw [← spinAction_ι_wedge P w ψ]
      exact (P.mem_spinorNullSpace_iff).mp hxNull
    have hproj1 : (TauCeti.exteriorPower.proj K P.W 1 (ExteriorAlgebra.ι K w * ψ) :
        ExteriorAlgebra K P.W) = ExteriorAlgebra.ι K w := by
      rw [ExteriorAlgebra.coe_proj_ι_mul, ite_eq_right Nat.one_ne_zero, Nat.sub_self,
        ExteriorAlgebra.coe_proj_zero, h0, map_one, mul_one]
    rw [hnull, map_zero, ZeroMemClass.coe_zero] at hproj1
    have hw0 : w = 0 := by
      simpa [ExteriorAlgebra.ι_leftInverse w] using congrArg ExteriorAlgebra.ιInv hproj1.symm
    exact Subtype.ext (show (x : V) = 0 from congrArg Subtype.val hw0)
  have hrank_eq : Module.finrank K (P.spinorNullSpace ψ) = Module.finrank K P.W' := by
    rw [hpure.finrank_spinorNullSpace, P.finrank_W'_eq_finrank_W]
  let eW' : P.spinorNullSpace ψ ≃ₗ[K] P.W' := LinearEquiv.ofBijective projW'
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hinj⟩
  let G : P.W' →ₗ[K] P.W :=
    -(LinearMap.fst K P.W P.W' ∘ₗ LinearMap.fst K (P.W × P.W') P.line ∘ₗ
      P.decompositionEquiv.symm.toLinearMap ∘ₗ (P.spinorNullSpace ψ).subtype ∘ₗ
        eW'.symm.toLinearMap)
  have heW'_coe (y : P.W') : (eW'.symm y : V) = -(G y : V) + (y : V) := by
    obtain ⟨w, y', hwy⟩ := decompose_of_line_eq_bot P hline (eW'.symm y : V)
    have hsymm := P.decompositionEquiv_symm_apply w y' 0
    rw [ZeroMemClass.coe_zero, add_zero, ← hwy] at hsymm
    have hy' : y' = y := (P.subProjW'_apply_of_add_coe hwy).symm.trans (eW'.apply_symm_apply y)
    have hw : G y = -w := by simp [G, hsymm]
    rw [hw, NegMemClass.coe_neg, neg_neg, hwy, hy']
  let F : Module.Dual K P.W →ₗ[K] P.W := G ∘ₗ P.pairingEquiv.symm.toLinearMap
  have hF (ξ : Module.Dual K P.W) : ξ (F ξ) = 0 := by
    let y := P.pairingEquiv.symm ξ
    have hmem : (-(G y : V) + (y : V)) ∈ P.spinorNullSpace ψ := heW'_coe y ▸ (eW'.symm y).2
    have hQ0 := (P.isTotallyIsotropic_spinorNullSpace hpure.ne_zero).apply_eq_zero hmem
    have hval : (-(G y : V) + (y : V)) = ((-G y : P.W) : V) + (y : V) + (0 : P.line) := by simp
    rw [hval, P.quadraticForm_coe_add_coe_add_coe, ZeroMemClass.coe_zero, map_zero, add_zero,
      ← P.pairingEquiv_apply, map_neg, neg_eq_zero] at hQ0
    simpa [F, y] using hQ0
  obtain ⟨β, hβ⟩ := exists_bivector_of_alternating_dual P F hF
  refine ⟨β, ExteriorAlgebra.eq_bivectorExp_of_algebraMapInv_of_contractLeft h0 fun ξ ↦ ?_⟩
  let y := P.pairingEquiv.symm ξ
  have hmem : (-(G y : V) + (y : V)) ∈ P.spinorNullSpace ψ := heW'_coe y ▸ (eW'.symm y).2
  rw [mem_spinorNullSpace_iff, show (-(G y : V) + (y : V)) = ((-G y : P.W) : V) + (y : V) by simp,
    spinAction_ι_add_coe, P.pairingEquiv.apply_symm_apply ξ, map_neg, neg_mul,
    show G y = F ξ from rfl, hβ ξ] at hmem
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hmem)

/-- Uniqueness-enhanced form of the Cartan big-cell theorem: every pure spinor `ψ` with
`algebraMapInv ψ = 1` is `bivectorExp β` for a *unique* bivector `β : ⋀[K]^2 P.W`. -/
theorem existsUnique_bivectorExp_of_isPureSpinor (hline : P.line = ⊥)
    {ψ : ExteriorAlgebra K P.W} (h0 : ExteriorAlgebra.algebraMapInv ψ = 1)
    (hpure : P.IsPureSpinor ψ) :
    ∃! β : ⋀[K]^2 P.W, ψ = ExteriorAlgebra.bivectorExp β := by
  obtain ⟨β, rfl⟩ := (P.isPureSpinor_iff_exists_bivectorExp hline h0).mp hpure
  exact ⟨β, rfl, fun β' hβ' ↦ ExteriorAlgebra.bivectorExp_inj.mp hβ'.symm⟩

end BigCellField
end TauCeti.SpinPolarizationData

