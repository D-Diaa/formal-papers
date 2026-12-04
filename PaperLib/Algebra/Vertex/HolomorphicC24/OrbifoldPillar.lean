/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Vertex.HolomorphicC24.CartanLift
public import PaperLib.Algebra.Vertex.HolomorphicC24.LeechAut
public import PaperLib.Algebra.Vertex.HolomorphicC24.LatticeVOA
public import Mathlib.LinearAlgebra.TensorProduct.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Meta.Megatheorem

/-!
# Cyclic Orbifold and $W$-Element Pillars for Holomorphic $c = 24$ VOAs

Formalizes the cyclic orbifold family `leechOrbifoldVOA` ($V_\Lambda^{[\tilde{g}]}$) and the
$W$-element reverse-orbifold theory (Frenkel--Lepowsky--Meurman 1988; Dong 1993; Dong--Lepowsky
1993; Bakalov--Kac 2004; Dong--Mason 2004; Lam--Shimakura 2019; van Ekeren--Möller--Scheithauer
2020; van Ekeren--Lam--Möller--Shimakura 2021; Chigira--Lam--Miyamoto 2022) from the
`ems_leech_cyclic_orbifold` pillar (declared in `LatticeVOA`) and the `megatheorem` pillar
`clm_wElement_intermediate_niemeier` via `@[megatheorem_corollary]` interfaces, together with
unmarked structural theorems proved under standard Lean axioms and tightness checks.

## Main definitions

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA`:
  the canonical cyclic orbifold VOA $V_\Lambda^{[\tilde{g}]}$ of the Leech lattice VOA, pinned on
  every type-$0$ triple `(τ, β, ord)` by `IsLatticeCyclicOrbifold leechLattice leechVOA τ β ord`
  and equal to `leechOrbifoldVOA 1 0` off the type-$0$ domain.

## Main results

* `PaperLib.VertexOperatorAlgebra.HolomorphicC24.clm_wElement_intermediate_niemeier`:
  atomic `megatheorem` pillar for the intermediate Niemeier lattice $P$, Cartan-compatible lifted
  isometry `LatticeIsometryLift P VP.va VP.wt τP τPHat.toEquiv`, and conformal fixed-point subVOA
  isomorphism $V^{g^{N_0}} \simeq V_P^{\tilde{\tau}_P}$.
* `@[megatheorem_corollary]` theorems:
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.isLatticeCyclicOrbifold_leechOrbifoldVOA`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_eq_one_zero_of_not_typeZero`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_one_zero`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_neg_zero_wt_one_eq_bot`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_niemeierVOA_of_deepHole`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_conj`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_sub_dual`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_pow_coprime`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_isIso_of_equiv`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_hasNonAbelianWeightOne`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.leechOrbifoldVOA_rank_eq_finrank_fixedLattice`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.exists_wElement_intermediate_niemeier_lift`,
  `PaperLib.VertexOperatorAlgebra.HolomorphicC24.exists_wElement_reverse_orbifold`.
* Unmarked theorems under standard Lean axioms in `PaperLib.VertexOperatorAlgebra.HolomorphicC24`:
  `finrank_fixedLattice_eq_of_conj`, `wElementShift_properties_of_schellekens`,
  `wElementShiftDen_dvd_dualCoxeterNat_of_schellekens`,
  `exists_leechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one`,
  `IsLatticeCyclicOrbifold.isLeechAutPowEqOne`.

## References

* I. B. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*,
  Pure Appl. Math., vol. 134, Academic Press, Boston, 1988.
* C. Dong, *Vertex algebras associated with even lattices*,
  J. Algebra 161 (1993), 245–265, doi:10.1006/jabr.1993.1217.
* C. Dong and J. Lepowsky, *Generalized Vertex Algebras and Relative Vertex Operators*,
  Progr. Math., vol. 112, Birkhäuser, Boston, 1993.
* B. Bakalov and V. G. Kac, *Twisted modules over lattice vertex algebras*,
  in Lie Theory and Its Applications in Physics V, World Sci. Publ., 2004, pp. 3–26.
* C. Dong and G. Mason, *Holomorphic vertex operator algebras of small central charge*,
  Pacific J. Math. 213 (2004), 253–266, doi:10.2140/pjm.2004.213.253.
* C. H. Lam and H. Shimakura, *Reverse orbifold construction and uniqueness of holomorphic vertex
  operator algebras*, Trans. Amer. Math. Soc. 372 (2019), no. 10, 7001–7024,
  doi:10.1090/tran/7887.
* J. van Ekeren, S. Möller, and N. R. Scheithauer, *Construction and classification of
  holomorphic vertex operator algebras*, J. Reine Angew. Math. 759 (2020), 61–99,
  doi:10.1515/crelle-2017-0046.
* J. van Ekeren, C. H. Lam, S. Möller, and H. Shimakura, *Schellekens' list and the very strange
  formula*, Adv. Math. 380 (2021), 107567, doi:10.1016/j.aim.2021.107567.
* N. Chigira, C. H. Lam, and M. Miyamoto, *Orbifold construction and Lorentzian construction of
  Leech lattice vertex operator algebra*, J. Algebra 593 (2022), 26–71,
  doi:10.1016/j.jalgebra.2021.11.006.
-/

public section

noncomputable section

namespace PaperLib.VertexOperatorAlgebra.HolomorphicC24

open TauCeti TauCeti.FormalVertexAxioms TauCeti.IntegralLattice TensorProduct
open PaperLib.LinearAlgebra.IntegralLattice
  (FrameShape IsLeechDeepHole fixedLattice fixedLattice_def vectorNeighbor)
open PaperLib.LinearAlgebra.IntegralLattice.Rank24Classification
open PaperLib.Algebra.Vertex
open scoped VertexOperator

/-! ### 1. Structural theorems under standard Lean axioms -/

/-- Under standard Lean axioms, conjugating an integral-lattice self-isometry `τ` by `σ`
preserves the `ℤ`-rank of the fixed-point sublattice. -/
theorem finrank_fixedLattice_eq_of_conj {W : Type*} [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice W) (τ σ : Isometry L L) :
    Module.finrank ℤ (fixedLattice L (σ * τ * σ⁻¹)) =
      Module.finrank ℤ (fixedLattice L τ) := by
  have hfwd : ∀ x : PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L τ,
      (σ * τ * σ⁻¹) (σ (x.1 : W)) = σ (x.1 : W) := fun x ↦ by
    rw [Isometry.mul_apply, Isometry.mul_apply, Isometry.inv_apply, σ.symm_apply_apply]
    have hx : τ (x.1 : W) = x.1 :=
      (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff L τ x.1).mp x.2
    rw [hx]
  have hbwd :
      ∀ y : PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L (σ * τ * σ⁻¹),
      τ (σ⁻¹ (y.1 : W)) = σ⁻¹ (y.1 : W) := fun y ↦ by
    have hy : (σ * τ * σ⁻¹) (y.1 : W) = y.1 :=
      (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff L _ y.1).mp y.2
    rw [Isometry.mul_apply, Isometry.mul_apply] at hy
    have h2 := congrArg σ.symm hy
    rw [σ.symm_apply_apply, Isometry.inv_apply] at h2
    exact h2
  let eSub : PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L τ ≃ₗ[ℤ]
      PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L (σ * τ * σ⁻¹) :=
    { toFun := fun x ↦ ⟨⟨σ x.1.1, (σ.apply_mem_carrier_iff x.1.1).mpr x.1.2⟩,
        (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff L _ _).mpr (hfwd x)⟩
      invFun := fun y ↦ ⟨⟨σ⁻¹ y.1.1, (σ⁻¹.apply_mem_carrier_iff y.1.1).mpr y.1.2⟩,
        (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff L _ _).mpr (hbwd y)⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (by
        change σ⁻¹ (σ (x.1 : W)) = x.1
        rw [Isometry.inv_apply, σ.symm_apply_apply]))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by
        change σ (σ⁻¹ (y.1 : W)) = y.1
        rw [Isometry.inv_apply, σ.apply_symm_apply]))
      map_add' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext (map_add σ x₁.1.1 x₂.1.1))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (map_zsmul σ c x.1.1)) }
  let e := ((L.restrictCarrierEquiv
      (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L τ)).symm.trans eSub).trans
    (L.restrictCarrierEquiv
      (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule L (σ * τ * σ⁻¹)))
  rw [fixedLattice_def L, fixedLattice_def L]
  exact (LinearEquiv.finrank_eq e).symm

/-- Under standard Lean axioms, for any nonempty Schellekens list `factors`, the canonical
W-element shift parameters `(N₀, K₀) = (wElementShiftDen d, wElementShiftNum d)` satisfy
`0 < N₀ < K₀`, `Nat.Coprime K₀ N₀`, and `(K₀ - N₀) * (d - 24) = 24 * N₀`. -/
theorem wElementShift_properties_of_schellekens {factors : List (DynkinType × ℕ)}
    (hne : factors ≠ []) (hsch : IsSchellekensLevelList factors) :
    let d := totalDimNat (factors.map Prod.fst)
    let N₀ := wElementShiftDen d
    let K₀ := wElementShiftNum d
    0 < N₀ ∧ N₀ < K₀ ∧ Nat.Coprime K₀ N₀ ∧ (K₀ - N₀) * (d - 24) = 24 * N₀ := by
  have hd : 24 < totalDimNat (factors.map Prod.fst) := hsch.twentyFour_lt_totalDimNat hne
  exact ⟨wElementShiftDen_pos hd, wElementShiftDen_lt_wElementShiftNum _,
    coprime_wElementShiftNum_wElementShiftDen hd, wElementShiftDiff_mul_sub_twentyFour _⟩

/-- Under standard Lean axioms, for any nonempty Schellekens list `factors`, `wElementShiftDen d`
divides `dualCoxeterNat p.1` for every `p ∈ factors`. -/
theorem wElementShiftDen_dvd_dualCoxeterNat_of_schellekens {factors : List (DynkinType × ℕ)}
    (hne : factors ≠ []) (hsch : IsSchellekensLevelList factors) {p : DynkinType × ℕ}
    (hp : p ∈ factors) :
    wElementShiftDen (totalDimNat (factors.map Prod.fst)) ∣ dualCoxeterNat p.1 := by
  set d := totalDimNat (factors.map Prod.fst)
  have hd : 24 < d := hsch.twentyFour_lt_totalDimNat hne
  have hg : 0 < Nat.gcd 24 (d - 24) :=
    Nat.gcd_pos_of_pos_right 24 (Nat.sub_pos_of_lt hd)
  have hcop : Nat.Coprime (24 / Nat.gcd 24 (d - 24)) ((d - 24) / Nat.gcd 24 (d - 24)) :=
    Nat.coprime_div_gcd_div_gcd hg
  have heq : 24 * dualCoxeterNat p.1 = p.2 * (d - 24) :=
    ((isSchellekensLevelList_iff _).mp hsch p hp).2.2
  have hmul : (24 / Nat.gcd 24 (d - 24)) * dualCoxeterNat p.1 =
      p.2 * wElementShiftDen d := by
    refine Nat.eq_of_mul_eq_mul_left hg ?_
    calc
      Nat.gcd 24 (d - 24) * ((24 / Nat.gcd 24 (d - 24)) * dualCoxeterNat p.1)
          = (Nat.gcd 24 (d - 24) * (24 / Nat.gcd 24 (d - 24))) * dualCoxeterNat p.1 := by ring
      _ = 24 * dualCoxeterNat p.1 := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left 24 (d - 24))]
      _ = p.2 * (d - 24) := heq
      _ = p.2 * (Nat.gcd 24 (d - 24) * wElementShiftDen d) := by
          rw [gcd_mul_wElementShiftDen]
      _ = Nat.gcd 24 (d - 24) * (p.2 * wElementShiftDen d) := by ring
  have hdvd : wElementShiftDen d ∣ (24 / Nat.gcd 24 (d - 24)) * dualCoxeterNat p.1 :=
    ⟨p.2, by rw [hmul, mul_comm]⟩
  exact (hcop.symm).dvd_of_dvd_mul_left hdvd

private lemma twistedWeight_ofList_pair (k : ℕ) (hk : 1 < k) (a b : ℤ)
    (h : (a : ℚ) * ((1 : ℚ) ^ 2 - 1) / 1 + (b : ℚ) * (((k : ℚ) ^ 2 - 1) / (k : ℚ)) = 24) :
    (FrameShape.ofList [(1, a), (k, b)] (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega)).twistedWeight = 1 := by
  let s := FrameShape.ofList [(1, a), (k, b)] (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega)
  rw [FrameShape.twistedWeight_def]
  have hne : (1 : ℕ) ≠ k := by omega
  have hsum : ∑ i ∈ s.exp.support, (s.exp i : ℚ) * (((i : ℚ) ^ 2 - 1) / (i : ℚ)) =
      ∑ i ∈ ({1, k} : Finset ℕ), (s.exp i : ℚ) * (((i : ℚ) ^ 2 - 1) / (i : ℚ)) := by
    refine Finset.sum_subset ?_ fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi]; simp
    intro i hi
    simp only [s, FrameShape.ofList_exp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (by simp [Ne.symm hnot.1, Ne.symm hnot.2])
  rw [hsum, Finset.sum_pair hne]
  have h1 : s.exp 1 = a := by simp [s, hne.symm]
  have hk' : s.exp k = b := by simp [s, hne]
  rw [h1, hk']
  linarith

private lemma twistedWeight_ofList_neg2A :
    (FrameShape.ofList [(1, -8), (2, 16)] (by decide)).twistedWeight = 1 :=
  twistedWeight_ofList_pair 2 (by decide) (-8) 16 (by norm_num)

private lemma twistedWeight_ofList_3C :
    (FrameShape.ofList [(1, -3), (3, 9)] (by decide)).twistedWeight = 1 :=
  twistedWeight_ofList_pair 3 (by decide) (-3) 9 (by norm_num)

private lemma twistedWeight_ofList_5C :
    (FrameShape.ofList [(1, -1), (5, 5)] (by decide)).twistedWeight = 1 :=
  twistedWeight_ofList_pair 5 (by decide) (-1) 5 (by norm_num)

private lemma exists_wElement_shift_lift_of_mem_carrier
    {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ} {N₀ ℓ ord : ℕ}
    (hord : IsLeechTypeZeroAutOrder τ β ord) (hord_eq : ord = N₀ * orderOf τ)
    (hN0 : 0 < N₀) (hℓ : 0 < ℓ) (hmem : (ℓ * N₀ : ℤ) • β ∈ leechLattice.carrier) :
    ∃ β0 : TensorProduct ℤ ℚ
        (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ),
      leechLattice.restrictMap
          (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) β0 = β ∧
      (N₀ * orderOf τ : ℤ) • β0 ∈ (fixedLattice leechLattice τ).dualCarrier ∧
      (ℓ * N₀ : ℤ) • β0 ∈ (fixedLattice leechLattice τ).carrier := by
  let x : PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ :=
    ⟨⟨(ℓ * N₀ : ℤ) • β, hmem⟩,
      (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff leechLattice τ _).mpr
        (by rw [map_zsmul, hord.fix])⟩
  have hln_pos : (0 : ℤ) < (ℓ * N₀ : ℤ) := by positivity
  have hln_q : ((ℓ * N₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hln_pos.ne'
  let β0 : TensorProduct ℤ ℚ
      (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) :=
    ((ℓ * N₀ : ℤ) : ℚ)⁻¹ • (1 ⊗ₜ[ℤ] x)
  have hmul_β0 : (ℓ * N₀ : ℤ) • β0 = 1 ⊗ₜ[ℤ] x := by
    dsimp only [β0]
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hln_q, one_smul]
  have hrest : leechLattice.restrictMap
      (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) β0 = β := by
    dsimp only [β0]
    rw [map_smul, leechLattice.restrictMap_tmul, one_smul]
    change ((ℓ * N₀ : ℤ) : ℚ)⁻¹ • ((ℓ * N₀ : ℤ) • β) = β
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hln_q, one_smul]
  refine ⟨β0, hrest, ?_, ?_⟩
  · intro u hu
    rw [fixedLattice_def leechLattice] at hu
    obtain ⟨y, hy⟩ := (leechLattice.mem_restrict_carrier_iff _ u).mp hu
    have hpow :=
      ((isLeechAutPowEqOne_iff _ _ _).mp
        ((isLeechAutOrder_iff _ _ _).mp hord.autOrder).2.1).2 (y.1 : Fin 24 → ℚ) y.1.2
    obtain ⟨z, hz⟩ := hpow
    rw [hord_eq] at hz
    have hyfix : τ (y.1 : Fin 24 → ℚ) = y.1 :=
      (PaperLib.LinearAlgebra.IntegralLattice.mem_fixedSubmodule_iff leechLattice τ y.1).mp y.2
    have hypow : ∀ k : ℕ, (τ ^ k) (y.1 : Fin 24 → ℚ) = y.1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Isometry.mul_apply, ih, hyfix]
    obtain ⟨z', hz'⟩ := isEven_leechLattice.exists_norm_eq_two_mul y.1
    have hnorm_y :
        leechLattice.form (y.1 : Fin 24 → ℚ) (y.1 : Fin 24 → ℚ) = ((2 * z' : ℤ) : ℚ) := by
      simpa [norm_apply] using hz'
    have hform_u :
        (fixedLattice leechLattice τ).form ((N₀ * orderOf τ : ℤ) • β0) u =
          ((z - if Even (orderOf τ) then (N₀ : ℤ) * z' else 0 : ℤ) : ℚ) := by
      rw [← hy, fixedLattice_def leechLattice, ← leechLattice.form_restrictMap, map_zsmul,
        leechLattice.restrictMap_tmul, one_smul, hrest, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      have hdiv : N₀ * orderOf τ / orderOf τ = N₀ :=
        Nat.mul_div_cancel _ (orderOf_pos τ)
      rw [hypow (orderOf τ / 2), hnorm_y, hdiv] at hz
      have hterm :
          (if Even (orderOf τ) then
              ((N₀ : ℚ) / 2) * ((2 * z' : ℤ) : ℚ)
            else 0) =
            ((if Even (orderOf τ) then (N₀ : ℤ) * z' else 0 : ℤ) : ℚ) := by
        split_ifs <;> push_cast <;> ring
      rw [hterm] at hz
      push_cast at hz ⊢
      linarith
    exact ⟨z - if Even (orderOf τ) then (N₀ : ℤ) * z' else 0, by rw [hform_u]; simp⟩
  · rw [hmul_β0, fixedLattice_def leechLattice]
    exact (leechLattice.mem_restrict_carrier_iff _ _).mpr ⟨x, rfl⟩

/-- Under standard Lean axioms, whenever `τ β = β`, `MatchesLeechIsometry s τ`, `0 < ℓ`,
`s.twistedWeight = 1 - 1 / ℓ`, and `leechLattice.form β β = 2 / ℓ`, the lifted automorphism
$\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ has a finite type-`0` order `ord`. -/
theorem exists_leechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one
    {τ : Isometry leechLattice leechLattice} {s : FrameShape} {β : Fin 24 → ℚ} {ℓ : ℕ}
    (hfix : τ β = β) (hm : MatchesLeechIsometry s τ) (hℓ : 0 < ℓ)
    (hw : s.twistedWeight = 1 - 1 / (ℓ : ℚ)) (hβ : leechLattice.form β β = 2 / (ℓ : ℚ)) :
    ∃ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord := by
  have hd_pos : 0 < orderOf τ := orderOf_pos τ
  let b := Module.finBasis ℤ leechLattice.carrier
  let D : ℕ := ∏ i, (leechLattice.form β (b i : Fin 24 → ℚ)).den
  have _hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (leechLattice.form β (b i : Fin 24 → ℚ)).den_pos
  have hD_int : ∀ α ∈ leechLattice.carrier, ∃ z : ℤ,
      (z : ℚ) = (D : ℚ) * leechLattice.form β α := by
    intro α hα
    let x : leechLattice.carrier := ⟨α, hα⟩
    have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    have hα_eq : α = ∑ i, (b.repr x i) • (b i : Fin 24 → ℚ) := by
      have hx' := congrArg (fun y : leechLattice.carrier ↦ (y : Fin 24 → ℚ)) hx
      rw [Submodule.coe_sum] at hx'
      exact hx'
    have hD_term : ∀ i, ∃ z : ℤ,
        (z : ℚ) = (D : ℚ) * leechLattice.form β (b i : Fin 24 → ℚ) := by
      intro i
      set q := leechLattice.form β (b i : Fin 24 → ℚ)
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
        (fun j ↦ (leechLattice.form β (b j : Fin 24 → ℚ)).den) (Finset.mem_univ i)
      change D = q.den * k at hk
      refine ⟨(k : ℤ) * q.num, ?_⟩
      have hq : (q.num : ℚ) = (q.den : ℚ) * q := by
        have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        calc (q.num : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by field_simp [hden]
          _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
      rw [hk]
      push_cast
      rw [mul_assoc, hq]
      ring
    choose z hz using hD_term
    refine ⟨∑ i, b.repr x i * z i, ?_⟩
    rw [hα_eq, map_sum]
    simp only [map_zsmul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz i]
    ring
  let M : ℕ := 2 * D * orderOf τ
  have hM_pos : 0 < M := by positivity
  have hM_pow : IsLeechAutPowEqOne τ β M := by
    rw [isLeechAutPowEqOne_iff]
    refine ⟨⟨2 * D, by simp [M]; ring⟩, fun α hα ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hD_int α hα
    have h_even_int : ∃ z₂ : ℤ,
        (z₂ : ℚ) = (D : ℚ) * leechLattice.form α ((τ ^ (orderOf τ / 2)) α) := by
      have hmem2 : (τ ^ (orderOf τ / 2)) α ∈ leechLattice.carrier :=
        ((τ ^ (orderOf τ / 2)).apply_mem_carrier_iff α).mpr hα
      let y : leechLattice.carrier := ⟨α, hα⟩
      let w : leechLattice.carrier := ⟨(τ ^ (orderOf τ / 2)) α, hmem2⟩
      obtain ⟨n₁, hn₁⟩ := isEven_leechLattice.exists_norm_eq_two_mul (y + w)
      obtain ⟨n₂, hn₂⟩ := isEven_leechLattice.exists_norm_eq_two_mul y
      obtain ⟨n₃, hn₃⟩ := isEven_leechLattice.exists_norm_eq_two_mul w
      have hform_int : leechLattice.form α ((τ ^ (orderOf τ / 2)) α) =
          ((n₁ - n₂ - n₃ : ℤ) : ℚ) := by
        have hsum : leechLattice.form (α + (τ ^ (orderOf τ / 2)) α)
            (α + (τ ^ (orderOf τ / 2)) α) =
            leechLattice.form α α + 2 * leechLattice.form α ((τ ^ (orderOf τ / 2)) α) +
              leechLattice.form ((τ ^ (orderOf τ / 2)) α) ((τ ^ (orderOf τ / 2)) α) := by
          simp only [map_add, LinearMap.add_apply]
          rw [leechLattice.isSymm.eq ((τ ^ (orderOf τ / 2)) α) α]
          ring
        have hq₁ : leechLattice.form (α + (τ ^ (orderOf τ / 2)) α)
            (α + (τ ^ (orderOf τ / 2)) α) = ((2 * n₁ : ℤ) : ℚ) := by
          simpa [norm_apply, y, w] using hn₁
        have hq₂ : leechLattice.form α α = ((2 * n₂ : ℤ) : ℚ) := by
          simpa [norm_apply, y] using hn₂
        have hq₃ : leechLattice.form ((τ ^ (orderOf τ / 2)) α)
            ((τ ^ (orderOf τ / 2)) α) = ((2 * n₃ : ℤ) : ℚ) := by
          simpa [norm_apply, w] using hn₃
        rw [hq₁, hq₂, hq₃] at hsum
        push_cast at hsum ⊢
        linarith
      refine ⟨(D : ℤ) * (n₁ - n₂ - n₃), ?_⟩
      rw [hform_int]
      push_cast
      ring
    obtain ⟨z₂, hz₂⟩ := h_even_int
    have hM_rat : (M : ℚ) = 2 * (orderOf τ : ℚ) * (D : ℚ) := by
      simp [M]; ring
    have hdiv_rat : ((M / orderOf τ : ℕ) : ℚ) / 2 = (D : ℚ) := by
      have hdiv : M / orderOf τ = 2 * D := by
        simpa [M] using Nat.mul_div_cancel (2 * D) hd_pos
      rw [hdiv]
      push_cast
      ring
    by_cases he : Even (orderOf τ)
    · refine ⟨2 * (orderOf τ : ℤ) * z₁ + z₂, ?_⟩
      simp only [he, ↓reduceIte, hdiv_rat]
      push_cast
      rw [hz₁, hz₂, hM_rat]
      ring
    · refine ⟨2 * (orderOf τ : ℤ) * z₁, ?_⟩
      simp only [he, ↓reduceIte, add_zero]
      push_cast
      rw [hz₁, hM_rat]
      ring
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ IsLeechAutPowEqOne τ β m := ⟨M, hM_pos, hM_pow⟩
  let ord := Nat.find hex
  have hord_spec : 0 < ord ∧ IsLeechAutPowEqOne τ β ord := Nat.find_spec hex
  have hord_pow := (isLeechAutPowEqOne_iff _ _ _).mp hord_spec.2
  have hord_dvd : ∀ m : ℕ, 0 < m → IsLeechAutPowEqOne τ β m → ord ∣ m := by
    intro m _hm_pos hm_pow
    have hm_pow' := (isLeechAutPowEqOne_iff _ _ _).mp hm_pow
    by_contra hndvd
    set r := m % ord
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hr_lt : r < ord := Nat.mod_lt m hord_spec.1
    have hr_pow : IsLeechAutPowEqOne τ β r := by
      rw [isLeechAutPowEqOne_iff]
      have hdvd_d : orderOf τ ∣ r := by
        rw [show r = m - ord * (m / ord) from Nat.mod_def m ord]
        exact Nat.dvd_sub hm_pow'.1 (dvd_mul_of_dvd_left hord_pow.1 _)
      refine ⟨hdvd_d, fun α hα ↦ ?_⟩
      obtain ⟨zm, hzm⟩ := hm_pow'.2 α hα
      obtain ⟨zo, hzo⟩ := hord_pow.2 α hα
      refine ⟨zm - ((m / ord : ℕ) : ℤ) * zo, ?_⟩
      have hmod_nat : m = ord * (m / ord) + r := (Nat.div_add_mod m ord).symm
      have hmod_q : (r : ℚ) = (m : ℚ) - ((m / ord : ℕ) : ℚ) * (ord : ℚ) := by
        have := congrArg (Nat.cast (R := ℚ)) hmod_nat
        push_cast at this ⊢
        linarith
      have hdiv_q :
          ((r / orderOf τ : ℕ) : ℚ) =
            ((m / orderOf τ : ℕ) : ℚ) - ((m / ord : ℕ) : ℚ) * ((ord / orderOf τ : ℕ) : ℚ) := by
        have h1 : r / orderOf τ + (m / ord) * (ord / orderOf τ) = m / orderOf τ := by
          refine Nat.eq_of_mul_eq_mul_left hd_pos ?_
          calc
            orderOf τ * (r / orderOf τ + (m / ord) * (ord / orderOf τ))
                = orderOf τ * (r / orderOf τ) +
                    (m / ord) * (orderOf τ * (ord / orderOf τ)) := by ring
            _ = r + (m / ord) * ord := by
                rw [Nat.mul_div_cancel' hdvd_d, Nat.mul_div_cancel' hord_pow.1]
            _ = m := by rw [add_comm, mul_comm (m / ord) ord, ← hmod_nat]
            _ = orderOf τ * (m / orderOf τ) := (Nat.mul_div_cancel' hm_pow'.1).symm
        have := congrArg (Nat.cast (R := ℚ)) h1
        push_cast at this ⊢
        linarith
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hzm, hzo, hmod_q]
      by_cases he : Even (orderOf τ)
      · simp only [he, ↓reduceIte]
        rw [hdiv_q]
        ring
      · simp only [he, ↓reduceIte, add_zero]
        ring
    exact Nat.find_min hex hr_lt ⟨hr_pos, hr_pow⟩
  exact ⟨ord, isLeechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one hfix
    ((isLeechAutOrder_iff _ _ _).mpr ⟨hord_spec.1, hord_spec.2, hord_dvd⟩) hm hℓ hw hβ⟩

/-- Under standard Lean axioms, any cyclic orbifold of a lattice VOA `V₀` satisfying
`IsLatticeCyclicOrbifold leechLattice V₀ τ β ord W` forces the Leech power-vanishing condition
`IsLeechAutPowEqOne τ β ord`. -/
theorem IsLatticeCyclicOrbifold.isLeechAutPowEqOne {V₀ W : HolomorphicC24VOA}
    {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ} {ord : ℕ}
    (h : IsLatticeCyclicOrbifold leechLattice V₀ τ β ord W) :
    IsLeechAutPowEqOne τ β ord := by
  have hdvd : orderOf τ ∣ ord := h.orderOf_dvd isPosDef_leechLattice
  obtain ⟨g, lift, _, _, hg, _, _, _, hpow, -⟩ := (isLatticeCyclicOrbifold_iff ..).mp h
  rw [isLeechAutPowEqOne_iff]
  refine ⟨hdvd, fun α hα ↦ ?_⟩
  obtain ⟨x, hx0, hxw⟩ := lift.weightSpace_ne_bot_of_mem α hα
  have hx : x ∈ latticeWeightSpace V₀.va leechLattice lift.toLinearMap α := hxw
  set θ : ℚ := (orderOf τ : ℚ) * leechLattice.form β α +
    if Even (orderOf τ) then leechLattice.form α ((τ ^ (orderOf τ / 2)) α) / 2 else 0
  set ζc : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  have hiter : ∀ k : ℕ, ((g ^ orderOf τ) ^ k).toEquiv x = ζc ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', HolomorphicC24VOA.Iso.mul_apply, ih, map_smul, hpow α hα x hx, pow_succ',
        smul_smul]
      change (ζc ^ k * ζc) • x = (ζc * ζc ^ k) • x
      rw [mul_comm]
  set q : ℕ := ord / orderOf τ
  have hmul_q : orderOf τ * q = ord := Nat.mul_div_cancel' hdvd
  have h1 : x = ζc ^ q • x := by
    have hq := hiter q
    rw [← pow_mul, hmul_q, ← hg, pow_orderOf_eq_one, HolomorphicC24VOA.Iso.one_apply] at hq
    exact hq
  have hζq : ζc ^ q = 1 :=
    smul_left_injective ℂ hx0 (h1.symm.trans (one_smul ℂ x).symm)
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (((q : ℚ) * θ : ℚ) : ℂ)) = 1 := by
    rw [Rat.cast_mul, Rat.cast_natCast, ← mul_assoc, mul_comm (2 * Real.pi * Complex.I) (q : ℂ),
      mul_assoc, Complex.exp_nat_mul]
    exact hζq
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hqθ : (z : ℚ) = (q : ℚ) * θ := by
    have hcast : (((q : ℚ) * θ : ℚ) : ℂ) = (z : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc (2 * Real.pi * Complex.I : ℂ) * (((q : ℚ) * θ : ℚ) : ℂ)
          = (z : ℂ) * (2 * Real.pi * Complex.I) := hz
        _ = (2 * Real.pi * Complex.I) * (z : ℂ) := mul_comm _ _
    exact Rat.cast_injective (α := ℂ) (by simpa using hcast.symm)
  refine ⟨z, ?_⟩
  rw [hqθ]
  have hmul_rat : (q : ℚ) * (orderOf τ : ℚ) = (ord : ℚ) := by
    have := congrArg (Nat.cast (R := ℚ)) hmul_q
    push_cast at this
    linarith
  dsimp only [θ]
  split_ifs with he
  · rw [mul_add, ← mul_assoc, hmul_rat]
    ring
  · rw [add_zero, add_zero, ← mul_assoc, hmul_rat]

/-! ### 2. Cyclic orbifolds of $V_\Lambda$ and $W$-element reverse orbifolds -/

/-- The canonical **cyclic orbifold vertex operator algebra** $V_\Lambda^{[\tilde{g}]}$ associated
with a type-$0$ automorphism $\tilde{g} = \hat{\tau}\exp(2\pi i \beta(0))$ on $V_\Lambda$
(van Ekeren--Möller--Scheithauer 2020). -/
@[megatheorem_corollary]
def leechOrbifoldVOA :
    Isometry leechLattice leechLattice → (Fin 24 → ℚ) → HolomorphicC24VOA :=
  Classical.choose ems_leech_cyclic_orbifold

@[megatheorem_corollary]
private theorem leechOrbifoldVOA_spec :
    ((leechOrbifoldVOA 1 0).IsLeechVOA ∧
      ∀ (τ : Isometry leechLattice leechLattice) (β : Fin 24 → ℚ),
        (∀ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord →
          IsLatticeCyclicOrbifold leechLattice (leechOrbifoldVOA 1 0) τ β ord
            (leechOrbifoldVOA τ β)) ∧
        ((¬ ∃ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord) →
          leechOrbifoldVOA τ β = leechOrbifoldVOA 1 0)) ∧
      (leechOrbifoldVOA (Isometry.neg leechLattice) 0).wt 1 = ⊥ ∧
      (∀ (β : Fin 24 → ℚ) (hw : leechLattice.form β β = 2) (r : RootfulNiemeierType),
        IsLeechDeepHole β →
        Nonempty (Isometry (vectorNeighbor leechLattice β ⟨2, by exact_mod_cast hw.symm⟩)
          r.lattice) →
        HolomorphicC24VOA.IsNiemeierVOA r (leechOrbifoldVOA 1 β)) ∧
      (∀ (τ₁ τ₂ σ : Isometry leechLattice leechLattice) (β₁ β₂ : Fin 24 → ℚ)
        (ord k : ℕ) (vbar : (fixedLattice leechLattice τ₂).dualCarrier),
        IsLeechTypeZeroAutOrder τ₁ β₁ ord → Nat.Coprime k ord →
        τ₂ = σ * (τ₁ ^ k) * σ⁻¹ →
        β₂ = σ ((k : ℚ) • β₁) - leechLattice.restrictMap
          (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ₂) vbar.1 →
        IsLeechTypeZeroAutOrder τ₂ β₂ ord ∧
          (leechOrbifoldVOA τ₂ β₂).IsIso (leechOrbifoldVOA τ₁ β₁)) ∧
      (∀ {τ : Isometry leechLattice leechLattice} {s : FrameShape} {β : Fin 24 → ℚ} {ℓ : ℕ},
        τ β = β → MatchesLeechIsometry s τ → 0 < ℓ →
        s.twistedWeight = 1 - 1 / (ℓ : ℚ) → leechLattice.form β β = 2 / (ℓ : ℚ) →
        (leechOrbifoldVOA τ β).HasNonAbelianWeightOne ∧
        (∀ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord →
          (∀ m : ℕ, 0 < m → m < ord →
            ¬ (∃ vbar : (fixedLattice leechLattice τ).dualCarrier,
              leechLattice.restrictMap
                (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) vbar.1 =
                (m : ℚ) • β)) →
          ∃ factors : List (DynkinType × ℕ),
            HasWeightOneDecomposition (leechOrbifoldVOA τ β).va
              (leechOrbifoldVOA τ β).wt factors ∧
            totalRankNat (factors.map Prod.fst) =
              Module.finrank ℤ (fixedLattice leechLattice τ))) ∧
      (∀ {V : HolomorphicC24VOA}, V.HasNonAbelianWeightOne →
        ∀ {factors : List (DynkinType × ℕ)},
          HasWeightOneDecomposition V.va V.wt factors → factors ≠ [] →
          IsSchellekensLevelList factors →
          ∃ (τ : Isometry leechLattice leechLattice) (β : Fin 24 → ℚ) (ℓ ord : ℕ),
            V.IsIso (leechOrbifoldVOA τ β) ∧ IsWElementLeechRealization factors τ β ℓ ord) :=
  Classical.choose_spec ems_leech_cyclic_orbifold

/-- **Intermediate Niemeier lattice and reverse orbifold of a $W$-element**
(N. Chigira, C. H. Lam, and M. Miyamoto 2022, *J. Algebra* 593, 26–71, Theorem 4.5 and Corollary
4.9):
for any strongly regular holomorphic $c = 24$ VOA `V` with non-abelian weight-one Lie algebra and
Schellekens decomposition `factors` of $W$-element parameter `N₀` and base order
`ord₀ = listLcmNat (factors.map fun p ↦ lacingNat p.1 * dualCoxeterNat p.1 / N₀)`, there exist a
rank-$24$ even unimodular lattice `P`, an order-`ord₀` isometry `τP`, a $W$-element `g` of order
`N₀ * ord₀`, a lattice VOA `VP` (`IsLatticeVOA P VP`), an automorphism `τPHat` of order `ord₀`,
and a `LatticeIsometryLift P VP.va VP.wt τP τPHat.toEquiv` pinning `τPHat` to lift `τP` on a
maximal abelian Cartan subalgebra $\iota(\mathbb{Q}^{24}) \subset (V_P)_{(1)}$ with exact integral
lattice spectrum `P`, such that $V^{g^{N_0}} \simeq V_P^{\tilde{\tau}_P}$ conformally and
$N_0 = 1 \implies V_P \simeq V_\Lambda$. (In general $\tilde{\tau}_P = \hat{\tau}_P \exp(2\pi i
\beta_P(0))$ is a lifted automorphism of $\tau_P$ that may carry a nonzero Cartan shift $\beta_P$,
as needed whenever a standard lift has doubled order or non-matching orbifold.) -/
megatheorem clm_wElement_intermediate_niemeier {V : HolomorphicC24VOA}
    (hV : V.HasNonAbelianWeightOne) {factors : List (DynkinType × ℕ)}
    (hdec : HasWeightOneDecomposition V.va V.wt factors)
    (hne : factors ≠ []) (hsch : IsSchellekensLevelList factors) :
    let N₀ := wElementShiftDen (totalDimNat (factors.map Prod.fst))
    let ord₀ := listLcmNat (factors.map fun p ↦ lacingNat p.1 * dualCoxeterNat p.1 / N₀)
    ∃ (P : IntegralLattice (Fin 24 → ℚ)) (_hP : IsNiemeierLattice P) (τP : Isometry P P)
      (g : HolomorphicC24VOA.Iso V V) (VP : HolomorphicC24VOA)
      (τPHat : HolomorphicC24VOA.Iso VP VP)
      (_lift : LatticeIsometryLift P VP.va VP.wt τP τPHat.toEquiv),
      HolomorphicC24VOA.IsLatticeVOA P VP ∧
      orderOf g = N₀ * ord₀ ∧
      orderOf τP = ord₀ ∧
      orderOf τPHat = ord₀ ∧
      Module.finrank ℤ (fixedLattice P τP) = totalRankNat (factors.map Prod.fst) ∧
      (∃ eqv : FormalVertexEquiv (fixedVOA V.va (g ^ N₀).toEquiv)
        (fixedVOA VP.va τPHat.toEquiv),
        eqv (fixedOmega V (g ^ N₀)) = fixedOmega VP τPHat) ∧
      (N₀ = 1 → VP.IsLeechVOA)

/-! ### 3. `@[megatheorem_corollary]` interfaces -/

/-- The trivial cyclic orbifold `leechOrbifoldVOA 1 0` is isomorphic to `leechVOA`. -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_one_zero : (leechOrbifoldVOA 1 0).IsIso leechVOA :=
  isIso_leechVOA_of_not_hasNonAbelianWeightOne leechOrbifoldVOA_spec.1.1.1
    leechOrbifoldVOA_spec.1.1.2

/-- For every type-$0$ triple `(τ, β, ord)`, `leechOrbifoldVOA τ β` satisfies the structural
cyclic-orbifold specification `IsLatticeCyclicOrbifold leechLattice leechVOA τ β ord`
(van Ekeren--Möller--Scheithauer 2020, Theorem 5.15). -/
@[megatheorem_corollary]
theorem isLatticeCyclicOrbifold_leechOrbifoldVOA
    {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ} {ord : ℕ}
    (h : IsLeechTypeZeroAutOrder τ β ord) :
    IsLatticeCyclicOrbifold leechLattice leechVOA τ β ord (leechOrbifoldVOA τ β) :=
  ((leechOrbifoldVOA_spec.1.2 τ β).1 ord h).of_base_isIso leechOrbifoldVOA_isIso_one_zero

/-- Outside the type-$0$ domain, `leechOrbifoldVOA τ β` is canonically normalized to
`leechOrbifoldVOA 1 0`. -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_eq_one_zero_of_not_typeZero
    {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    (h : ¬ ∃ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord) :
    leechOrbifoldVOA τ β = leechOrbifoldVOA 1 0 :=
  (leechOrbifoldVOA_spec.1.2 τ β).2 h

/-- The $\mathbb{Z}_2$-orbifold `leechOrbifoldVOA (Isometry.neg leechLattice) 0` (the Moonshine
module $V^\natural$, FLM 1988) has trivial weight-$1$ space `wt 1 = ⊥`. -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_neg_zero_wt_one_eq_bot :
    (leechOrbifoldVOA (Isometry.neg leechLattice) 0).wt 1 = ⊥ :=
  leechOrbifoldVOA_spec.2.1

/-- For every norm-$2$ deep hole `β` of `leechLattice`, `leechOrbifoldVOA 1 β` is isomorphic to
`niemeierVOA r` for the unique `r` matching `vectorNeighbor leechLattice β`. -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_niemeierVOA_of_deepHole
    {β : Fin 24 → ℚ} (hw : leechLattice.form β β = 2) {r : RootfulNiemeierType}
    (hβ : IsLeechDeepHole β)
    (hr : Nonempty (Isometry (vectorNeighbor leechLattice β ⟨2, by exact_mod_cast hw.symm⟩)
      r.lattice)) :
    (leechOrbifoldVOA 1 β).IsIso (niemeierVOA r) :=
  isIso_niemeierVOA_of_isNiemeierVOA (leechOrbifoldVOA_spec.2.2.1 β hw r hβ hr)

/-- Combined equivalence invariance of type-$0$ Leech cyclic orbifolds: if `(τ₁, β₁, ord)` is
type-$0$ and `(τ₂, β₂)` satisfies `τ₂ = σ * (τ₁ ^ k) * σ⁻¹` and
`β₂ = σ ((k : ℚ) • β₁) - restrictMap _ vbar` with `Nat.Coprime k ord`, then `(τ₂, β₂, ord)`
is type-$0$ and `(leechOrbifoldVOA τ₂ β₂).IsIso (leechOrbifoldVOA τ₁ β₁)`. -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_of_equiv
    {τ₁ τ₂ σ : Isometry leechLattice leechLattice} {β₁ β₂ : Fin 24 → ℚ} {ord k : ℕ}
    (vbar : (fixedLattice leechLattice τ₂).dualCarrier)
    (h : IsLeechTypeZeroAutOrder τ₁ β₁ ord) (hk : Nat.Coprime k ord)
    (hτ : τ₂ = σ * (τ₁ ^ k) * σ⁻¹)
    (hβ : β₂ = σ ((k : ℚ) • β₁) - leechLattice.restrictMap
      (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ₂) vbar.1) :
    IsLeechTypeZeroAutOrder τ₂ β₂ ord ∧
      (leechOrbifoldVOA τ₂ β₂).IsIso (leechOrbifoldVOA τ₁ β₁) :=
  leechOrbifoldVOA_spec.2.2.2.1 τ₁ τ₂ σ β₁ β₂ ord k vbar h hk hτ hβ

/-- Conjugacy invariance of type-$0$ Leech cyclic orbifolds: conjugating `(τ, β)` by
`σ : Isometry leechLattice leechLattice` preserves `IsLeechTypeZeroAutOrder` and the isomorphism
class of `leechOrbifoldVOA τ β` (van Ekeren--Möller--Scheithauer 2020). -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_conj {τ σ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) :
    IsLeechTypeZeroAutOrder (σ * τ * σ⁻¹) (σ β) ord ∧
      (leechOrbifoldVOA (σ * τ * σ⁻¹) (σ β)).IsIso (leechOrbifoldVOA τ β) :=
  leechOrbifoldVOA_isIso_of_equiv (τ₁ := τ) (τ₂ := σ * τ * σ⁻¹) (σ := σ) (k := 1) 0 h
    (Nat.coprime_one_left ord) (by rw [pow_one]) (by simp)

/-- Dual-lattice shift invariance of type-$0$ Leech cyclic orbifolds: subtracting any
`vbar ∈ (fixedLattice leechLattice τ).dualCarrier` from `β` preserves `IsLeechTypeZeroAutOrder`
and the isomorphism class of `leechOrbifoldVOA τ β` (Lam--Shimakura 2019, Lemma 4.5(2)). -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_sub_dual {τ : Isometry leechLattice leechLattice} {β : Fin 24 → ℚ}
    {ord : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord)
    (vbar : (fixedLattice leechLattice τ).dualCarrier) :
    IsLeechTypeZeroAutOrder τ (β - leechLattice.restrictMap
        (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) vbar.1) ord ∧
      (leechOrbifoldVOA τ (β - leechLattice.restrictMap
        (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) vbar.1)).IsIso
        (leechOrbifoldVOA τ β) :=
  leechOrbifoldVOA_isIso_of_equiv (τ₁ := τ) (τ₂ := τ) (σ := 1) (k := 1) vbar h
    (Nat.coprime_one_left ord) (by simp) (by simp)

/-- Generator invariance of type-$0$ Leech cyclic orbifolds: replacing `(τ, β)` by
`(τ ^ k, (k : ℚ) • β)` for `Nat.Coprime k ord` preserves `IsLeechTypeZeroAutOrder` and the
isomorphism class of `leechOrbifoldVOA τ β` (van Ekeren--Möller--Scheithauer 2020). -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_isIso_pow_coprime {τ : Isometry leechLattice leechLattice}
    {β : Fin 24 → ℚ} {ord k : ℕ} (h : IsLeechTypeZeroAutOrder τ β ord) (hk : Nat.Coprime k ord) :
    IsLeechTypeZeroAutOrder (τ ^ k) ((k : ℚ) • β) ord ∧
      (leechOrbifoldVOA (τ ^ k) ((k : ℚ) • β)).IsIso (leechOrbifoldVOA τ β) :=
  leechOrbifoldVOA_isIso_of_equiv (τ₁ := τ) (τ₂ := τ ^ k) (σ := 1) (k := k) 0 h hk
    (by simp) (by simp)

/-- Existence of non-abelian weight-one Lie bracket on `leechOrbifoldVOA τ β` whenever
$\tau\beta = \beta$, $\phi(\tau) = 1 - 1/\ell$, and $\langle \beta, \beta \rangle = 2/\ell$
(Dong--Lepowsky 1993; Bakalov--Kac 2004; van Ekeren--Möller--Scheithauer 2020). -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_hasNonAbelianWeightOne {τ : Isometry leechLattice leechLattice}
    {s : FrameShape} {β : Fin 24 → ℚ} {ℓ : ℕ} (hfix : τ β = β) (hm : MatchesLeechIsometry s τ)
    (hℓ : 0 < ℓ) (hw : s.twistedWeight = 1 - 1 / (ℓ : ℚ))
    (hβ : leechLattice.form β β = 2 / (ℓ : ℚ)) :
    (∃ ord : ℕ, IsLeechTypeZeroAutOrder τ β ord) ∧
      (leechOrbifoldVOA τ β).HasNonAbelianWeightOne :=
  ⟨exists_leechTypeZeroAutOrder_of_twistedWeight_add_norm_eq_one hfix hm hℓ hw hβ,
    (leechOrbifoldVOA_spec.2.2.2.2.1 hfix hm hℓ hw hβ).1⟩

/-- Cartan-centralizer rank formula for type-$0$ Leech cyclic orbifolds: when `(τ, β, ord)` is
type-$0$ with $\phi(\tau) = 1 - 1/\ell$, $\langle \beta, \beta \rangle = 2/\ell$, and no proper
multiple $m\beta$ ($0 < m < \mathrm{ord}$) lies in $(\Lambda^\tau)^*$, the weight-$1$ Lie algebra
of `leechOrbifoldVOA τ β` admits a simple affine decomposition of rank
$\mathrm{rk}(\Lambda^\tau)$ (Dong--Lepowsky 1993; Bakalov--Kac 2004; Dong--Mason 2004;
van Ekeren--Möller--Scheithauer 2020). -/
@[megatheorem_corollary]
theorem leechOrbifoldVOA_rank_eq_finrank_fixedLattice
    {τ : Isometry leechLattice leechLattice} {s : FrameShape} {β : Fin 24 → ℚ} {ℓ ord : ℕ}
    (hord : IsLeechTypeZeroAutOrder τ β ord) (hm : MatchesLeechIsometry s τ) (hℓ : 0 < ℓ)
    (hw : s.twistedWeight = 1 - 1 / (ℓ : ℚ)) (hβ : leechLattice.form β β = 2 / (ℓ : ℚ))
    (hnopow : ∀ m : ℕ, 0 < m → m < ord →
      ¬ (∃ vbar : (fixedLattice leechLattice τ).dualCarrier,
        leechLattice.restrictMap
          (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) vbar.1 =
          (m : ℚ) • β)) :
    ∃ factors : List (DynkinType × ℕ),
      HasWeightOneDecomposition (leechOrbifoldVOA τ β).va (leechOrbifoldVOA τ β).wt factors ∧
      totalRankNat (factors.map Prod.fst) = Module.finrank ℤ (fixedLattice leechLattice τ) :=
  (leechOrbifoldVOA_spec.2.2.2.2.1 hord.fix hm hℓ hw hβ).2 ord hord hnopow

/-- Intermediate Niemeier lattice realization on the canonical lattice VOA `latticeVOAOf P hP`
carrying the transported Cartan-embedding lift `LatticeIsometryLift P (latticeVOAOf P hP).va
(latticeVOAOf P hP).wt τP τPHat.toEquiv` (Chigira--Lam--Miyamoto 2022, Theorem 4.5). -/
@[megatheorem_corollary]
theorem exists_wElement_intermediate_niemeier_lift {V : HolomorphicC24VOA}
    (hV : V.HasNonAbelianWeightOne) {factors : List (DynkinType × ℕ)}
    (hdec : HasWeightOneDecomposition V.va V.wt factors)
    (hne : factors ≠ []) (hsch : IsSchellekensLevelList factors) :
    let N₀ := wElementShiftDen (totalDimNat (factors.map Prod.fst))
    let ord₀ := listLcmNat (factors.map fun p ↦ lacingNat p.1 * dualCoxeterNat p.1 / N₀)
    ∃ (P : IntegralLattice (Fin 24 → ℚ)) (hP : IsNiemeierLattice P) (τP : Isometry P P)
      (g : HolomorphicC24VOA.Iso V V)
      (τPHat : HolomorphicC24VOA.Iso (latticeVOAOf P hP) (latticeVOAOf P hP))
      (_lift : LatticeIsometryLift P (latticeVOAOf P hP).va (latticeVOAOf P hP).wt τP
        τPHat.toEquiv),
      orderOf g = N₀ * ord₀ ∧
      orderOf τP = ord₀ ∧
      orderOf τPHat = ord₀ ∧
      Module.finrank ℤ (fixedLattice P τP) = totalRankNat (factors.map Prod.fst) ∧
      (∃ eqv : FormalVertexEquiv (fixedVOA V.va (g ^ N₀).toEquiv)
        (fixedVOA (latticeVOAOf P hP).va τPHat.toEquiv),
        eqv (fixedOmega V (g ^ N₀)) = fixedOmega (latticeVOAOf P hP) τPHat) ∧
      (N₀ = 1 → (latticeVOAOf P hP).IsIso leechVOA) := by
  intro N₀ ord₀
  obtain ⟨P, hP, τP, g, VP, τPHat, lift, hVP, hg_ord, hτP_ord, hτPHat_ord, hP_rk,
    ⟨eqv, heqv⟩, hN0_1⟩ := clm_wElement_intermediate_niemeier hV hdec hne hsch
  obtain ⟨eVP⟩ := isIso_latticeVOAOf_of_isLatticeVOA hP hVP
  obtain ⟨hord_conj, eqv₂, heqv₂⟩ := fixedVOAEquiv_of_iso eVP τPHat
  let τPHat' : HolomorphicC24VOA.Iso (latticeVOAOf P hP) (latticeVOAOf P hP) :=
    (eVP.symm.trans τPHat).trans eVP
  refine ⟨P, hP, τP, g, τPHat', lift.mapIso eVP, hg_ord, hτP_ord, hord_conj.trans hτPHat_ord,
    hP_rk, ⟨eqv.trans eqv₂, ?_⟩, fun h1 ↦ HolomorphicC24VOA.isIso_trans ⟨eVP.symm⟩
      (isIso_leechVOA_of_not_hasNonAbelianWeightOne (hN0_1 h1).1 (hN0_1 h1).2)⟩
  dsimp only [τPHat']
  rw [FormalVertexEquiv.trans_apply, heqv, heqv₂]

/-- **$W$-element reverse-orbifold theorem** (ELMS 2021; CLM 2022): every strongly regular
holomorphic $c = 24$ VOA `V` with non-abelian weight-one Lie algebra is isomorphic to a type-$0$
Leech cyclic orbifold `leechOrbifoldVOA τ β` realizing a $W$-element of `V`, with exact level,
LCM, fixed-point rank, twisted-weight, shortest-root norm, and intermediate Niemeier lattice
properties, including the fixed-point subVOA isomorphism
$V^{g^{N_0}} \simeq V_P^{\tilde{\tau}_P}$. -/
@[megatheorem_corollary]
theorem exists_wElement_reverse_orbifold {V : HolomorphicC24VOA}
    (hV : V.HasNonAbelianWeightOne) :
    ∃ (factors : List (DynkinType × ℕ)) (τ : Isometry leechLattice leechLattice)
      (β : Fin 24 → ℚ) (N₀ K₀ ℓ ord : ℕ)
      (P : IntegralLattice (Fin 24 → ℚ)) (hP : IsNiemeierLattice P) (τP : Isometry P P)
      (g : HolomorphicC24VOA.Iso V V)
      (τPHat : HolomorphicC24VOA.Iso (latticeVOAOf P hP) (latticeVOAOf P hP)),
      HasWeightOneDecomposition V.va V.wt factors ∧
      factors ≠ [] ∧
      IsSchellekensLevelList factors ∧
      24 < totalDimNat (factors.map Prod.fst) ∧
      4 ≤ totalRankNat (factors.map Prod.fst) ∧
      IsLeechTypeZeroAutOrder τ β ord ∧
      V.IsIso (leechOrbifoldVOA τ β) ∧
      Module.finrank ℤ (fixedLattice leechLattice τ) =
        totalRankNat (factors.map Prod.fst) ∧
      0 < N₀ ∧ N₀ < K₀ ∧ Nat.Coprime K₀ N₀ ∧
      (K₀ - N₀) * (totalDimNat (factors.map Prod.fst) - 24) = 24 * N₀ ∧
      (∀ p ∈ factors, N₀ ∣ dualCoxeterNat p.1) ∧
      listLcmNat (factors.map fun p ↦
        lacingNat p.1 * dualCoxeterNat p.1 / N₀) = orderOf τ ∧
      ord = N₀ * orderOf τ ∧
      (ℓ = orderOf τ ∨ ℓ = 2 * orderOf τ) ∧ 0 < ℓ ∧
      (∀ s : FrameShape, MatchesLeechIsometry s τ →
        s.twistedWeight < 1 ∧
        (∃ k : ℤ, s.twistedWeight + leechLattice.form β β / 2 = (k : ℚ)) ∧
        s ≠ FrameShape.ofList [(1, -8), (2, 16)] (by decide) ∧
        s ≠ FrameShape.ofList [(1, -3), (3, 9)] (by decide) ∧
        s ≠ FrameShape.ofList [(1, -1), (5, 5)] (by decide) ∧
        (s.twistedWeight = 1 - 1 / (ℓ : ℚ) →
          (∃ p ∈ factors, lacingNat p.1 * dualCoxeterNat p.1 = ord) →
          leechLattice.form β β = 2 / (ℓ : ℚ))) ∧
      (∃ β0 : TensorProduct ℤ ℚ
          (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ),
        leechLattice.restrictMap
          (PaperLib.LinearAlgebra.IntegralLattice.fixedSubmodule leechLattice τ) β0 = β ∧
        (N₀ * orderOf τ : ℤ) • β0 ∈ (fixedLattice leechLattice τ).dualCarrier ∧
        (ℓ * N₀ : ℤ) • β0 ∈ (fixedLattice leechLattice τ).carrier) ∧
      (orderOf g = N₀ * orderOf τ ∧
        orderOf τP = orderOf τ ∧
        orderOf τPHat = orderOf τ ∧
        Module.finrank ℤ (fixedLattice P τP) =
          Module.finrank ℤ (fixedLattice leechLattice τ) ∧
        (∃ eqv : FormalVertexEquiv (fixedVOA V.va (g ^ N₀).toEquiv)
          (fixedVOA (latticeVOAOf P hP).va τPHat.toEquiv),
          eqv (fixedOmega V (g ^ N₀)) = fixedOmega (latticeVOAOf P hP) τPHat) ∧
        (N₀ = 1 → (latticeVOAOf P hP).IsIso leechVOA) ∧
        (orderOf τ = 1 → (latticeVOAOf P hP).IsIso V)) := by
  obtain ⟨factors, hdec, hne, hsch, _, hdim, hrkV, _⟩ :=
    exists_weightOneDecomposition_schellekens hV
  set d := totalDimNat (factors.map Prod.fst)
  set N₀ := wElementShiftDen d
  set K₀ := wElementShiftNum d
  obtain ⟨hN0, hNK, hcop, heq⟩ := wElementShift_properties_of_schellekens hne hsch
  have hdvd : ∀ p ∈ factors, N₀ ∣ dualCoxeterNat p.1 := fun p hp ↦
    wElementShiftDen_dvd_dualCoxeterNat_of_schellekens hne hsch hp
  obtain ⟨τ, β, ℓ, ord, hiso, hord, hrk, hlcm, hord_eq, hℓ_eq, hframe, hβ_mem⟩ :=
    leechOrbifoldVOA_spec.2.2.2.2.2 hV hdec hne hsch
  have hℓ_pos : 0 < ℓ := by
    have hτ_pos : 0 < orderOf τ := Nat.pos_of_dvd_of_pos hord.orderOf_dvd hord.order_pos
    rcases hℓ_eq with rfl | rfl <;> omega
  have hβ0 := exists_wElement_shift_lift_of_mem_carrier hord hord_eq hN0 hℓ_pos hβ_mem
  obtain ⟨P, hP, τP, g, τPHat', _lift, hg_ord, hτP_ord, hτPHat'_ord, hP_rk, heqv_full,
    hN0_1⟩ := exists_wElement_intermediate_niemeier_lift hV hdec hne hsch
  rw [hlcm] at hg_ord hτP_ord hτPHat'_ord
  rw [← hrk] at hP_rk
  refine ⟨factors, τ, β, N₀, K₀, ℓ, ord, P, hP, τP, g, τPHat', hdec, hne, hsch, hdim, hrkV,
    hord, hiso, hrk, hN0, hNK, hcop, heq, hdvd, hlcm, hord_eq, hℓ_eq, hℓ_pos, ?_, hβ0,
    ⟨hg_ord, hτP_ord, hτPHat'_ord, hP_rk, heqv_full, hN0_1, ?_⟩⟩
  · intro s hs
    obtain ⟨hlow, hint, hshort⟩ := hframe s hs
    refine ⟨hlow, hint, ?_, ?_, ?_, hshort⟩
    · intro heqs; rw [heqs, twistedWeight_ofList_neg2A] at hlow; exact lt_irrefl 1 hlow
    · intro heqs; rw [heqs, twistedWeight_ofList_3C] at hlow; exact lt_irrefl 1 hlow
    · intro heqs; rw [heqs, twistedWeight_ofList_5C] at hlow; exact lt_irrefl 1 hlow
  · intro hτ1
    have hgpow_ord : g ^ N₀ = 1 := by
      have hg_eq : orderOf g = N₀ := by rw [hg_ord, hτ1, mul_one]
      rw [← hg_eq]
      exact pow_orderOf_eq_one g
    have hτPHat'_eq : τPHat' = 1 := orderOf_eq_one_iff.mp (hτPHat'_ord.trans hτ1)
    obtain ⟨eqv', heqv'⟩ := heqv_full
    exact (holomorphicC24VOA_isIso_of_fixedVOA_one_equiv hgpow_ord hτPHat'_eq eqv' heqv').symm

/-! ### 4. Tightness and non-degeneracy checks -/

section TightnessChecks

example : IsLatticeCyclicOrbifold leechLattice leechVOA (Isometry.neg leechLattice) 0 2
    (leechOrbifoldVOA (Isometry.neg leechLattice) 0) :=
  isLatticeCyclicOrbifold_leechOrbifoldVOA isLeechTypeZeroAutOrder_neg_zero

example : ¬ (leechOrbifoldVOA 1 0).IsIso (niemeierVOA .d24) := fun h ↦
  not_isIso_leechVOA_niemeierVOA .d24 (leechOrbifoldVOA_isIso_one_zero.symm.trans h)

example : ¬ (leechOrbifoldVOA (Isometry.neg leechLattice) 0).IsIso leechVOA := fun h ↦ by
  have hfr := HolomorphicC24VOA.finrank_wt_one_eq_of_isIso h
  rw [leechOrbifoldVOA_neg_zero_wt_one_eq_bot, finrank_bot, finrank_wt_one_leechVOA] at hfr
  omega

example {β : Fin 24 → ℚ} (hw : leechLattice.form β β = 2) (hβ : IsLeechDeepHole β)
    (h16 : Nonempty (Isometry (vectorNeighbor leechLattice β ⟨2, by exact_mod_cast hw.symm⟩)
      RootfulNiemeierType.d16e8.lattice)) :
    ¬ (leechOrbifoldVOA 1 β).IsIso (niemeierVOA .e8Cubed) := fun h ↦ by
  have hiso := (leechOrbifoldVOA_isIso_niemeierVOA_of_deepHole hw hβ h16).symm.trans h
  have heq := eq_of_isIso_niemeierVOA hiso
  cases heq

example {V : HolomorphicC24VOA} (hV : V.HasNonAbelianWeightOne)
    {P : IntegralLattice (Fin 24 → ℚ)} (hP : IsNiemeierLattice P)
    {τ : Isometry leechLattice leechLattice} (hτ : orderOf τ = 1)
    (hiso : orderOf τ = 1 → (latticeVOAOf P hP).IsIso V) :
    ¬ Nonempty (Isometry P leechLattice) := fun hL ↦ by
  have hPV : (latticeVOAOf P hP).IsIso V := hiso hτ
  rw [latticeVOAOf_eq_leechVOA_of_isometry hP hL] at hPV
  exact not_isIso_of_hasNonAbelianWeightOne not_hasNonAbelianWeightOne_leechVOA hV hPV

end TightnessChecks

end PaperLib.VertexOperatorAlgebra.HolomorphicC24
