/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The $\ell^1$ Norm on Exterior Powers of Finite Coordinate Spaces

For a finite index type `ι` and degree `L : ℕ`, this module defines the canonical $\ell^1$ norm
`exteriorPower.l1Norm L ω` on the $L$-th exterior power `⋀[ℝ]^L (ι → ℝ)` of the real coordinate
space `ι → ℝ` with respect to the standard exterior basis indexed by $L$-element subsets
`Set.powersetCard ι L`.

Although `(Pi.basisFun ℝ ι).exteriorPower L` uses an auxiliary linear order on `ι` to orient each
$L$-element subset, changing the linear order multiplies each basis $L$-vector by `±1`, so the sum
of absolute values of the coordinates is independent of the chosen linear order. On any pure wedge
`exteriorPower.ιMulti ℝ L x`, `exteriorPower.l1Norm` equals the sum of the absolute values of all
$L \times L$ minors of `x`, and is invariant under permutations of the `L` factors and under
bijections of the coordinate index set `ι`.

## Main declarations

* `exteriorPower.l1Norm`, `exteriorPower.l1Norm_def`,
  `exteriorPower.l1Norm_eq_sum_powersetCard`: order-independent $\ell^1$ norm on
  `⋀[ℝ]^L (ι → ℝ)` and its coordinate-sum formula in any linear order on `ι`.
* `exteriorPower.l1Norm_nonneg`, `exteriorPower.l1Norm_zero`, `exteriorPower.l1Norm_neg`,
  `exteriorPower.l1Norm_smul`, `exteriorPower.l1Norm_add_le`, `exteriorPower.l1Norm_sum_le`:
  nonnegativity, zero, negation invariance, absolute homogeneity, and triangle inequalities.
* `exteriorPower.l1Norm_iotaMulti_eq_sum_abs_det`,
  `exteriorPower.l1Norm_iotaMulti_eq_sum_abs_det_cols`: sum-of-minors formulas on pure wedges.
* `exteriorPower.l1Norm_iotaMulti_perm`, `exteriorPower.l1Norm_iotaMulti_equiv`: invariance under
  factor permutations and coordinate-index bijections.
* `exteriorPower.l1Norm_iotaMulti_fin_self`, `exteriorPower.l1Norm_iotaMulti_fin_one`:
  specializations to $L = N$ on `Fin N → ℝ` (absolute determinant) and $L = 1$ (coordinate $\ell^1$
  norm).
-/

public section

open Finset
open scoped BigOperators

namespace exteriorPower

/-- The $\ell^1$ norm on the $L$-th exterior power $\bigwedge^L (\mathbb{R}^\iota)$ with respect
to the standard basis of $L$-element subsets of `ι`. On a pure wedge
$\mathbf{x}_1 \wedge \cdots \wedge \mathbf{x}_L$, this equals $\sum_{|I| = L} |\det X_I|$. -/
noncomputable def l1Norm {ι : Type*} [Fintype ι] (L : ℕ)
    (ω : ⋀[ℝ]^L (ι → ℝ)) : ℝ :=
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  ∑ s : Set.powersetCard ι L, |((Pi.basisFun ℝ ι).exteriorPower L).repr ω s|

/-- Definitional unfolding of `exteriorPower.l1Norm`. -/
theorem l1Norm_def {ι : Type*} [Fintype ι] (L : ℕ) (ω : ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L ω =
      let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
      ∑ s : Set.powersetCard ι L, |((Pi.basisFun ℝ ι).exteriorPower L).repr ω s| := by
  rfl

private lemma l1Norm_eq_sum_powersetCard_aux {ι : Type*} [Fintype ι]
    (h₁ h₂ : LinearOrder ι) (L : ℕ) (ω : ⋀[ℝ]^L (ι → ℝ)) :
    (let _ := h₁; ∑ s : Set.powersetCard ι L,
        |((Pi.basisFun ℝ ι).exteriorPower L).repr ω s|) =
      (let _ := h₂; ∑ s : Set.powersetCard ι L,
        |((Pi.basisFun ℝ ι).exteriorPower L).repr ω s|) := by
  classical
  let b₁ : Module.Basis (Set.powersetCard ι L) ℝ (⋀[ℝ]^L (ι → ℝ)) :=
    let _ := h₁; (Pi.basisFun ℝ ι).exteriorPower L
  let b₂ : Module.Basis (Set.powersetCard ι L) ℝ (⋀[ℝ]^L (ι → ℝ)) :=
    let _ := h₂; (Pi.basisFun ℝ ι).exteriorPower L
  have hcoord : ∀ s : Set.powersetCard ι L, ∃ ε : ℝ, |ε| = 1 ∧ b₁ s = ε • b₂ s := by
    intro s
    let f₁ : Fin L ≃ s.1 := (let _ := h₁; Finset.orderIsoOfFin s.1 s.2).toEquiv
    let f₂ : Fin L ≃ s.1 := (let _ := h₂; Finset.orderIsoOfFin s.1 s.2).toEquiv
    let σ : Equiv.Perm (Fin L) := f₁.trans f₂.symm
    refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ), ?_, ?_⟩
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
    · have hb₁ : b₁ s = ιMulti ℝ L (fun j ↦ Pi.single (f₁ j).1 (1 : ℝ)) := by
        let _ := h₁
        have hf₁ : ∀ j : Fin L, (f₁ j).1 = (s.1.orderEmbOfFin s.2) j :=
          fun j ↦ Finset.coe_orderIsoOfFin_apply s.1 s.2 j
        rw [basis_apply, ιMulti_family]
        refine congrArg (ιMulti ℝ L) (funext fun j ↦ funext fun x ↦ ?_)
        simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
          Pi.basisFun_apply, hf₁, Pi.single_apply]
        split_ifs <;> rfl
      have hb₂ : b₂ s = ιMulti ℝ L (fun j ↦ Pi.single (f₂ j).1 (1 : ℝ)) := by
        let _ := h₂
        have hf₂ : ∀ j : Fin L, (f₂ j).1 = (s.1.orderEmbOfFin s.2) j :=
          fun j ↦ Finset.coe_orderIsoOfFin_apply s.1 s.2 j
        rw [basis_apply, ιMulti_family]
        refine congrArg (ιMulti ℝ L) (funext fun j ↦ funext fun x ↦ ?_)
        simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
          Pi.basisFun_apply, hf₂, Pi.single_apply]
      have hcomp : (fun j ↦ Pi.single (f₁ j).1 (1 : ℝ)) =
          (fun j ↦ Pi.single (f₂ j).1 (1 : ℝ)) ∘ σ := by
        ext j
        simp [σ]
      rw [hb₁, hb₂, hcomp, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  choose ε hε_abs hε_eq using hcoord
  have hrepr : ∀ s, b₂.repr ω s = ε s * b₁.repr ω s := by
    intro s
    have hω : ω = ∑ t : Set.powersetCard ι L, (b₁.repr ω t * ε t) • b₂ t := by
      conv_lhs => rw [← b₁.sum_repr ω]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hε_eq t, smul_smul]
    have hs := congrArg (b₂.coord s) hω
    rw [map_sum] at hs
    simp only [Module.Basis.coord_apply, map_smul, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hs
    rw [hs, mul_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change |b₁.repr ω s| = |b₂.repr ω s|
  rw [hrepr s, abs_mul, hε_abs s, one_mul]

/-- In any linear order on `ι`, `exteriorPower.l1Norm` equals the sum of absolute values
of the coordinates in `(Pi.basisFun ℝ ι).exteriorPower L`. -/
theorem l1Norm_eq_sum_powersetCard {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) (ω : ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L ω =
      ∑ s : Set.powersetCard ι L, |((Pi.basisFun ℝ ι).exteriorPower L).repr ω s| := by
  rw [l1Norm_def]
  exact l1Norm_eq_sum_powersetCard_aux
    (LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective) inferInstance L ω

/-- Nonnegativity of `exteriorPower.l1Norm`. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (L : ℕ) (ω : ⋀[ℝ]^L (ι → ℝ)) :
    0 ≤ l1Norm L ω := by
  rw [l1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The exterior $\ell^1$ norm of `0` is `0`. -/
@[simp, grind =]
theorem l1Norm_zero {ι : Type*} [Fintype ι] (L : ℕ) :
    l1Norm L (0 : ⋀[ℝ]^L (ι → ℝ)) = 0 := by
  rw [l1Norm_def]
  simp

/-- Negation invariance of `exteriorPower.l1Norm`. -/
@[simp, grind =]
theorem l1Norm_neg {ι : Type*} [Fintype ι] (L : ℕ) (ω : ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L (-ω) = l1Norm L ω := by
  rw [l1Norm_def, l1Norm_def]
  simp

/-- Absolute homogeneity of `exteriorPower.l1Norm`. -/
@[simp, grind =]
theorem l1Norm_smul {ι : Type*} [Fintype ι] (L : ℕ) (c : ℝ)
    (ω : ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L (c • ω) = |c| * l1Norm L ω := by
  rw [l1Norm_def, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [abs_mul]

/-- Triangle inequality for `exteriorPower.l1Norm`. -/
theorem l1Norm_add_le {ι : Type*} [Fintype ι] (L : ℕ)
    (ω₁ ω₂ : ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L (ω₁ + ω₂) ≤ l1Norm L ω₁ + l1Norm L ω₂ := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  simpa only [map_add, Finsupp.coe_add, Pi.add_apply] using abs_add_le _ _

/-- Finite-sum triangle inequality for `exteriorPower.l1Norm`. -/
theorem l1Norm_sum_le {ι κ : Type*} [Fintype ι] (L : ℕ)
    (t : Finset κ) (f : κ → ⋀[ℝ]^L (ι → ℝ)) :
    l1Norm L (∑ j ∈ t, f j) ≤ ∑ j ∈ t, l1Norm L (f j) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (l1Norm_add_le L (f a) (∑ j ∈ s, f j)).trans (add_le_add le_rfl ih)

/-- On a pure wedge `exteriorPower.ιMulti ℝ L x`, `exteriorPower.l1Norm` equals the sum of
absolute values of all $L \times L$ minors indexed by `s : Set.powersetCard ι L`. -/
theorem l1Norm_iotaMulti_eq_sum_abs_det {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) (x : Fin L → (ι → ℝ)) :
    l1Norm L (ιMulti ℝ L x) =
      ∑ s : Set.powersetCard ι L,
        |(Matrix.of fun i j ↦ x i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det| := by
  rw [l1Norm_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp

/-- Column-matrix form of `exteriorPower.l1Norm_iotaMulti_eq_sum_abs_det`. -/
theorem l1Norm_iotaMulti_eq_sum_abs_det_cols {ι : Type*} [Fintype ι] [LinearOrder ι]
    (L : ℕ) (x : Fin L → (ι → ℝ)) :
    l1Norm L (ιMulti ℝ L x) =
      ∑ s : Set.powersetCard ι L,
        |(Matrix.of fun i j ↦ x j (Set.powersetCard.ofFinEmbEquiv.symm s i)).det| := by
  rw [l1Norm_iotaMulti_eq_sum_abs_det]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Matrix.det_transpose]
  rfl

/-- Permuting the factors of a pure wedge preserves `exteriorPower.l1Norm`. -/
@[simp, grind =]
theorem l1Norm_iotaMulti_perm {ι : Type*} [Fintype ι] (L : ℕ)
    (x : Fin L → (ι → ℝ)) (σ : Equiv.Perm (Fin L)) :
    l1Norm L (ιMulti ℝ L (x ∘ σ)) =
      l1Norm L (ιMulti ℝ L x) := by
  rw [AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, l1Norm_smul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]

/-- For `N` vectors in `Fin N → ℝ`, `exteriorPower.l1Norm N` is the absolute value of the
determinant. -/
theorem l1Norm_iotaMulti_fin_self (N : ℕ) (x : Fin N → (Fin N → ℝ)) :
    l1Norm N (ιMulti ℝ N x) = |(Matrix.of x).det| := by
  rw [l1Norm_iotaMulti_eq_sum_abs_det]
  let s₀ : Set.powersetCard (Fin N) N := ⟨Finset.univ, Finset.card_fin N⟩
  have huniq : ∀ s : Set.powersetCard (Fin N) N, s = s₀ := fun s ↦
    Subtype.ext (Finset.eq_univ_of_card s.1 (by simp))
  rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs) (fun h ↦ absurd (mem_univ s₀) h)]
  let f : Fin N → Fin N := fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s₀ j
  have hf_mono : StrictMono f := (Finset.orderEmbOfFin s₀.1 s₀.2).strictMono
  have hf_eq : ∀ j : Fin N, f j = j := by
    intro j
    by_contra hne
    let bad : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ f k ≠ k)
    have hbad : bad.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
    let m := bad.max' hbad
    have hm_mem : m ∈ bad := Finset.max'_mem bad hbad
    have hm_lt : m < f m := lt_of_le_of_ne (hf_mono.id_le m)
      (Finset.mem_filter.mp hm_mem).2.symm
    have hfm_mem : f m ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_mono hm_lt).ne'⟩
    exact absurd (Finset.le_max' bad (f m) hfm_mem) (not_le.mpr hm_lt)
  congr 2
  ext i j
  exact congrArg (x i) (hf_eq j)

/-- For a single vector (`L = 1`), `exteriorPower.l1Norm 1` is the coordinate $\ell^1$ norm. -/
theorem l1Norm_iotaMulti_fin_one {ι : Type*} [Fintype ι] (x : Fin 1 → (ι → ℝ)) :
    l1Norm 1 (ιMulti ℝ 1 x) = ∑ i : ι, |x 0 i| := by
  classical
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [l1Norm_iotaMulti_eq_sum_abs_det]
  let e : ι ≃ Set.powersetCard ι 1 :=
    { toFun := fun i ↦ ⟨{i}, Finset.card_singleton i⟩
      invFun := fun s ↦ (Finset.card_eq_one.mp s.2).choose
      left_inv := fun i ↦ by
        have h := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
        exact Finset.singleton_injective h.symm
      right_inv := fun s ↦ Subtype.ext (Finset.card_eq_one.mp s.2).choose_spec.symm }
  refine Fintype.sum_equiv e.symm _ (fun i ↦ |x 0 i|) fun s ↦ ?_
  obtain ⟨i, rfl⟩ := e.surjective s
  simp only [Equiv.symm_apply_apply]
  have h0 : (Set.powersetCard.ofFinEmbEquiv.symm (e i) 0 : ι) = i := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    have hmem : ((e i).1.orderEmbOfFin (e i).2) 0 ∈ ({i} : Finset ι) :=
      Finset.orderEmbOfFin_mem (e i).1 (e i).2 0
    exact Finset.mem_singleton.mp hmem
  rw [Matrix.det_fin_one]
  simp [h0]

/-- Reindexing coordinates by an arbitrary bijection `e : ι₁ ≃ ι₂` preserves
`exteriorPower.l1Norm` of a pure wedge. -/
theorem l1Norm_iotaMulti_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L : ℕ) (e : ι₁ ≃ ι₂) (x : Fin L → (ι₂ → ℝ)) :
    l1Norm L (ιMulti ℝ L (fun j ↦ x j ∘ e)) =
      l1Norm L (ιMulti ℝ L x) := by
  classical
  let : LinearOrder ι₁ := LinearOrder.lift' (Fintype.equivFin ι₁) (Fintype.equivFin ι₁).injective
  let : LinearOrder ι₂ := LinearOrder.lift' (Fintype.equivFin ι₂) (Fintype.equivFin ι₂).injective
  rw [l1Norm_iotaMulti_eq_sum_abs_det, l1Norm_iotaMulti_eq_sum_abs_det]
  let φ : Set.powersetCard ι₁ L ≃ Set.powersetCard ι₂ L :=
    { toFun := fun s ↦ ⟨s.1.map e.toEmbedding, by simp⟩
      invFun := fun t ↦ ⟨t.1.map e.symm.toEmbedding, by simp⟩
      left_inv := fun s ↦ by
        ext a
        simp
      right_inv := fun t ↦ by
        ext b
        simp }
  refine Fintype.sum_equiv φ _ _ fun s ↦ ?_
  let f₁ : Fin L ≃ s.1 := (Finset.orderIsoOfFin s.1 s.2).toEquiv
  let f₂ : Fin L ≃ (φ s).1 := (Finset.orderIsoOfFin (φ s).1 (φ s).2).toEquiv
  let eS : s.1 ≃ (φ s).1 :=
    { toFun := fun a ↦ ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
      invFun := fun b ↦ ⟨e.symm b.1, by
        rcases Finset.mem_map.mp b.2 with ⟨a, ha, hab⟩
        have hba : e.symm b.1 = a := e.symm_apply_eq.mpr hab.symm
        rwa [hba]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
  let σ : Equiv.Perm (Fin L) := (f₁.trans eS).trans f₂.symm
  have hmat :
      (Matrix.of fun i j ↦ (x i ∘ e) (Set.powersetCard.ofFinEmbEquiv.symm s j)) =
        (Matrix.of fun i j ↦ x i (Set.powersetCard.ofFinEmbEquiv.symm (φ s) j)).submatrix
          id σ := by
    ext i j
    simp only [Function.comp_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change x i (e (f₁ j).1) = x i (f₂ (σ j)).1
    have hσ : f₂ (σ j) = eS (f₁ j) := by simp [σ]
    rw [hσ]
    rfl
  rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]

end exteriorPower
