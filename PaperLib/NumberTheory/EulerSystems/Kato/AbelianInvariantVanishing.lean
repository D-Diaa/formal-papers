/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Group.Commutator
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commutator Invariant Torsion Exponent for Two-Dimensional DVR Representations

Establishes uniform mod-$\varpi^n$ torsion control on commutator-invariant vectors for a
two-dimensional representation $\rho_O : G \to \mathrm{GL}_2(O)$ over a discrete valuation ring
$(O, \varpi)$ whose scalar extension spans $M_2(\mathrm{Frac}(O))$, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `commutator_fixed_eq_zero_of_span_eq_top`: if $\rho_O(G)$ spans $M_2(\mathrm{Frac}(O))$, the only
  vector in $\mathrm{Frac}(O)^2$ fixed by every commutator $c \in [G, G]$ is $0$.
* `exists_commutator_minor_det_ne_zero`: if $\rho_O(G)$ spans $M_2(\mathrm{Frac}(O))$, there exist
  two commutators $c_0, c_1 \in [G, G]$ and row indices $i_0, i_1 \in \mathrm{Fin}\,2$ whose stacked
  $2 \times 2$ shift minor $(\rho_O(c_r) - I)_{i_r, \bullet}$ has nonzero determinant in $O$.
* `exists_commutator_torsion_exponent`: there exists a uniform exponent $e_0 \in \mathbb{N}$ such
   that for every
  $n \in \mathbb{N}$ and every $v \in O^2$ fixed modulo $\varpi^n$ by $[G, G]$, each coordinate
  satisfies $\varpi^{e_0} v_i \in (\varpi^n)$.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290, MR2104361.
* W. Burnside, *On the condition of reducibility of any group of linear substitutions*, Proc.
  London Math. Soc. (2) 3 (1905), 430–434.
-/

public section

open scoped MatrixGroups

namespace PaperLib.NumberTheory.EulerSystems.Kato.AbelianInvariantVanishing

private theorem map_rho_mul {O : Type} [CommRing O] {G : Type} [Group G]
    (ρO : G →* GL (Fin 2) O) (g h : G) :
    Matrix.map (ρO (g * h) : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)) =
      Matrix.map (ρO g : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)) *
        Matrix.map (ρO h : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)) := by
  rw [map_mul, Units.val_mul]
  exact Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

/-- Over an integral domain $O$ with fraction field $K = \mathrm{Frac}(O)$, if the image of
$\rho_O : G \to \mathrm{GL}_2(O)$ spans $M_2(K)$ as a $K$-vector space, then no nonzero vector in
$K^2$ is fixed by every element of the commutator subgroup $[G, G]$. -/
theorem commutator_fixed_eq_zero_of_span_eq_top {O : Type} [CommRing O] [IsDomain O]
    {G : Type} [Group G] (ρO : G →* GL (Fin 2) O)
    (hspan : Submodule.span (FractionRing O)
      (Set.range (fun g : G ↦
        Matrix.map (ρO g : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)))) = ⊤)
    {w : Fin 2 → FractionRing O}
    (hw : ∀ c ∈ commutator G,
      Matrix.mulVec
        (Matrix.map (ρO c : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O))) w = w) :
    w = 0 := by
  let MK : G → Matrix (Fin 2) (Fin 2) (FractionRing O) := fun g ↦
    Matrix.map (ρO g : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O))
  by_contra hw_ne
  have hN : (commutator G).Normal := inferInstance
  have hg_inv : ∀ (g : G), ∀ c ∈ commutator G,
      Matrix.mulVec (MK c) (Matrix.mulVec (MK g) w) = Matrix.mulVec (MK g) w := by
    intro g c hc
    have hconj : g⁻¹ * c * g ∈ commutator G := by
      simpa only [inv_inv] using hN.conj_mem c hc g⁻¹
    have hfix : Matrix.mulVec (MK (g⁻¹ * c * g)) w = w := hw (g⁻¹ * c * g) hconj
    have hmul_eq : MK c * MK g = MK g * MK (g⁻¹ * c * g) := by
      rw [← map_rho_mul ρO c g, ← map_rho_mul ρO g (g⁻¹ * c * g)]
      congr 1
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [Matrix.mulVec_mulVec, hmul_eq, ← Matrix.mulVec_mulVec, hfix]
  have hX_inv : ∀ (X : Matrix (Fin 2) (Fin 2) (FractionRing O)), ∀ c ∈ commutator G,
      Matrix.mulVec (MK c) (Matrix.mulVec X w) = Matrix.mulVec X w := by
    intro X
    have hX_mem : X ∈ Submodule.span (FractionRing O) (Set.range MK) :=
      hspan ▸ Submodule.mem_top
    exact Submodule.span_induction
      (fun Y hY ↦ by
        rcases hY with ⟨g, rfl⟩
        exact hg_inv g)
      (fun c _ ↦ by
        simp only [Matrix.zero_mulVec, Matrix.mulVec_zero])
      (fun Y Z _ _ hY hZ c hc ↦ by
        rw [Matrix.add_mulVec, Matrix.mulVec_add, hY c hc, hZ c hc])
      (fun a Y _ hY c hc ↦ by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, hY c hc])
      hX_mem
  have hall_vec : ∀ (u : Fin 2 → FractionRing O), ∀ c ∈ commutator G,
      Matrix.mulVec (MK c) u = u := by
    intro u c hc
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := by
        intro hw1
        apply hw_ne
        exact funext fun i ↦ by
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
          · exact hw0
          · exact hw1
      let X : Matrix (Fin 2) (Fin 2) (FractionRing O) :=
        Matrix.of ![![0, u 0 * (w 1)⁻¹], ![0, u 1 * (w 1)⁻¹]]
      have hXw : Matrix.mulVec X w = u := funext fun i ↦ by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hw1]
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hw1]
      rw [← hXw]
      exact hX_inv X c hc
    · let X : Matrix (Fin 2) (Fin 2) (FractionRing O) :=
        Matrix.of ![![u 0 * (w 0)⁻¹, 0], ![u 1 * (w 0)⁻¹, 0]]
      have hXw : Matrix.mulVec X w = u := funext fun i ↦ by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hw0]
        · simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, inv_mul_cancel₀ hw0]
      rw [← hXw]
      exact hX_inv X c hc
  have hMK_one : ∀ c ∈ commutator G, MK c = 1 := by
    intro c hc
    refine Matrix.ext fun i j ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have he0 := congrFun (hall_vec ![1, 0] c hc) i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he0
    · have he1 := congrFun (hall_vec ![0, 1] c hc) i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he1
  have hMK_comm : ∀ g h : G, MK g * MK h = MK h * MK g := by
    intro g h
    have hc_mem : g * h * g⁻¹ * h⁻¹ ∈ commutator G := by
      rw [commutator_def]
      simpa only [commutatorElement_def] using
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have hgrp : (g * h * g⁻¹ * h⁻¹) * (h * g) = g * h := by
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    calc MK g * MK h
        = MK (g * h) := (map_rho_mul ρO g h).symm
      _ = MK ((g * h * g⁻¹ * h⁻¹) * (h * g)) := by rw [hgrp]
      _ = MK (g * h * g⁻¹ * h⁻¹) * MK (h * g) := map_rho_mul ρO (g * h * g⁻¹ * h⁻¹) (h * g)
      _ = 1 * MK (h * g) := by rw [hMK_one (g * h * g⁻¹ * h⁻¹) hc_mem]
      _ = MK h * MK g := (Matrix.one_mul _).trans (map_rho_mul ρO h g)
  have hcomm_gen : ∀ (X : Matrix (Fin 2) (Fin 2) (FractionRing O)) (h : G),
      X * MK h = MK h * X := by
    intro X h
    have hX_mem : X ∈ Submodule.span (FractionRing O) (Set.range MK) :=
      hspan ▸ Submodule.mem_top
    exact Submodule.span_induction
      (fun Y hY ↦ by
        rcases hY with ⟨g, rfl⟩
        exact hMK_comm g h)
      (by simp)
      (fun Y Z _ _ hY hZ ↦ by rw [Matrix.add_mul, Matrix.mul_add, hY, hZ])
      (fun a Y _ hY ↦ by rw [Matrix.smul_mul, Matrix.mul_smul, hY])
      hX_mem
  have hall_comm : ∀ X Y : Matrix (Fin 2) (Fin 2) (FractionRing O), X * Y = Y * X := by
    intro X Y
    have hY_mem : Y ∈ Submodule.span (FractionRing O) (Set.range MK) :=
      hspan ▸ Submodule.mem_top
    exact Submodule.span_induction
      (fun Z hZ ↦ by
        rcases hZ with ⟨h, rfl⟩
        exact hcomm_gen X h)
      (by simp)
      (fun Z W _ _ hZ hW ↦ by rw [Matrix.mul_add, Matrix.add_mul, hZ, hW])
      (fun a Z _ hZ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hZ])
      hY_mem
  let E01 : Matrix (Fin 2) (Fin 2) (FractionRing O) := Matrix.of ![![0, 1], ![0, 0]]
  let E10 : Matrix (Fin 2) (Fin 2) (FractionRing O) := Matrix.of ![![0, 0], ![1, 0]]
  have hent := congrArg (fun M ↦ M 0 0) (hall_comm E01 E10)
  simp only [E01, E10, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero] at hent
  exact one_ne_zero hent

/-- Over an integral domain $O$, if $\rho_O(G)$ spans $M_2(\mathrm{Frac}(O))$, there exist two
commutators $c_0, c_1 \in [G, G]$ and row indices $i_0, i_1 \in \mathrm{Fin}\,2$ such that the
stacked $2 \times 2$ shift matrix built from row $i_0$ of $\rho_O(c_0) - I$ and row $i_1$ of
$\rho_O(c_1) - I$ has nonzero determinant in $O$. -/
theorem exists_commutator_minor_det_ne_zero {O : Type} [CommRing O] [IsDomain O]
    {G : Type} [Group G] (ρO : G →* GL (Fin 2) O)
    (hspan : Submodule.span (FractionRing O)
      (Set.range (fun g : G ↦
        Matrix.map (ρO g : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)))) = ⊤) :
    ∃ c₀ ∈ commutator G, ∃ c₁ ∈ commutator G, ∃ (i₀ i₁ : Fin 2),
      (Matrix.of ![![((ρO c₀ : Matrix (Fin 2) (Fin 2) O) - 1) i₀ 0,
          ((ρO c₀ : Matrix (Fin 2) (Fin 2) O) - 1) i₀ 1],
        ![((ρO c₁ : Matrix (Fin 2) (Fin 2) O) - 1) i₁ 0,
          ((ρO c₁ : Matrix (Fin 2) (Fin 2) O) - 1) i₁ 1]]).det ≠ 0 := by
  let shift : G → Matrix (Fin 2) (Fin 2) O := fun g ↦ (ρO g : Matrix (Fin 2) (Fin 2) O) - 1
  by_contra hno_minor
  have hall_det_zero : ∀ c₀ ∈ commutator G, ∀ c₁ ∈ commutator G, ∀ (i₀ i₁ : Fin 2),
      shift c₀ i₀ 0 * shift c₁ i₁ 1 - shift c₀ i₀ 1 * shift c₁ i₁ 0 = 0 := by
    intro c₀ hc₀ c₁ hc₁ i₀ i₁
    by_contra hdet_ne
    apply hno_minor
    refine ⟨c₀, hc₀, c₁, hc₁, i₀, i₁, ?_⟩
    simpa [shift, Matrix.det_fin_two] using hdet_ne
  by_cases hex_entry : ∃ c₀ ∈ commutator G, ∃ (i₀ j₀ : Fin 2), shift c₀ i₀ j₀ ≠ 0
  · rcases hex_entry with ⟨c₀, hc₀, i₀, j₀, hne_ent⟩
    let v₀ : Fin 2 → O := ![-shift c₀ i₀ 1, shift c₀ i₀ 0]
    let w₀ : Fin 2 → FractionRing O := fun j ↦ algebraMap O (FractionRing O) (v₀ j)
    have hw₀_ne : w₀ ≠ 0 := by
      intro hw₀_zero
      have hinj := IsFractionRing.injective O (FractionRing O)
      rcases Fin.exists_fin_two.mp ⟨j₀, rfl⟩ with rfl | rfl
      · apply hne_ent
        exact hinj (by simpa [w₀, v₀] using congrFun hw₀_zero 1)
      · apply neg_ne_zero.mpr hne_ent
        exact hinj (by simpa [w₀, v₀] using congrFun hw₀_zero 0)
    have hw₀_fix : ∀ c ∈ commutator G,
        Matrix.mulVec
          (Matrix.map (ρO c : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O))) w₀ =
          w₀ := by
      intro c hc
      refine funext fun i ↦ ?_
      have hdet_ci := hall_det_zero c₀ hc₀ c hc i₀ i
      have hrow_zero : (ρO c : Matrix (Fin 2) (Fin 2) O) i 0 * v₀ 0 +
          (ρO c : Matrix (Fin 2) (Fin 2) O) i 1 * v₀ 1 = v₀ i := by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [shift, v₀, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            show (1 : Matrix (Fin 2) (Fin 2) O) 0 0 = 1 from rfl,
            show (1 : Matrix (Fin 2) (Fin 2) O) 0 1 = 0 from rfl] at hdet_ci ⊢
          linear_combination hdet_ci
        · simp only [shift, v₀, Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            show (1 : Matrix (Fin 2) (Fin 2) O) 1 0 = 0 from rfl,
            show (1 : Matrix (Fin 2) (Fin 2) O) 1 1 = 1 from rfl] at hdet_ci ⊢
          linear_combination hdet_ci
      have hmap := congrArg (algebraMap O (FractionRing O)) hrow_zero
      simpa [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul] using hmap
    exact hw₀_ne (commutator_fixed_eq_zero_of_span_eq_top ρO hspan hw₀_fix)
  · have hall_ent_zero : ∀ c ∈ commutator G, ∀ (i j : Fin 2), shift c i j = 0 := by
      intro c hc i j
      by_contra hne
      exact hex_entry ⟨c, hc, i, j, hne⟩
    let w₁ : Fin 2 → FractionRing O := ![1, 0]
    have hw₁_ne : w₁ ≠ 0 := by
      intro h
      have h0 : (1 : FractionRing O) = 0 := by simpa [w₁] using congrFun h (0 : Fin 2)
      exact one_ne_zero h0
    have hw₁_fix : ∀ c ∈ commutator G,
        Matrix.mulVec
          (Matrix.map (ρO c : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O))) w₁ =
          w₁ := by
      intro c hc
      refine funext fun i ↦ ?_
      have hi0 := hall_ent_zero c hc i 0
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · have hc00 : (ρO c : Matrix (Fin 2) (Fin 2) O) 0 0 = 1 :=
          sub_eq_zero.mp (by simpa [shift] using hi0)
        simp [w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc00]
      · have hc10 : (ρO c : Matrix (Fin 2) (Fin 2) O) 1 0 = 0 :=
          by simpa [shift] using hi0
        simp [w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc10]
    exact hw₁_ne (commutator_fixed_eq_zero_of_span_eq_top ρO hspan hw₁_fix)

/-- Uniform mod-$\varpi^n$ commutator invariant torsion exponent over any discrete valuation ring
$(O, \varpi)$: when $\rho_O(G)$ spans $M_2(\mathrm{Frac}(O))$, there exists $e_0 \in \mathbb{N}$
annihilating the mod-$\varpi^n$ $[G, G]$-invariants uniformly across all $n \in \mathbb{N}$. -/
theorem exists_commutator_torsion_exponent {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O]
    {G : Type} [Group G] (ρO : G →* GL (Fin 2) O)
    {ϖ : O} (hϖ : Irreducible ϖ)
    (hspan : Submodule.span (FractionRing O)
      (Set.range (fun g : G ↦
        Matrix.map (ρO g : Matrix (Fin 2) (Fin 2) O) (algebraMap O (FractionRing O)))) = ⊤) :
    ∃ e₀ : ℕ, ∀ (n : ℕ) (v : Fin 2 → O),
      (∀ c ∈ commutator G, ∀ i : Fin 2,
        (Matrix.mulVec (ρO c : Matrix (Fin 2) (Fin 2) O) v - v) i ∈ Ideal.span {ϖ ^ n}) →
      ∀ i : Fin 2, ϖ ^ e₀ * v i ∈ Ideal.span {ϖ ^ n} := by
  obtain ⟨c₀, hc₀, c₁, hc₁, i₀, i₁, hA_det⟩ := exists_commutator_minor_det_ne_zero ρO hspan
  let A : Matrix (Fin 2) (Fin 2) O :=
    Matrix.of ![![((ρO c₀ : Matrix (Fin 2) (Fin 2) O) - 1) i₀ 0,
        ((ρO c₀ : Matrix (Fin 2) (Fin 2) O) - 1) i₀ 1],
      ![((ρO c₁ : Matrix (Fin 2) (Fin 2) O) - 1) i₁ 0,
        ((ρO c₁ : Matrix (Fin 2) (Fin 2) O) - 1) i₁ 1]]
  obtain ⟨e₀, u, hu_det⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hA_det hϖ
  refine ⟨e₀, fun n v hv i ↦ ?_⟩
  have hshift_eq : ∀ (c : G) (k : Fin 2),
      (((ρO c : Matrix (Fin 2) (Fin 2) O) - 1).mulVec v) k =
        (Matrix.mulVec (ρO c : Matrix (Fin 2) (Fin 2) O) v - v) k := by
    intro c k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hAv0 : (A.mulVec v) 0 ∈ Ideal.span {ϖ ^ n} := by
    have h0 : (A.mulVec v) 0 = (((ρO c₀ : Matrix (Fin 2) (Fin 2) O) - 1).mulVec v) i₀ := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h0, hshift_eq]
    exact hv c₀ hc₀ i₀
  have hAv1 : (A.mulVec v) 1 ∈ Ideal.span {ϖ ^ n} := by
    have h1 : (A.mulVec v) 1 = (((ρO c₁ : Matrix (Fin 2) (Fin 2) O) - 1).mulVec v) i₁ := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h1, hshift_eq]
    exact hv c₁ hc₁ i₁
  have hcramer : A.det * v i =
      A.adjugate i 0 * (A.mulVec v) 0 + A.adjugate i 1 * (A.mulVec v) 1 := by
    have hadj : (A.adjugate.mulVec (A.mulVec v)) i = (A.det • v) i := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] using
      hadj.symm
  have hdet_mem : A.det * v i ∈ Ideal.span {ϖ ^ n} := by
    rw [hcramer]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hAv0) (Ideal.mul_mem_left _ _ hAv1)
  have hscale : ϖ ^ e₀ * v i = (↑u⁻¹ : O) * (A.det * v i) := by
    rw [hu_det, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hscale]
  exact Ideal.mul_mem_left _ _ hdet_mem

end PaperLib.NumberTheory.EulerSystems.Kato.AbelianInvariantVanishing
