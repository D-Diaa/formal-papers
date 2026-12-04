/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.NoncommutativeTorus
public import PaperLib.Analysis.OperatorAlgebraClassification.TorusModel

import PaperLib.Analysis.OperatorAlgebraClassification.TorusBundleK0
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Noncommutative Torus Universal Identification and Symmetries

Identifies the reduced twisted group $C^*$-algebra $C^*_r(\mathbb{Z}^n, \omega_\theta)$ with the
universal noncommutative torus $A_\theta$ and its canonical tracial state, proves uniqueness of
the canonical torus trace, and establishes the fundamental symmetries of $A_\theta$
(integer-shift, signed permutation, inversion, dimension-$2$ sign negation, and conjugate-linear
negation in all dimensions with a sharpness counterexample).

## Main declarations

- `CStarAlgebra.twistedLeftRegular_torus_isTwistedUnitaryFamily`,
  `CStarAlgebra.twistedGroupCStarTorusHom`, `CStarAlgebra.twistedGroupCStarTorusEquiv`,
  `CStarAlgebra.twistedGroupCStar_torus_isNoncommutativeTorus`.
- `CStarAlgebra.canonicalTrace_eq_of_isCanonicalTorusTrace`,
  `CStarAlgebra.starAlgEquiv_of_int_shift`, `CStarAlgebra.starAlgEquiv_signPerm`,
  `CStarAlgebra.starAlgEquiv_inv`, `CStarAlgebra.starAlgEquiv_neg_fin_two`,
  `CStarAlgebra.starRingEquiv_neg`, `CStarAlgebra.not_isTwistedUnitaryFamily_neg_inv`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Universal Identification of $C^*_r(\mathbb{Z}^n, \omega_\theta)$ as $A_\theta$ -/

section TorusIdentification

/-- Lattice generators `twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)` form a
`θ`-twisted unitary family in $C^*_r(\mathbb{Z}^n, \omega_\theta)$. -/
theorem twistedLeftRegular_torus_isTwistedUnitaryFamily {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating) :
    IsTwistedUnitaryFamily θ
      (fun j : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)) := by
  intro i j
  rw [twistedLeftRegular_mul, twistedLeftRegular_mul, mul_comm (torusLatticeGen j), smul_smul]
  congr 1
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) (torusCocycle_commutator_gen hθ i j)
  rw [Circle.coe_mul, Circle.coe_exp] at hc
  have hinv : (((torusCocycle θ (torusLatticeGen j) (torusLatticeGen i))⁻¹ : Circle) : ℂ) *
      ((torusCocycle θ (torusLatticeGen j) (torusLatticeGen i) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (θ i j : ℂ)) =
      Complex.exp (((2 * Real.pi * θ i j : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [hexp, ← hc, mul_assoc, hinv, mul_one]

private lemma torusMonomial_vacuum_total : ∀ {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (ξ : TorusHilbert n),
    (∀ k : Fin n → ℤ, ⟪torusRep n θ (torusMonomial n θ k) (torusVacuum n), ξ⟫_ℂ = 0) → ξ = 0
  | 0, _, ξ, hξ => by
    have h0 := hξ 0; rw [torusMonomial_zero, map_one, one_apply_eq_self] at h0
    change ⟪(1 : ℂ), ξ⟫_ℂ = 0 at h0
    simpa using h0
  | n + 1, θ, ξ, hξ => by
    ext m; refine torusMonomial_vacuum_total (θ := torusSubMat θ) (ξ m) fun k' ↦ ?_
    have hk := hξ (Fin.snoc k' m)
    rw [torusMonomial_succ, map_mul, mul_apply_eq_comp, Fin.snoc_last] at hk
    have hshift : torusRep (n + 1) θ
        ((torusGen (n + 1) θ (Fin.last n) ^ m : unitary _) : TorusModel (n + 1) θ)
        (torusVacuum (n + 1)) = coordInclZ (TorusHilbert n) m (torusVacuum n) := by
      have hgen_last : Unitary.mapStarAlgHom (torusRep (n + 1) θ)
          (torusGen (n + 1) θ (Fin.last n)) = bilatShiftUnitary (TorusHilbert n) :=
        Subtype.ext (by change torusRep (n + 1) θ _ = _; rw [torusGen_last]; rfl)
      have hval : torusRep (n + 1) θ
          ((torusGen (n + 1) θ (Fin.last n) ^ m : unitary _) : TorusModel (n + 1) θ) =
          bilatShiftPow (TorusHilbert n) m := by
        have hz := congrArg Subtype.val (congrArg (· ^ m) hgen_last)
        rwa [bilatShiftUnitary_zpow, ← map_zpow] at hz
      rw [hval]; ext j; change (coordInclZ (TorusHilbert n) 0 (torusVacuum n)) (j - m) = _
      simp [coordInclZ_apply, lp.single_apply, Pi.single_apply, sub_eq_zero]
    rw [hshift, show (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ ℤ) k' m i.castSucc) = k' from
      funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℤ) m k' i] at hk
    have hreg : torusRep (n + 1) θ (torusStepIncl θ (torusMonomial n (torusSubMat θ) k'))
        (coordInclZ (TorusHilbert n) m (torusVacuum n)) =
        coordInclZ (TorusHilbert n) m (torusRep n (torusSubMat θ)
          (autZp (torusGauge n (torusSubMat θ) (torusLastRow θ)) (-m)
            (torusMonomial n (torusSubMat θ) k')) (torusVacuum n)) := by
      ext j
      change torusRep n (torusSubMat θ) (autZp (torusGauge n (torusSubMat θ) (torusLastRow θ)) (-j)
          (torusMonomial n (torusSubMat θ) k'))
          ((lp.single (E := fun _ : ℤ ↦ TorusHilbert n) 2 m (torusVacuum n)) j) =
        (lp.single (E := fun _ : ℤ ↦ TorusHilbert n) 2 m _) j
      simp only [lp.single_apply, Pi.single_apply]; split_ifs with hj
      · subst hj; rfl
      · simp
    rw [hreg, autPow_torusGauge, torusGauge_monomial, map_smul, FunLike.coe_smul,
      Pi.smul_apply, map_smul, inner_smul_left, coordInclZ_apply, lp.inner_single_left] at hk
    exact (mul_eq_zero.mp hk).resolve_left ((map_ne_zero _).mpr (Complex.exp_ne_zero _))

private lemma twistedLeftRegular_list_phase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (l : List (Fin n × ℤ)) :
    ∃ c : Circle,
      ((l.map fun p ↦ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen p.1) ^ p.2 :
          unitary _)).prod : TwistedGroupCStar _ (torusCocycle θ)) =
        (c : ℂ) • (twistedLeftRegular (torusCocycle θ)
          ((l.map fun p ↦ torusLatticeGen p.1 ^ p.2).prod) : _) := by
  let u := fun j : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)
  have hzpow : ∀ (j : Fin n) (m : ℤ), ∃ c : Circle,
      ((u j ^ m : unitary _) : TwistedGroupCStar _ (torusCocycle θ)) =
        (c : ℂ) • (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j ^ m) : _) := by
    intro j m
    induction m using Int.induction_on with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * torusCocycle θ (torusLatticeGen j ^ (m : ℤ)) (torusLatticeGen j), ?_⟩
      rw [zpow_add_one, Submonoid.coe_mul, hc, smul_mul_assoc, twistedLeftRegular_mul, smul_smul,
        ← Circle.coe_mul, zpow_add_one]
    | pred m ih =>
      obtain ⟨c, hc⟩ := ih
      have huinv : (((u j)⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle θ)) =
          (((torusCocycle θ (torusLatticeGen j) (torusLatticeGen j)⁻¹)⁻¹ : Circle) : ℂ) •
            (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)⁻¹ : _) :=
        star_twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)
      have hgp : torusLatticeGen j ^ (-(m : ℤ)) * (torusLatticeGen j)⁻¹ =
          torusLatticeGen j ^ (-(m : ℤ) - 1) := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      refine ⟨c * (torusCocycle θ (torusLatticeGen j) (torusLatticeGen j)⁻¹)⁻¹ *
          torusCocycle θ (torusLatticeGen j ^ (-(m : ℤ))) (torusLatticeGen j)⁻¹, ?_⟩
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, hc, huinv,
        smul_mul_smul_comm, twistedLeftRegular_mul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul,
        ← sub_eq_add_neg, hgp]
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons p t ih =>
    obtain ⟨c₁, hc₁⟩ := hzpow p.1 p.2; obtain ⟨c₂, hc₂⟩ := ih
    refine ⟨c₁ * c₂ * torusCocycle θ (torusLatticeGen p.1 ^ p.2)
        ((t.map fun q ↦ torusLatticeGen q.1 ^ q.2).prod), ?_⟩
    simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]
    rw [hc₁, hc₂, smul_mul_smul_comm, twistedLeftRegular_mul, smul_smul,
      ← Circle.coe_mul, ← Circle.coe_mul]

private lemma twistedLeftRegular_torus_monomial_phase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → ℤ) :
    ∃ c : Circle,
      ((List.ofFn fun j : Fin n ↦
          (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) ^ k j : unitary _)).prod :
        TwistedGroupCStar _ (torusCocycle θ)) =
      (c : ℂ) • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) : _) := by
  obtain ⟨c, hc⟩ := twistedLeftRegular_list_phase θ (List.ofFn fun j : Fin n ↦ (j, k j))
  rw [List.map_ofFn, List.map_ofFn] at hc
  exact ⟨c, by simpa [Function.comp_def, list_prod_torusLatticeGen] using hc⟩

private lemma unitary_list_prod_val {A : Type*} [CStarAlgebra A] (l : List (unitary A)) :
    ((l.prod : unitary A) : A) = (l.map Subtype.val).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

private lemma map_torusMonomial {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {B : Type*} [CStarAlgebra B] (φ : TorusModel n θ →⋆ₐ[ℂ] B) (u : Fin n → unitary B)
    (hφ : ∀ j, φ (torusGen n θ j : TorusModel n θ) = (u j : B)) (k : Fin n → ℤ) :
    φ (torusMonomial n θ k) =
      ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary B)).prod : B) := by
  rw [torusMonomial_def, unitary_list_prod_val, unitary_list_prod_val, List.map_ofFn,
    List.map_ofFn, map_list_prod, List.map_ofFn]
  congr 1; apply List.ofFn_inj.mpr; funext j
  have h1 : Unitary.mapStarAlgHom φ (torusGen n θ j) = u j := Subtype.ext (hφ j)
  change ((Unitary.mapStarAlgHom φ (torusGen n θ j ^ k j) : unitary B) : B) = _
  rw [map_zpow, h1]; rfl

/-- Canonical unital $*$-homomorphism `TorusModel n θ →⋆ₐ[ℂ] TwistedGroupCStar
(Multiplicative (Fin n → ℤ)) (torusCocycle θ)` sending `torusGen n θ j` to `λ_{e_j}`. -/
noncomputable def twistedGroupCStarTorusHom {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    TorusModel n θ →⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) :=
  Classical.choose (torusModel_exists_lift hθ
    (fun j : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j))
    (twistedLeftRegular_torus_isTwistedUnitaryFamily hθ))

/-- `twistedGroupCStarTorusHom` sends `torusGen n θ j` to `twistedLeftRegular` of $e_j$. -/
theorem twistedGroupCStarTorusHom_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (j : Fin n) :
    twistedGroupCStarTorusHom hθ (torusGen n θ j : TorusModel n θ) =
      (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _) :=
  Classical.choose_spec (torusModel_exists_lift hθ
    (fun i : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen i))
    (twistedLeftRegular_torus_isTwistedUnitaryFamily hθ)) j

/-- Bijectivity and trace-preservation of `twistedGroupCStarTorusHom hθ`. -/
theorem twistedGroupCStarTorusHom_bijective {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    Function.Bijective (twistedGroupCStarTorusHom hθ) ∧
      ∀ x : TorusModel n θ,
        twistedGroupTrace (torusCocycle θ) (twistedGroupCStarTorusHom hθ x) = torusTrace n θ x := by
  let φ := twistedGroupCStarTorusHom hθ
  have hmono_phase : ∀ k : Fin n → ℤ, ∃ c : Circle,
      φ (torusMonomial n θ k) =
        (c : ℂ) • (twistedLeftRegular (torusCocycle θ) (Multiplicative.ofAdd k) : _) := fun k ↦ by
    rw [map_torusMonomial φ _ (twistedGroupCStarTorusHom_gen hθ) k]
    exact twistedLeftRegular_torus_monomial_phase θ k
  have htr : ∀ x : TorusModel n θ, twistedGroupTrace (torusCocycle θ) (φ x) = torusTrace n θ x := by
    intro x; refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨p, hp⟩ := torusMonomial_dense θ x (half_pos hε)
    let s : TorusModel n θ := p.sum fun k c ↦ c • torusMonomial n θ k
    have hmono : ∀ k : Fin n → ℤ,
        twistedGroupTrace (torusCocycle θ) (φ (torusMonomial n θ k)) =
          torusTrace n θ (torusMonomial n θ k) := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; rw [torusMonomial_zero, map_one, twistedGroupTrace_one, torusTrace_one]
      · obtain ⟨c, hc⟩ := hmono_phase k
        have hk' : Multiplicative.ofAdd k ≠ 1 := fun h1 ↦ hk (by simpa using h1)
        rw [hc, map_smul, twistedGroupTrace_leftRegular]
        simp [hk', torusTrace_monomial_eq_zero θ hk]
    have hs : twistedGroupTrace (torusCocycle θ) (φ s) = torusTrace n θ s := by
      simp only [s, Finsupp.sum, map_sum, map_smul, hmono]
    have hbound : ∀ y : TorusModel n θ, ‖twistedGroupTrace (torusCocycle θ) (φ y)‖ ≤ ‖y‖ := by
      intro y; rw [twistedGroupTrace_apply]
      calc ‖⟪groupDelta (1 : Multiplicative (Fin n → ℤ)),
              TwistedGroupCStar.val (torusCocycle θ) (φ y) (groupDelta 1)⟫_ℂ‖
          ≤ ‖groupDelta (1 : Multiplicative (Fin n → ℤ))‖ *
              ‖TwistedGroupCStar.val (torusCocycle θ) (φ y) (groupDelta 1)‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * (‖TwistedGroupCStar.val (torusCocycle θ) (φ y)‖ * 1) := by
            rw [norm_groupDelta]
            exact mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_groupDelta])) zero_le_one
        _ ≤ ‖y‖ := by
            rw [one_mul, mul_one]
            exact (NonUnitalStarAlgHom.norm_apply_le
              (TwistedGroupCStar.val (torusCocycle θ)).toNonUnitalStarAlgHom (φ y)).trans
              (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom y)
    rw [dist_eq_norm, show twistedGroupTrace (torusCocycle θ) (φ x) - torusTrace n θ x =
        twistedGroupTrace (torusCocycle θ) (φ (x - s)) - torusTrace n θ (x - s) by
      rw [map_sub, map_sub, map_sub, hs]; ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hbound _) (norm_torusTrace_le n θ _)).trans
      ((add_le_add hp.le hp.le).trans_eq (add_halves ε)))
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hmat : ∀ k l : Fin n → ℤ,
        ⟪torusRep n θ (torusMonomial n θ k) (torusVacuum n),
          torusRep n θ x (torusRep n θ (torusMonomial n θ l) (torusVacuum n))⟫_ℂ = 0 := fun k l ↦ by
      calc ⟪torusRep n θ (torusMonomial n θ k) (torusVacuum n),
              torusRep n θ x (torusRep n θ (torusMonomial n θ l) (torusVacuum n))⟫_ℂ
          = ⟪torusVacuum n, (torusRep n θ (torusMonomial n θ k)).adjoint
              (torusRep n θ x (torusRep n θ (torusMonomial n θ l) (torusVacuum n)))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = torusTrace n θ (star (torusMonomial n θ k) * x * torusMonomial n θ l) := by
              rw [torusTrace_apply, map_mul, map_mul, ContinuousLinearMap.mul_def,
                ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        _ = 0 := by rw [← htr, map_mul φ, map_mul φ, hx, mul_zero, zero_mul, map_zero]
    have hrep_m : ∀ l : Fin n → ℤ,
        torusRep n θ x (torusRep n θ (torusMonomial n θ l) (torusVacuum n)) = 0 := fun l ↦
      torusMonomial_vacuum_total _ fun k ↦ hmat k l
    have hstar : star x = 0 := torusRep_injective n θ (by
      rw [map_zero]; ext ξ; rw [zero_apply]
      refine torusMonomial_vacuum_total (θ := θ) _ fun l ↦ ?_
      rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        hrep_m l, inner_zero_left])
    simpa using congrArg star hstar
  have hsurj : Function.Surjective φ := fun b ↦ by
    have hmem : b.1 ∈ ((TwistedGroupCStar.val (torusCocycle θ)).comp φ).range :=
      StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun _ hx ↦ by
        rcases hx with ⟨g, rfl⟩
        obtain ⟨c, hc⟩ := hmono_phase (Multiplicative.toAdd g)
        refine ⟨((c⁻¹ : Circle) : ℂ) • torusMonomial n θ (Multiplicative.toAdd g), ?_⟩
        change TwistedGroupCStar.val (torusCocycle θ) (φ _) = _
        rw [map_smul, hc, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
        exact val_twistedLeftRegular (torusCocycle θ) g)
        (StarAlgHom.isClosed_range _) b.2
    rcases hmem with ⟨a, ha⟩
    exact ⟨a, TwistedGroupCStar.val_injective (torusCocycle θ) ha⟩
  exact ⟨⟨hinj, hsurj⟩, htr⟩

/-- Canonical $*$-isomorphism `TorusModel n θ ≃⋆ₐ[ℂ] TwistedGroupCStar (Multiplicative (Fin n → ℤ))
(torusCocycle θ)` for every alternating matrix `θ`. -/
noncomputable def twistedGroupCStarTorusEquiv {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    TorusModel n θ ≃⋆ₐ[ℂ]
      TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) :=
  StarAlgEquiv.ofBijective (twistedGroupCStarTorusHom hθ)
    (twistedGroupCStarTorusHom_bijective hθ).1

/-- `twistedGroupCStarTorusEquiv` sends the $j$-th `torusGen` to `twistedLeftRegular` of $e_j$. -/
theorem twistedGroupCStarTorusEquiv_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (j : Fin n) :
    twistedGroupCStarTorusEquiv hθ (torusGen n θ j : TorusModel n θ) =
      (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _) :=
  twistedGroupCStarTorusHom_gen hθ j

/-- **Identification of $C^*_r(\mathbb{Z}^n, \omega_\theta)$ as the universal noncommutative torus
$A_\theta$ with its canonical tracial state.** -/
theorem twistedGroupCStar_torus_isNoncommutativeTorus {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) :
    IsNoncommutativeTorus θ (TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ)) ∧
      IsCanonicalTorusTrace
        (fun j : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j))
        (twistedGroupTrace (torusCocycle θ)) := by
  have hmodel : IsNoncommutativeTorus θ (TorusModel n θ) :=
    ⟨torusGen n θ, torusGen_twist hθ, fun B _ v hv ↦ by
      obtain ⟨φ, hφ⟩ := torusModel_exists_lift hθ v hv
      exact ⟨φ, hφ, fun ψ hψ ↦ torusModel_ext fun j ↦ (hψ j).trans (hφ j).symm⟩⟩
  refine ⟨hmodel.of_starAlgEquiv (twistedGroupCStarTorusEquiv hθ),
    twistedGroupTrace_isTracialState (torusCocycle θ), fun k hk ↦ ?_⟩
  obtain ⟨c, hc⟩ := twistedLeftRegular_torus_monomial_phase θ k
  have hk' : Multiplicative.ofAdd k ≠ 1 := fun h1 ↦ hk (by simpa using h1)
  rw [hc, map_smul, twistedGroupTrace_leftRegular]; simp [hk']

/-- Universal property of $C^*_r(\mathbb{Z}^n, \omega_\theta)$ with respect to the canonical
lattice generators `twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)`. -/
theorem twistedGroupCStar_torus_existsUnique_lift {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {D : Type} [CStarAlgebra D] (v : Fin n → unitary D)
    (hv : IsTwistedUnitaryFamily θ v) :
    ∃! φ : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ) →⋆ₐ[ℂ] D,
      ∀ j : Fin n, φ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _) = (v j : D) := by
  let e := twistedGroupCStarTorusEquiv hθ
  obtain ⟨φ₀, hφ₀⟩ := torusModel_exists_lift hθ v hv
  refine ⟨φ₀.comp e.symm.toStarAlgHom, fun j ↦ ?_, fun ψ hψ ↦ ?_⟩
  · change φ₀ (e.symm (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _)) = (v j : D)
    rw [← twistedGroupCStarTorusEquiv_gen hθ j, e.symm_apply_apply, hφ₀ j]
  · have hcomp : ψ.comp e.toStarAlgHom = φ₀ := torusModel_ext fun j ↦ by
      change ψ (e (torusGen n θ j : _)) = φ₀ (torusGen n θ j : _)
      rw [twistedGroupCStarTorusEquiv_gen hθ j, hψ j, hφ₀ j]
    exact StarAlgHom.ext fun a ↦ by
      have := DFunLike.congr_fun hcomp (e.symm a)
      simpa using this

/-! ### Section 2: Trace Uniqueness and Noncommutative Torus Symmetries -/

/-- Pullback of a positive linear functional along a unital $*$-homomorphism. -/
private noncomputable def positiveLinearMapPullback {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (τ.toLinearMap.comp φ.toLinearMap) fun x hx ↦ by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    change 0 ≤ τ (φ (star y * y))
    rw [map_mul, map_star]
    exact τ.map_nonneg (star_mul_self_nonneg (φ y))

/-- Uniqueness of the canonical torus trace on any unital $C^*$-algebra universally generated by a
$\theta$-twisted unitary family `u`. -/
theorem canonicalTrace_eq_of_isCanonicalTorusTrace.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {u : Fin n → unitary A} (hu : IsTwistedUnitaryFamily θ u)
    (huniv : ∀ (B : Type u) [CStarAlgebra B] (v : Fin n → unitary B),
      IsTwistedUnitaryFamily θ v → ∃! φ : A →⋆ₐ[ℂ] B, ∀ j, φ (u j : A) = (v j : B))
    {τ₁ τ₂ : A →ₚ[ℂ] ℂ} (h₁ : IsCanonicalTorusTrace u τ₁) (h₂ : IsCanonicalTorusTrace u τ₂) :
    τ₁ = τ₂ := by
  obtain ⟨φ, hφ⟩ := torusModel_exists_lift hθ u hu
  have hsurj : Function.Surjective φ := by
    let uR : Fin n → unitary φ.range := fun j ↦
      ⟨⟨(u j : A), ⟨torusGen n θ j, hφ j⟩⟩, Subtype.ext (u j).2.1, Subtype.ext (u j).2.2⟩
    obtain ⟨ψ, hψ, _⟩ := huniv φ.range uR (fun j k ↦ Subtype.ext (hu j k))
    obtain ⟨_, _, huniq⟩ := huniv A u hu
    have hid : φ.range.subtype.comp ψ = StarAlgHom.id ℂ A :=
      (huniq (φ.range.subtype.comp ψ) fun j ↦ congrArg Subtype.val (hψ j)).trans
        (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
    intro a; have ha : φ.range.subtype (ψ a) = a := DFunLike.congr_fun hid a
    exact ha ▸ (ψ a).2
  have hEq : ∀ x : TorusModel n θ, τ₁ (φ x) = τ₂ (φ x) := fun x ↦ by
    refine (isClosed_eq ((PositiveContinuousLinearMap.ofClass τ₁).continuous.comp
        (continuous_starAlgHom φ))
      ((PositiveContinuousLinearMap.ofClass τ₂).continuous.comp
        (continuous_starAlgHom φ))).closure_subset ?_
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨p, hp⟩ := torusMonomial_dense θ x hε
    refine ⟨p.sum fun k c ↦ c • torusMonomial n θ k, ?_, by simpa [dist_eq_norm] using hp⟩
    change τ₁ (φ (∑ k ∈ p.support, p k • torusMonomial n θ k)) =
      τ₂ (φ (∑ k ∈ p.support, p k • torusMonomial n θ k))
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    by_cases hk : k = 0
    · subst hk; rw [torusMonomial_zero, map_one, h₁.1.1, h₂.1.1]
    · rw [map_torusMonomial φ u hφ k, h₁.2 k hk, h₂.2 k hk]
  ext a; obtain ⟨x, rfl⟩ := hsurj a; exact hEq x

private lemma unitary_comm_inv_right {A : Type*} [CStarAlgebra A] {u v : unitary A} {z : ℂ}
    (h : (u : A) * (v : A) = z • ((v : A) * (u : A))) (hz : z ≠ 0) :
    (u : A) * ((v⁻¹ : unitary A) : A) = z⁻¹ • (((v⁻¹ : unitary A) : A) * (u : A)) := by
  have h1 : ((v⁻¹ : unitary A) : A) * ((u : A) * (v : A)) * ((v⁻¹ : unitary A) : A) =
      z • (((v⁻¹ : unitary A) : A) * ((v : A) * (u : A)) * ((v⁻¹ : unitary A) : A)) := by
    rw [h, mul_smul_comm, smul_mul_assoc]
  have hvv : (v : A) * ((v⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have hvv' : ((v⁻¹ : unitary A) : A) * (v : A) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  rw [mul_assoc ((v⁻¹ : unitary A) : A), mul_assoc (u : A), hvv, mul_one,
    ← mul_assoc ((v⁻¹ : unitary A) : A), hvv', one_mul] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hz, one_smul]

private lemma unitary_comm_inv_left {A : Type*} [CStarAlgebra A] {u v : unitary A} {z : ℂ}
    (h : (u : A) * (v : A) = z • ((v : A) * (u : A))) (hz : z ≠ 0) :
    ((u⁻¹ : unitary A) : A) * (v : A) = z⁻¹ • ((v : A) * ((u⁻¹ : unitary A) : A)) := by
  have h1 : ((u⁻¹ : unitary A) : A) * ((u : A) * (v : A)) * ((u⁻¹ : unitary A) : A) =
      z • (((u⁻¹ : unitary A) : A) * ((v : A) * (u : A)) * ((u⁻¹ : unitary A) : A)) := by
    rw [h, mul_smul_comm, smul_mul_assoc]
  have huu : (u : A) * ((u⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have huu' : ((u⁻¹ : unitary A) : A) * (u : A) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  rw [← mul_assoc ((u⁻¹ : unitary A) : A), huu', one_mul,
    mul_assoc ((u⁻¹ : unitary A) : A), mul_assoc (v : A), huu, mul_one] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hz, one_smul]

private lemma isTwistedUnitaryFamily_signPerm {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    {B : Type*} [CStarAlgebra B] {v : Fin n → unitary B} (hv : IsTwistedUnitaryFamily θ v)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    IsTwistedUnitaryFamily
      (Matrix.of fun i j ↦ (if ε i then (1 : ℝ) else -1) * (if ε j then 1 else -1) *
        θ (σ i) (σ j))
      (fun j ↦ if ε j then v (σ j) else (v (σ j))⁻¹) := fun i j ↦ by
  have hbij := hv (σ i) (σ j)
  have hne : Complex.exp (2 * Real.pi * Complex.I * θ (σ i) (σ j)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_inv : (Complex.exp (2 * Real.pi * Complex.I * θ (σ i) (σ j)))⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I * (-(θ (σ i) (σ j)))) := by
    rw [← Complex.exp_neg]; congr 1; ring
  cases hεi : ε i <;> cases hεj : ε j
  · simpa [hεi, hεj, inv_inv] using
      unitary_comm_inv_right (unitary_comm_inv_left hbij hne) (inv_ne_zero hne)
  · simpa [hεi, hεj, hexp_inv] using unitary_comm_inv_left hbij hne
  · simpa [hεi, hεj, hexp_inv] using unitary_comm_inv_right hbij hne
  · simpa [hεi, hεj] using hbij

/-- **Integer-shift symmetry $A_{\theta_1} \simeq A_{\theta_2}$**: if $\theta_1 - \theta_2$ has
integer entries, universal models $A_{\theta_1}$ and $A_{\theta_2}$ are canonically $*$-isomorphic,
preserving generators and canonical torus traces. -/
theorem starAlgEquiv_of_int_shift.{u} {n : ℕ} {θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ}
    (hθ₁ : θ₁.IsAlternating) (hint : ∀ i j, ∃ m : ℤ, θ₁ i j - θ₂ i j = m)
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    {u : Fin n → unitary A} (hu : IsTwistedUnitaryFamily θ₁ u)
    (hunivA : ∀ (D : Type u) [CStarAlgebra D] (w : Fin n → unitary D),
      IsTwistedUnitaryFamily θ₁ w → ∃! φ : A →⋆ₐ[ℂ] D, ∀ j, φ (u j : A) = (w j : D))
    {v : Fin n → unitary B} (hv : IsTwistedUnitaryFamily θ₂ v)
    (hunivB : ∀ (D : Type u) [CStarAlgebra D] (w : Fin n → unitary D),
      IsTwistedUnitaryFamily θ₂ w → ∃! φ : B →⋆ₐ[ℂ] D, ∀ j, φ (v j : B) = (w j : D)) :
    ∃ e : A ≃⋆ₐ[ℂ] B, (∀ j, e (u j : A) = (v j : B)) ∧
      ∀ [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
        (τA : A →ₚ[ℂ] ℂ) (τB : B →ₚ[ℂ] ℂ),
        IsCanonicalTorusTrace u τA → IsCanonicalTorusTrace v τB → ∀ a, τB (e a) = τA a := by
  have hph : ∀ i j, Complex.exp (2 * Real.pi * Complex.I * θ₁ i j) =
      Complex.exp (2 * Real.pi * Complex.I * θ₂ i j) := fun i j ↦ by
    obtain ⟨m, hm⟩ := hint i j
    change torusPhase (θ₁ i j) = torusPhase (θ₂ i j)
    rw [show θ₁ i j = θ₂ i j + (m : ℝ) by linarith, torusPhase_add, torusPhase_int, mul_one]
  have hv₁ : IsTwistedUnitaryFamily θ₁ v := fun i j ↦ by rw [hph]; exact hv i j
  have hu₂ : IsTwistedUnitaryFamily θ₂ u := fun i j ↦ by rw [← hph]; exact hu i j
  obtain ⟨φ, hφ, _⟩ := hunivA B v hv₁; obtain ⟨ψ, hψ, _⟩ := hunivB A u hu₂
  have hψφ : ψ.comp φ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, huniq⟩ := hunivA A u hu
    exact (huniq (ψ.comp φ) fun j ↦ by simp [hφ j, hψ j]).trans
      (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
  have hφψ : φ.comp ψ = StarAlgHom.id ℂ B := by
    obtain ⟨_, _, huniq⟩ := hunivB B v hv
    exact (huniq (φ.comp ψ) fun j ↦ by simp [hψ j, hφ j]).trans
      (huniq (StarAlgHom.id ℂ B) fun _ ↦ rfl).symm
  let e : A ≃⋆ₐ[ℂ] B :=
    { toFun := φ, invFun := ψ, left_inv := DFunLike.congr_fun hψφ,
      right_inv := DFunLike.congr_fun hφψ, map_mul' := φ.map_mul', map_add' := φ.map_add',
      map_smul' := map_smul φ, map_star' := φ.map_star' }
  refine ⟨e, hφ, fun τA τB hτA hτB a ↦ ?_⟩
  let τA' : A →ₚ[ℂ] ℂ := positiveLinearMapPullback e.toStarAlgHom τB
  have hτA' : IsCanonicalTorusTrace u τA' := by
    refine ⟨⟨by change τB (e 1) = 1; rw [map_one, hτB.1.1],
      fun x y ↦ by change τB (e (x * y)) = τB (e (y * x)); rw [map_mul e, map_mul e, hτB.1.2]⟩,
      fun k hk ↦ ?_⟩
    change τB (e ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A)) = 0
    have hev : e ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A) =
        ((List.ofFn fun j : Fin n ↦ (v j ^ k j : unitary B)).prod : B) := by
      rw [unitary_list_prod_val, unitary_list_prod_val, List.map_ofFn, List.map_ofFn,
        map_list_prod, List.map_ofFn]
      congr 1; apply List.ofFn_inj.mpr; funext j
      have h1 : Unitary.mapStarAlgHom e.toStarAlgHom (u j) = v j := Subtype.ext (hφ j)
      change ((Unitary.mapStarAlgHom e.toStarAlgHom (u j ^ k j) : unitary B) : B) = _
      rw [map_zpow, h1]; rfl
    rw [hev]; exact hτB.2 k hk
  exact DFunLike.congr_fun (canonicalTrace_eq_of_isCanonicalTorusTrace hθ₁ hu hunivA hτA' hτA) a

/-- **Signed permutation symmetry $A_{\theta'} \simeq A_\theta$**: for $\sigma \in S_n$ and signs
$\varepsilon : \mathrm{Fin}\,n \to \mathrm{Bool}$, with
$\theta'_{ij} = \varepsilon_i \varepsilon_j \theta_{\sigma(i), \sigma(j)}$, universal models
$A_{\theta'}$ and $A_\theta$ are canonically $*$-isomorphic via $u_j \mapsto v_{\sigma(j)}^{\pm 1}$,
preserving canonical torus traces. -/
theorem starAlgEquiv_signPerm.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    {u : Fin n → unitary A}
    (hu : IsTwistedUnitaryFamily
      (Matrix.of fun i j ↦ (if ε i then (1 : ℝ) else -1) * (if ε j then 1 else -1) *
        θ (σ i) (σ j)) u)
    (hunivA : ∀ (D : Type u) [CStarAlgebra D] (w : Fin n → unitary D),
      IsTwistedUnitaryFamily
        (Matrix.of fun i j ↦ (if ε i then (1 : ℝ) else -1) * (if ε j then 1 else -1) *
          θ (σ i) (σ j)) w → ∃! φ : A →⋆ₐ[ℂ] D, ∀ j, φ (u j : A) = (w j : D))
    {v : Fin n → unitary B} (hv : IsTwistedUnitaryFamily θ v)
    (hunivB : ∀ (D : Type u) [CStarAlgebra D] (w : Fin n → unitary D),
      IsTwistedUnitaryFamily θ w → ∃! φ : B →⋆ₐ[ℂ] D, ∀ j, φ (v j : B) = (w j : D)) :
    ∃ e : A ≃⋆ₐ[ℂ] B,
      (∀ j, e (u j : A) = ((if ε j then v (σ j) else (v (σ j))⁻¹ : unitary B) : B)) ∧
      ∀ [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
        (τA : A →ₚ[ℂ] ℂ) (τB : B →ₚ[ℂ] ℂ),
        IsCanonicalTorusTrace u τA → IsCanonicalTorusTrace v τB → ∀ a, τB (e a) = τA a := by
  let θ' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    (if ε i then (1 : ℝ) else -1) * (if ε j then 1 else -1) * θ (σ i) (σ j)
  have hθ' : θ'.IsAlternating := Matrix.isAlternating_iff.mpr
    ⟨Matrix.ext fun i j ↦ by simp only [Matrix.transpose_apply, Matrix.neg_apply, θ',
      Matrix.of_apply, hθ.apply_symm (σ j) (σ i)]; ring,
     fun i ↦ by simp [θ', hθ.diag_eq_zero]⟩
  let wB : Fin n → unitary B := fun j ↦ if ε j then v (σ j) else (v (σ j))⁻¹
  let wA : Fin n → unitary A := fun i ↦ if ε (σ.symm i) then u (σ.symm i) else (u (σ.symm i))⁻¹
  have hwA_mat : (Matrix.of fun i j ↦
      (if ε (σ.symm i) then (1 : ℝ) else -1) * (if ε (σ.symm j) then 1 else -1) *
        θ' (σ.symm i) (σ.symm j)) = θ := by
    ext i j; simp only [Matrix.of_apply, θ', Equiv.apply_symm_apply]
    cases ε (σ.symm i) <;> cases ε (σ.symm j) <;> norm_num
  have hwB : IsTwistedUnitaryFamily θ' wB := isTwistedUnitaryFamily_signPerm hv σ ε
  have hwA : IsTwistedUnitaryFamily θ wA :=
    hwA_mat ▸ isTwistedUnitaryFamily_signPerm hu σ.symm (ε ∘ σ.symm)
  obtain ⟨φ, hφ, _⟩ := hunivA B wB hwB; obtain ⟨ψ, hψ, _⟩ := hunivB A wA hwA
  have hψφ : ψ.comp φ = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, huniq⟩ := hunivA A u hu
    refine (huniq (ψ.comp φ) fun j ↦ ?_).trans (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
    change ψ (φ (u j : A)) = (u j : A); rw [hφ j]
    cases hεj : ε j
    · simp only [wB, hεj, Bool.false_eq_true, ↓reduceIte]
      change ψ (star (v (σ j) : B)) = (u j : A)
      rw [map_star, hψ (σ j)]; simp only [wA, Equiv.symm_apply_apply, hεj, Bool.false_eq_true,
        ↓reduceIte]; exact star_star (u j : A)
    · simp only [wB, hεj, ↓reduceIte]; rw [hψ (σ j)]; simp [wA, hεj]
  have hφψ : φ.comp ψ = StarAlgHom.id ℂ B := by
    obtain ⟨_, _, huniq⟩ := hunivB B v hv
    refine (huniq (φ.comp ψ) fun i ↦ ?_).trans (huniq (StarAlgHom.id ℂ B) fun _ ↦ rfl).symm
    change φ (ψ (v i : B)) = (v i : B); rw [hψ i]
    cases hεi : ε (σ.symm i)
    · simp only [wA, hεi, Bool.false_eq_true, ↓reduceIte]
      change φ (star (u (σ.symm i) : A)) = (v i : B)
      rw [map_star, hφ (σ.symm i)]; simp only [wB, Equiv.apply_symm_apply, hεi, Bool.false_eq_true,
        ↓reduceIte]; exact star_star (v i : B)
    · simp only [wA, hεi, ↓reduceIte]; rw [hφ (σ.symm i)]; simp [wB, hεi]
  let e : A ≃⋆ₐ[ℂ] B :=
    { toFun := φ, invFun := ψ, left_inv := DFunLike.congr_fun hψφ,
      right_inv := DFunLike.congr_fun hφψ, map_mul' := φ.map_mul', map_add' := φ.map_add',
      map_smul' := map_smul φ, map_star' := φ.map_star' }
  refine ⟨e, hφ, fun τA τB hτA hτB a ↦ ?_⟩
  let τA' : A →ₚ[ℂ] ℂ := positiveLinearMapPullback e.toStarAlgHom τB
  have hτA' : IsCanonicalTorusTrace u τA' := by
    refine ⟨⟨by change τB (e 1) = 1; rw [map_one, hτB.1.1],
      fun x y ↦ by change τB (e (x * y)) = τB (e (y * x)); rw [map_mul e, map_mul e, hτB.1.2]⟩,
      fun k hk ↦ ?_⟩
    obtain ⟨ιB, hιB⟩ := torusModel_exists_lift hθ v hv
    let ρ := ιB.comp (twistedGroupCStarTorusEquiv hθ).symm.toStarAlgHom
    have hρ : ∀ i, ρ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen i) : _) = (v i : B) :=
      fun i ↦ by
        change ιB ((twistedGroupCStarTorusEquiv hθ).symm _) = _
        rw [← twistedGroupCStarTorusEquiv_gen hθ i, StarAlgEquiv.symm_apply_apply, hιB i]
    let k' : Fin n → ℤ := fun i ↦ (if ε (σ.symm i) then (1 : ℤ) else -1) * k (σ.symm i)
    let l : List (Fin n × ℤ) := List.ofFn fun j : Fin n ↦ (σ j, (if ε j then (1 : ℤ) else -1) * k j)
    obtain ⟨c, hc⟩ := twistedLeftRegular_list_phase θ l
    obtain ⟨c', hc'⟩ := twistedLeftRegular_torus_monomial_phase θ k'
    have hl_prod : (l.map fun p ↦ torusLatticeGen p.1 ^ p.2).prod = Multiplicative.ofAdd k' := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_list_prod_eq, List.map_map, toAdd_ofAdd]
      simp only [l, List.map_ofFn, List.sum_ofFn, Function.comp_def]
      ext i
      simp only [Finset.sum_apply, toAdd_zpow, toAdd_torusLatticeGen, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, k']
      rw [Finset.sum_eq_single (σ.symm i) (fun j _ hj ↦ by
        have hne : i ≠ σ j := fun h ↦ hj ((Equiv.symm_apply_eq σ).mpr h).symm; simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hk' : k' ≠ 0 := fun h0 ↦ hk (funext fun j ↦ by
      have hj := congrFun h0 (σ j); simp only [k', Equiv.symm_apply_apply, Pi.zero_apply] at hj
      cases hεj : ε j <;> simpa [hεj] using hj)
    have hmap_lhs : e ((List.ofFn fun j : Fin n ↦ (u j ^ k j : unitary A)).prod : A) =
        ρ ((l.map fun p ↦ (twistedLeftRegular (torusCocycle θ) (torusLatticeGen p.1) ^ p.2 :
          unitary _)).prod : _) := by
      rw [unitary_list_prod_val, unitary_list_prod_val, List.map_ofFn, List.map_map,
        map_list_prod, map_list_prod, List.map_ofFn, List.map_map]
      simp only [l, List.map_ofFn, Function.comp_def]
      congr 1; apply List.ofFn_inj.mpr; funext j
      have h1 : Unitary.mapStarAlgHom e.toStarAlgHom (u j) = wB j := Subtype.ext (hφ j)
      have h2 : Unitary.mapStarAlgHom ρ
          (twistedLeftRegular (torusCocycle θ) (torusLatticeGen (σ j))) = v (σ j) :=
        Subtype.ext (hρ (σ j))
      change ((Unitary.mapStarAlgHom e.toStarAlgHom (u j ^ k j) : unitary B) : B) =
        ((Unitary.mapStarAlgHom ρ (twistedLeftRegular _ _ ^ _) : unitary B) : B)
      rw [map_zpow, map_zpow, h1, h2]; cases hεj : ε j <;> simp [wB, hεj]
    have hmap_rhs : ρ ((List.ofFn fun i : Fin n ↦ (twistedLeftRegular (torusCocycle θ)
          (torusLatticeGen i) ^ k' i : unitary _)).prod : _) =
        ((List.ofFn fun i : Fin n ↦ (v i ^ k' i : unitary B)).prod : B) := by
      rw [unitary_list_prod_val, unitary_list_prod_val, List.map_ofFn, List.map_ofFn,
        map_list_prod, List.map_ofFn]
      congr 1; apply List.ofFn_inj.mpr; funext i
      have h2 : Unitary.mapStarAlgHom ρ
          (twistedLeftRegular (torusCocycle θ) (torusLatticeGen i)) = v i := Subtype.ext (hρ i)
      change ((Unitary.mapStarAlgHom ρ (twistedLeftRegular _ _ ^ _) : unitary B) : B) = _
      rw [map_zpow, h2]; rfl
    change τB (e _) = 0; rw [hmap_lhs, hc, hl_prod, map_smul, map_smul]
    have htr_z : τB (ρ (twistedLeftRegular (torusCocycle θ)
        (Multiplicative.ofAdd k') : _)) = 0 := by
      have h0 := hτB.2 _ hk'
      rw [← hmap_rhs, hc', map_smul, map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (Circle.coe_ne_zero c')
    rw [htr_z, smul_zero]
  exact DFunLike.congr_fun (canonicalTrace_eq_of_isCanonicalTorusTrace hθ' hu hunivA hτA' hτA) a

/-- **Flip automorphism of $A_\theta$**: sending $u_j \mapsto u_j^{-1}$ defines a trace-preserving
$*$-automorphism of $A_\theta$ (preserving $\theta$, since $(-1)(-1) = +1$). -/
theorem starAlgEquiv_inv.{u} {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    {A : Type u} [CStarAlgebra A]
    {u : Fin n → unitary A} (hu : IsTwistedUnitaryFamily θ u)
    (huniv : ∀ (D : Type u) [CStarAlgebra D] (w : Fin n → unitary D),
      IsTwistedUnitaryFamily θ w → ∃! φ : A →⋆ₐ[ℂ] D, ∀ j, φ (u j : A) = (w j : D)) :
    ∃ e : A ≃⋆ₐ[ℂ] A, (∀ j, e (u j : A) = ((u j)⁻¹ : unitary A)) ∧
      ∀ [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ),
        IsCanonicalTorusTrace u τ → ∀ a, τ (e a) = τ a := by
  have hθeq : (Matrix.of fun i j : Fin n ↦
      (if (false : Bool) then (1 : ℝ) else -1) * (if (false : Bool) then 1 else -1) *
        θ (Equiv.refl (Fin n) i) (Equiv.refl (Fin n) j)) = θ := by ext i j; simp
  obtain ⟨e, he, htr⟩ := starAlgEquiv_signPerm hθ (Equiv.refl (Fin n)) (fun _ ↦ false)
    (hθeq.symm ▸ hu) (hθeq.symm ▸ huniv) hu huniv
  exact ⟨e, fun j ↦ by simpa using he j, fun τ hτ a ↦ htr τ τ hτ hτ a⟩

/-- **Sign-negation $*$-isomorphism in dimension $2$ ($A_{-\theta} \simeq A_\theta$)**: sending
$u_0 \mapsto v_0$ and $u_1 \mapsto v_1^{-1}$ yields a trace-preserving $\mathbb{C}$-linear
$*$-isomorphism $A_{-\theta} \simeq^{\star}_1 A_\theta$. -/
theorem starAlgEquiv_neg_fin_two.{u} {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θ.IsAlternating)
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    {u : Fin 2 → unitary A} (hu : IsTwistedUnitaryFamily (-θ) u)
    (hunivA : ∀ (D : Type u) [CStarAlgebra D] (w : Fin 2 → unitary D),
      IsTwistedUnitaryFamily (-θ) w → ∃! φ : A →⋆ₐ[ℂ] D, ∀ j, φ (u j : A) = (w j : D))
    {v : Fin 2 → unitary B} (hv : IsTwistedUnitaryFamily θ v)
    (hunivB : ∀ (D : Type u) [CStarAlgebra D] (w : Fin 2 → unitary D),
      IsTwistedUnitaryFamily θ w → ∃! φ : B →⋆ₐ[ℂ] D, ∀ j, φ (v j : B) = (w j : D)) :
    ∃ e : A ≃⋆ₐ[ℂ] B, e (u 0 : A) = (v 0 : B) ∧ e (u 1 : A) = ((v 1)⁻¹ : unitary B) ∧
      ∀ [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
        (τA : A →ₚ[ℂ] ℂ) (τB : B →ₚ[ℂ] ℂ),
        IsCanonicalTorusTrace u τA → IsCanonicalTorusTrace v τB → ∀ a, τB (e a) = τA a := by
  let ε : Fin 2 → Bool := fun i ↦ decide (i = 0)
  have hθeq : (Matrix.of fun i j : Fin 2 ↦
      (if ε i then (1 : ℝ) else -1) * (if ε j then 1 else -1) *
        θ (Equiv.refl (Fin 2) i) (Equiv.refl (Fin 2) j)) = -θ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε, hθ.diag_eq_zero]
  obtain ⟨e, he, htr⟩ := starAlgEquiv_signPerm hθ (Equiv.refl (Fin 2)) ε
    (hθeq.symm ▸ hu) (hθeq.symm ▸ hunivA) hv hunivB
  exact ⟨e, by simpa [ε] using he 0, by simpa [ε] using he 1, htr⟩

/-- **Conjugate-linear $*$-ring isomorphism $C^*_r(\mathbb{Z}^n, \omega_{-\theta}) \simeq^{\star}
C^*_r(\mathbb{Z}^n, \omega_\theta)$** in every dimension $n$, induced by pointwise complex
conjugation on $\ell^2(\mathbb{Z}^n, \mathbb{C})$. -/
theorem starRingEquiv_neg {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ e : TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle (-θ)) ≃⋆+*
        TwistedGroupCStar (Multiplicative (Fin n → ℤ)) (torusCocycle θ),
      (∀ g, e (twistedLeftRegular (torusCocycle (-θ)) g : _) =
        (twistedLeftRegular (torusCocycle θ) g : _)) ∧
      ∀ a, twistedGroupTrace (torusCocycle θ) (e a) =
        star (twistedGroupTrace (torusCocycle (-θ)) a) := by
  let G := Multiplicative (Fin n → ℤ)
  have hmemJ : ∀ f : lp (fun _ : G ↦ ℂ) 2, Memℓp (fun x ↦ star (f x)) 2 := fun f ↦ by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hpos]; exact ((lp.memℓp f).summable hpos).congr fun x ↦ by simp
  let J : lp (fun _ : G ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    { toFun := fun f ↦ ⟨fun x ↦ star (f x), hmemJ f⟩
      invFun := fun f ↦ ⟨fun x ↦ star (f x), hmemJ f⟩
      left_inv := fun f ↦ by ext x; exact star_star _
      right_inv := fun f ↦ by ext x; exact star_star _
      map_add' := fun _ _ ↦ by ext x; exact star_add _ _
      map_smul' := fun _ _ ↦ by ext x; exact star_mul' _ _
      norm_map' := fun f ↦ by
        have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
        dsimp only; rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
        congr 1; funext x; change ‖star (f x)‖ ^ _ = _; rw [norm_star] }
  let Jclm : lp (fun _ : G ↦ ℂ) 2 →L⋆[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    J.toLinearIsometry.toContinuousLinearMap
  have hJJ : ∀ f, Jclm (Jclm f) = f := J.left_inv
  have hJinner : ∀ f g, ⟪Jclm f, Jclm g⟫_ℂ = star ⟪f, g⟫_ℂ := fun f g ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_star]
    congr 1; funext x
    simp only [RCLike.inner_apply]
    change star (g x) * starRingEnd ℂ (star (f x)) = star (g x * starRingEnd ℂ (f x))
    rw [star_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  let conjJ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) ≃⋆+*
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { toFun := fun T ↦ Jclm.comp (T.comp Jclm), invFun := fun T ↦ Jclm.comp (T.comp Jclm)
      left_inv := fun T ↦ ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.comp_apply, hJJ]
      right_inv := fun T ↦ ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.comp_apply, hJJ]
      map_mul' := fun S T ↦ ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hJJ]
      map_add' := fun S T ↦ ContinuousLinearMap.ext fun f ↦ by
        simp only [ContinuousLinearMap.comp_apply, add_apply, map_add]
      map_star' := fun T ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
        simp only [ContinuousLinearMap.comp_apply]
        rw [← hJJ y, hJinner, ContinuousLinearMap.adjoint_inner_left, ← hJinner, hJJ, hJJ] }
  have hconj_smul : ∀ (c : ℂ) (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2),
      conjJ (c • T) = star c • conjJ T := fun c T ↦ ContinuousLinearMap.ext fun f ↦ by
    change Jclm ((c • T) (Jclm f)) = star c • Jclm (T (Jclm f))
    rw [smul_apply, map_smulₛₗ, Complex.star_def]
  have hcoc_neg : ∀ (θ₀ : Matrix (Fin n) (Fin n) ℝ) (g h : G),
      star ((torusCocycle (-θ₀) g h : Circle) : ℂ) = ((torusCocycle θ₀ g h : Circle) : ℂ) :=
    fun θ₀ g h ↦ by
      rw [torusCocycle_neg, Circle.coe_inv_eq_conj, Complex.star_def, starRingEnd_self_apply]
  have hconj_gen : ∀ (θ₀ : Matrix (Fin n) (Fin n) ℝ) (g : G),
      conjJ (twistedLeftRegularCLM (torusCocycle (-θ₀)) g) =
        twistedLeftRegularCLM (torusCocycle θ₀) g := fun θ₀ g ↦ by
    ext f x
    change star (((torusCocycle (-θ₀) g (g⁻¹ * x) : Circle) : ℂ) * star (f (g⁻¹ * x))) =
      ((torusCocycle θ₀ g (g⁻¹ * x) : Circle) : ℂ) * f (g⁻¹ * x)
    rw [star_mul, star_star, mul_comm, hcoc_neg]
  have hcont : Continuous conjJ := Metric.continuous_iff.mpr fun T ε hε ↦ ⟨ε, hε, fun S hST ↦ by
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (S - T)) fun f ↦ ?_)
      (by rwa [← dist_eq_norm])
    change ‖J ((S - T) (J f))‖ ≤ ‖S - T‖ * ‖f‖
    rw [J.norm_map]; exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [J.norm_map])⟩
  have hmem : ∀ (θ₁ θ₂ : Matrix (Fin n) (Fin n) ℝ), θ₂ = -θ₁ →
      ∀ T ∈ twistedGroupSubalgebra G (torusCocycle θ₁),
        conjJ T ∈ twistedGroupSubalgebra G (torusCocycle θ₂) := fun θ₁ θ₂ h12 T hT ↦ by
    subst h12
    let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
      { carrier := {A | conjJ A ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))}
        add_mem' := fun {a b} ha hb ↦ by
          change conjJ (a + b) ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))
          rw [map_add]; exact add_mem ha hb
        one_mem' := by
          change conjJ 1 ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))
          rw [map_one]; exact one_mem _
        mul_mem' := fun {a b} ha hb ↦ by
          change conjJ (a * b) ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))
          rw [map_mul]; exact mul_mem ha hb
        algebraMap_mem' := fun c ↦ by
          change conjJ (algebraMap ℂ _ c) ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))
          rw [Algebra.algebraMap_eq_smul_one, hconj_smul, map_one]
          exact Subalgebra.smul_mem _ (one_mem _) _
        star_mem' := fun {a} ha ↦ by
          change conjJ (star a) ∈ twistedGroupSubalgebra G (torusCocycle (-θ₁))
          rw [map_star]; exact star_mem ha }
    have hsub : StarAlgebra.adjoin ℂ (Set.range (twistedLeftRegularCLM (torusCocycle θ₁))) ≤ S :=
      StarAlgebra.adjoin_le fun _ hx ↦ by
        rcases hx with ⟨g, rfl⟩
        change conjJ (twistedLeftRegularCLM (torusCocycle θ₁) g) ∈
          twistedGroupSubalgebra G (torusCocycle (-θ₁))
        have hgen : conjJ (twistedLeftRegularCLM (torusCocycle θ₁) g) =
            twistedLeftRegularCLM (torusCocycle (-θ₁)) g := by
          simpa only [neg_neg] using hconj_gen (-θ₁) g
        rw [hgen]
        exact twistedLeftRegularCLM_mem_twistedGroupSubalgebra (torusCocycle (-θ₁)) g
    exact ((isClosed_twistedGroupSubalgebra (torusCocycle (-θ₁))).preimage
      hcont).closure_subset_iff.mpr hsub hT
  refine ⟨{ toFun := fun a ↦ ⟨conjJ a.1, hmem (-θ) θ (neg_neg θ).symm a.1 a.2⟩
            invFun := fun b ↦ ⟨conjJ b.1, hmem θ (-θ) rfl b.1 b.2⟩
            left_inv := fun a ↦ Subtype.ext (conjJ.left_inv a.1)
            right_inv := fun b ↦ Subtype.ext (conjJ.right_inv b.1)
            map_mul' := fun a b ↦ Subtype.ext (map_mul conjJ a.1 b.1)
            map_add' := fun a b ↦ Subtype.ext (map_add conjJ a.1 b.1)
            map_star' := fun a ↦ Subtype.ext (map_star conjJ a.1) },
    fun g ↦ TwistedGroupCStar.val_injective (torusCocycle θ) (hconj_gen θ g), fun a ↦ ?_⟩
  have hJd : Jclm (groupDelta (1 : G)) = groupDelta (1 : G) := by
    classical ext x; rw [groupDelta_eq_single]
    change star ((lp.single (E := fun _ : G ↦ ℂ) 2 (1 : G) (1 : ℂ)) x) = _
    rw [lp.single_apply, Pi.single_apply]; split_ifs <;> simp
  change ⟪groupDelta (1 : G), Jclm (a.1 (Jclm (groupDelta (1 : G))))⟫_ℂ =
    star ⟪groupDelta (1 : G), a.1 (groupDelta (1 : G))⟫_ℂ
  rw [hJd, ← hJd, hJinner, hJd]

/-- **Sharpness counterexample**: sending $u_j \mapsto u_j^{-1}$ preserves $\theta$ rather than
negating it; at $\theta_{01} = 1/4$ in $C^*_r(\mathbb{Z}^2, \omega_\theta)$, the inverted family
$j \mapsto u_j^{-1}$ is **not** $(-\theta)$-twisted. -/
theorem not_isTwistedUnitaryFamily_neg_inv :
    let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 4 : ℝ))
    let u := fun j : Fin 2 ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)
    θ.IsAlternating ∧ ¬ IsTwistedUnitaryFamily (-θ) (fun j ↦ (u j)⁻¹) := by
  dsimp only
  let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 4 : ℝ))
  have hθ : θ.IsAlternating := Matrix.isAlternating_ofStrictUpper _
  let u := fun j : Fin 2 ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen j)
  refine ⟨hθ, fun hneg ↦ ?_⟩
  have hu := twistedLeftRegular_torus_isTwistedUnitaryFamily hθ
  have hpos := unitary_comm_inv_right (unitary_comm_inv_left (hu 0 1) (Complex.exp_ne_zero _))
    (inv_ne_zero (Complex.exp_ne_zero _))
  rw [inv_inv] at hpos
  have heq := (hneg 0 1).symm.trans hpos
  have h01 : θ 0 1 = 1 / 4 := Matrix.ofStrictUpper_apply_of_lt _ ⟨(0, 1), by decide⟩
  have hne_z : Complex.exp (2 * Real.pi * Complex.I * ((-θ) 0 1 : ℝ)) ≠
      Complex.exp (2 * Real.pi * Complex.I * (θ 0 1 : ℝ)) := by
    simp only [Matrix.neg_apply, h01]
    have hL : Complex.exp (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ) : ℝ)) = -Complex.I := by
      rw [show (2 * Real.pi * Complex.I * (-(1 / 4 : ℝ) : ℝ)) = -(Real.pi / 2 * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hR : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℝ)) = Complex.I := by
      rw [show (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℝ)) = Real.pi / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    rw [hL, hR]; intro hI; have := congrArg Complex.im hI; norm_num at this
  have hzero : (Complex.exp (2 * Real.pi * Complex.I * ((-θ) 0 1 : ℝ)) -
      Complex.exp (2 * Real.pi * Complex.I * (θ 0 1 : ℝ))) •
        ((((u 1)⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle θ)) *
          (((u 0)⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle θ))) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact heq
  have hunit_ne : (((u 1)⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle θ)) *
      (((u 0)⁻¹ : unitary _) : TwistedGroupCStar _ (torusCocycle θ)) ≠ 0 := fun h0 ↦ by
    have hmul : (((u 0 : TwistedGroupCStar _ (torusCocycle θ)) * (u 1 : _)) *
        ((((u 1)⁻¹ : unitary _) : _) * (((u 0)⁻¹ : unitary _) : _))) = 1 := by
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← Submonoid.coe_mul, mul_assoc (u 0),
        ← mul_assoc (u 1), mul_inv_cancel, one_mul, mul_inv_cancel, OneMemClass.coe_one]
    rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  exact hne_z (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hunit_ne))

end TorusIdentification

end CStarAlgebra
