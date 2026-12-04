/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RingTheory.Nakayama
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.AdaptedTraceBasis

/-!
# Ribet's Proposition 2.1 and Non-Split Residual Cohomology Classes

This module proves K. A. Ribet's non-split residual extension theorem from *A modular construction
of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$* (Invent. Math. 34, 1976, Proposition 2.1,
pp. 151--162), building atop the $g_0$-adapted diagonal integrality and generalized matrix algebra
foundations in `AdaptedTraceBasis`
(Bellaiche--Chenevier, Asterisque 324, 2009, Section 1.5).

## Main definitions and results

* `IsRepInvariant`, `IsIrreducibleGl2`,
  `exists_offDiag_ne_zero_of_isIrreducibleGl2`: Generic $K$-irreducibility criterion ensuring both
  off-diagonal corner submodules $B$ and $C$ are non-zero.
* `nontrivial_quotient_of_fg_le_jacobson`,
  `ribetUpperQuotient_nontrivial`: Nakayama non-vanishing $B / \mathfrak{m}B \ne 0$ over any local
  ring $(R, \mathfrak{m})$.
* `ribetResChar0`, `ribetResChar1`, `ribetCocycle`,
  `ribetCohomologyClass`, `ribetCohomologyClass_eq_zero_iff`, `ribetCohomologyClass_ne_zero`,
  `ribetCohomologyClass_ne_zero_of_isIrreducibleGl2`: **Ribet's Proposition 2.1 (Local Ring Form)**
  proving $[c] \ne 0$ in $H^1(G, (B/\mathfrak{m}B)(\bar{\chi}_1\bar{\chi}_2^{-1}))$.
* `ribetUpperEquivSelfOfPir`,
  `quotientIdealSmulEquivOfEquivSelf`, `ribetDvrCohomologyClass`,
  `ribetDvrCohomologyClass_ne_zero`, `ribetDvrCohomologyClass_ne_zero_of_isIrreducibleGl2`:
  **Ribet's Proposition 2.1 (DVR Form)** proving $B \simeq_R R$ automatically and constructing a
  provably non-zero class in $H^1(G, (R/\mathfrak{m}_R)(\bar{\chi}_1\bar{\chi}_2^{-1}))$.
* `dihedralRibetHom`, `dihedralRibet_isIrreducibleGl2`,
  `dihedralRibet_dvrClass_ne_zero`, `ribetUpper_and_class_zero_of_upper_zero`,
  `diagSharpnessHom`, `diagSharpness_reducible_and_class_zero`: Concrete arithmetic non-vacuity
  witness for $D_3 \cong S_3$ over $\mathbb{Z}_{(3)} \subset \mathbb{Q}$ and sharpness
  counterexample for diagonal representations over $K$.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France (2009).
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151–162.
-/

public section

namespace PaperLib.NumberTheory.Automorphic.CongruenceIdeal

open scoped Pointwise

/-- Entrywise equality criterion for $2$-vectors. -/
theorem ext_fin2_vector {α : Type*} {u v : Fin 2 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

section IrreducibilityAndNakayama

/-- Invariance of a $K$-subspace $W \subseteq K^2$ under a matrix representation
$\rho : G \to \mathrm{GL}_2(K)$. -/
@[expose]
def IsRepInvariant {K G : Type*} [CommRing K] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) (W : Submodule K (Fin 2 → K)) : Prop :=
  ∀ g : G, ∀ v ∈ W, Matrix.mulVec (ρ g : Matrix (Fin 2) (Fin 2) K) v ∈ W

/-- $K$-irreducibility of a $2$-dimensional representation $\rho : G \to \mathrm{GL}_2(K)$:
the only $G$-invariant $K$-subspaces of $K^2$ are $\bot$ and $\top$. -/
@[expose]
def IsIrreducibleGl2 {K G : Type*} [Field K] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K) : Prop :=
  ∀ W : Submodule K (Fin 2 → K), IsRepInvariant ρ W → W = ⊥ ∨ W = ⊤

/-- **Irreducibility Off-Diagonal Criterion**: Any $K$-irreducible representation
$\rho : G \to \mathrm{GL}_2(K)$ over a field $K$ is neither upper- nor lower-triangular, so there
exist $g_1, g_2 \in G$ with $\rho(g_1)_{01} \ne 0$ and $\rho(g_2)_{10} \ne 0$. -/
theorem exists_offDiag_ne_zero_of_isIrreducibleGl2 {K G : Type*} [Field K] [Group G]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K} (hirr : IsIrreducibleGl2 ρ) :
    (∃ g₁ : G, (ρ g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0) ∧
      (∃ g₂ : G, (ρ g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) := by
  constructor
  · by_contra h_upper_zero
    push Not at h_upper_zero
    let e₂ : Fin 2 → K := ![0, 1]
    let W₂ : Submodule K (Fin 2 → K) := Submodule.span K {e₂}
    have hW₂_zero : ∀ w ∈ W₂, w 0 = 0 := by
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      exact smul_zero c
    have hinv₂ : IsRepInvariant ρ W₂ := by
      intro g v hv
      have hv0 : v 0 = 0 := hW₂_zero v hv
      rw [Submodule.mem_span_singleton]
      refine ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 * v 1, ?_⟩
      refine ext_fin2_vector ?_ ?_
      · simp only [e₂, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, hv0, h_upper_zero g]
        ring
      · simp only [e₂, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_one, hv0]
        change ((ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 * v 1) * 1 =
          (ρ g : Matrix (Fin 2) (Fin 2) K) 1 0 * 0 + (ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 * v 1
        ring
    rcases hirr W₂ hinv₂ with hbot | htop
    · have he₂ : e₂ ∈ W₂ := Submodule.mem_span_singleton_self e₂
      rw [hbot, Submodule.mem_bot] at he₂
      exact one_ne_zero (congr_fun he₂ 1)
    · have he₁ : (![1, 0] : Fin 2 → K) ∈ W₂ := by
        rw [htop]
        exact Submodule.mem_top
      exact one_ne_zero (hW₂_zero ![1, 0] he₁)
  · by_contra h_lower_zero
    push Not at h_lower_zero
    let e₁ : Fin 2 → K := ![1, 0]
    let W₁ : Submodule K (Fin 2 → K) := Submodule.span K {e₁}
    have hW₁_one : ∀ w ∈ W₁, w 1 = 0 := by
      intro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      exact smul_zero c
    have hinv₁ : IsRepInvariant ρ W₁ := by
      intro g v hv
      have hv1 : v 1 = 0 := hW₁_one v hv
      rw [Submodule.mem_span_singleton]
      refine ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 0 0 * v 0, ?_⟩
      refine ext_fin2_vector ?_ ?_
      · simp only [e₁, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, hv1]
        ring
      · simp only [e₁, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_one, hv1, h_lower_zero g]
        change ((ρ g : Matrix (Fin 2) (Fin 2) K) 0 0 * v 0) * 0 = 0 * v 0 +
          (ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 * 0
        ring
    rcases hirr W₁ hinv₁ with hbot | htop
    · have he₁ : e₁ ∈ W₁ := Submodule.mem_span_singleton_self e₁
      rw [hbot, Submodule.mem_bot] at he₁
      exact one_ne_zero (congr_fun he₁ 0)
    · have he₂ : (![0, 1] : Fin 2 → K) ∈ W₁ := by
        rw [htop]
        exact Submodule.mem_top
      exact one_ne_zero (hW₁_one ![0, 1] he₂)

theorem ribetUpperModule_ne_bot_of_exists {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Group G] (A : AdaptedGl2Hom R K G)
    (h : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0) :
    ribetUpperModule A ≠ ⊥ := by
  rcases h with ⟨g₁, hg₁⟩
  intro hbot
  have hmem := mem_ribetUpperModule_entry A g₁
  rw [hbot, Submodule.mem_bot] at hmem
  exact hg₁ hmem

theorem ribetLowerModule_ne_bot_of_exists {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Group G] (A : AdaptedGl2Hom R K G)
    (h : ∃ g₂ : G, (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    ribetLowerModule A ≠ ⊥ := by
  rcases h with ⟨g₂, hg₂⟩
  intro hbot
  have hmem := mem_ribetLowerModule_entry A g₂
  rw [hbot, Submodule.mem_bot] at hmem
  exact hg₂ hmem

/-- Submodule-subtype characterization of ideal-smul membership:
for any $R$-submodule $N \le M$ and ideal $m$, $x \in m \cdot \top_N \iff (x : M) \in m \cdot N$. -/
theorem mem_ideal_smul_top_iff_coe_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (m : Ideal R) (x : N) :
    x ∈ m • (⊤ : Submodule R N) ↔ (x : M) ∈ m • N := by
  have hmap : Submodule.map N.subtype (m • (⊤ : Submodule R N)) = m • N := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [← hmap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have heq : y = x := Submodule.injective_subtype N hyx
    rwa [← heq]

/-- **Nakayama Non-Vanishing of $N / \mathfrak{m}N$**: If $N \le M$ is a non-zero finitely
generated $R$-submodule and $\mathfrak{m} \le J(R)$ lies in the Jacobson radical, then
$N / \mathfrak{m}N$ is non-trivial. -/
theorem nontrivial_quotient_of_fg_le_jacobson {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {N : Submodule R M} (hN_fg : N.FG) (hN_ne : N ≠ ⊥) {m : Ideal R}
    (hm_jac : m ≤ Ring.jacobson R) :
    Nontrivial (N ⧸ (m • (⊤ : Submodule R N))) := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hle : N ≤ m • N := by
    intro v hv
    have hq : Submodule.Quotient.mk (p := m • (⊤ : Submodule R N)) (⟨v, hv⟩ : N) = 0 :=
      Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero, mem_ideal_smul_top_iff_coe_mem] at hq
    exact hq
  exact hN_ne (Submodule.eq_bot_of_le_smul_of_le_jacobson m N hN_fg hle hm_jac)

/-- Over a local ring $(R, \mathfrak{m})$, if $B = \mathrm{ribetUpperModule}\;A$ is finitely
generated and $\exists g_1,\, \rho(g_1)_{01} \ne 0$, then $B / \mathfrak{m}B$ is non-trivial. -/
theorem ribetUpperQuotient_nontrivial {R K G : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G) (hfg : (ribetUpperModule A).FG)
    (hne : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0) :
    Nontrivial ((ribetUpperModule A) ⧸
      (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (ribetUpperModule A)))) := by
  refine nontrivial_quotient_of_fg_le_jacobson hfg (ribetUpperModule_ne_bot_of_exists A hne) ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]

end IrreducibilityAndNakayama

section RibetCocycleAndLocalTheorem

/-- First residual diagonal character $\bar{\chi}_1 : G \to (R/\mathfrak{m})^\times$ induced by
`diagCoord0` when `pairIdeal 0 1 ≤ m`. -/
@[expose]
def ribetResChar0 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) : G →* (R ⧸ m)ˣ := by
  have hprod := (ribetPairIdeal_le_iff A hinj m).mp hred
  have hmul : ∀ g h : G,
      Ideal.Quotient.mk m (A.diagCoord0 (g * h)) =
        Ideal.Quotient.mk m (A.diagCoord0 g) * Ideal.Quotient.mk m (A.diagCoord0 h) := by
    intro g h
    rw [A.diagCoord0_mul, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hprod g h),
      add_zero]
  have hone : Ideal.Quotient.mk m (A.diagCoord0 1) = 1 := by
    rw [A.diagCoord0_one hinj, map_one]
  refine
    { toFun := fun g =>
        { val := Ideal.Quotient.mk m (A.diagCoord0 g)
          inv := Ideal.Quotient.mk m (A.diagCoord0 g⁻¹)
          val_inv := by rw [← hmul g g⁻¹, mul_inv_cancel, hone]
          inv_val := by rw [← hmul g⁻¹ g, inv_mul_cancel, hone] }
      map_one' := Units.ext hone
      map_mul' := fun g h => Units.ext (hmul g h) }

/-- Second residual diagonal character $\bar{\chi}_2 : G \to (R/\mathfrak{m})^\times$ induced by
`diagCoord1` when `pairIdeal 0 1 ≤ m`. -/
@[expose]
def ribetResChar1 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) : G →* (R ⧸ m)ˣ := by
  have hprod := (ribetPairIdeal_le_iff A hinj m).mp hred
  have hmul : ∀ g h : G,
      Ideal.Quotient.mk m (A.diagCoord1 (g * h)) =
        Ideal.Quotient.mk m (A.diagCoord1 g) * Ideal.Quotient.mk m (A.diagCoord1 h) := by
    intro g h
    rw [A.diagCoord1_mul hinj, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hprod h g),
      add_zero]
  have hone : Ideal.Quotient.mk m (A.diagCoord1 1) = 1 := by
    rw [A.diagCoord1_one hinj, map_one]
  refine
    { toFun := fun g =>
        { val := Ideal.Quotient.mk m (A.diagCoord1 g)
          inv := Ideal.Quotient.mk m (A.diagCoord1 g⁻¹)
          val_inv := by rw [← hmul g g⁻¹, mul_inv_cancel, hone]
          inv_val := by rw [← hmul g⁻¹ g, inv_mul_cancel, hone] }
      map_one' := Units.ext hone
      map_mul' := fun g h => Units.ext (hmul g h) }

@[scoped simp]
theorem coe_ribetResChar0 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) (g : G) :
    ((ribetResChar0 A hinj m hred g : (R ⧸ m)ˣ) : R ⧸ m) =
      Ideal.Quotient.mk m (A.diagCoord0 g) :=
  rfl

@[scoped simp]
theorem coe_ribetResChar1 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) (g : G) :
    ((ribetResChar1 A hinj m hred g : (R ⧸ m)ˣ) : R ⧸ m) =
      Ideal.Quotient.mk m (A.diagCoord1 g) :=
  rfl

/-- At the distinguished element $g_0$, $(\bar{\chi}_1 \bar{\chi}_2^{-1})(g_0) - 1$ is a unit in
$R/\mathfrak{m}$ because $d_1 - d_2 = \mathrm{sepUnit} \in R^\times$. -/
theorem isUnit_ratioChar_ribetResChar_g0_sub_one {R K G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    IsUnit (((ratioChar (ribetResChar0 A hinj m hred)
      (ribetResChar1 A hinj m hred) A.g0 : (R ⧸ m)ˣ) : R ⧸ m) - 1) := by
  let χ₁ := ribetResChar0 A hinj m hred
  let χ₂ := ribetResChar1 A hinj m hred
  refine IsUnit.of_mul_eq_one
    (((χ₂ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R)) ?_
  have hval : ((ratioChar χ₁ χ₂ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) =
      ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ A.g0)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) := rfl
  rw [hval, sub_mul, one_mul]
  have hcancel :
      ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ A.g0)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) *
          (((χ₂ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R)) =
        ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R) := by
    calc
      ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ A.g0)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) *
          (((χ₂ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R))
          = ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) *
              ((((χ₂ A.g0)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) * ((χ₂ A.g0 : (R ⧸ m)ˣ) : R ⧸ m)) *
              Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R) := by ring
      _ = ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * 1 *
            Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R) := by rw [Units.inv_mul]
      _ = ((χ₁ A.g0 : (R ⧸ m)ˣ) : R ⧸ m) * Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R) := by
            rw [mul_one]
  rw [hcancel, ← sub_mul]
  change (Ideal.Quotient.mk m (A.diagCoord0 A.g0) - Ideal.Quotient.mk m (A.diagCoord1 A.g0)) *
      Ideal.Quotient.mk m ((A.sepUnit⁻¹ : Rˣ) : R) = 1
  rw [A.diagCoord0_g0 hinj, A.diagCoord1_g0 hinj, ← map_sub, ← A.sepUnit_coe]
  rw [← map_mul, Units.mul_inv, map_one]

/-- Generator element $\rho(g)_{01} \in B$ viewed inside `ribetUpperModule A`. -/
@[expose]
def ribetUpperGen {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (g : G) : ribetUpperModule A :=
  ⟨(A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1, mem_ribetUpperModule_entry A g⟩

theorem ribetUpperGen_g0 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) :
    ribetUpperGen A A.g0 = 0 := by
  apply Subtype.ext
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  change (A.rho A.g0 : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
  rw [A.rho_g0, Matrix.diagonal_apply_ne _ h01]

theorem ribetUpperGen_mul {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (g h : G) :
    ribetUpperGen A (g * h) =
      A.diagCoord0 g • ribetUpperGen A h + A.diagCoord1 h • ribetUpperGen A g := by
  apply Subtype.ext
  change (A.rho (g * h) : Matrix (Fin 2) (Fin 2) K) 0 1 =
    A.diagCoord0 g • (A.rho h : Matrix (Fin 2) (Fin 2) K) 0 1 +
      A.diagCoord1 h • (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1
  rw [Algebra.smul_def, Algebra.smul_def, A.algebraMap_diagCoord0, A.algebraMap_diagCoord1]
  rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Ribet's Inhomogeneous 1-Cocycle**
$c(g) = \bar{\chi}_2(g)^{-1} \cdot (\rho(g)_{01} \bmod \mathfrak{m}B)$ in
$Z^1(G, (B/\mathfrak{m}B)(\bar{\chi}_1 \bar{\chi}_2^{-1}))$ (Ribet 1976, p. 155). -/
@[expose]
def ribetCocycle {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    TwistedCocycle (R ⧸ m) G
      ((ribetUpperModule A) ⧸ (m • (⊤ : Submodule R (ribetUpperModule A))))
      (ratioChar (ribetResChar0 A hinj m hred) (ribetResChar1 A hinj m hred)) := by
  let B := ribetUpperModule A
  let Q := B ⧸ (m • (⊤ : Submodule R B))
  let χ₁ := ribetResChar0 A hinj m hred
  let χ₂ := ribetResChar1 A hinj m hred
  let u : G → Q := fun g =>
    Submodule.Quotient.mk (p := m • (⊤ : Submodule R B)) (ribetUpperGen A g)
  refine ⟨fun g => (((χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) • u g, ?_⟩
  intro g h
  dsimp only
  have hu : u (g * h) = ((χ₁ g : (R ⧸ m)ˣ) : R ⧸ m) • u h +
      ((χ₂ h : (R ⧸ m)ˣ) : R ⧸ m) • u g := by
    dsimp only [u]
    rw [ribetUpperGen_mul, Submodule.Quotient.mk_add]
    rfl
  have hinv_mul : ((χ₂ (g * h))⁻¹ : (R ⧸ m)ˣ) = (χ₂ g)⁻¹ * (χ₂ h)⁻¹ := by
    rw [map_mul, mul_inv]
  rw [hu, hinv_mul, Units.val_mul, smul_add]
  congr 1
  · rw [← mul_smul, ← mul_smul]
    congr 1
    change (((χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ h)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) *
        ((χ₁ g : (R ⧸ m)ˣ) : R ⧸ m) =
      (((χ₁ g * (χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m)) * (((χ₂ h)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m)
    rw [Units.val_mul]
    ring
  · rw [← mul_smul]
    have hunit :
        (((χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ h)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) *
            ((χ₂ h : (R ⧸ m)ˣ) : R ⧸ m) =
          (((χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hunit]

/-- Vanishing of `ribetCocycle` at the distinguished diagonal element $g_0$. -/
@[scoped simp]
theorem ribetCocycle_apply_g0 {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    (ribetCocycle A hinj m hred).1 A.g0 = 0 := by
  unfold ribetCocycle
  dsimp only
  rw [ribetUpperGen_g0, Submodule.Quotient.mk_zero, smul_zero]

/-- **Ribet's Residual Cohomology Class** in
$H^1(G, (B/\mathfrak{m}B)(\bar{\chi}_1 \bar{\chi}_2^{-1}))$. -/
@[expose]
def ribetCohomologyClass {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    TwistedH1 (R ⧸ m) G
      ((ribetUpperModule A) ⧸ (m • (⊤ : Submodule R (ribetUpperModule A))))
      (ratioChar (ribetResChar0 A hinj m hred) (ribetResChar1 A hinj m hred)) :=
  mkTwistedH1
    (N := (ribetUpperModule A) ⧸ (m • (⊤ : Submodule R (ribetUpperModule A))))
    (ratioChar (ribetResChar0 A hinj m hred) (ribetResChar1 A hinj m hred))
    (ribetCocycle A hinj m hred)

/-- **Exact Coboundary Vanishing Criterion**: Ribet's cohomology class vanishes in $H^1$ if and
only if $B \le \mathfrak{m} B$. -/
theorem ribetCohomologyClass_eq_zero_iff {R K G : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [Group G] (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K))
    (m : Ideal R) (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    ribetCohomologyClass A hinj m hred = 0 ↔
      ribetUpperModule A ≤ m • ribetUpperModule A := by
  unfold ribetCohomologyClass
  rw [ribetMkTwistedH1_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hg0 := hn A.g0
    rw [ribetCocycle_apply_g0] at hg0
    rcases isUnit_ratioChar_ribetResChar_g0_sub_one A hinj m hred with ⟨u, hu⟩
    have hn_zero : n = 0 := by
      have hu_smul : (u : R ⧸ m) • n = 0 := by
        rw [hu]
        exact hg0.symm
      calc
        n = (1 : R ⧸ m) • n := (one_smul _ n).symm
        _ = (((u⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) * (u : R ⧸ m)) • n := by rw [Units.inv_mul]
        _ = ((u⁻¹ : (R ⧸ m)ˣ) : R ⧸ m) • ((u : R ⧸ m) • n) := mul_smul _ _ n
        _ = 0 := by rw [hu_smul, smul_zero]
    rw [ribetUpperModule_le_iff]
    intro g
    have hcg := hn g
    rw [hn_zero, smul_zero] at hcg
    have hmk_zero :
        Submodule.Quotient.mk (p := m • (⊤ : Submodule R (ribetUpperModule A)))
          (ribetUpperGen A g) = 0 := by
      let χ₂ := ribetResChar1 A hinj m hred
      calc
        Submodule.Quotient.mk (p := m • (⊤ : Submodule R (ribetUpperModule A)))
            (ribetUpperGen A g)
            = (1 : R ⧸ m) • Submodule.Quotient.mk
                (p := m • (⊤ : Submodule R (ribetUpperModule A))) (ribetUpperGen A g) :=
              (one_smul _ _).symm
        _ = (((χ₂ g : (R ⧸ m)ˣ) : R ⧸ m) * (((χ₂ g)⁻¹ : (R ⧸ m)ˣ) : R ⧸ m)) •
              Submodule.Quotient.mk (p := m • (⊤ : Submodule R (ribetUpperModule A)))
                (ribetUpperGen A g) := by rw [Units.mul_inv]
        _ = ((χ₂ g : (R ⧸ m)ˣ) : R ⧸ m) • (ribetCocycle A hinj m hred).1 g := by
              rw [mul_smul]
              rfl
        _ = 0 := by rw [hcg, smul_zero]
    rw [Submodule.Quotient.mk_eq_zero, mem_ideal_smul_top_iff_coe_mem] at hmk_zero
    exact hmk_zero
  · intro hle
    refine ⟨0, fun g => ?_⟩
    rw [smul_zero]
    have hmem : (ribetUpperGen A g : K) ∈ m • ribetUpperModule A :=
      hle (mem_ribetUpperModule_entry A g)
    rw [← mem_ideal_smul_top_iff_coe_mem, ← Submodule.Quotient.mk_eq_zero] at hmem
    unfold ribetCocycle
    dsimp only
    rw [hmem, smul_zero]

/-- **Ribet's Proposition 2.1 (Local Ring Form)**: Over a local ring $(R, \mathfrak{m})$, if
$B = \mathrm{ribetUpperModule}\;A$ is finitely generated, $\exists g_1 \in G$ with
$\rho(g_1)_{01} \ne 0$, and $\rho$ is residually reducible modulo $\mathfrak{m}$
(`pairIdeal 0 1 ≤ maximalIdeal R`), then `ribetCohomologyClass` is **non-zero** in
$H^1(G, (B/\mathfrak{m}B)(\bar{\chi}_1\bar{\chi}_2^{-1}))$. -/
theorem ribetCohomologyClass_ne_zero {R K G : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (hfg : (ribetUpperModule A).FG)
    (hne : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R) :
    ribetCohomologyClass A hinj (IsLocalRing.maximalIdeal R) hred ≠ 0 := by
  intro hzero
  rw [ribetCohomologyClass_eq_zero_iff] at hzero
  have hjac : IsLocalRing.maximalIdeal R ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R)
    (ribetUpperModule A) hfg hzero hjac
  exact ribetUpperModule_ne_bot_of_exists A hne hbot

/-- Specialization of Ribet's Proposition 2.1 to any $K$-irreducible $g_0$-adapted representation
over a local ring $(R, \mathfrak{m})$ with finitely generated corner $B$. -/
theorem ribetCohomologyClass_ne_zero_of_isIrreducibleGl2 {R K G : Type*} [CommRing R]
    [IsLocalRing R] [Field K] [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (hfg : (ribetUpperModule A).FG)
    (hirr : IsIrreducibleGl2 A.rho)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R) :
    ribetCohomologyClass A hinj (IsLocalRing.maximalIdeal R) hred ≠ 0 :=
  ribetCohomologyClass_ne_zero A hinj hfg (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).1 hred

end RibetCocycleAndLocalTheorem

section DvrSpecialization

/-- Over a principal ideal domain $R$ embedded into a field $K$, if both off-diagonal corners $B$
and $C$ are non-zero, then $B \simeq_R R$ is automatically free of rank $1$ (Ribet 1976, p. 154:
scaling $B$ by $0 \ne c_0 \in C$ embeds $B$ as a non-zero principal ideal of $R$). -/
@[expose]
noncomputable def ribetUpperEquivSelfOfPir {R K G : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K))
    (h₁ : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (h₂ : ∃ g₂ : G, (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    ribetUpperModule A ≃ₗ[R] R := by
  let g₂ := h₂.choose
  have hg₂ : (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := h₂.choose_spec
  let c₀ : K := (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0
  have hc₀_mem : c₀ ∈ ribetLowerModule A := mem_ribetLowerModule_entry A g₂
  let embRange := LinearEquiv.ofInjective (Algebra.linearMap R K) hinj
  let mulMapK : ribetUpperModule A →ₗ[R] LinearMap.range (Algebra.linearMap R K) :=
    { toFun := fun b => ⟨(b : K) * c₀, ribetUpper_mul_lower_mem_range A b.2 hc₀_mem⟩
      map_add' := fun b₁ b₂ => Subtype.ext (add_mul (b₁ : K) (b₂ : K) c₀)
      map_smul' := fun r b => Subtype.ext (smul_mul_assoc r (b : K) c₀) }
  let φ : ribetUpperModule A →ₗ[R] R := embRange.symm.toLinearMap.comp mulMapK
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ hb
    have hm : mulMapK b₁ = mulMapK b₂ := embRange.symm.injective hb
    have hk : (b₁ : K) * c₀ = (b₂ : K) * c₀ := congr_arg Subtype.val hm
    exact Subtype.ext (mul_right_cancel₀ hg₂ hk)
  let I : Ideal R := LinearMap.range φ
  let a₀ : R := Submodule.IsPrincipal.generator I
  have ha₀_span : Ideal.span {a₀} = I := Submodule.IsPrincipal.span_singleton_generator I
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha₀
    rcases h₁ with ⟨g₁, hg₁⟩
    let b₁ : ribetUpperModule A := ribetUpperGen A g₁
    have hb₁_ne : b₁ ≠ 0 := fun hb₀ => hg₁ (congr_arg Subtype.val hb₀)
    have hmemI : φ b₁ ∈ I := LinearMap.mem_range_self φ b₁
    rw [← ha₀_span, ha₀, Ideal.span_singleton_zero, Ideal.mem_bot] at hmemI
    exact hb₁_ne (hφ_inj (hmemI.trans (map_zero φ).symm))
  let spanMap : R →ₗ[R] I :=
    { toFun := fun r => ⟨r * a₀, by
        rw [← ha₀_span, Ideal.mem_span_singleton]
        exact dvd_mul_left a₀ r⟩
      map_add' := fun r₁ r₂ => Subtype.ext (add_mul r₁ r₂ a₀)
      map_smul' := fun s r => Subtype.ext (mul_assoc s r a₀) }
  have hspan_bij : Function.Bijective spanMap := by
    constructor
    · intro r₁ r₂ hr
      exact mul_right_cancel₀ ha₀_ne (congr_arg Subtype.val hr)
    · rintro ⟨x, hx⟩
      rw [← ha₀_span, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      exact ⟨r, Subtype.ext (mul_comm r a₀)⟩
  exact (LinearEquiv.ofInjective φ hφ_inj).trans (LinearEquiv.ofBijective spanMap hspan_bij).symm

/-- Automatic finite generation of `ribetUpperModule A` over any PID (in particular any DVR) when
both off-diagonal corners are non-zero. -/
theorem ribetUpperModule_fg_of_pir {R K G : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K))
    (h₁ : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (h₂ : ∃ g₂ : G, (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    (ribetUpperModule A).FG := by
  let e := ribetUpperEquivSelfOfPir A hinj h₁ h₂
  refine ⟨{((ribetUpperModule A).subtype (e.symm 1))}, ?_⟩
  apply le_antisymm
  · rw [Finset.coe_singleton, Submodule.span_singleton_le_iff_mem]
    exact (e.symm 1).2
  · intro x hx
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨e ⟨x, hx⟩, ?_⟩
    have hval : (e ⟨x, hx⟩) • (e.symm 1) = (⟨x, hx⟩ : ribetUpperModule A) := by
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    exact congr_arg Subtype.val hval

/-- Any $R$-linear equivalence $M \simeq_R R$ induces an $(R/\mathfrak{m})$-linear equivalence
$(M / \mathfrak{m}M) \simeq_{R/\mathfrak{m}} (R/\mathfrak{m})$. -/
@[expose]
def quotientIdealSmulEquivOfEquivSelf {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : Ideal R) (e : M ≃ₗ[R] R) :
    (M ⧸ (m • (⊤ : Submodule R M))) ≃ₗ[R ⧸ m] (R ⧸ m) := by
  let q : M →ₗ[R] R ⧸ m := (Submodule.mkQ m).comp e.toLinearMap
  have hle : m • (⊤ : Submodule R M) ≤ LinearMap.ker q := by
    refine Submodule.smul_le.mpr (fun r hr x _ => ?_)
    change Ideal.Quotient.mk m (e (r • x)) = 0
    rw [map_smul, smul_eq_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  let fwdR : (M ⧸ (m • (⊤ : Submodule R M))) →ₗ[R] (R ⧸ m) := Submodule.liftQ _ q hle
  let invBase : R →ₗ[R] (M ⧸ (m • (⊤ : Submodule R M))) :=
    (Submodule.mkQ (m • (⊤ : Submodule R M))).comp e.symm.toLinearMap
  have hinv_le : m ≤ LinearMap.ker invBase := by
    intro r hr
    change Submodule.Quotient.mk (p := m • (⊤ : Submodule R M)) (e.symm r) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hsymm : e.symm r = r • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hsymm]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  let invR : (R ⧸ m) →ₗ[R] (M ⧸ (m • (⊤ : Submodule R M))) := Submodule.liftQ m invBase hinv_le
  refine
    { toFun := fwdR
      invFun := invR
      map_add' := fwdR.map_add
      map_smul' := fun s z => by
        rcases Ideal.Quotient.mk_surjective s with ⟨r, rfl⟩
        refine Submodule.Quotient.induction_on _ z (fun x => ?_)
        change Ideal.Quotient.mk m (e (r • x)) =
          Ideal.Quotient.mk m r * Ideal.Quotient.mk m (e x)
        rw [map_smul, smul_eq_mul, map_mul]
      left_inv := fun z => by
        refine Submodule.Quotient.induction_on _ z (fun x => ?_)
        change Submodule.Quotient.mk (p := m • (⊤ : Submodule R M)) (e.symm (e x)) =
          Submodule.Quotient.mk (p := m • (⊤ : Submodule R M)) x
        rw [e.symm_apply_apply]
      right_inv := fun s => by
        rcases Ideal.Quotient.mk_surjective s with ⟨r, rfl⟩
        change Ideal.Quotient.mk m (e (e.symm r)) = Ideal.Quotient.mk m r
        rw [e.apply_symm_apply] }

/-- Explicit $(R/\mathfrak{m})$-valued Ribet cohomology class over a DVR $R$ in
$H^1(G, (R/\mathfrak{m})(\bar{\chi}_1 \bar{\chi}_2^{-1}))$. -/
@[expose]
noncomputable def ribetDvrCohomologyClass {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K))
    (h₁ : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (h₂ : ∃ g₂ : G, (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R) :
    TwistedH1 (R ⧸ IsLocalRing.maximalIdeal R) G (R ⧸ IsLocalRing.maximalIdeal R)
      (ratioChar (ribetResChar0 A hinj (IsLocalRing.maximalIdeal R) hred)
        (ribetResChar1 A hinj (IsLocalRing.maximalIdeal R) hred)) :=
  equivTwistedH1
    (ratioChar (ribetResChar0 A hinj (IsLocalRing.maximalIdeal R) hred)
      (ribetResChar1 A hinj (IsLocalRing.maximalIdeal R) hred))
    (quotientIdealSmulEquivOfEquivSelf (IsLocalRing.maximalIdeal R)
      (ribetUpperEquivSelfOfPir A hinj h₁ h₂))
    (ribetCohomologyClass A hinj (IsLocalRing.maximalIdeal R) hred)

/-- **Ribet's Proposition 2.1 (DVR Form)**: Over any discrete valuation ring $R$ embedded in a
field $K$, if $\rho$ has non-zero upper-right and lower-left off-diagonal entries and is residually
reducible modulo $\mathfrak{m}_R$, then `ribetDvrCohomologyClass` is **non-zero** in
$H^1(G, (R/\mathfrak{m}_R)(\bar{\chi}_1\bar{\chi}_2^{-1}))$ without any finiteness assumption on
$G$. -/
theorem ribetDvrCohomologyClass_ne_zero {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K))
    (h₁ : ∃ g₁ : G, (A.rho g₁ : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0)
    (h₂ : ∃ g₂ : G, (A.rho g₂ : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R) :
    ribetDvrCohomologyClass A hinj h₁ h₂ hred ≠ 0 := by
  unfold ribetDvrCohomologyClass
  exact (LinearEquiv.map_ne_zero_iff _).mpr
    (ribetCohomologyClass_ne_zero A hinj (ribetUpperModule_fg_of_pir A hinj h₁ h₂) h₁ hred)

/-- **Ribet's Proposition 2.1 for $K$-Irreducible Representations over a DVR**: Every
$K$-irreducible $g_0$-adapted representation over a DVR $R$ that is residually reducible modulo
$\mathfrak{m}_R$ produces a non-zero cohomology class in
$H^1(G, (R/\mathfrak{m}_R)(\bar{\chi}_1\bar{\chi}_2^{-1}))$. -/
theorem ribetDvrCohomologyClass_ne_zero_of_isIrreducibleGl2 {R K G : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [Group G]
    (A : AdaptedGl2Hom R K G) (hinj : Function.Injective (algebraMap R K))
    (hirr : IsIrreducibleGl2 A.rho)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ IsLocalRing.maximalIdeal R) :
    ribetDvrCohomologyClass A hinj
      (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).1
      (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).2 hred ≠ 0 :=
  ribetDvrCohomologyClass_ne_zero A hinj
    (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).1
    (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).2 hred

end DvrSpecialization

section DihedralWitnessAndReducibilitySharpness

/-- Order-2 reflection matrix $\mathrm{diag}(1, -1) \in \mathrm{GL}_2(\mathbb{Q})$. -/
@[expose]
def dihedralReflGl2 : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.diagonal ![1, -1]
  inv := Matrix.diagonal ![1, -1]
  val_inv := ext_fin2_matrix
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  inv_val := ext_fin2_matrix
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-- Order-3 rotation matrix $\begin{pmatrix} -1/2 & 1 \\ -3/4 & -1/2 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Q})$ generating the faithful irreducible $D_3$-representation. -/
@[expose]
def dihedralRotGl2 : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of ![![(-1 / 2 : ℚ), 1], ![-3 / 4, -1 / 2]]
  inv := Matrix.of ![![(-1 / 2 : ℚ), -1], ![3 / 4, -1 / 2]]
  val_inv := ext_fin2_matrix
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  inv_val := ext_fin2_matrix
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [Matrix.mul_apply, Fin.sum_univ_two])

private theorem dihedralReflGl2_sq : dihedralReflGl2 * dihedralReflGl2 = 1 := by
  change dihedralReflGl2 * dihedralReflGl2⁻¹ = 1
  exact mul_inv_cancel dihedralReflGl2

private theorem dihedralRotGl2_sq_val :
    (dihedralRotGl2 ^ 2 : Matrix.GeneralLinearGroup (Fin 2) ℚ).1 =
      Matrix.of ![![(-1 / 2 : ℚ), -1], ![3 / 4, -1 / 2]] := by
  rw [pow_two, Matrix.GeneralLinearGroup.coe_mul]
  exact ext_fin2_matrix
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])

private theorem dihedralRotGl2_cube : dihedralRotGl2 ^ 3 = 1 := by
  apply Units.ext
  rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, dihedralRotGl2_sq_val,
    Matrix.GeneralLinearGroup.coe_one]
  exact ext_fin2_matrix
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])

private theorem dihedralRotGl2_pow_mod (m : ℕ) :
    dihedralRotGl2 ^ m = dihedralRotGl2 ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, dihedralRotGl2_cube, one_pow, one_mul]

private theorem dihedralRefl_conj_rot :
    dihedralReflGl2 * dihedralRotGl2 * dihedralReflGl2 = dihedralRotGl2 ^ 2 := by
  apply Units.ext
  rw [dihedralRotGl2_sq_val, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
  exact ext_fin2_matrix
    (by norm_num [dihedralReflGl2, dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralReflGl2, dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralReflGl2, dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [dihedralReflGl2, dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two])

private theorem dihedralRot_pow_add (i j : ZMod 3) :
    dihedralRotGl2 ^ (i + j).val = dihedralRotGl2 ^ i.val * dihedralRotGl2 ^ j.val := by
  rw [ZMod.val_add, ← dihedralRotGl2_pow_mod, pow_add]

private theorem dihedralRot_comm_refl (i : ZMod 3) :
    dihedralRotGl2 ^ i.val * dihedralReflGl2 = dihedralReflGl2 * dihedralRotGl2 ^ (-i).val := by
  fin_cases i
  · change dihedralRotGl2 ^ (0 : ZMod 3).val * dihedralReflGl2 =
      dihedralReflGl2 * dihedralRotGl2 ^ (-(0 : ZMod 3)).val
    have h0 : (0 : ZMod 3).val = 0 := rfl
    have hn0 : (-(0 : ZMod 3)).val = 0 := rfl
    rw [h0, hn0, pow_zero, one_mul, mul_one]
  · change dihedralRotGl2 ^ (1 : ZMod 3).val * dihedralReflGl2 =
      dihedralReflGl2 * dihedralRotGl2 ^ (-(1 : ZMod 3)).val
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have hn1 : (-(1 : ZMod 3)).val = 2 := rfl
    rw [h1, hn1, pow_one, ← dihedralRefl_conj_rot, ← mul_assoc, ← mul_assoc,
      dihedralReflGl2_sq, one_mul]
  · change dihedralRotGl2 ^ (2 : ZMod 3).val * dihedralReflGl2 =
      dihedralReflGl2 * dihedralRotGl2 ^ (-(2 : ZMod 3)).val
    have h2 : (2 : ZMod 3).val = 2 := rfl
    have hn2 : (-(2 : ZMod 3)).val = 1 := rfl
    rw [h2, hn2, pow_one, ← dihedralRefl_conj_rot, mul_assoc, dihedralReflGl2_sq, mul_one]

/-- Faithful $2$-dimensional dihedral representation $\rho : D_3 \to \mathrm{GL}_2(\mathbb{Q})$. -/
@[expose]
def dihedralRibetRep : DihedralGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) ℚ where
  toFun
    | DihedralGroup.r i => dihedralRotGl2 ^ i.val
    | DihedralGroup.sr i => dihedralReflGl2 * dihedralRotGl2 ^ i.val
  map_one' := pow_zero dihedralRotGl2
  map_mul' g h := by
    rcases g with i | i
    · rcases h with j | j
      · exact dihedralRot_pow_add i j
      · change dihedralReflGl2 * dihedralRotGl2 ^ (j - i).val = _
        calc
          dihedralReflGl2 * dihedralRotGl2 ^ (j - i).val
              = dihedralReflGl2 * (dihedralRotGl2 ^ (-i).val * dihedralRotGl2 ^ j.val) := by
                rw [← dihedralRot_pow_add, sub_eq_add_neg, add_comm]
          _ = (dihedralReflGl2 * dihedralRotGl2 ^ (-i).val) * dihedralRotGl2 ^ j.val := by
                rw [mul_assoc]
          _ = dihedralRotGl2 ^ i.val * (dihedralReflGl2 * dihedralRotGl2 ^ j.val) := by
                rw [← dihedralRot_comm_refl i, mul_assoc]
    · rcases h with j | j
      · change dihedralReflGl2 * dihedralRotGl2 ^ (i + j).val = _
        rw [mul_assoc, ← dihedralRot_pow_add]
      · change dihedralRotGl2 ^ (j - i).val = _
        calc
          dihedralRotGl2 ^ (j - i).val
              = dihedralRotGl2 ^ (-i).val * dihedralRotGl2 ^ j.val := by
                rw [← dihedralRot_pow_add, sub_eq_add_neg, add_comm]
          _ = (dihedralReflGl2 * dihedralReflGl2) * dihedralRotGl2 ^ (-i).val *
                dihedralRotGl2 ^ j.val := by rw [dihedralReflGl2_sq, one_mul]
          _ = dihedralReflGl2 * (dihedralReflGl2 * dihedralRotGl2 ^ (-i).val) *
                dihedralRotGl2 ^ j.val := by
                rw [mul_assoc dihedralReflGl2 dihedralReflGl2 (dihedralRotGl2 ^ (-i).val)]
          _ = dihedralReflGl2 * (dihedralRotGl2 ^ i.val * dihedralReflGl2) *
                dihedralRotGl2 ^ j.val := by rw [← dihedralRot_comm_refl i]
          _ = dihedralReflGl2 * dihedralRotGl2 ^ i.val *
                (dihedralReflGl2 * dihedralRotGl2 ^ j.val) := by
                rw [← mul_assoc dihedralReflGl2 (dihedralRotGl2 ^ i.val) dihedralReflGl2,
                  mul_assoc]

/-- Integral trace map $D_3 \to \mathbb{Z}_{(3)}$ taking values $2, -1, 0$. -/
@[expose]
noncomputable def dihedralRibetIntTrace : DihedralGroup 3 → zLocThree
  | DihedralGroup.r i => if i = 0 then 2 else -1
  | DihedralGroup.sr _ => 0

/-- Concrete $g_0$-adapted dihedral representation over $\mathbb{Z}_{(3)} \subset \mathbb{Q}$
with $g_0 = \mathrm{sr}(0)$, $d_1 = 1$, $d_2 = -1$, and $d_1 - d_2 = 2$. -/
@[expose]
noncomputable def dihedralRibetHom : AdaptedGl2Hom zLocThree ℚ (DihedralGroup 3) where
  rho := dihedralRibetRep
  g0 := DihedralGroup.sr 0
  d1 := 1
  d2 := -1
  sepUnit := zLocThreeTwoUnit
  sepUnit_coe := zLocThreeTwoUnit_eq_one_sub_neg_one
  rho_g0 := by
    change ((dihedralReflGl2 * dihedralRotGl2 ^ (0 : ZMod 3).val :
      Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = _
    have h0 : (0 : ZMod 3).val = 0 := rfl
    rw [h0, pow_zero, mul_one, Units.val_one, Units.val_neg, Units.val_one, map_one, map_neg,
      map_one]
    exact ext_fin2_matrix (by norm_num [dihedralReflGl2]) (by norm_num [dihedralReflGl2])
      (by norm_num [dihedralReflGl2]) (by norm_num [dihedralReflGl2])
  intTrace := dihedralRibetIntTrace
  algebraMap_intTrace g := by
    rcases g with i | i
    · fin_cases i
      · change algebraMap zLocThree ℚ 2 =
          Matrix.trace (dihedralRotGl2 ^ (0 : ZMod 3).val).1
        have h0 : (0 : ZMod 3).val = 0 := rfl
        rw [map_ofNat, h0, pow_zero, Matrix.GeneralLinearGroup.coe_one, Matrix.trace_fin_two]
        norm_num
      · change algebraMap zLocThree ℚ (-1) =
          Matrix.trace (dihedralRotGl2 ^ (1 : ZMod 3).val).1
        have h1 : (1 : ZMod 3).val = 1 := rfl
        rw [map_neg, map_one, h1, pow_one, Matrix.trace_fin_two]
        norm_num [dihedralRotGl2]
      · change algebraMap zLocThree ℚ (-1) =
          Matrix.trace (dihedralRotGl2 ^ (2 : ZMod 3).val).1
        have h2 : (2 : ZMod 3).val = 2 := rfl
        rw [map_neg, map_one, h2, dihedralRotGl2_sq_val, Matrix.trace_fin_two]
        norm_num
    · fin_cases i
      · change algebraMap zLocThree ℚ (dihedralRibetIntTrace (DihedralGroup.sr 0)) =
          Matrix.trace (dihedralReflGl2 * dihedralRotGl2 ^ (0 : ZMod 3).val).1
        have h0 : (0 : ZMod 3).val = 0 := rfl
        dsimp only [dihedralRibetIntTrace]
        rw [map_zero, h0, pow_zero, mul_one, Matrix.trace_fin_two]
        norm_num [dihedralReflGl2]
      · change algebraMap zLocThree ℚ (dihedralRibetIntTrace (DihedralGroup.sr 1)) =
          Matrix.trace (dihedralReflGl2 * dihedralRotGl2 ^ (1 : ZMod 3).val).1
        have h1 : (1 : ZMod 3).val = 1 := rfl
        dsimp only [dihedralRibetIntTrace]
        rw [map_zero, h1, pow_one, Matrix.GeneralLinearGroup.coe_mul, Matrix.trace_fin_two]
        norm_num [dihedralReflGl2, dihedralRotGl2, Matrix.mul_apply, Fin.sum_univ_two]
      · change algebraMap zLocThree ℚ (dihedralRibetIntTrace (DihedralGroup.sr 2)) =
          Matrix.trace (dihedralReflGl2 * dihedralRotGl2 ^ (2 : ZMod 3).val).1
        have h2 : (2 : ZMod 3).val = 2 := rfl
        dsimp only [dihedralRibetIntTrace]
        rw [map_zero, h2, Matrix.GeneralLinearGroup.coe_mul, dihedralRotGl2_sq_val,
          Matrix.trace_fin_two]
        norm_num [dihedralReflGl2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete proof that `dihedralRibetHom.rho` is **irreducible over $\mathbb{Q}$**. -/
theorem dihedralRibet_isIrreducibleGl2 : IsIrreducibleGl2 dihedralRibetHom.rho := by
  intro W hinv
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hvW, hv_ne⟩
    have hg0v : Matrix.mulVec (dihedralRibetHom.rho dihedralRibetHom.g0).1 v ∈ W :=
      hinv dihedralRibetHom.g0 v hvW
    have hg0_eq : Matrix.mulVec (dihedralRibetHom.rho dihedralRibetHom.g0).1 v = ![v 0, -v 1] := by
      rw [dihedralRibetHom.rho_g0]
      change Matrix.mulVec
        (Matrix.diagonal ![algebraMap zLocThree ℚ ((1 : zLocThreeˣ) : zLocThree),
          algebraMap zLocThree ℚ ((-1 : zLocThreeˣ) : zLocThree)]) v = ![v 0, -v 1]
      rw [Units.val_one, Units.val_neg, Units.val_one, map_one, map_neg, map_one]
      exact ext_fin2_vector
        (by norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (by norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    rw [hg0_eq] at hg0v
    have hproj0 : (![v 0, 0] : Fin 2 → ℚ) ∈ W := by
      have hsum := W.smul_mem (1 / 2 : ℚ) (W.add_mem hvW hg0v)
      have heq : (1 / 2 : ℚ) • (v + ![v 0, -v 1]) = ![v 0, 0] :=
        ext_fin2_vector
          (by
            change (1 / 2 : ℚ) * (v 0 + v 0) = v 0
            ring)
          (by
            change (1 / 2 : ℚ) * (v 1 + -v 1) = 0
            ring)
      rwa [heq] at hsum
    have hproj1 : (![0, v 1] : Fin 2 → ℚ) ∈ W := by
      have hdiff := W.smul_mem (1 / 2 : ℚ) (W.sub_mem hvW hg0v)
      have heq : (1 / 2 : ℚ) • (v - ![v 0, -v 1]) = ![0, v 1] :=
        ext_fin2_vector
          (by
            change (1 / 2 : ℚ) * (v 0 - v 0) = 0
            ring)
          (by
            change (1 / 2 : ℚ) * (v 1 - -v 1) = v 1
            ring)
      rwa [heq] at hdiff
    have hr1_mat : (dihedralRibetHom.rho (DihedralGroup.r 1)).1 = dihedralRotGl2.1 := by
      change (dihedralRotGl2 ^ (1 : ZMod 3).val).1 = dihedralRotGl2.1
      have h1 : (1 : ZMod 3).val = 1 := rfl
      rw [h1, pow_one]
    have hbasis : (![1, 0] : Fin 2 → ℚ) ∈ W ∧ (![0, 1] : Fin 2 → ℚ) ∈ W := by
      by_cases hv0 : v 0 ≠ 0
      · have he1 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
          have hs := W.smul_mem (v 0)⁻¹ hproj0
          have heq : (v 0)⁻¹ • (![v 0, 0] : Fin 2 → ℚ) = ![1, 0] :=
            ext_fin2_vector (inv_mul_cancel₀ hv0) (mul_zero (v 0)⁻¹)
          rwa [heq] at hs
        have hr1 := hinv (DihedralGroup.r 1) ![1, 0] he1
        have hr1_eq : Matrix.mulVec (dihedralRibetHom.rho (DihedralGroup.r 1)).1 ![1, 0] =
            ![-1 / 2, -3 / 4] := by
          rw [hr1_mat]
          exact ext_fin2_vector
            (by norm_num [dihedralRotGl2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
            (by norm_num [dihedralRotGl2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        rw [hr1_eq] at hr1
        have he2 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
          have hlin := W.smul_mem (-4 / 3 : ℚ) (W.add_mem hr1 (W.smul_mem (1 / 2 : ℚ) he1))
          have heq : (-4 / 3 : ℚ) • ((![-1 / 2, -3 / 4] : Fin 2 → ℚ) +
              (1 / 2 : ℚ) • ![1, 0]) = ![0, 1] :=
            ext_fin2_vector (by norm_num) (by norm_num)
          rwa [heq] at hlin
        exact ⟨he1, he2⟩
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun hv1 => hv_ne (ext_fin2_vector hv0 hv1)
        have he2 : (![0, 1] : Fin 2 → ℚ) ∈ W := by
          have hs := W.smul_mem (v 1)⁻¹ hproj1
          have heq : (v 1)⁻¹ • (![0, v 1] : Fin 2 → ℚ) = ![0, 1] :=
            ext_fin2_vector (mul_zero (v 1)⁻¹) (inv_mul_cancel₀ hv1)
          rwa [heq] at hs
        have hr1 := hinv (DihedralGroup.r 1) ![0, 1] he2
        have hr1_eq : Matrix.mulVec (dihedralRibetHom.rho (DihedralGroup.r 1)).1 ![0, 1] =
            ![1, -1 / 2] := by
          rw [hr1_mat]
          exact ext_fin2_vector
            (by norm_num [dihedralRotGl2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
            (by norm_num [dihedralRotGl2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        rw [hr1_eq] at hr1
        have he1 : (![1, 0] : Fin 2 → ℚ) ∈ W := by
          have hlin := W.add_mem hr1 (W.smul_mem (1 / 2 : ℚ) he2)
          have heq : (![1, -1 / 2] : Fin 2 → ℚ) + (1 / 2 : ℚ) • ![0, 1] = ![1, 0] :=
            ext_fin2_vector (by norm_num) (by norm_num)
          rwa [heq] at hlin
        exact ⟨he1, he2⟩
    rw [eq_top_iff]
    intro w _
    have hw_eq : w = (w 0) • (![1, 0] : Fin 2 → ℚ) + (w 1) • (![0, 1] : Fin 2 → ℚ) :=
      ext_fin2_vector
        (by
          change w 0 = w 0 * 1 + w 1 * 0
          ring)
        (by
          change w 1 = w 0 * 0 + w 1 * 1
          ring)
    rw [hw_eq]
    exact W.add_mem (W.smul_mem (w 0) hbasis.1) (W.smul_mem (w 1) hbasis.2)

private theorem dihedralRot_pow_offDiag (i : ZMod 3) :
    (∃ a : ℤ, (dihedralRotGl2 ^ i.val).1 0 1 = (a : ℚ)) ∧
      (∃ b : ℤ, (dihedralRotGl2 ^ i.val).1 1 0 = (b : ℚ) * (3 / 4 : ℚ)) := by
  fin_cases i
  · change (∃ a : ℤ, (dihedralRotGl2 ^ (0 : ZMod 3).val).1 0 1 = (a : ℚ)) ∧
      (∃ b : ℤ, (dihedralRotGl2 ^ (0 : ZMod 3).val).1 1 0 = (b : ℚ) * (3 / 4 : ℚ))
    have h0 : (0 : ZMod 3).val = 0 := rfl
    rw [h0, pow_zero, Matrix.GeneralLinearGroup.coe_one]
    exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · change (∃ a : ℤ, (dihedralRotGl2 ^ (1 : ZMod 3).val).1 0 1 = (a : ℚ)) ∧
      (∃ b : ℤ, (dihedralRotGl2 ^ (1 : ZMod 3).val).1 1 0 = (b : ℚ) * (3 / 4 : ℚ))
    have h1 : (1 : ZMod 3).val = 1 := rfl
    rw [h1, pow_one]
    exact ⟨⟨1, by norm_num [dihedralRotGl2]⟩, ⟨-1, by norm_num [dihedralRotGl2]⟩⟩
  · change (∃ a : ℤ, (dihedralRotGl2 ^ (2 : ZMod 3).val).1 0 1 = (a : ℚ)) ∧
      (∃ b : ℤ, (dihedralRotGl2 ^ (2 : ZMod 3).val).1 1 0 = (b : ℚ) * (3 / 4 : ℚ))
    have h2 : (2 : ZMod 3).val = 2 := rfl
    rw [h2, dihedralRotGl2_sq_val]
    exact ⟨⟨-1, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- Residual reducibility modulo $\mathfrak{m}_{\mathbb{Z}_{(3)}} = 3\mathbb{Z}_{(3)}$: every
off-diagonal product of `dihedralRibetHom` lies in `IsLocalRing.maximalIdeal zLocThree`. -/
theorem dihedralRibet_pairIdeal_le_maximalIdeal :
    (ribetGma dihedralRibetHom zLocThree_algebraMap_injective).pairIdeal 0 1 ≤
      IsLocalRing.maximalIdeal zLocThree := by
  rw [ribetPairIdeal_le_iff]
  let q4 : zLocThree := ⟨1 / 4, by
    simpa only [Int.cast_one, Int.cast_ofNat] using mem_zLocThree_of_int_div 1 4 (by norm_num)⟩
  have hq4 : algebraMap zLocThree ℚ q4 = 1 / 4 := rfl
  have h_upper : ∀ g : DihedralGroup 3,
      ∃ a : ℤ, (dihedralRibetHom.rho g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = (a : ℚ) := by
    rintro (i | i)
    · exact (dihedralRot_pow_offDiag i).1
    · rcases (dihedralRot_pow_offDiag i).1 with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change (dihedralReflGl2.1 * (dihedralRotGl2 ^ i.val).1) 0 1 = (a : ℚ)
      rw [Matrix.mul_apply, Fin.sum_univ_two, ha]
      norm_num [dihedralReflGl2]
  have h_lower : ∀ h : DihedralGroup 3,
      ∃ b : ℤ, (dihedralRibetHom.rho h : Matrix (Fin 2) (Fin 2) ℚ) 1 0 =
        (b : ℚ) * (3 / 4 : ℚ) := by
    rintro (j | j)
    · exact (dihedralRot_pow_offDiag j).2
    · rcases (dihedralRot_pow_offDiag j).2 with ⟨b, hb⟩
      refine ⟨-b, ?_⟩
      change (dihedralReflGl2.1 * (dihedralRotGl2 ^ j.val).1) 1 0 = ((-b : ℤ) : ℚ) * (3 / 4)
      rw [Matrix.mul_apply, Fin.sum_univ_two, hb]
      push_cast
      norm_num [dihedralReflGl2]
  intro g h
  rcases h_upper g with ⟨a, ha⟩
  rcases h_lower h with ⟨b, hb⟩
  have hcoord : dihedralRibetHom.offDiagProdCoord g h = ((a * b : ℤ) : zLocThree) * q4 * 3 := by
    apply zLocThree_algebraMap_injective
    rw [dihedralRibetHom.algebraMap_offDiagProdCoord, ha, hb, map_mul, map_mul, map_intCast,
      hq4, map_ofNat]
    push_cast
    ring
  rw [hcoord]
  exact Ideal.mul_mem_left _ ((a * b : ℤ) * q4) three_mem_maximalIdeal_zLocThree

/-- **Unconditional Non-Vacuity Theorem**: The concrete $D_3$-representation over the DVR
$\mathbb{Z}_{(3)} \subset \mathbb{Q}$ produces a provably **non-zero** residual cohomology class in
$H^1(D_3, (\mathbb{Z}_{(3)}/\mathfrak{m}_3)(\bar{\chi}_1\bar{\chi}_2^{-1}))$. -/
theorem dihedralRibet_dvrClass_ne_zero :
    ribetDvrCohomologyClass dihedralRibetHom zLocThree_algebraMap_injective
      (exists_offDiag_ne_zero_of_isIrreducibleGl2 dihedralRibet_isIrreducibleGl2).1
      (exists_offDiag_ne_zero_of_isIrreducibleGl2 dihedralRibet_isIrreducibleGl2).2
      dihedralRibet_pairIdeal_le_maximalIdeal ≠ 0 :=
  ribetDvrCohomologyClass_ne_zero_of_isIrreducibleGl2 dihedralRibetHom
    zLocThree_algebraMap_injective dihedralRibet_isIrreducibleGl2
    dihedralRibet_pairIdeal_le_maximalIdeal

/-- **Sharpness (General Reducible / Upper-Zero Vanishing)**: If $\rho(g)_{01} = 0$ for all
$g \in G$ (for instance when $\rho$ is diagonal over $K$), then $B = \bot$ and Ribet's cohomology
class vanishes identically. -/
theorem ribetUpper_and_class_zero_of_upper_zero {R K G : Type*} [CommRing R] [CommRing K]
    [Algebra R K] [Group G] (A : AdaptedGl2Hom R K G)
    (hinj : Function.Injective (algebraMap R K)) (m : Ideal R)
    (hzero : ∀ g : G, (A.rho g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0)
    (hred : (ribetGma A hinj).pairIdeal 0 1 ≤ m) :
    ribetUpperModule A = ⊥ ∧ ribetCohomologyClass A hinj m hred = 0 := by
  have hbot : ribetUpperModule A = ⊥ := (ribetUpperModule_eq_bot_iff A).mpr hzero
  refine ⟨hbot, ?_⟩
  rw [ribetCohomologyClass_eq_zero_iff, hbot, Submodule.smul_bot]

/-- Concrete reducible (diagonal) representation $D_3 \to \mathrm{GL}_2(\mathbb{Q})$ over
$\mathbb{Z}_{(3)}$ with $d_1 = 1$, $d_2 = -1$, $d_1 - d_2 = 2 \in \mathbb{Z}_{(3)}^\times$. -/
@[expose]
noncomputable def diagSharpnessHom : AdaptedGl2Hom zLocThree ℚ (DihedralGroup 3) where
  rho :=
    { toFun := fun g =>
        match g with
        | DihedralGroup.r _ => 1
        | DihedralGroup.sr _ => dihedralReflGl2
      map_one' := rfl
      map_mul' := fun g h => by
        rcases g with i | i
        · rcases h with _ | _
          · exact (one_mul 1).symm
          · exact (one_mul dihedralReflGl2).symm
        · rcases h with _ | _
          · exact (mul_one dihedralReflGl2).symm
          · exact dihedralReflGl2_sq.symm }
  g0 := DihedralGroup.sr 0
  d1 := 1
  d2 := -1
  sepUnit := zLocThreeTwoUnit
  sepUnit_coe := zLocThreeTwoUnit_eq_one_sub_neg_one
  rho_g0 := by
    change dihedralReflGl2.1 = _
    rw [Units.val_one, Units.val_neg, Units.val_one, map_one, map_neg, map_one]
    exact ext_fin2_matrix (by norm_num [dihedralReflGl2]) (by norm_num [dihedralReflGl2])
      (by norm_num [dihedralReflGl2]) (by norm_num [dihedralReflGl2])
  intTrace g :=
    match g with
    | DihedralGroup.r _ => 2
    | DihedralGroup.sr _ => 0
  algebraMap_intTrace g := by
    rcases g with i | i
    · change algebraMap zLocThree ℚ 2 = Matrix.trace (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ).1
      rw [map_ofNat, Matrix.GeneralLinearGroup.coe_one, Matrix.trace_fin_two]
      norm_num
    · change algebraMap zLocThree ℚ 0 = Matrix.trace dihedralReflGl2.1
      rw [map_zero, Matrix.trace_fin_two]
      norm_num [dihedralReflGl2]

theorem diagSharpness_pairIdeal_le_maximalIdeal :
    (ribetGma diagSharpnessHom zLocThree_algebraMap_injective).pairIdeal 0 1 ≤
      IsLocalRing.maximalIdeal zLocThree := by
  rw [ribetPairIdeal_le_iff]
  intro g h
  have hzero : diagSharpnessHom.offDiagProdCoord g h = 0 := by
    apply zLocThree_algebraMap_injective
    rw [diagSharpnessHom.algebraMap_offDiagProdCoord, map_zero]
    have hg01 : (diagSharpnessHom.rho g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := by
      rcases g with i | i
      · change (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0
        norm_num
      · change dihedralReflGl2.1 0 1 = 0
        norm_num [dihedralReflGl2]
    rw [hg01, zero_mul]
  rw [hzero]
  exact Ideal.zero_mem _

/-- Concrete verification that `diagSharpnessHom` over $\mathbb{Z}_{(3)}$ is reducible over
$\mathbb{Q}$ and yields $B = \bot$ and zero Ribet cohomology class. -/
theorem diagSharpness_reducible_and_class_zero :
    ¬ IsIrreducibleGl2 diagSharpnessHom.rho ∧
      ribetUpperModule diagSharpnessHom = ⊥ ∧
      ribetCohomologyClass diagSharpnessHom zLocThree_algebraMap_injective
        (IsLocalRing.maximalIdeal zLocThree) diagSharpness_pairIdeal_le_maximalIdeal = 0 := by
  have hup : ∀ g : DihedralGroup 3,
      (diagSharpnessHom.rho g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := by
    rintro (i | i)
    · change (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0
      norm_num
    · change dihedralReflGl2.1 0 1 = 0
      norm_num [dihedralReflGl2]
  have hbc := ribetUpper_and_class_zero_of_upper_zero diagSharpnessHom
    zLocThree_algebraMap_injective (IsLocalRing.maximalIdeal zLocThree) hup
    diagSharpness_pairIdeal_le_maximalIdeal
  refine ⟨?_, hbc.1, hbc.2⟩
  intro hirr
  rcases (exists_offDiag_ne_zero_of_isIrreducibleGl2 hirr).1 with ⟨g₁, hg₁⟩
  exact hg₁ (hup g₁)

end DihedralWitnessAndReducibilitySharpness

end PaperLib.NumberTheory.Automorphic.CongruenceIdeal
