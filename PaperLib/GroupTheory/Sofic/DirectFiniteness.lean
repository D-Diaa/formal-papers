module

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.GroupTheory.Sofic.Permanence
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Direct and Stable Finiteness of Sofic Group Algebras

This module proves the Elek–Szabó theorem (2004, *J. Algebra* 280(2)) that for any sofic group $G$
(`Group.IsSofic G`) and any division ring $D$ (`DivisionRing D`), the group algebra
`MonoidAlgebra D G` is stably finite (`IsStablyFiniteRing`) and in particular Dedekind-finite
(directly finite, `IsDedekindFiniteMonoid`).

The proof is completely elementary (under standard Lean axioms): given square
matrices $A, B \in M_m(D[G])$ with $A B = 1$ and $C \coloneqq B A - 1 \ne 0$,
one extracts a sufficiently accurate finite
$(F, \varepsilon)$-sofic approximation $\sigma : G \to \mathrm{Sym}(\mathrm{Fin}\,N)$ and converts
matrices over $D[G]$ into finite-dimensional matrices $\Phi_\sigma(X) \in M_{m N}(D)$ acting on
row vectors by right multiplication. On the good coordinate subspace $W_U$ of dimension
$m \lvert U \rvert$, $\Phi_\sigma$ respects multiplication of $A, B, C$, yielding
$\dim_D \ker T_B \le m \lvert U^c \rvert$ by rank-nullity while a greedy independent subset
$I \subseteq U$ produces $\lvert I \rvert \ge \lvert U \rvert / \lvert S \rvert^2$ linearly
independent vectors in $T_C(W_U) \subseteq \ker T_B$, contradicting the choice of $\varepsilon$.

## Main declarations

- `Ring.not_isDedekindFiniteMonoid_of_mul_eq_one_mul_eq_zero`:
  in any monoid with zero `R`, elements `a * b = 1` and `a * c = 0` with `c ≠ 0` imply `b * a ≠ 1`
  and `¬ IsDedekindFiniteMonoid R`.
- `Group.IsSofic.isStablyFiniteRing_monoidAlgebra`,
  `Group.IsSofic.instIsStablyFiniteRingMonoidAlgebra`:
  Elek–Szabó stable finiteness of `MonoidAlgebra D G` for any `[DivisionRing D]` and
  `[Group G] [Group.IsSofic G]`.
- `Group.IsSofic.isDedekindFiniteMonoid_monoidAlgebra`,
  `Group.IsSofic.instIsDedekindFiniteMonoidMonoidAlgebra`:
  direct (Dedekind) finiteness of `MonoidAlgebra D G` for any `[DivisionRing D]` and
  `[Group G] [Group.IsSofic G]`.
- `Group.not_isSofic_of_not_isStablyFiniteRing_monoidAlgebra`,
  `Group.not_isSofic_of_not_isDedekindFiniteMonoid_monoidAlgebra`,
  `Group.not_isSofic_of_exists_mul_eq_one_mul_eq_zero`:
  contrapositive non-soficity criteria from failure of stable/direct finiteness or one-sided units
  with nonzero right zero-divisors in `MonoidAlgebra D G`.
- `Group.isStablyFiniteRing_monoidAlgebra_rat_freeGroup_fin_two`,
  `Group.isDedekindFiniteMonoid_monoidAlgebra_zmod_freeGroup_fin_two`:
  concrete nontrivial witnesses over $\mathbb{Q}$ and $\mathbb{Z}/3\mathbb{Z}$ for the non-abelian
  free group $F_2$.
-/

open scoped Matrix

/-! ### One-sided inverses and Dedekind-finiteness obstruction -/

namespace Ring

/-- In any monoid with zero `R`, if `a * b = 1` and `a * c = 0` for a nonzero element `c`, then
`b * a ≠ 1` and `R` is not Dedekind-finite (`¬ IsDedekindFiniteMonoid R`). -/
public theorem not_isDedekindFiniteMonoid_of_mul_eq_one_mul_eq_zero {R : Type*}
    [MonoidWithZero R] {a b c : R} (hab : a * b = 1) (hac : a * c = 0) (hc : c ≠ 0) :
    b * a ≠ 1 ∧ ¬ IsDedekindFiniteMonoid R := by
  have hba : b * a ≠ 1 := by
    intro h
    apply hc
    calc c = 1 * c := (one_mul c).symm
      _ = (b * a) * c := by rw [h]
      _ = b * (a * c) := mul_assoc b a c
      _ = 0 := by rw [hac, mul_zero]
  exact ⟨hba, fun _ ↦ hba (mul_eq_one_symm hab)⟩

end Ring

/-! ### Finite-dimensional sofic matrix model and greedy separation (private helpers) -/

namespace Group

section PrivateSoficMatrixModel

private noncomputable def soficMatrixModel {D G : Type*} [Semiring D] {m N : ℕ}
    (σ : G → Equiv.Perm (Fin N)) (X : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)) :
    Matrix (Fin m × Fin N) (Fin m × Fin N) D := by
  classical
  exact Matrix.of fun p q ↦
    ∑ g ∈ (X p.1 q.1).coeff.support, if (σ g)⁻¹ p.2 = q.2 then (X p.1 q.1).coeff g else 0

private lemma soficMatrixModel_apply {D G : Type*} [Semiring D] {m N : ℕ}
    (σ : G → Equiv.Perm (Fin N)) (X : Matrix (Fin m) (Fin m) (MonoidAlgebra D G))
    (i j : Fin m) (x y : Fin N) :
    soficMatrixModel σ X (i, x) (j, y) =
      ∑ g ∈ (X i j).coeff.support, if (σ g)⁻¹ x = y then (X i j).coeff g else 0 := by
  classical simp [soficMatrixModel]

private lemma soficMatrixModel_apply_of_subset {D G : Type*} [Semiring D] {m N : ℕ}
    (σ : G → Equiv.Perm (Fin N)) {F : Finset G}
    {X : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)}
    (hX : ∀ i j, (X i j).coeff.support ⊆ F) (i j : Fin m) (x y : Fin N) :
    soficMatrixModel σ X (i, x) (j, y) =
      ∑ g ∈ F, if (σ g)⁻¹ x = y then (X i j).coeff g else 0 := by
  rw [soficMatrixModel_apply]
  refine Finset.sum_subset (hX i j) fun g _ hg ↦ ?_
  have hzero : (X i j).coeff g = 0 := by simpa [Finsupp.mem_support_iff] using hg
  simp [hzero]

private lemma soficMatrixModel_zero {D G : Type*} [Semiring D] {m N : ℕ}
    (σ : G → Equiv.Perm (Fin N)) :
    soficMatrixModel σ (0 : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [soficMatrixModel_apply]

private lemma soficMatrixModel_one {D G : Type*} [Semiring D] [One G] {m N : ℕ}
    {σ : G → Equiv.Perm (Fin N)} (hσ1 : σ 1 = 1) :
    soficMatrixModel σ (1 : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)) = 1 := by
  classical
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [soficMatrixModel_apply]
  by_cases hij : i = j
  · subst hij
    have hsub : ((1 : MonoidAlgebra D G).coeff.support) ⊆ ({1} : Finset G) := by
      intro g hg
      rw [MonoidAlgebra.one_def, Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hg
      by_cases hg1 : g = 1
      · simp [hg1]
      · simp [Ne.symm hg1] at hg
    have hsum : (∑ g ∈ (1 : MonoidAlgebra D G).coeff.support,
          if (σ g)⁻¹ x = y then (1 : MonoidAlgebra D G).coeff g else 0) =
        if x = y then (1 : D) else 0 := by
      refine (Finset.sum_subset hsub fun g _ hg ↦ ?_).trans ?_
      · have hzero : (1 : MonoidAlgebra D G).coeff g = 0 := by
          simpa [Finsupp.mem_support_iff] using hg
        simp [hzero]
      · simp [hσ1, Equiv.Perm.one_def]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and, ite_true, hsum]
  · simp [hij]

private lemma soficMatrixModel_mul_apply_of_good {D G : Type*} [Semiring D] [Group G]
    {m N : ℕ} {σ : G → Equiv.Perm (Fin N)} {F : Finset G}
    {X Y : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)}
    (hX : ∀ i j, (X i j).coeff.support ⊆ F) (hY : ∀ i j, (Y i j).coeff.support ⊆ F)
    {x : Fin N} (hx : ∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x)
    (i j : Fin m) (y : Fin N) :
    (soficMatrixModel σ X * soficMatrixModel σ Y) (i, x) (j, y) =
      soficMatrixModel σ (X * Y) (i, x) (j, y) := by
  classical
  let P : Finset G := F.biUnion fun g ↦ F.image fun h ↦ g * h
  have hXY_sub : ∀ a b, ((X * Y) a b).coeff.support ⊆ P := by
    intro a b u hu
    rw [Finsupp.mem_support_iff, Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply'] at hu
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [MonoidAlgebra.coeff_mul, Finsupp.sum] at hk
    obtain ⟨g, hg, hgk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finsupp.sum] at hgk
    obtain ⟨h, hh, hghk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgk
    have hmul : g * h = u := by by_contra hne; simp [hne] at hghk
    exact Finset.mem_biUnion.mpr ⟨g, hX a k hg, Finset.mem_image.mpr ⟨h, hY k b hh, hmul⟩⟩
  have hL : (soficMatrixModel σ X * soficMatrixModel σ Y) (i, x) (j, y) =
      ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F,
        if (σ (g * h))⁻¹ x = y then (X i k).coeff g * (Y k j).coeff h else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [soficMatrixModel_apply_of_subset σ hX, soficMatrixModel_apply_of_subset σ hY,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hstep : ∀ z : Fin N,
        (if (σ g)⁻¹ x = z then (X i k).coeff g else 0) *
          (if (σ h)⁻¹ z = y then (Y k j).coeff h else 0) =
        if z = (σ g)⁻¹ x then
          (if (σ h)⁻¹ ((σ g)⁻¹ x) = y then (X i k).coeff g * (Y k j).coeff h else 0)
        else 0 := fun z ↦ by
      by_cases hz : z = (σ g)⁻¹ x
      · subst hz
        simp only [ite_true]
        by_cases hy : (σ h)⁻¹ ((σ g)⁻¹ x) = y
        · rw [ite_eq_left hy, ite_eq_left hy]
        · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
      · rw [ite_eq_right (Ne.symm hz), zero_mul, ite_eq_right hz]
    simp_rw [hstep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (σ h)⁻¹ ((σ g)⁻¹ x) = (σ (g * h))⁻¹ x by
      rw [← Equiv.Perm.mul_apply, ← mul_inv_rev, hx g hg h hh]]
  have hR : soficMatrixModel σ (X * Y) (i, x) (j, y) =
      ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F,
        if (σ (g * h))⁻¹ x = y then (X i k).coeff g * (Y k j).coeff h else 0 := by
    rw [soficMatrixModel_apply_of_subset σ hXY_sub]
    have hcoeff : ∀ u ∈ P, ((X * Y) i j).coeff u =
        ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F,
          if g * h = u then (X i k).coeff g * (Y k j).coeff h else 0 := by
      intro u _
      rw [Matrix.mul_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
      refine (Finset.sum_subset (hX i k) fun g _ hg ↦ ?_).trans ?_
      · have h0 : (X i k).coeff g = 0 := by simpa [Finsupp.mem_support_iff] using hg
        simp [h0]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finsupp.sum]
        refine Finset.sum_subset (hY k j) fun h _ hh ↦ ?_
        have h0 : (Y k j).coeff h = 0 := by simpa [Finsupp.mem_support_iff] using hh
        simp [h0]
    calc
      (∑ u ∈ P, if (σ u)⁻¹ x = y then ((X * Y) i j).coeff u else 0)
        = ∑ u ∈ P, ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F,
            if (σ u)⁻¹ x = y then
              (if g * h = u then (X i k).coeff g * (Y k j).coeff h else 0)
            else 0 := Finset.sum_congr rfl fun u hu ↦ by
              rw [hcoeff u hu]; by_cases hxy : (σ u)⁻¹ x = y <;> simp [hxy]
      _ = ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F, ∑ u ∈ P,
            if (σ u)⁻¹ x = y then
              (if g * h = u then (X i k).coeff g * (Y k j).coeff h else 0)
            else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ g ∈ F, ∑ h ∈ F,
            if (σ (g * h))⁻¹ x = y then (X i k).coeff g * (Y k j).coeff h else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun g hg ↦
                Finset.sum_congr rfl fun h hh ↦ ?_
              have hmemP : g * h ∈ P :=
                Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩
              have hterm : ∀ u ∈ P,
                  (if (σ u)⁻¹ x = y then
                    (if g * h = u then (X i k).coeff g * (Y k j).coeff h else 0)
                  else 0) =
                  if u = g * h then
                    (if (σ (g * h))⁻¹ x = y then (X i k).coeff g * (Y k j).coeff h else 0)
                  else 0 := fun u _ ↦ by
                by_cases hu : u = g * h
                · subst hu; simp
                · simp [hu, Ne.symm hu]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' P (g * h)]
              simp [hmemP]
  rw [hL, hR]

private lemma vecMul_soficMatrixModel_mul_of_mem_goodSubmodule
    {D G : Type*} [Semiring D] [Group G] {m N : ℕ}
    {σ : G → Equiv.Perm (Fin N)} {F : Finset G} {U : Finset (Fin N)}
    {X Y : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)}
    (hX : ∀ i j, (X i j).coeff.support ⊆ F) (hY : ∀ i j, (Y i j).coeff.support ⊆ F)
    (hU : ∀ x ∈ U, ∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x)
    {v : (Fin m × Fin N) → D} (hv : ∀ i, ∀ x ∉ U, v (i, x) = 0) :
    (v ᵥ* soficMatrixModel σ X) ᵥ* soficMatrixModel σ Y = v ᵥ* soficMatrixModel σ (X * Y) := by
  rw [Matrix.vecMul_vecMul]
  ext ⟨j, y⟩
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun ⟨i, x⟩ _ ↦ ?_
  by_cases hx : x ∈ U
  · rw [soficMatrixModel_mul_apply_of_good hX hY (hU x hx)]
  · rw [hv i x hx, zero_mul, zero_mul]

private lemma card_bad_compl_le {G : Type*} [Group G] {N : ℕ}
    {σ : G → Equiv.Perm (Fin N)} {F S : Finset G} {ε : ℝ}
    (hσ : IsSoficApprox F ε σ) (hS_sub : S ⊆ F)
    (hS_div : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₂⁻¹ * g₁ ∈ F)
    {U : Finset (Fin N)}
    (hU_iff : ∀ x : Fin N, x ∈ U ↔
      (∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x)) :
    ((Uᶜ.card : ℝ)) ≤ ((F.card ^ 2 + 2 * S.card ^ 2 : ℕ) : ℝ) * ε * (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hσ.1
  have hmul_card : ∀ g ∈ F, ∀ h ∈ F,
      ((Finset.univ.filter fun x : Fin N ↦ (σ g * σ h)⁻¹ x ≠ (σ (g * h))⁻¹ x).card : ℝ) ≤
        ε * (N : ℝ) := by
    intro g hg h hh
    have hdist : (σ g * σ h).normHammingDist (σ (g * h)) < ε := hσ.normHammingDist_lt hg hh
    rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin] at hdist
    have hcard_eq :
        (Finset.univ.filter fun x : Fin N ↦ (σ g * σ h)⁻¹ x ≠ (σ (g * h))⁻¹ x).card =
        (Finset.univ.filter fun y : Fin N ↦ (σ g * σ h) y ≠ σ (g * h) y).card := by
      refine Finset.card_bij (fun x _ ↦ (σ (g * h))⁻¹ x) (fun x hx ↦ ?_)
        (fun _ _ _ _ heq ↦ (σ (g * h))⁻¹.injective heq) (fun y hy ↦ ⟨σ (g * h) y, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro heq
        apply hx
        have := congrArg (⇑((σ g * σ h)⁻¹)) heq
        simpa using this.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        intro heq
        apply hy
        have := congrArg (⇑(σ g * σ h)) heq
        simpa using this.symm
    rw [hcard_eq]
    exact ((div_lt_iff₀ hNpos).mp hdist).le
  have hsep_card : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ →
      ((Finset.univ.filter fun x : Fin N ↦ (σ g₁)⁻¹ x = (σ g₂)⁻¹ x).card : ℝ) ≤
        2 * ε * (N : ℝ) := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hdivF : g₂⁻¹ * g₁ ∈ F := hS_div g₁ hg₁ g₂ hg₂
    have hdiv_ne : g₂⁻¹ * g₁ ≠ 1 := fun h ↦ hne (by rw [← mul_one g₂, ← h, mul_inv_cancel_left])
    have hA_lt : (σ g₂ * σ (g₂⁻¹ * g₁)).normHammingDist (σ (g₂ * (g₂⁻¹ * g₁))) < ε :=
      hσ.normHammingDist_lt (hS_sub hg₂) hdivF
    rw [mul_inv_cancel_left, Equiv.Perm.normHammingDist_eq_filter_card_div,
      Fintype.card_fin] at hA_lt
    have hB_lt : (σ (g₂⁻¹ * g₁)).permTrace < ε := hσ.2.2.2 (g₂⁻¹ * g₁) hdivF hdiv_ne
    rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hσ.1] at hB_lt
    let A := Finset.univ.filter fun y : Fin N ↦ (σ g₂ * σ (g₂⁻¹ * g₁)) y ≠ σ g₁ y
    let B := Finset.univ.filter fun y : Fin N ↦ σ (g₂⁻¹ * g₁) y = y
    have hsub_y : (Finset.univ.filter fun y : Fin N ↦ σ g₁ y = σ g₂ y) ⊆ A ∪ B := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Finset.mem_union]
      by_cases hfix : σ (g₂⁻¹ * g₁) y = y
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩)
      · left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hfix ?_⟩
        rw [Equiv.Perm.mul_apply, hy] at heq
        exact (σ g₂).injective heq
    have hcard_eq :
        (Finset.univ.filter fun x : Fin N ↦ (σ g₁)⁻¹ x = (σ g₂)⁻¹ x).card =
        (Finset.univ.filter fun y : Fin N ↦ σ g₁ y = σ g₂ y).card := by
      refine Finset.card_bij (fun x _ ↦ (σ g₁)⁻¹ x) (fun x hx ↦ ?_)
        (fun _ _ _ _ heq ↦ (σ g₁)⁻¹.injective heq) (fun y hy ↦ ⟨σ g₁ y, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        calc σ g₁ ((σ g₁)⁻¹ x) = x := (σ g₁).apply_symm_apply x
          _ = σ g₂ ((σ g₂)⁻¹ x) := ((σ g₂).apply_symm_apply x).symm
          _ = σ g₂ ((σ g₁)⁻¹ x) := by rw [hx]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        calc (σ g₁)⁻¹ (σ g₁ y) = y := (σ g₁).symm_apply_apply y
          _ = (σ g₂)⁻¹ (σ g₂ y) := ((σ g₂).symm_apply_apply y).symm
          _ = (σ g₂)⁻¹ (σ g₁ y) := by rw [hy]
    have hcard_le : (Finset.univ.filter fun y : Fin N ↦ σ g₁ y = σ g₂ y).card ≤ A.card + B.card :=
      (Finset.card_le_card hsub_y).trans (Finset.card_union_le A B)
    rw [hcard_eq]
    calc ((Finset.univ.filter fun y : Fin N ↦ σ g₁ y = σ g₂ y).card : ℝ)
      _ ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ε * (N : ℝ) + ε * (N : ℝ) :=
          add_le_add ((div_lt_iff₀ hNpos).mp hA_lt).le ((div_lt_iff₀ hNpos).mp hB_lt).le
      _ = 2 * ε * (N : ℝ) := by ring
  let badMul : Finset (Fin N) :=
    (F ×ˢ F).biUnion fun p ↦ Finset.univ.filter fun x : Fin N ↦
      (σ p.1 * σ p.2)⁻¹ x ≠ (σ (p.1 * p.2))⁻¹ x
  let badSep : Finset (Fin N) :=
    (S ×ˢ S).biUnion fun p ↦
      if p.1 ≠ p.2 then Finset.univ.filter fun x : Fin N ↦ (σ p.1)⁻¹ x = (σ p.2)⁻¹ x else ∅
  have hUc_sub : Uᶜ ⊆ badMul ∪ badSep := by
    intro x hx
    rw [Finset.mem_compl, hU_iff, not_and_or] at hx
    rw [Finset.mem_union]
    rcases hx with h1 | h2
    · left; push Not at h1; obtain ⟨g, hg, h, hh, hne⟩ := h1
      exact Finset.mem_biUnion.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    · right; push Not at h2; obtain ⟨g₁, hg₁, g₂, hg₂, hne, heq⟩ := h2
      refine Finset.mem_biUnion.mpr ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, ?_⟩
      simpa [hne] using heq
  have hbadMul : (badMul.card : ℝ) ≤ ((F.card ^ 2 : ℕ) : ℝ) * (ε * (N : ℝ)) := by
    calc (badMul.card : ℝ)
      _ ≤ ∑ p ∈ F ×ˢ F, ((Finset.univ.filter fun x : Fin N ↦
            (σ p.1 * σ p.2)⁻¹ x ≠ (σ (p.1 * p.2))⁻¹ x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ F ×ˢ F, (ε * (N : ℝ)) := Finset.sum_le_sum fun p hp ↦
          hmul_card p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      _ = ((F.card ^ 2 : ℕ) : ℝ) * (ε * (N : ℝ)) := by simp [Finset.card_product, sq]
  have hbadSep : (badSep.card : ℝ) ≤ ((S.card ^ 2 : ℕ) : ℝ) * (2 * ε * (N : ℝ)) := by
    calc (badSep.card : ℝ)
      _ ≤ ∑ p ∈ S ×ˢ S, ((if p.1 ≠ p.2 then
            Finset.univ.filter fun x : Fin N ↦ (σ p.1)⁻¹ x = (σ p.2)⁻¹ x else ∅).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, (2 * ε * (N : ℝ)) := Finset.sum_le_sum fun p hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          by_cases hne : p.1 ≠ p.2
          · simpa [hne] using hsep_card p.1 h1 p.2 h2 hne
          · have hε_nonneg : 0 ≤ ε :=
              (Equiv.Perm.normHammingDist_nonneg _ _).trans
                (hσ.normHammingDist_lt (hS_sub h1) (hS_sub h2)).le
            simp only [hne, ite_false, Finset.card_empty, Nat.cast_zero]; positivity
      _ = ((S.card ^ 2 : ℕ) : ℝ) * (2 * ε * (N : ℝ)) := by simp [Finset.card_product, sq]
  calc (Uᶜ.card : ℝ)
    _ ≤ (badMul.card : ℝ) + (badSep.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hUc_sub).trans (Finset.card_union_le badMul badSep)
    _ ≤ ((F.card ^ 2 : ℕ) : ℝ) * (ε * (N : ℝ)) +
          ((S.card ^ 2 : ℕ) : ℝ) * (2 * ε * (N : ℝ)) := add_le_add hbadMul hbadSep
    _ = ((F.card ^ 2 + 2 * S.card ^ 2 : ℕ) : ℝ) * ε * (N : ℝ) := by push_cast; ring

private lemma exists_separated_subset {G : Type*} {N : ℕ}
    (σ : G → Equiv.Perm (Fin N)) {S : Finset G} (hS : S.Nonempty) (U : Finset (Fin N)) :
    ∃ I ⊆ U, U.card ≤ S.card ^ 2 * I.card ∧
      ∀ x ∈ I, ∀ x' ∈ I, x ≠ x' → ∀ g₁ ∈ S, ∀ g₂ ∈ S, (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x' := by
  classical
  obtain ⟨g₀, hg₀⟩ := hS
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨∅, Finset.empty_subset _, by simp [← hcard],
        fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    · let B : Finset (Fin N) := (S ×ˢ S).image fun p ↦ σ p.2 ((σ p.1)⁻¹ x₀)
      let U' : Finset (Fin N) := U \ B
      have hB_card : B.card ≤ S.card ^ 2 :=
        Finset.card_image_le.trans (by rw [Finset.card_product, sq])
      have hx₀B : x₀ ∈ B := Finset.mem_image.mpr
        ⟨(g₀, g₀), Finset.mem_product.mpr ⟨hg₀, hg₀⟩, (σ g₀).apply_symm_apply x₀⟩
      have hU'_lt : U'.card < k := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        exact (Finset.mem_sdiff.mp (heq ▸ hx₀)).2 hx₀B
      obtain ⟨I', hI'_sub, hI'_card, hI'_sep⟩ := ih U'.card hU'_lt U' rfl
      have hx₀_not_I' : x₀ ∉ I' := fun h ↦ (Finset.mem_sdiff.mp (hI'_sub h)).2 hx₀B
      refine ⟨insert x₀ I', Finset.insert_subset_iff.mpr ⟨hx₀, hI'_sub.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · have hU_sub : U ⊆ U' ∪ B := fun y hy ↦ by
          by_cases hyB : y ∈ B
          · exact Finset.mem_union_right _ hyB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
        rw [← hcard]
        calc U.card
          _ ≤ (U' ∪ B).card := Finset.card_le_card hU_sub
          _ ≤ U'.card + B.card := Finset.card_union_le U' B
          _ ≤ S.card ^ 2 * I'.card + S.card ^ 2 := add_le_add hI'_card hB_card
          _ = S.card ^ 2 * (I'.card + 1) := by ring
          _ = S.card ^ 2 * (insert x₀ I').card := by rw [Finset.card_insert_of_notMem hx₀_not_I']
      · intro x hx x' hx' hne g₁ hg₁ g₂ hg₂ heq
        rcases Finset.mem_insert.mp hx with rfl | hxI' <;>
          rcases Finset.mem_insert.mp hx' with rfl | hx'I'
        · exact hne rfl
        · refine (Finset.mem_sdiff.mp (hI'_sub hx'I')).2 <| Finset.mem_image.mpr
            ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, ?_⟩
          rw [heq]; exact (σ g₂).apply_symm_apply x'
        · refine (Finset.mem_sdiff.mp (hI'_sub hxI')).2 <| Finset.mem_image.mpr
            ⟨(g₂, g₁), Finset.mem_product.mpr ⟨hg₂, hg₁⟩, ?_⟩
          rw [← heq]; exact (σ g₁).apply_symm_apply x
        · exact hI'_sep x hxI' x' hx'I' hne g₁ hg₁ g₂ hg₂ heq

private lemma finrank_goodSubmodule (D : Type*) [DivisionRing D] {m N : ℕ}
    (U : Finset (Fin N)) :
    let W : Submodule D ((Fin m × Fin N) → D) :=
      { carrier := {v | ∀ i, ∀ x ∉ U, v (i, x) = 0}
        add_mem' := fun ha hb i x hx ↦ by simp [ha i x hx, hb i x hx]
        zero_mem' := fun _ _ _ ↦ rfl
        smul_mem' := fun c _ hv i x hx ↦ by simp [hv i x hx] }
    Module.finrank D W = m * U.card := by
  classical
  intro W
  let e : W ≃ₗ[D] ((Fin m × {x : Fin N // x ∈ U}) → D) :=
    { toFun := fun v p ↦ v.1 (p.1, p.2.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun p ↦ if h : p.2 ∈ U then f (p.1, ⟨p.2, h⟩) else 0, fun i x hx ↦ by simp [hx]⟩
      left_inv := fun v ↦ by
        ext ⟨i, x⟩
        by_cases hx : x ∈ U
        · simp [hx]
        · simp [hx, v.2 i x hx]
      right_inv := fun f ↦ by ext ⟨i, ⟨x, hx⟩⟩; simp [hx] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

private lemma linearIndependent_soficMatrixModel_rows {D G : Type*} [DivisionRing D]
    {m N : ℕ} {σ : G → Equiv.Perm (Fin N)}
    {C : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)}
    {i₀ j₀ : Fin m} {g₀ : G} (hg₀ : (C i₀ j₀).coeff g₀ ≠ 0)
    {U I : Finset (Fin N)} (hIU : I ⊆ U)
    (hU_inj : ∀ x ∈ U, ∀ g₁ ∈ (C i₀ j₀).coeff.support, ∀ g₂ ∈ (C i₀ j₀).coeff.support,
      g₁ ≠ g₂ → (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x)
    (hI_sep : ∀ x ∈ I, ∀ x' ∈ I, x ≠ x' →
      ∀ g₁ ∈ (C i₀ j₀).coeff.support, ∀ g₂ ∈ (C i₀ j₀).coeff.support,
      (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x') :
    LinearIndependent D (fun x : I ↦
      (soficMatrixModel σ C).vecMulLinear (Pi.single (i₀, x.1) (1 : D))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have heval : (∑ y : I, c y * soficMatrixModel σ C (i₀, y.1) (j₀, (σ g₀)⁻¹ x.1)) = 0 := by
    have h0 := congrFun hc (j₀, (σ g₀)⁻¹ x.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul,
      zero_mul] at h0
    have hinner : ∀ y : I,
        (∑ p : Fin m × Fin N, if p = (i₀, y.1) then
          soficMatrixModel σ C p (j₀, (σ g₀)⁻¹ x.1) else 0) =
        soficMatrixModel σ C (i₀, y.1) (j₀, (σ g₀)⁻¹ x.1) := fun y ↦ by
      simp [Finset.sum_ite_eq']
    simpa only [hinner] using h0
  have hg₀_mem : g₀ ∈ (C i₀ j₀).coeff.support := Finsupp.mem_support_iff.mpr hg₀
  have hsingle : ∀ y : I,
      c y * soficMatrixModel σ C (i₀, y.1) (j₀, (σ g₀)⁻¹ x.1) =
        if y = x then c x * (C i₀ j₀).coeff g₀ else 0 := by
    intro y
    rw [soficMatrixModel_apply]
    by_cases hyx : y = x
    · subst hyx
      have hterm : ∀ g ∈ (C i₀ j₀).coeff.support,
          (if (σ g)⁻¹ y.1 = (σ g₀)⁻¹ y.1 then (C i₀ j₀).coeff g else 0) =
          if g = g₀ then (C i₀ j₀).coeff g₀ else 0 := fun g hg ↦ by
        by_cases hgg₀ : g = g₀
        · subst hgg₀; simp
        · have hne : (σ g)⁻¹ y.1 ≠ (σ g₀)⁻¹ y.1 :=
            hU_inj y.1 (hIU y.2) g hg g₀ hg₀_mem hgg₀
          rw [ite_eq_right hne, ite_eq_right hgg₀]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hg₀_mem]
    · have hyx_val : y.1 ≠ x.1 := fun h ↦ hyx (Subtype.ext h)
      have hzero : ∑ g ∈ (C i₀ j₀).coeff.support,
          (if (σ g)⁻¹ y.1 = (σ g₀)⁻¹ x.1 then (C i₀ j₀).coeff g else 0) = 0 :=
        Finset.sum_eq_zero fun g hg ↦
          ite_eq_right (hI_sep y.1 y.2 x.1 x.2 hyx_val g hg g₀ hg₀_mem)
      rw [hzero, mul_zero, ite_eq_right hyx]
  simp_rw [hsingle] at heval
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heval
  exact (mul_eq_zero.mp heval).resolve_right hg₀

end PrivateSoficMatrixModel

/-! ### Elek–Szabó stable finiteness and direct finiteness of sofic group algebras -/

section DirectAndStableFiniteness

/-- **Elek–Szabó theorem** (2004, *J. Algebra* 280(2)): for any division ring `D` and any sofic
group `G`, the group algebra `MonoidAlgebra D G` is stably finite, i.e., every matrix ring
`Matrix (Fin m) (Fin m) (MonoidAlgebra D G)` is Dedekind-finite. -/
public theorem IsSofic.isStablyFiniteRing_monoidAlgebra {D G : Type*} [DivisionRing D] [Group G]
    (hG : IsSofic G) : IsStablyFiniteRing (MonoidAlgebra D G) := by
  classical
  refine ⟨fun m ↦ ⟨fun {A B} hAB ↦ ?_⟩⟩
  by_contra hBA
  let C : Matrix (Fin m) (Fin m) (MonoidAlgebra D G) := B * A - 1
  have hC_ne : C ≠ 0 := sub_ne_zero.mpr hBA
  have hCB : C * B = 0 := by
    simp only [C, sub_mul, Matrix.mul_assoc, hAB, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hex : ∃ i₀ j₀ : Fin m, ∃ g₀ : G, (C i₀ j₀).coeff g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hC_ne
    ext i j g
    exact hall i j g
  obtain ⟨i₀, j₀, g₀, hg₀⟩ := hex
  let S : Finset G := (C i₀ j₀).coeff.support
  have hg₀S : g₀ ∈ S := Finsupp.mem_support_iff.mpr hg₀
  let suppMat (X : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)) : Finset G :=
    Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ (X i j).coeff.support
  have hsupp_sub (X : Matrix (Fin m) (Fin m) (MonoidAlgebra D G)) (i j : Fin m) :
      (X i j).coeff.support ⊆ suppMat X := fun g hg ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩⟩
  let F : Finset G :=
    {1} ∪ suppMat A ∪ suppMat B ∪ suppMat C ∪ (S ×ˢ S).image fun p ↦ p.2⁻¹ * p.1
  have hA_sub : ∀ i j, (A i j).coeff.support ⊆ F := fun i j ↦
    (hsupp_sub A i j).trans (fun _ hg ↦ by simp [F, hg])
  have hB_sub : ∀ i j, (B i j).coeff.support ⊆ F := fun i j ↦
    (hsupp_sub B i j).trans (fun _ hg ↦ by simp [F, hg])
  have hC_sub : ∀ i j, (C i j).coeff.support ⊆ F := fun i j ↦
    (hsupp_sub C i j).trans (fun _ hg ↦ by simp [F, hg])
  have hS_div : ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₂⁻¹ * g₁ ∈ F := fun g₁ hg₁ g₂ hg₂ ↦ by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, rfl⟩
  let a : ℝ := ((F.card ^ 2 + 2 * S.card ^ 2 : ℕ) : ℝ)
  let b : ℝ := ((S.card ^ 2 * m + 1 : ℕ) : ℝ)
  have ha_nonneg : 0 ≤ a := Nat.cast_nonneg _
  have hb_nonneg : 0 ≤ b := Nat.cast_nonneg _
  let denom : ℝ := (a + 1) * (b + 1)
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := 1 / denom
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, σ, hσ⟩ := hG.exists_isSoficApprox F hε_pos
  have hNpos : 0 < N := hσ.1
  let U : Finset (Fin N) :=
    Finset.univ.filter fun x ↦
      (∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x)
  have hU_iff : ∀ x : Fin N, x ∈ U ↔
      (∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x) ∧
      (∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x) := fun x ↦ by simp [U]
  have hU_mul : ∀ x ∈ U, ∀ g ∈ F, ∀ h ∈ F, (σ g * σ h)⁻¹ x = (σ (g * h))⁻¹ x :=
    fun x hx ↦ ((hU_iff x).mp hx).1
  have hU_inj : ∀ x ∈ U, ∀ g₁ ∈ S, ∀ g₂ ∈ S, g₁ ≠ g₂ → (σ g₁)⁻¹ x ≠ (σ g₂)⁻¹ x :=
    fun x hx ↦ ((hU_iff x).mp hx).2
  let W : Submodule D ((Fin m × Fin N) → D) :=
    { carrier := {v | ∀ i, ∀ x ∉ U, v (i, x) = 0}
      add_mem' := fun ha hb i x hx ↦ by simp [ha i x hx, hb i x hx]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c _ hv i x hx ↦ by simp [hv i x hx] }
  let TA := (soficMatrixModel σ A).vecMulLinear
  let TB := (soficMatrixModel σ B).vecMulLinear
  let TC := (soficMatrixModel σ C).vecMulLinear
  have hW_le_range : W ≤ LinearMap.range TB := fun v hv ↦ ⟨TA v, by
    change (v ᵥ* soficMatrixModel σ A) ᵥ* soficMatrixModel σ B = v
    rw [vecMul_soficMatrixModel_mul_of_mem_goodSubmodule hA_sub hB_sub hU_mul hv,
      hAB, soficMatrixModel_one hσ.2.1, Matrix.vecMul_one]⟩
  have hmap_le_ker : W.map TC ≤ LinearMap.ker TB := by
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker]
    change (v ᵥ* soficMatrixModel σ C) ᵥ* soficMatrixModel σ B = 0
    rw [vecMul_soficMatrixModel_mul_of_mem_goodSubmodule hC_sub hB_sub hU_mul hv,
      hCB, soficMatrixModel_zero, Matrix.vecMul_zero]
  have hfinW : Module.finrank D W = m * U.card := finrank_goodSubmodule D U
  have hfinTot : Module.finrank D ((Fin m × Fin N) → D) = m * N := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hrange_ge : m * U.card ≤ Module.finrank D (LinearMap.range TB) :=
    hfinW ▸ Submodule.finrank_mono hW_le_range
  have hU_add : U.card + Uᶜ.card = N := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hker_le : Module.finrank D (LinearMap.ker TB) ≤ m * Uᶜ.card := by
    have hrn := TB.finrank_range_add_finrank_ker
    rw [hfinTot] at hrn
    have hmul_eq : m * U.card + m * Uᶜ.card = m * N := by rw [← mul_add, hU_add]
    omega
  obtain ⟨I, hIU, hU_le_I, hI_sep⟩ := exists_separated_subset σ ⟨g₀, hg₀S⟩ U
  have hlinInd : LinearIndependent D (fun x : I ↦ TC (Pi.single (i₀, x.1) (1 : D))) :=
    linearIndependent_soficMatrixModel_rows hg₀ hIU hU_inj hI_sep
  let vecI : I → W.map TC := fun x ↦
    ⟨TC (Pi.single (i₀, x.1) (1 : D)),
      ⟨Pi.single (i₀, x.1) (1 : D), fun i y hy ↦ by
        have hne : (i, y) ≠ (i₀, x.1) := fun h ↦ by
          have hyx : y = x.1 := congrArg Prod.snd h
          exact hy (hyx ▸ hIU x.2)
        simp [Pi.single_eq_of_ne hne], rfl⟩⟩
  have hvecI_lin : LinearIndependent D vecI :=
    LinearIndependent.of_comp (W.map TC).subtype hlinInd
  have hI_le : I.card ≤ m * Uᶜ.card := by
    have hI_le_map : I.card ≤ Module.finrank D (W.map TC) := by
      simpa [Fintype.card_coe] using hvecI_lin.fintype_card_le_finrank
    exact hI_le_map.trans ((Submodule.finrank_mono hmap_le_ker).trans hker_le)
  have hN_le : N ≤ (S.card ^ 2 * m + 1) * Uᶜ.card := by
    have hU_le : U.card ≤ S.card ^ 2 * (m * Uᶜ.card) :=
      hU_le_I.trans (Nat.mul_le_mul_left _ hI_le)
    calc N = U.card + Uᶜ.card := hU_add.symm
      _ ≤ S.card ^ 2 * (m * Uᶜ.card) + Uᶜ.card := Nat.add_le_add_right hU_le _
      _ = (S.card ^ 2 * m + 1) * Uᶜ.card := by ring
  have hUc_bound : (Uᶜ.card : ℝ) ≤ a * ε * (N : ℝ) :=
    card_bad_compl_le hσ (hC_sub i₀ j₀) hS_div hU_iff
  have hN_real : (N : ℝ) ≤ b * (Uᶜ.card : ℝ) := by
    change (N : ℝ) ≤ ((S.card ^ 2 * m + 1 : ℕ) : ℝ) * (Uᶜ.card : ℝ)
    exact_mod_cast hN_le
  have hprod_lt : b * (a * ε) < 1 := by
    have hdiv_lt : (a * b) / denom < 1 :=
      (div_lt_one hdenom_pos).mpr (mul_lt_mul'' (lt_add_one a) (lt_add_one b) ha_nonneg hb_nonneg)
    have heq : b * (a * ε) = (a * b) / denom := by rw [show ε = 1 / denom from rfl]; ring
    linarith
  have hN_lt_N : (N : ℝ) < (N : ℝ) := calc (N : ℝ)
    _ ≤ b * (Uᶜ.card : ℝ) := hN_real
    _ ≤ b * (a * ε * (N : ℝ)) := mul_le_mul_of_nonneg_left hUc_bound hb_nonneg
    _ = (b * (a * ε)) * (N : ℝ) := by ring
    _ < 1 * (N : ℝ) := mul_lt_mul_of_pos_right hprod_lt (Nat.cast_pos.mpr hNpos)
    _ = (N : ℝ) := one_mul _
  exact lt_irrefl _ hN_lt_N

/-- Low-priority instance of `IsStablyFiniteRing (MonoidAlgebra D G)` for any division ring `D`
and sofic group `G`. -/
instance (priority := 100) IsSofic.instIsStablyFiniteRingMonoidAlgebra
    (D G : Type*) [DivisionRing D] [Group G] [IsSofic G] :
    IsStablyFiniteRing (MonoidAlgebra D G) :=
  IsSofic.isStablyFiniteRing_monoidAlgebra inferInstance

/-- **Elek–Szabó direct finiteness theorem** (Kaplansky's direct finiteness conjecture for sofic
groups): for any division ring `D` and any sofic group `G`, the group algebra `MonoidAlgebra D G`
is Dedekind-finite (`IsDedekindFiniteMonoid`). -/
theorem IsSofic.isDedekindFiniteMonoid_monoidAlgebra {D G : Type*} [DivisionRing D] [Group G]
    (hG : IsSofic G) : IsDedekindFiniteMonoid (MonoidAlgebra D G) := by
  have := hG.isStablyFiniteRing_monoidAlgebra (D := D)
  infer_instance

/-- Low-priority instance of `IsDedekindFiniteMonoid (MonoidAlgebra D G)` for any division ring
`D` and sofic group `G`. -/
instance (priority := 100) IsSofic.instIsDedekindFiniteMonoidMonoidAlgebra
    (D G : Type*) [DivisionRing D] [Group G] [IsSofic G] :
    IsDedekindFiniteMonoid (MonoidAlgebra D G) :=
  IsSofic.isDedekindFiniteMonoid_monoidAlgebra inferInstance

/-- Contrapositive of Elek–Szabó stable finiteness: if `MonoidAlgebra D G` is not stably finite
over some division ring `D`, then `G` is not sofic. -/
theorem not_isSofic_of_not_isStablyFiniteRing_monoidAlgebra {D G : Type*} [DivisionRing D] [Group G]
    (h : ¬ IsStablyFiniteRing (MonoidAlgebra D G)) : ¬ IsSofic G :=
  fun hG ↦ h (hG.isStablyFiniteRing_monoidAlgebra (D := D))

/-- Contrapositive of Elek–Szabó direct finiteness: if `MonoidAlgebra D G` is not Dedekind-finite
over some division ring `D`, then `G` is not sofic. -/
theorem not_isSofic_of_not_isDedekindFiniteMonoid_monoidAlgebra {D G : Type*} [DivisionRing D]
    [Group G] (h : ¬ IsDedekindFiniteMonoid (MonoidAlgebra D G)) : ¬ IsSofic G :=
  fun hG ↦ h (hG.isDedekindFiniteMonoid_monoidAlgebra (D := D))

/-- Non-soficity criterion from a right-invertible element with a nonzero right zero-divisor in
`MonoidAlgebra D G` over any division ring `D`. -/
theorem not_isSofic_of_exists_mul_eq_one_mul_eq_zero {D G : Type*} [DivisionRing D] [Group G]
    (h : ∃ a b c : MonoidAlgebra D G, a * b = 1 ∧ a * c = 0 ∧ c ≠ 0) : ¬ IsSofic G := by
  obtain ⟨a, b, c, hab, hac, hc⟩ := h
  exact not_isSofic_of_not_isDedekindFiniteMonoid_monoidAlgebra
    (Ring.not_isDedekindFiniteMonoid_of_mul_eq_one_mul_eq_zero hab hac hc).2

/-- Concrete nontrivial witness: the rational group algebra $\mathbb{Q}[F_2]$ of the non-abelian
free group of rank $2$ is stably finite. -/
theorem isStablyFiniteRing_monoidAlgebra_rat_freeGroup_fin_two :
    IsStablyFiniteRing (MonoidAlgebra ℚ (FreeGroup (Fin 2))) :=
  (FreeGroup.instIsSofic (Fin 2)).isStablyFiniteRing_monoidAlgebra

/-- Concrete nontrivial positive-characteristic witness: the group algebra
$(\mathbb{Z}/3\mathbb{Z})[F_2]$ of the non-abelian free group of rank $2$ is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_monoidAlgebra_zmod_freeGroup_fin_two :
    IsDedekindFiniteMonoid (MonoidAlgebra (ZMod 3) (FreeGroup (Fin 2))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (FreeGroup.instIsSofic (Fin 2)).isDedekindFiniteMonoid_monoidAlgebra (D := ZMod 3)

end DirectAndStableFiniteness

end Group
