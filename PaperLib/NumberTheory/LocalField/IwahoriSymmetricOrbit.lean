module

public import PaperLib.NumberTheory.LocalField.SymmetricHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Iwahori Congruence Orbits and Local Stabilizer Densities on Symmetric Matrices

Over a nonarchimedean local field $F$ with valuation ring $\mathcal{O}_F$, maximal ideal
$\mathfrak{m}_F$, finite residue field $\kappa_F$ of cardinality $q = |\kappa_F|$, and normalized
additive Haar measures $\mu_{M_n}$ and $\mu_{\mathrm{Sym}_n}$, this module develops the Iwahori
congruence orbit classification and orbit integration theory on nondegenerate symmetric matrices
$S_n(F) = \{Y \in \mathrm{Sym}_n(F) \mid \det Y \neq 0\}$, following Y. Hironaka and F. Sato,
*Local densities of representations of quadratic forms over $p$-adic integers (the non-dyadic
case)*, J. Number Theory **83** (2000), 106–136 (Proposition 1.2 and Theorem 2.1):

1. **Iwahori subgroup and congruence orbits**: the upper-triangular modulo-$\mathfrak{m}_F$ Iwahori
   subgroup $\Gamma_0 \le \mathrm{GL}_n(\mathcal{O}_F)$, its compact open realization in $M_n(F)$
   of volume $(1 - q^{-1})^n q^{-n(n-1)/2}$, and its left congruence orbits
   $\gamma \cdot Y = \gamma Y \gamma^{\mathrm{T}}$ on $\mathrm{Sym}_n(F)$.
2. **Non-dyadic involutive orbit classification**: when $2 \in \mathcal{O}_F^\times$, for any
   non-square unit $\delta \in \mathcal{O}_F^\times$ and uniformizer $\varpi \in F^\times$, every
   $Y \in S_n(F)$ is $\Gamma_0$-congruent to a unique monomial symmetric representative
   $S(\sigma, h, \varepsilon)$ indexed by an involution $\sigma \in \mathfrak{S}_n$, a
   $\sigma$-invariant exponent tuple $h : \mathrm{Fin}\,n \to \mathbb{Z}$, and unit representatives
   $\varepsilon : \mathrm{Fin}\,n \to \{1, \delta\}$ equal to $1$ outside fixed points of $\sigma$.
3. **Local stabilizer density and orbit integration**: for $2 \in \mathcal{O}_F^\times$ and
   $Y_0 \in S_n(F)$, the congruence stabilizer volumes stabilize via matrix Hensel lifting, the
   orbit $\Gamma_0 \cdot Y_0$ is compact and open of positive Haar measure, the local stabilizer
   density $\alpha(\Gamma_0; Y_0)$ satisfies scaling and modulo-$\mathfrak{m}_F^l$ congruence-count
   identities, and continuous functions integrate over $\Gamma_0 \cdot Y_0$ via pullback to
   $\Gamma_0$ divided by $\alpha(\Gamma_0; Y_0)$.

All results are proved under standard Lean axioms.
-/

public section

open Filter IsLocalRing MeasureTheory Measure Multiplicative Set Topology ValuativeRel
open scoped ENNReal Matrix NNRat NNReal Pointwise WithZero

namespace IsNonarchimedeanLocalField

/-! ### 1. Iwahori Subgroup, Matrix Realization, and Congruence Orbits -/

section IwahoriSubgroup

private theorem inv_upperTriangular_mod_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {n : ℕ} (γ : GL (Fin n) R) (hγ : ∀ i j : Fin n, j < i → γ.val i j ∈ maximalIdeal R) :
    ∀ i j : Fin n, j < i → (γ⁻¹).val i j ∈ maximalIdeal R := by
  let M : Matrix (Fin n) (Fin n) (ResidueField R) := γ.val.map (residue R)
  let N : Matrix (Fin n) (Fin n) (ResidueField R) := (γ⁻¹).val.map (residue R)
  have hMN : M * N = 1 := by
    have h1 :
        (γ.val * (γ⁻¹).val).map (residue R) = (1 : Matrix (Fin n) (Fin n) R).map (residue R) :=
      congrArg (Matrix.map · (residue R)) γ.mul_inv
    have hmul : (γ.val * (γ⁻¹).val).map (residue R) = M * N := by
      rw [← RingHom.mapMatrix_apply, map_mul]; rfl
    have hone : (1 : Matrix (Fin n) (Fin n) R).map (residue R) = 1 := by
      rw [← RingHom.mapMatrix_apply, map_one]
    exact hmul.symm.trans (h1.trans hone)
  have htri : M.BlockTriangular id := fun i j hij ↦
    (residue_eq_zero_iff (γ.val i j)).mpr (hγ i j hij)
  have hdiag_ne : ∀ i : Fin n, M i i ≠ 0 := by
    intro i hi0
    have hdet0 : M.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
    have hdet1 : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    rw [hdet0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hN0 : ∀ (j : Fin n) (m : ℕ), ∀ i : Fin n, n - i.val = m → j < i → N i j = 0 := by
    intro j m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him hji
      have h0 : (M * N) i j = 0 := by rw [hMN]; exact Matrix.one_apply_ne hji.ne'
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
      have hrest : ∑ x ∈ Finset.univ.erase i, M i x * N x j = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        rcases lt_or_gt_of_ne hne with hxi | hix
        · rw [htri hxi, zero_mul]
        · have hm' : n - x.val < m := by omega
          rw [ih (n - x.val) hm' x rfl (hji.trans hix), mul_zero]
      rw [hrest, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hdiag_ne i)
  intro i j hji
  exact (residue_eq_zero_iff ((γ⁻¹).val i j)).mp (hN0 j (n - i.val) i rfl hji)

/-- The Iwahori subgroup $\Gamma_0 \le \mathrm{GL}_n(\mathcal{O}_F)$ of integral invertible
matrices that are upper-triangular modulo $\mathfrak{m}_F$. -/
def iwahoriSubgroup (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    Subgroup (GL (Fin n) 𝒪[F]) where
  carrier := {γ : GL (Fin n) 𝒪[F] | ∀ i j : Fin n, j < i → γ.val i j ∈ 𝓂[F]}
  one_mem' i j hji := by
    change (1 : Matrix (Fin n) (Fin n) 𝒪[F]) i j ∈ 𝓂[F]
    rw [Matrix.one_apply_ne hji.ne']; exact Ideal.zero_mem _
  mul_mem' {a b} ha hb i j hji := by
    change (a.val * b.val) i j ∈ 𝓂[F]
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases lt_or_ge k i with hki | hik
    · exact Ideal.mul_mem_right _ _ (ha i k hki)
    · exact Ideal.mul_mem_left _ _ (hb k j (lt_of_lt_of_le hji hik))
  inv_mem' {γ} hγ := inv_upperTriangular_mod_maximalIdeal γ hγ

theorem iwahoriSubgroup_def (F : Type*) [Field F] [ValuativeRel F] (n : ℕ) :
    (iwahoriSubgroup F n : Set (GL (Fin n) 𝒪[F])) =
      {γ : GL (Fin n) 𝒪[F] | ∀ i j : Fin n, j < i → γ.val i j ∈ 𝓂[F]} := by rfl

@[simp, grind =]
theorem mem_iwahoriSubgroup_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GL (Fin n) 𝒪[F]} :
    γ ∈ iwahoriSubgroup F n ↔ ∀ i j : Fin n, j < i → γ.val i j ∈ 𝓂[F] := by rfl

/-- Every diagonal entry of an element of `iwahoriSubgroup F n` is a unit in $\mathcal{O}_F$. -/
theorem isUnit_diag_of_mem_iwahoriSubgroup {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {γ : GL (Fin n) 𝒪[F]} (hγ : γ ∈ iwahoriSubgroup F n) (i : Fin n) :
    IsUnit (γ.val i i) := by
  rw [← notMem_maximalIdeal]
  intro hmem
  let M : Matrix (Fin n) (Fin n) 𝓀[F] := γ.val.map (residue 𝒪[F])
  have htri : M.BlockTriangular id := fun a b hab ↦
    (residue_eq_zero_iff (γ.val a b)).mpr (hγ a b hab)
  have hdet0 : M.det = 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((residue_eq_zero_iff _).mpr hmem)
  have hdetu : IsUnit M.det := by
    have heq : M.det = residue 𝒪[F] γ.val.det := by rw [RingHom.map_det]; rfl
    rw [heq]; exact γ.det.isUnit.map (residue 𝒪[F])
  exact hdetu.ne_zero hdet0

end IwahoriSubgroup

section IwahoriSetAndOrbit

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- Realization in $M_n(F)$ of the Iwahori subgroup $\Gamma_0$, consisting of matrices with
strictly lower-triangular entries in $\mathfrak{m}_F$, diagonal entries in $\mathcal{O}_F^\times$,
and strictly upper-triangular entries in $\mathcal{O}_F$. -/
def iwahoriSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) F) :=
  {A : Matrix (Fin n) (Fin n) F | ∀ i j : Fin n,
    A i j ∈ if j < i then TauCeti.valuationBall F 1
      else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F)}

variable (F) in
theorem iwahoriSet_def (n : ℕ) :
    iwahoriSet F n = {A : Matrix (Fin n) (Fin n) F | ∀ i j : Fin n,
      A i j ∈ if j < i then TauCeti.valuationBall F 1
        else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F)} := by rfl

@[simp, grind =]
theorem mem_iwahoriSet_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ iwahoriSet F n ↔ ∀ i j : Fin n,
      A i j ∈ if j < i then TauCeti.valuationBall F 1
        else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F) := by rfl

variable (F) in
theorem iwahoriSet_eq_pi (n : ℕ) :
    iwahoriSet F n = univ.pi fun i : Fin n ↦ univ.pi fun j : Fin n ↦
      if j < i then TauCeti.valuationBall F 1
      else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F) := by
  ext A
  exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i (mem_univ i) j (mem_univ j)⟩

private theorem valuationBall_antitone_int {a b : ℤ} (hab : a ≤ b) :
    TauCeti.valuationBall F b ⊆ TauCeti.valuationBall F a :=
  fun _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hab).trans h)

private theorem mem_maximalIdeal_iff_coe_mem_valuationBall_one {x : 𝒪[F]} :
    x ∈ 𝓂[F] ↔ (x : F) ∈ TauCeti.valuationBall F 1 := by
  have h := TauCeti.image_maximalIdeal_pow_eq_valuationBall (K := F) 1
  simp only [pow_one, Nat.cast_one] at h
  rw [← h]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩

private theorem isUnit_integer_iff_coe_mem_valuationSphere_zero {x : 𝒪[F]} :
    IsUnit x ↔ (x : F) ∈ TauCeti.valuationSphere F 0 := by
  rw [← notMem_maximalIdeal, mem_maximalIdeal_iff_coe_mem_valuationBall_one,
    TauCeti.valuationSphere_eq_sdiff, Set.mem_sdiff, TauCeti.valuationBall_zero, zero_add]
  exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩

/-- A matrix $A \in M_n(F)$ belongs to `iwahoriSet F n` if and only if it is the image of an
element of `iwahoriSubgroup F n` under `algebraMap 𝒪[F] F`. -/
theorem mem_iwahoriSet_iff_exists_iwahoriSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ iwahoriSet F n ↔
      ∃ γ ∈ iwahoriSubgroup F n, γ.val.map (algebraMap 𝒪[F] F) = A := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · have hint : ∀ i j : Fin n, A i j ∈ 𝒪[F] := fun i j ↦ by
      have hij := hA i j
      by_cases hji : j < i
      · simp only [hji, ↓reduceIte] at hij
        have h0 := valuationBall_antitone_int zero_le_one hij
        rwa [TauCeti.valuationBall_zero] at h0
      · simp only [hji, ↓reduceIte] at hij
        by_cases heq : i = j
        · subst heq
          simp only [↓reduceIte, TauCeti.valuationSphere_eq_sdiff,
            TauCeti.valuationBall_zero] at hij
          exact hij.1
        · simp only [heq, ↓reduceIte, SetLike.mem_coe] at hij
          exact hij
    let A₀ : Matrix (Fin n) (Fin n) 𝒪[F] := fun i j ↦ ⟨A i j, hint i j⟩
    have hlow : ∀ i j : Fin n, j < i → A₀ i j ∈ 𝓂[F] := fun i j hji ↦ by
      have hij := hA i j; simp only [hji, ↓reduceIte] at hij
      exact mem_maximalIdeal_iff_coe_mem_valuationBall_one.mpr hij
    have hdiag : ∀ i : Fin n, IsUnit (A₀ i i) := fun i ↦ by
      have hii := hA i i; simp only [lt_irrefl, ↓reduceIte] at hii
      exact isUnit_integer_iff_coe_mem_valuationSphere_zero.mpr hii
    have hdet : IsUnit A₀.det := by
      rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
      let M : Matrix (Fin n) (Fin n) 𝓀[F] := A₀.map (residue 𝒪[F])
      have htri : M.BlockTriangular id := fun i j hij ↦
        (residue_eq_zero_iff (A₀ i j)).mpr (hlow i j hij)
      change M.det ≠ 0
      rw [Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (residue_ne_zero_iff_isUnit (A₀ i i)).mpr (hdiag i)
    let γ : GL (Fin n) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' A₀ hdet
    exact ⟨γ, hlow, by ext i j; rfl⟩
  · rintro ⟨γ, hγ, rfl⟩ i j
    change (γ.val i j : F) ∈ _
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]
      exact mem_maximalIdeal_iff_coe_mem_valuationBall_one.mp (hγ i j hji)
    · simp only [hji, ↓reduceIte]
      by_cases heq : i = j
      · subst heq; simp only [↓reduceIte]
        exact isUnit_integer_iff_coe_mem_valuationSphere_zero.mp
          (isUnit_diag_of_mem_iwahoriSubgroup hγ i)
      · simp only [heq, ↓reduceIte]; exact (γ.val i j).2

variable (F) in
theorem one_mem_iwahoriSet (n : ℕ) : (1 : Matrix (Fin n) (Fin n) F) ∈ iwahoriSet F n := by
  rw [mem_iwahoriSet_iff_exists_iwahoriSubgroup]
  refine ⟨1, (iwahoriSubgroup F n).one_mem, ?_⟩
  rw [Units.val_one, ← RingHom.mapMatrix_apply, map_one]

theorem mul_mem_iwahoriSet {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ iwahoriSet F n) (hB : B ∈ iwahoriSet F n) :
    A * B ∈ iwahoriSet F n := by
  obtain ⟨γ₁, hγ₁, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hA
  obtain ⟨γ₂, hγ₂, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hB
  rw [mem_iwahoriSet_iff_exists_iwahoriSubgroup]
  refine ⟨γ₁ * γ₂, (iwahoriSubgroup F n).mul_mem hγ₁ hγ₂, ?_⟩
  rw [Units.val_mul, ← RingHom.mapMatrix_apply, map_mul]; rfl

private theorem isOpen_valuationBall_one_local : IsOpen (TauCeti.valuationBall F 1) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  rw [TauCeti.valuationBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mp hϖ) 1]
  exact (Homeomorph.mulLeft₀ ((ϖ ^ (1 : ℤ) : Fˣ) : F) (ϖ ^ (1 : ℤ)).ne_zero).isOpenMap _
    Valuation.isOpen_integer

private theorem isCompact_valuationBall_local (k : ℤ) : IsCompact (TauCeti.valuationBall F k) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  rw [TauCeti.valuationBall_eq_smul_integer ((TauCeti.isUniformizer_def ϖ).mp hϖ) k]
  exact (isCompact_closedBall F 1).image (continuous_const_smul _)

private theorem isOpen_valuationSphere_zero_local : IsOpen (TauCeti.valuationSphere F 0) := by
  rw [TauCeti.valuationSphere_eq_sdiff, TauCeti.valuationBall_zero, zero_add]
  exact Valuation.isOpen_integer.sdiff (isCompact_valuationBall_local 1).isClosed

private theorem isCompact_valuationSphere_zero_local :
    IsCompact (TauCeti.valuationSphere F 0) := by
  rw [TauCeti.valuationSphere_eq_sdiff, TauCeti.valuationBall_zero, zero_add]
  exact (isCompact_closedBall F 1).diff isOpen_valuationBall_one_local

variable (F) in
/-- `iwahoriSet F n` is open in $M_n(F)$. -/
theorem isOpen_iwahoriSet (n : ℕ) : IsOpen (iwahoriSet F n) := by
  rw [iwahoriSet_eq_pi]
  refine isOpen_set_pi finite_univ fun i _ ↦ isOpen_set_pi finite_univ fun j _ ↦ ?_
  split_ifs
  · exact isOpen_valuationBall_one_local
  · exact isOpen_valuationSphere_zero_local
  · exact Valuation.isOpen_integer

variable (F) in
/-- `iwahoriSet F n` is compact in $M_n(F)$. -/
theorem isCompact_iwahoriSet (n : ℕ) : IsCompact (iwahoriSet F n) := by
  rw [iwahoriSet_eq_pi]
  refine isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ ?_
  split_ifs
  · exact isCompact_valuationBall_local 1
  · exact isCompact_valuationSphere_zero_local
  · exact isCompact_closedBall F 1

section Volume

variable [MeasurableSpace F] [BorelSpace F]

private theorem card_fin_lt (n : ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.val := by
  trans (Finset.range i.val).card
  · refine Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  · exact Finset.card_range i.val

private theorem sum_fin_val (n : ℕ) : (∑ i : Fin n, i.val) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

private theorem ennreal_inv_pow_eq_zpow_neg {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxtop : x ≠ ∞) (m : ℕ) :
    (x⁻¹) ^ m = x ^ (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← zpow_neg_one x, ← ENNReal.zpow_add hx0 hxtop]
    congr 1; push_cast; ring

private theorem ennreal_toReal_zpow (x : ℝ≥0∞) (z : ℤ) :
    (x ^ z).toReal = x.toReal ^ z := by
  cases z with
  | ofNat m => simp [ENNReal.toReal_pow]
  | negSucc m => simp [zpow_negSucc, ENNReal.toReal_inv, ENNReal.toReal_pow]

variable (F) in
/-- Volume of `iwahoriSet F n` under `matrixAddHaar F n`:
$\mu_{M_n}(\Gamma_0) = (1 - q^{-1})^n q^{-n(n-1)/2}$. -/
@[simp, grind =]
theorem matrixAddHaar_iwahoriSet (n : ℕ) :
    matrixAddHaar F n (iwahoriSet F n) =
      (1 - (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹) ^ n *
        (Nat.card 𝓀[F] : ℝ≥0∞) ^ (-(n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hq0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hqtop : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [matrixAddHaar_eq_pi, iwahoriSet_eq_pi]
  change (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ TauCeti.localAddHaar F)
    (univ.pi fun i : Fin n ↦ univ.pi fun j : Fin n ↦
      if j < i then TauCeti.valuationBall F 1
      else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F)) = _
  rw [Measure.pi_pi]; simp_rw [Measure.pi_pi]
  have hrow : ∀ i : Fin n,
      (∏ j : Fin n, TauCeti.localAddHaar F
        (if j < i then TauCeti.valuationBall F 1
         else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F))) =
      (1 - (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹) * ((Nat.card 𝓀[F] : ℝ≥0∞)⁻¹) ^ i.val := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, TauCeti.localAddHaar_valuationSphere, neg_zero, zpow_zero,
      mul_one]
    congr 1
    have hrest : ∀ j ∈ Finset.univ.erase i,
        TauCeti.localAddHaar F
          (if j < i then TauCeti.valuationBall F 1
           else if i = j then TauCeti.valuationSphere F 0 else (𝒪[F] : Set F)) =
        if j < i then (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ else 1 := by
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hji : j < i
      · simp [hji, TauCeti.localAddHaar_valuationBall, zpow_neg_one]
      · simp [hji, hne]
    rw [Finset.prod_congr rfl hrest, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    have hfilt : (Finset.univ.erase i).filter (fun j : Fin n ↦ j < i) =
        Finset.univ.filter (fun j : Fin n ↦ j < i) := by
      ext j
      refine ⟨fun hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩,
        fun hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩,
            (Finset.mem_filter.mp hj).2⟩⟩
    rw [hfilt, card_fin_lt]
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_fin_val, ennreal_inv_pow_eq_zpow_neg hq0 hqtop]

variable (F) in
/-- Real-valued Haar volume of `iwahoriSet F n`. -/
theorem matrixAddHaar_real_iwahoriSet (n : ℕ) :
    (matrixAddHaar F n).real (iwahoriSet F n) =
      (1 - (Nat.card 𝓀[F] : ℝ)⁻¹) ^ n *
        (Nat.card 𝓀[F] : ℝ) ^ (-(n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hq1 : (1 : ℝ≥0∞) < Nat.card 𝓀[F] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
  have hinv_le : (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq1.le
  rw [Measure.real, matrixAddHaar_iwahoriSet, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv,
    ennreal_toReal_zpow, ENNReal.toReal_natCast]

variable (F) in
/-- The real-valued Haar volume of `iwahoriSet F n` is strictly positive. -/
theorem matrixAddHaar_real_iwahoriSet_pos (n : ℕ) :
    0 < (matrixAddHaar F n).real (iwahoriSet F n) := by
  rw [matrixAddHaar_real_iwahoriSet]
  have hq1 : (1 : ℝ) < Nat.card 𝓀[F] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[F] := by positivity
  have hsub : 0 < 1 - (Nat.card 𝓀[F] : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1)
  exact mul_pos (pow_pos hsub n) (zpow_pos hq0 _)

end Volume

variable (F) in
/-- The left Iwahori congruence orbit $\Gamma_0 \cdot Y = \{\gamma Y \gamma^{\mathrm{T}} \mid
\gamma \in \Gamma_0\} \subseteq \mathrm{Sym}_n(F)$. -/
def iwahoriOrbitSet (n : ℕ) (Y : symSubmodule F n) : Set (symSubmodule F n) :=
  (fun γ ↦ symCongr γ Y) '' iwahoriSet F n

variable (F) in
theorem iwahoriOrbitSet_def (n : ℕ) (Y : symSubmodule F n) :
    iwahoriOrbitSet F n Y = (fun γ ↦ symCongr γ Y) '' iwahoriSet F n := by rfl

@[simp, grind =]
theorem mem_iwahoriOrbitSet_iff {n : ℕ} {X Y : symSubmodule F n} :
    X ∈ iwahoriOrbitSet F n Y ↔ ∃ γ ∈ iwahoriSet F n, symCongr γ Y = X := by rfl

theorem mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup {n : ℕ} {X Y : symSubmodule F n} :
    X ∈ iwahoriOrbitSet F n Y ↔
      ∃ γ ∈ iwahoriSubgroup F n, symCongr (γ.val.map (algebraMap 𝒪[F] F)) Y = X := by
  rw [mem_iwahoriOrbitSet_iff]
  refine ⟨fun ⟨A, hA, hAY⟩ ↦ ?_, fun ⟨γ, hγ, hγY⟩ ↦ ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hA
    exact ⟨γ, hγ, hAY⟩
  · exact ⟨γ.val.map (algebraMap 𝒪[F] F),
      mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr ⟨γ, hγ, rfl⟩, hγY⟩

theorem self_mem_iwahoriOrbitSet {n : ℕ} (Y : symSubmodule F n) :
    Y ∈ iwahoriOrbitSet F n Y :=
  ⟨1, one_mem_iwahoriSet F n, symCongr_one Y⟩

theorem mem_iwahoriOrbitSet_comm {n : ℕ} {X Y : symSubmodule F n} :
    X ∈ iwahoriOrbitSet F n Y ↔ Y ∈ iwahoriOrbitSet F n X := by
  rw [mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup,
    mem_iwahoriOrbitSet_iff_exists_iwahoriSubgroup]
  have hdir : ∀ {A B : symSubmodule F n},
      (∃ γ ∈ iwahoriSubgroup F n, symCongr (γ.val.map (algebraMap 𝒪[F] F)) B = A) →
      ∃ γ ∈ iwahoriSubgroup F n, symCongr (γ.val.map (algebraMap 𝒪[F] F)) A = B := by
    rintro A B ⟨γ, hγ, rfl⟩
    refine ⟨γ⁻¹, (iwahoriSubgroup F n).inv_mem hγ, ?_⟩
    rw [← symCongr_mul]
    have hmul : (γ⁻¹).val.map (algebraMap 𝒪[F] F) * γ.val.map (algebraMap 𝒪[F] F) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, γ.inv_mul, map_one]
    rw [hmul, symCongr_one]
  exact ⟨hdir, hdir⟩

theorem iwahoriOrbitSet_eq_of_mem {n : ℕ} {X Y : symSubmodule F n}
    (hXY : X ∈ iwahoriOrbitSet F n Y) :
    iwahoriOrbitSet F n X = iwahoriOrbitSet F n Y := by
  obtain ⟨γ₀, hγ₀, rfl⟩ := hXY
  ext Z
  simp only [mem_iwahoriOrbitSet_iff]
  refine ⟨?_, fun ⟨γ, hγ, hZ⟩ ↦ ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ * γ₀, mul_mem_iwahoriSet hγ hγ₀, symCongr_mul γ γ₀ Y⟩
  · obtain ⟨g₀, hg₀, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ₀
    let γ₀_inv := (g₀⁻¹).val.map (algebraMap 𝒪[F] F)
    have hinv_mem : γ₀_inv ∈ iwahoriSet F n :=
      mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr ⟨g₀⁻¹, (iwahoriSubgroup F n).inv_mem hg₀, rfl⟩
    have hmul1 : γ₀_inv * g₀.val.map (algebraMap 𝒪[F] F) = 1 := by
      dsimp [γ₀_inv]
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g₀.inv_mul, map_one]
    refine ⟨γ * γ₀_inv, mul_mem_iwahoriSet hγ hinv_mem, ?_⟩
    rw [symCongr_mul, ← symCongr_mul γ₀_inv, hmul1, symCongr_one, hZ]

theorem disjoint_or_eq_iwahoriOrbitSet {n : ℕ} (X Y : symSubmodule F n) :
    Disjoint (iwahoriOrbitSet F n X) (iwahoriOrbitSet F n Y) ∨
      iwahoriOrbitSet F n X = iwahoriOrbitSet F n Y := by
  by_cases h : Disjoint (iwahoriOrbitSet F n X) (iwahoriOrbitSet F n Y)
  · exact Or.inl h
  · obtain ⟨Z, hZX, hZY⟩ := Set.not_disjoint_iff.mp h
    exact Or.inr ((iwahoriOrbitSet_eq_of_mem hZX).symm.trans (iwahoriOrbitSet_eq_of_mem hZY))

theorem iwahoriOrbitSet_subset_nondegSymSet {n : ℕ} {Y : symSubmodule F n}
    (hY : Y ∈ nondegSymSet F n) :
    iwahoriOrbitSet F n Y ⊆ nondegSymSet F n := by
  rintro X ⟨γ, hγ, rfl⟩
  obtain ⟨g, _, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
  rw [mem_nondegSymSet_iff, coe_symCongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetg : (g.val.map (algebraMap 𝒪[F] F)).det ≠ 0 := by
    have heq : (g.val.map (algebraMap 𝒪[F] F)).det = algebraMap 𝒪[F] F g.val.det := by
      rw [RingHom.map_det]; rfl
    rw [heq]
    exact fun h0 ↦ g.det.ne_zero (Subtype.ext h0)
  exact mul_ne_zero (mul_ne_zero hdetg (mem_nondegSymSet_iff.mp hY)) hdetg

end IwahoriSetAndOrbit

/-! ### 2. Involutive Orbit Representatives and Non-Dyadic Classification -/

section Representatives

/-- Admissibility predicate on $(\sigma, h, \varepsilon)$ indexing Iwahori symmetric orbit
representatives: $\sigma^2 = 1$, $h \circ \sigma = h$, $\varepsilon_i \in \{1, \delta\}$, and
$\varepsilon_i = 1$ whenever $\sigma(i) \neq i$. -/
def IsIwahoriRepIndex {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) : Prop :=
  σ * σ = 1 ∧ (∀ i, h (σ i) = h i) ∧ (∀ i, ε i = 1 ∨ ε i = δ) ∧ (∀ i, σ i ≠ i → ε i = 1)

theorem isIwahoriRepIndex_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (δ : 𝒪[F]ˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) :
    IsIwahoriRepIndex δ σ h ε ↔
      σ * σ = 1 ∧ (∀ i, h (σ i) = h i) ∧ (∀ i, ε i = 1 ∨ ε i = δ) ∧
        (∀ i, σ i ≠ i → ε i = 1) := by rfl

@[simp, grind =]
theorem isIwahoriRepIndex_iff {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ} :
    IsIwahoriRepIndex δ σ h ε ↔
      σ * σ = 1 ∧ (∀ i, h (σ i) = h i) ∧ (∀ i, ε i = 1 ∨ ε i = δ) ∧
        (∀ i, σ i ≠ i → ε i = 1) := by rfl

private theorem perm_apply_apply_of_mul_self_eq_one {α : Type*} {σ : Equiv.Perm α}
    (hσ : σ * σ = 1) (i : α) : σ (σ i) = i :=
  Equiv.Perm.ext_iff.mp hσ i

private theorem repIndex_eps_perm {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (i : Fin n) :
    ε (σ i) = ε i := by
  by_cases hi : σ i = i
  · rw [hi]
  · have hσi : σ (σ i) ≠ σ i := by
      rw [perm_apply_apply_of_mul_self_eq_one h_idx.1 i]; exact Ne.symm hi
    rw [h_idx.2.2.2 (σ i) hσi, h_idx.2.2.2 i hi]

/-- Monomial matrix $S(\sigma, h, \varepsilon)$ with $(i, j)$-entry $\varepsilon_i \varpi^{h_i}$ if
$i = \sigma(j)$ and $0$ otherwise. -/
def iwahoriRepMat {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (ϖ : Fˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) :
    Matrix (Fin n) (Fin n) F :=
  fun i j ↦ if i = σ j then ((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i) else 0

theorem iwahoriRepMat_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (ϖ : Fˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) :
    iwahoriRepMat ϖ σ h ε =
      fun i j ↦ if i = σ j then ((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i) else 0 := by rfl

@[simp, grind =]
theorem iwahoriRepMat_apply {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (ϖ : Fˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) (i j : Fin n) :
    iwahoriRepMat ϖ σ h ε i j =
      if i = σ j then ((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i) else 0 := by rfl

/-- When $(\sigma, h, \varepsilon)$ satisfies `IsIwahoriRepIndex δ σ h ε`, `iwahoriRepMat ϖ σ h ε`
is symmetric. -/
theorem isSymm_iwahoriRepMat {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (ϖ : Fˣ) (h_idx : IsIwahoriRepIndex δ σ h ε) :
    (iwahoriRepMat ϖ σ h ε).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, iwahoriRepMat_apply]
  have hiff : j = σ i ↔ i = σ j :=
    ⟨fun hji ↦ by rw [hji, perm_apply_apply_of_mul_self_eq_one h_idx.1 i],
     fun hij ↦ by rw [hij, perm_apply_apply_of_mul_self_eq_one h_idx.1 j]⟩
  by_cases hji : j = σ i
  · have hij : i = σ j := hiff.mp hji
    rw [ite_eq_left hji, ite_eq_left hij, hji, repIndex_eps_perm h_idx i, h_idx.2.1 i]
  · have hij : i ≠ σ j := fun h ↦ hji (hiff.mpr h)
    rw [ite_eq_right hji, ite_eq_right hij]

/-- Bundled symmetric representative `iwahoriRepMat ϖ σ h ε` in `symSubmodule F n`. -/
def iwahoriRepSym {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (ϖ : Fˣ) (h_idx : IsIwahoriRepIndex δ σ h ε) : symSubmodule F n :=
  mkSym (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx)

theorem iwahoriRepSym_def {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (ϖ : Fˣ) (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriRepSym ϖ h_idx = mkSym (iwahoriRepMat ϖ σ h ε) (isSymm_iwahoriRepMat ϖ h_idx) := by rfl

@[simp, grind =]
theorem coe_iwahoriRepSym {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (ϖ : Fˣ) (h_idx : IsIwahoriRepIndex δ σ h ε) :
    (iwahoriRepSym ϖ h_idx : Matrix (Fin n) (Fin n) F) = iwahoriRepMat ϖ σ h ε := by
  rw [iwahoriRepSym, coe_mkSym]

private theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroupWithZero G] {ι : Type*} (s : Finset ι)
    {a : G} (ha : a ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ (f i)) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Determinant formula for `iwahoriRepMat ϖ σ h ε`:
$\det S(\sigma, h, \varepsilon) = \mathrm{sgn}(\sigma) (\prod_i \varepsilon_i)
\varpi^{\sum_i h_i}$. -/
theorem det_iwahoriRepMat {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    (ϖ : Fˣ) (σ : Equiv.Perm (Fin n)) (h : Fin n → ℤ) (ε : Fin n → 𝒪[F]ˣ) :
    (iwahoriRepMat ϖ σ h ε).det =
      ((Equiv.Perm.sign σ : ℤ) : F) * (∏ i : Fin n, ((ε i : 𝒪[F]) : F)) *
        (ϖ : F) ^ (∑ i : Fin n, h i) := by
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · simp only [iwahoriRepMat_apply, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
    rw [Equiv.prod_comp σ (fun i ↦ ((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)),
      Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ ϖ.ne_zero, mul_assoc]
  · intro τ _ hτ
    have hex : ∃ i : Fin n, τ i ≠ σ i := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀), smul_zero]
    simp [iwahoriRepMat_apply, hi₀]
  · intro hmem; exact (hmem (Finset.mem_univ σ)).elim

/-- Every `iwahoriRepSym ϖ h_idx` lies in the nondegenerate symmetric locus `nondegSymSet F n`. -/
theorem iwahoriRepSym_mem_nondegSymSet {F : Type*} [Field F] [ValuativeRel F] {n : ℕ}
    {δ : 𝒪[F]ˣ} {σ : Equiv.Perm (Fin n)} {h : Fin n → ℤ} {ε : Fin n → 𝒪[F]ˣ}
    (ϖ : Fˣ) (h_idx : IsIwahoriRepIndex δ σ h ε) :
    iwahoriRepSym ϖ h_idx ∈ nondegSymSet F n := by
  rw [mem_nondegSymSet_iff, coe_iwahoriRepSym, det_iwahoriRepMat]
  have hsgn : (((Equiv.Perm.sign σ : ℤ) : F)) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have heps : (∏ i : Fin n, ((ε i : 𝒪[F]) : F)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ fun h0 ↦ (ε i).ne_zero (Subtype.ext h0)
  exact mul_ne_zero (mul_ne_zero hsgn heps) (zpow_ne_zero _ ϖ.ne_zero)

end Representatives

section Classification

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem toAdd_val_repTerm {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (u : 𝒪[F]ˣ) (k : ℤ) :
    let hu0 : ((u : 𝒪[F]) : F) * (ϖ : F) ^ k ≠ 0 :=
      mul_ne_zero (fun h0 ↦ u.ne_zero (Subtype.ext h0)) (zpow_ne_zero k ϖ.ne_zero)
    (TauCeti.normalizedValuation F (Units.mk0 _ hu0)).toAdd = k := by
  intro hu0
  have heq : Units.mk0 (((u : 𝒪[F]) : F) * (ϖ : F) ^ k) hu0 =
      Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u * ϖ ^ k := by
    ext; simp
  rw [heq, map_mul, TauCeti.normalizedValuation_integerUnits, one_mul,
    TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]

/-- Unconditional uniqueness of $(\sigma, h)$ across Iwahori congruence orbits of monomial
symmetric representatives. -/
theorem iwahoriRepIndex_perm_exp_unique {δ : 𝒪[F]ˣ} {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {σ σ' : Equiv.Perm (Fin n)} {h h' : Fin n → ℤ} {ε ε' : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (h_idx' : IsIwahoriRepIndex δ σ' h' ε')
    {γ : Matrix (Fin n) (Fin n) F} (hγ : γ ∈ iwahoriSet F n)
    (hcongr : symCongr γ (iwahoriRepSym ϖ h_idx) = iwahoriRepSym ϖ h_idx') :
    σ = σ' ∧ h = h' := by
  obtain ⟨g, hg, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
  let γ_F := g.val.map (algebraMap 𝒪[F] F)
  let γ_inv := (g⁻¹).val.map (algebraMap 𝒪[F] F)
  have hγ_inv_mem : γ_inv ∈ iwahoriSet F n :=
    mem_iwahoriSet_iff_exists_iwahoriSubgroup.mpr ⟨g⁻¹, (iwahoriSubgroup F n).inv_mem hg, rfl⟩
  have hinv_mul : γ_inv * γ_F = 1 := by
    dsimp [γ_F, γ_inv]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g.inv_mul, map_one]
  have hc : γ_F * iwahoriRepMat ϖ σ h ε * γ_Fᵀ = iwahoriRepMat ϖ σ' h' ε' := by
    simpa only [coe_symCongr, coe_iwahoriRepSym] using congrArg Subtype.val hcongr
  have hmat : γ_F * iwahoriRepMat ϖ σ h ε = iwahoriRepMat ϖ σ' h' ε' * γ_invᵀ := by
    calc γ_F * iwahoriRepMat ϖ σ h ε
        = (γ_F * iwahoriRepMat ϖ σ h ε * γ_Fᵀ) * γ_invᵀ := by
          rw [Matrix.mul_assoc _ γ_Fᵀ, ← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one,
            Matrix.mul_one]
      _ = iwahoriRepMat ϖ σ' h' ε' * γ_invᵀ := by rw [hc]
  have hentry : ∀ i j : Fin n,
      γ_F i (σ j) * (((ε j : 𝒪[F]) : F) * (ϖ : F) ^ (h j)) =
        (((ε' i : 𝒪[F]) : F) * (ϖ : F) ^ (h' i)) * γ_inv j (σ' i) := by
    intro i j
    have hij := congrFun (congrFun hmat i) j
    have hL : (γ_F * iwahoriRepMat ϖ σ h ε) i j =
        γ_F i (σ j) * (((ε j : 𝒪[F]) : F) * (ϖ : F) ^ (h j)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
      · simp [iwahoriRepMat_apply, repIndex_eps_perm h_idx j, h_idx.2.1 j]
      · intro k _ hk; simp [iwahoriRepMat_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : (iwahoriRepMat ϖ σ' h' ε' * γ_invᵀ) i j =
        (((ε' i : 𝒪[F]) : F) * (ϖ : F) ^ (h' i)) * γ_inv j (σ' i) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ' i)]
      · simp [iwahoriRepMat_apply, perm_apply_apply_of_mul_self_eq_one h_idx'.1 i]
      · intro k _ hk
        have hik : i ≠ σ' k := fun heq ↦ hk (by
          rw [heq, perm_apply_apply_of_mul_self_eq_one h_idx'.1 k])
        simp [iwahoriRepMat_apply, hik]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact hL.symm.trans (hij.trans hR)
  have hle_and_unit : ∀ j : Fin n,
      h' (σ j) ≤ h j ∧ (h' (σ j) = h j → γ_inv j (σ' (σ j)) ∉ TauCeti.valuationBall F 1) := by
    intro j
    have heq := hentry (σ j) j
    have hd := isUnit_diag_of_mem_iwahoriSubgroup hg (σ j)
    have hdiag_ne : γ_F (σ j) (σ j) ≠ 0 := by
      change (g.val (σ j) (σ j) : F) ≠ 0
      exact fun h0 ↦ hd.ne_zero (Subtype.ext h0)
    have hterm_ne : ((ε j : 𝒪[F]) : F) * (ϖ : F) ^ (h j) ≠ 0 :=
      mul_ne_zero (fun h0 ↦ (ε j).ne_zero (Subtype.ext h0)) (zpow_ne_zero _ ϖ.ne_zero)
    have hterm'_ne : ((ε' (σ j) : 𝒪[F]) : F) * (ϖ : F) ^ (h' (σ j)) ≠ 0 :=
      mul_ne_zero (fun h0 ↦ (ε' (σ j)).ne_zero (Subtype.ext h0)) (zpow_ne_zero _ ϖ.ne_zero)
    have hL_ne : γ_F (σ j) (σ j) * (((ε j : 𝒪[F]) : F) * (ϖ : F) ^ (h j)) ≠ 0 :=
      mul_ne_zero hdiag_ne hterm_ne
    have hinv_ne : γ_inv j (σ' (σ j)) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq; exact hL_ne heq
    have hinv_int : γ_inv j (σ' (σ j)) ∈ (𝒪[F] : Set F) := ((g⁻¹).val j (σ' (σ j))).2
    let u_inv : Fˣ := Units.mk0 (γ_inv j (σ' (σ j))) hinv_ne
    have hv_nonneg : 0 ≤ (TauCeti.normalizedValuation F u_inv).toAdd :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u_inv).mp hinv_int
    have hdiag_val :
        (TauCeti.normalizedValuation F (Units.mk0 (γ_F (σ j) (σ j)) hdiag_ne)).toAdd = 0 := by
      have hmap : Units.mk0 (γ_F (σ j) (σ j)) hdiag_ne =
          Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) hd.unit := by
        apply Units.ext
        change (g.val (σ j) (σ j) : F) = ((hd.unit : 𝒪[F]) : F)
        exact congrArg Subtype.val hd.unit_spec.symm
      rw [hmap, TauCeti.normalizedValuation_integerUnits, toAdd_one]
    have hval_eq : h j = h' (σ j) + (TauCeti.normalizedValuation F u_inv).toAdd := by
      have hu_eq : Units.mk0 (γ_F (σ j) (σ j)) hdiag_ne * Units.mk0 _ hterm_ne =
          Units.mk0 _ hterm'_ne * u_inv := Units.ext heq
      have hv := congrArg (fun x : Fˣ ↦ (TauCeti.normalizedValuation F x).toAdd) hu_eq
      rw [map_mul, toAdd_mul, map_mul, toAdd_mul, hdiag_val, zero_add,
        toAdd_val_repTerm hϖ, toAdd_val_repTerm hϖ] at hv
      exact hv
    refine ⟨by omega, fun hhj hball ↦ ?_⟩
    have hv0 : (TauCeti.normalizedValuation F u_inv).toAdd = 0 := by omega
    rcases (TauCeti.mem_valuationBall_iff.mp hball) with h0 | hexp
    · exact hinv_ne h0
    · change WithZero.exp 1 ≤ TauCeti.normalizedValuationWithZero F (u_inv : F) at hexp
      rw [TauCeti.normalizedValuationWithZero_coe,
        ← ofAdd_toAdd (TauCeti.normalizedValuation F u_inv), hv0,
        ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp] at hexp
      omega
  have hsum_eq : (∑ j : Fin n, h' (σ j)) = ∑ j : Fin n, h j := by
    have hdet_congr : (γ_F * iwahoriRepMat ϖ σ h ε * γ_Fᵀ).det =
        (iwahoriRepMat ϖ σ' h' ε').det := congrArg Matrix.det hc
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_iwahoriRepMat,
      det_iwahoriRepMat] at hdet_congr
    have hsgn_u : IsUnit ((Equiv.Perm.sign σ : ℤ) : 𝒪[F]) :=
      (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom 𝒪[F])
    have hsgn'_u : IsUnit ((Equiv.Perm.sign σ' : ℤ) : 𝒪[F]) :=
      (Equiv.Perm.sign σ').isUnit.map (Int.castRingHom 𝒪[F])
    let uL : 𝒪[F]ˣ := g.det * hsgn_u.unit * (∏ i : Fin n, ε i) * g.det
    let uR : 𝒪[F]ˣ := hsgn'_u.unit * (∏ i : Fin n, ε' i)
    have hcast_eq : ((uL : 𝒪[F]) : F) * (ϖ : F) ^ (∑ i : Fin n, h i) =
        ((uR : 𝒪[F]) : F) * (ϖ : F) ^ (∑ i : Fin n, h' i) := by
      have hdetg : γ_F.det = ((g.det : 𝒪[F]) : F) := by
        dsimp [γ_F]
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
      have hs1 : ((hsgn_u.unit : 𝒪[F]) : F) = ((Equiv.Perm.sign σ : ℤ) : F) := by
        rw [hsgn_u.unit_spec]; norm_cast
      have hs2 : ((hsgn'_u.unit : 𝒪[F]) : F) = ((Equiv.Perm.sign σ' : ℤ) : F) := by
        rw [hsgn'_u.unit_spec]; norm_cast
      dsimp [uL, uR]
      push_cast [hs1, hs2]
      rw [← hdetg]
      calc (γ_F.det * ((Equiv.Perm.sign σ : ℤ) : F) * (∏ x : Fin n, ((ε x : 𝒪[F]) : F)) *
              γ_F.det) * (ϖ : F) ^ (∑ i : Fin n, h i)
          = γ_F.det * (((Equiv.Perm.sign σ : ℤ) : F) * (∏ x : Fin n, ((ε x : 𝒪[F]) : F)) *
              (ϖ : F) ^ (∑ i : Fin n, h i)) * γ_F.det := by ring
        _ = ((Equiv.Perm.sign σ' : ℤ) : F) * (∏ x : Fin n, ((ε' x : 𝒪[F]) : F)) *
              (ϖ : F) ^ (∑ i : Fin n, h' i) := hdet_congr
    have hvL := toAdd_val_repTerm hϖ uL (∑ i : Fin n, h i)
    have hvR := toAdd_val_repTerm hϖ uR (∑ i : Fin n, h' i)
    have hsum1 : (∑ i : Fin n, h i) = ∑ i : Fin n, h' i := by
      rw [← hvL, ← hvR]; congr 2; exact Units.ext hcast_eq
    rw [Equiv.sum_comp σ h', hsum1.symm]
  have h_eq_perm : ∀ j : Fin n, h' (σ j) = h j := fun j ↦
    (Finset.sum_eq_sum_iff_of_le fun k _ ↦ (hle_and_unit k).1).mp hsum_eq j (Finset.mem_univ j)
  have hle_idx : ∀ j : Fin n, j.val ≤ (σ' (σ j)).val := by
    intro j
    by_contra hlt; push Not at hlt
    have hlt_fin : σ' (σ j) < j := hlt
    have hball : γ_inv j (σ' (σ j)) ∈ TauCeti.valuationBall F 1 := by
      have hh := hγ_inv_mem j (σ' (σ j)); simpa only [hlt_fin, ↓reduceIte] using hh
    exact (hle_and_unit j).2 (h_eq_perm j) hball
  have hτ_eq : ∀ j : Fin n, σ' (σ j) = j := by
    have hsum_val : (∑ j : Fin n, j.val) = ∑ j : Fin n, (σ' (σ j)).val :=
      (Equiv.sum_comp (σ' * σ) (fun k : Fin n ↦ k.val)).symm
    intro j
    exact Fin.ext (((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hle_idx k).mp hsum_val j
      (Finset.mem_univ j)).symm)
  have hσσ' : σ = σ' := by
    apply Equiv.ext; intro i
    have h1 := hτ_eq (σ i)
    rw [perm_apply_apply_of_mul_self_eq_one h_idx.1 i] at h1
    exact h1.symm
  refine ⟨hσσ', ?_⟩
  ext i
  rw [← perm_apply_apply_of_mul_self_eq_one h_idx.1 i, h_idx.2.1 (σ i), ← h_eq_perm (σ i),
    perm_apply_apply_of_mul_self_eq_one h_idx.1 i]

/-- **Uniqueness of Iwahori symmetric orbit representatives** (Hironaka–Sato, Theorem 2.1): on a
non-dyadic local field ($2 \in \mathcal{O}_F^\times$), if $\gamma \cdot S(\sigma, h, \varepsilon) =
S(\sigma', h', \varepsilon')$ for $\gamma \in \Gamma_0$, then $(\sigma, h, \varepsilon) =
(\sigma', h', \varepsilon')$. -/
theorem iwahoriRepIndex_unique (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {σ σ' : Equiv.Perm (Fin n)} {h h' : Fin n → ℤ} {ε ε' : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (h_idx' : IsIwahoriRepIndex δ σ' h' ε')
    {γ : Matrix (Fin n) (Fin n) F} (hγ : γ ∈ iwahoriSet F n)
    (hcongr : symCongr γ (iwahoriRepSym ϖ h_idx) = iwahoriRepSym ϖ h_idx') :
    σ = σ' ∧ h = h' ∧ ε = ε' := by
  obtain ⟨rfl, rfl⟩ := iwahoriRepIndex_perm_exp_unique hϖ h_idx h_idx' hγ hcongr
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨g, hg, rfl⟩ := mem_iwahoriSet_iff_exists_iwahoriSubgroup.mp hγ
  let γ_F := g.val.map (algebraMap 𝒪[F] F)
  let γ_inv := (g⁻¹).val.map (algebraMap 𝒪[F] F)
  have hinv_mul : γ_inv * γ_F = 1 := by
    dsimp [γ_F, γ_inv]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, g.inv_mul, map_one]
  have hc : γ_F * iwahoriRepMat ϖ σ h ε * γ_Fᵀ = iwahoriRepMat ϖ σ h ε' := by
    simpa only [coe_symCongr, coe_iwahoriRepSym] using congrArg Subtype.val hcongr
  have hmat : γ_F * iwahoriRepMat ϖ σ h ε = iwahoriRepMat ϖ σ h ε' * γ_invᵀ := by
    calc γ_F * iwahoriRepMat ϖ σ h ε
        = (γ_F * iwahoriRepMat ϖ σ h ε * γ_Fᵀ) * γ_invᵀ := by
          rw [Matrix.mul_assoc _ γ_Fᵀ, ← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one,
            Matrix.mul_one]
      _ = iwahoriRepMat ϖ σ h ε' * γ_invᵀ := by rw [hc]
  have hδ_res : ¬ IsSquare (Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) δ) := by
    rw [← TauCeti.isSquare_unitsMap_subtype_iff h2u δ]
    intro ⟨x, hx⟩
    have hx0 : (TauCeti.normalizedValuation F x).toAdd = 0 := by
      have hsq : (TauCeti.normalizedValuation F (x * x)).toAdd = 0 := by
        rw [← hx, TauCeti.normalizedValuation_integerUnits, toAdd_one]
      rw [map_mul, toAdd_mul] at hsq; omega
    have hmem : x ∈ TauCeti.unitFiltration F 0 :=
      (TauCeti.mem_unitFiltration_zero x).mpr
        ((TauCeti.normalizedValuation_eq_one_iff x).mp (toAdd.injective hx0))
    let x₀ : 𝒪[F]ˣ := TauCeti.unitFiltrationZeroEquivIntegerUnits ⟨x, hmem⟩
    have hx₀ : Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) x₀ = x :=
      Units.ext (TauCeti.coe_unitFiltrationZeroEquivIntegerUnits ⟨x, hmem⟩)
    exact hδ ⟨x₀, Units.ext (Subtype.ext (by
      have hc0 := congrArg Units.val hx
      rw [← hx₀] at hc0; exact hc0))⟩
  ext i
  by_cases hi : σ i = i
  · have hij := congrFun (congrFun hmat i) i
    have hL : (γ_F * iwahoriRepMat ϖ σ h ε) i i =
        γ_F i i * (((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [iwahoriRepMat_apply, hi]
      · intro k _ hk
        have hne : k ≠ i := hk
        rw [iwahoriRepMat_apply, hi]
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hR : (iwahoriRepMat ϖ σ h ε' * γ_invᵀ) i i =
        (((ε' i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)) * γ_inv i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [iwahoriRepMat_apply, hi]
      · intro k _ hk
        have hik : i ≠ σ k := fun heq ↦ hk (by
          rw [← hi, σ.injective.eq_iff] at heq; exact heq.symm)
        simp [iwahoriRepMat_apply, hik]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have heqF : γ_F i i * (((ε i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)) =
        (((ε' i : 𝒪[F]) : F) * (ϖ : F) ^ (h i)) * γ_inv i i := hL.symm.trans (hij.trans hR)
    have hcanc : γ_F i i * ((ε i : 𝒪[F]) : F) = ((ε' i : 𝒪[F]) : F) * γ_inv i i :=
      mul_right_cancel₀ (zpow_ne_zero (h i) ϖ.ne_zero) (by linear_combination heqF)
    have hint_eq : g.val i i * (ε i : 𝒪[F]) = (ε' i : 𝒪[F]) * (g⁻¹).val i i :=
      Subtype.ext hcanc
    have hinv_res : residue 𝒪[F] (g.val i i) * residue 𝒪[F] ((g⁻¹).val i i) = 1 := by
      have h1 : residue 𝒪[F] ((g.val * (g⁻¹).val) i i) = 1 := by
        rw [g.mul_inv, Matrix.one_apply_eq, map_one]
      rw [Matrix.mul_apply, _root_.map_sum, Finset.sum_eq_single i] at h1
      · simpa only [map_mul] using h1
      · intro k _ hk
        rw [map_mul]
        rcases lt_or_gt_of_ne hk with hki | hik
        · rw [(residue_eq_zero_iff _).mpr (hg i k hki), zero_mul]
        · rw [(residue_eq_zero_iff _).mpr (((iwahoriSubgroup F n).inv_mem hg) k i hik), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hres_sq : (residue 𝒪[F] (g.val i i)) ^ 2 * residue 𝒪[F] (ε i : 𝒪[F]) =
        residue 𝒪[F] (ε' i : 𝒪[F]) := by
      have hm := congrArg (residue 𝒪[F]) hint_eq
      simp only [map_mul] at hm
      calc (residue 𝒪[F] (g.val i i)) ^ 2 * residue 𝒪[F] (ε i : 𝒪[F])
          = residue 𝒪[F] (g.val i i) *
              (residue 𝒪[F] (g.val i i) * residue 𝒪[F] (ε i : 𝒪[F])) := by ring
        _ = residue 𝒪[F] (g.val i i) *
              (residue 𝒪[F] (ε' i : 𝒪[F]) * residue 𝒪[F] ((g⁻¹).val i i)) := by rw [hm]
        _ = residue 𝒪[F] (ε' i : 𝒪[F]) *
              (residue 𝒪[F] (g.val i i) * residue 𝒪[F] ((g⁻¹).val i i)) := by ring
        _ = residue 𝒪[F] (ε' i : 𝒪[F]) := by rw [hinv_res, mul_one]
    let ug : 𝓀[F]ˣ := Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F])
      (isUnit_diag_of_mem_iwahoriSubgroup hg i).unit
    have hug : (ug : 𝓀[F]) = residue 𝒪[F] (g.val i i) := by
      change residue 𝒪[F] ((isUnit_diag_of_mem_iwahoriSubgroup hg i).unit : 𝒪[F]) = _
      rw [(isUnit_diag_of_mem_iwahoriSubgroup hg i).unit_spec]
    rcases h_idx.2.2.1 i with he1 | heδ <;> rcases h_idx'.2.2.1 i with he1' | heδ'
    · rw [he1, he1']
    · exfalso; apply hδ_res
      refine ⟨ug, Units.ext ?_⟩
      change (Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) δ : 𝓀[F]) = (ug : 𝓀[F]) * (ug : 𝓀[F])
      rw [hug, ← sq]
      have hs := hres_sq; rw [he1, heδ', Units.val_one, map_one, mul_one] at hs
      exact hs.symm
    · exfalso; apply hδ_res
      refine ⟨ug⁻¹, Units.ext ?_⟩
      change (Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) δ : 𝓀[F]) = (ug⁻¹ : 𝓀[F]ˣ) * (ug⁻¹ : 𝓀[F]ˣ)
      have hs := hres_sq; rw [heδ, he1', Units.val_one, map_one] at hs
      have hug_ne : (ug : 𝓀[F]) ≠ 0 := ug.ne_zero
      rw [← hug] at hs
      apply mul_left_cancel₀ (pow_ne_zero 2 hug_ne)
      calc (ug : 𝓀[F]) ^ 2 * residue 𝒪[F] (δ : 𝒪[F]) = 1 := hs
        _ = (ug : 𝓀[F]) ^ 2 * ((ug⁻¹ : 𝓀[F]ˣ) * (ug⁻¹ : 𝓀[F]ˣ)) := by
            rw [sq, mul_assoc, ← mul_assoc (ug : 𝓀[F]) (ug⁻¹ : 𝓀[F]ˣ), Units.mul_inv, one_mul,
              Units.mul_inv]
    · rw [heδ, heδ']
  · rw [h_idx.2.2.2 i hi, h_idx'.2.2.2 i hi]

/-- Orbit-equality form of `iwahoriRepIndex_unique`. -/
theorem iwahoriRepIndex_unique_of_iwahoriOrbitSet_eq (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} {σ σ' : Equiv.Perm (Fin n)} {h h' : Fin n → ℤ} {ε ε' : Fin n → 𝒪[F]ˣ}
    (h_idx : IsIwahoriRepIndex δ σ h ε) (h_idx' : IsIwahoriRepIndex δ σ' h' ε')
    (horb : iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) =
      iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx')) :
    σ = σ' ∧ h = h' ∧ ε = ε' := by
  have hmem : iwahoriRepSym ϖ h_idx' ∈ iwahoriOrbitSet F n (iwahoriRepSym ϖ h_idx) :=
    horb ▸ self_mem_iwahoriOrbitSet (iwahoriRepSym ϖ h_idx')
  obtain ⟨γ, hγ, hcongr⟩ := hmem
  exact iwahoriRepIndex_unique h2u hδ hϖ h_idx h_idx' hγ hcongr


end Classification

end IsNonarchimedeanLocalField
