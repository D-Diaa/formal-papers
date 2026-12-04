module

public import PaperLib.InformationTheory.Coding.LinearizedRankMetric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# McGuire--Sheekey Companion Matrix Rank Formula

This module establishes the McGuire--Sheekey companion matrix rank formula for $\sigma$-linearized
polynomials over finite cyclic Galois extensions under standard Lean axioms:

1. **McGuire--Sheekey companion matrix and $\sigma$-degree characterizations**:
   - `LinearizedRankMetric.companionMatrix f`: the $k \times k$ companion matrix $C_f \in M_k(L)$
     of a $\sigma$-polynomial $f \in \mathrm{LinearizedPoly}(K, L, \sigma)$ of $\sigma$-degree
     $k = \deg_\sigma(f)$, together with $\sigma$-degree characterizations `sigmaDeg_le_iff`,
     `sigmaDeg_eq_zero_iff`, and `sigmaDeg_eq_iff`.
2. **McGuire--Sheekey rank formula and maximal-nullity criterion**:
   - `LinearizedRankMetric.rank_eq_sub_sigmaDeg_add_rank`: for every nonzero $f$,
     $$\mathrm{rk}(f) = [L : K] - \deg_\sigma(f) + \mathrm{rank}_L\Bigl(
       \prod_{i=0}^{[L : K] - 1} C_f^{\sigma^i} - I_k\Bigr),$$
     proved via an explicit $K$-linear isomorphism between $\ker(\mathrm{eval}(f^*))$ and
     $\sigma$-semilinear fixed points of $C_f$, followed by Galois descent via Dedekind's lemma.
   - `LinearizedRankMetric.rank_eq_sub_sigmaDeg_iff_prod_eq_one`: maximal-nullity criterion
     $\mathrm{rk}(f) = [L : K] - \deg_\sigma(f) \iff
     \prod_{i=0}^{[L : K] - 1} C_f^{\sigma^i} = I_k$.
3. **Concrete witnesses over $\mathbb{F}_4 / \mathbb{F}_2$**: explicit verification of
   `companionMatrix` and `rank_eq_sub_sigmaDeg_add_rank` on elements of $\sigma$-degrees $1$
   and $0$.

## Main declarations

* `LinearizedRankMetric.companionMatrix`, `LinearizedRankMetric.companionMatrix_apply`,
  `LinearizedRankMetric.sigmaDeg_le_iff`, `LinearizedRankMetric.sigmaDeg_eq_zero_iff`,
  `LinearizedRankMetric.sigmaDeg_eq_iff`: companion matrix and $\sigma$-degree characterizations.
* `LinearizedRankMetric.rank_eq_sub_sigmaDeg_add_rank`,
  `LinearizedRankMetric.rank_eq_sub_sigmaDeg_iff_prod_eq_one`: McGuire--Sheekey companion matrix
  rank formula and maximal-nullity criterion.
* `LinearizedRankMetric.exists_companionMatrix_rank_witness_gf4`: concrete witness over
  $\mathbb{F}_4 / \mathbb{F}_2$.
-/

@[expose] public section

namespace LinearizedRankMetric

open scoped Matrix

/-! ### 1. McGuire--Sheekey Companion Matrix and Rank Formula -/

section CompanionMatrixAndRank

/-- The $k \times k$ McGuire--Sheekey companion matrix $C_f \in M_k(L)$ of a $\sigma$-polynomial
$f \in \mathrm{LinearizedPoly}(K, L, \sigma)$ of $\sigma$-degree $k = \deg_\sigma(f)$. -/
noncomputable def companionMatrix {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {σ : L ≃ₐ[K] L} (f : LinearizedPoly K L σ) :
    Matrix (Fin (sigmaDeg f)) (Fin (sigmaDeg f)) L :=
  Matrix.of fun i j ↦
    if j.1 + 1 = sigmaDeg f then
      -f.coeff ⟨i.1, lt_of_lt_of_le i.isLt (le_of_lt (sigmaDeg_lt f))⟩ /
        f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩
    else if i.1 = j.1 + 1 then 1 else 0

/-- Entrywise formula for `LinearizedRankMetric.companionMatrix`. -/
@[simp] theorem companionMatrix_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {σ : L ≃ₐ[K] L} (f : LinearizedPoly K L σ)
    (i j : Fin (sigmaDeg f)) :
    companionMatrix f i j =
      if j.1 + 1 = sigmaDeg f then
        -f.coeff ⟨i.1, lt_of_lt_of_le i.isLt (le_of_lt (sigmaDeg_lt f))⟩ /
          f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩
      else if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- Characterization of `sigmaDeg f ≤ k` by vanishing of higher coefficients. -/
theorem sigmaDeg_le_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {f : LinearizedPoly K L σ} {k : ℕ} :
    sigmaDeg f ≤ k ↔ ∀ i : Fin (Module.finrank K L), k < i.1 → f.coeff i = 0 := by
  rw [sigmaDeg_def, Finset.sup_le_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hne; exact (not_le_of_gt hi) (h i (mem_sigmaSupp.mpr hne))
  · by_contra! hlt; exact (mem_sigmaSupp.mp hi) (h i hlt)

/-- Characterization of `sigmaDeg f = 0` by vanishing of all positive-index coefficients. -/
theorem sigmaDeg_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {f : LinearizedPoly K L σ} :
    sigmaDeg f = 0 ↔ ∀ i : Fin (Module.finrank K L), 0 < i.1 → f.coeff i = 0 := by
  rw [← Nat.le_zero, sigmaDeg_le_iff]

/-- Characterization of `sigmaDeg f = k` for a positive degree `0 < k < [L : K]`. -/
theorem sigmaDeg_eq_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {σ : L ≃ₐ[K] L} {f : LinearizedPoly K L σ} {k : ℕ}
    (hk0 : 0 < k) (hk : k < Module.finrank K L) :
    sigmaDeg f = k ↔
      f.coeff ⟨k, hk⟩ ≠ 0 ∧ ∀ i : Fin (Module.finrank K L), k < i.1 → f.coeff i = 0 := by
  refine ⟨fun heq ↦ ⟨?_, sigmaDeg_le_iff.mp heq.le⟩, fun ⟨hk_ne, hvan⟩ ↦ ?_⟩
  · have hne : f ≠ 0 := by rintro rfl; rw [sigmaDeg_zero] at heq; omega
    have hcoeff := coeff_sigmaDeg_ne_zero hne
    have hfin : (⟨sigmaDeg f, sigmaDeg_lt f⟩ : Fin (Module.finrank K L)) = ⟨k, hk⟩ :=
      Fin.ext heq
    rwa [hfin] at hcoeff
  · exact le_antisymm (sigmaDeg_le_iff.mpr hvan) (le_sigmaDeg_of_coeff_ne_zero hk_ne)

section CompanionProofHelpers

private lemma list_prod_ofFn_succ {α : Type*} [Monoid α] {n : ℕ} (g : Fin (n + 1) → α) :
    (List.ofFn g).prod = (List.ofFn (fun i : Fin n ↦ g i.castSucc)).prod * g (Fin.last n) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

private lemma val_neg_eq_natMod {n : ℕ} (hn : 0 < n) (r : Fin n) :
    (-r).1 = (-(r.1 : ℤ)).natMod n := by
  have : NeZero n := ⟨hn.ne'⟩
  by_cases hr : r = 0
  · subst hr; simp [Int.natMod]
  · have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero hr0
    simp only [Fin.val_neg, hr, ↓reduceIte, Int.natMod]
    have hmod : (-(r.1 : ℤ)) % (n : ℤ) = ((n - r.1 : ℕ) : ℤ) := by
      have heq : (-(r.1 : ℤ)) = ((n - r.1 : ℕ) : ℤ) + (n : ℤ) * (-1) := by omega
      rw [heq, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    rw [hmod, Int.toNat_natCast]

private lemma zpow_succ_neg_nat {K L : Type*} [Field K] [Field L] [Algebra K L]
    (τ : L ≃ₐ[K] L) (m : ℕ) (x : L) :
    τ ((τ ^ (-(m + 1 : ℤ))) x) = (τ ^ (-(m : ℤ))) x := by
  have h : τ * τ ^ (-(m + 1 : ℤ)) = τ ^ (-(m : ℤ)) := by
    have hexp : (-(m : ℤ)) = 1 + -(m + 1 : ℤ) := by omega
    rw [hexp, zpow_add, zpow_one]
  rw [← AlgEquiv.mul_apply, h]

private lemma zpow_neg_one_zpow_neg_nat {K L : Type*} [Field K] [Field L] [Algebra K L]
    (τ : L ≃ₐ[K] L) (m : ℕ) (x : L) :
    (τ ^ (-1 : ℤ)) ((τ ^ (-(m + 1 : ℤ))) x) = (τ ^ (-((m + 1 : ℕ) + 1 : ℤ))) x := by
  rw [← AlgEquiv.mul_apply, ← zpow_add]
  have hexp : (-1 : ℤ) + -(m + 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
  rw [hexp]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  {σ : L ≃ₐ[K] L}

private noncomputable def companionStep (f : LinearizedPoly K L σ)
    (v : Fin (sigmaDeg f) → L) : Fin (sigmaDeg f) → L :=
  companionMatrix f *ᵥ (fun i ↦ σ (v i))

private lemma companionStep_zero (f : LinearizedPoly K L σ) : companionStep f 0 = 0 := by
  have h : (fun i : Fin (sigmaDeg f) ↦ σ ((0 : Fin (sigmaDeg f) → L) i)) = 0 := by ext; simp
  rw [companionStep, h, Matrix.mulVec_zero]

private lemma companionStep_add (f : LinearizedPoly K L σ) (u v : Fin (sigmaDeg f) → L) :
    companionStep f (u + v) = companionStep f u + companionStep f v := by
  have h : (fun i ↦ σ ((u + v) i)) = (fun i ↦ σ (u i)) + (fun i ↦ σ (v i)) := by ext; simp
  rw [companionStep, h, Matrix.mulVec_add]; rfl

private lemma companionStep_smul (f : LinearizedPoly K L σ) (c : L)
    (v : Fin (sigmaDeg f) → L) :
    companionStep f (c • v) = σ c • companionStep f v := by
  have h : (fun i ↦ σ ((c • v) i)) = σ c • (fun i ↦ σ (v i)) := by ext i; simp [map_mul]
  rw [companionStep, h, Matrix.mulVec_smul]; rfl

private lemma companionStep_sum {ι : Type*} (f : LinearizedPoly K L σ) (s : Finset ι)
    (g : ι → Fin (sigmaDeg f) → L) :
    companionStep f (∑ i ∈ s, g i) = ∑ i ∈ s, companionStep f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [companionStep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, companionStep_add, ih, Finset.sum_insert ha]

private lemma companionStep_iterate_smul (f : LinearizedPoly K L σ) (m : ℕ) (c : L)
    (v : Fin (sigmaDeg f) → L) :
    (companionStep f)^[m] (c • v) = (σ ^ m) c • (companionStep f)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, companionStep_smul]
    congr 1; rw [pow_succ', AlgEquiv.mul_apply]

private lemma companionStep_iterate (f : LinearizedPoly K L σ) (m : ℕ)
    (v : Fin (sigmaDeg f) → L) :
    (companionStep f)^[m] v =
      (List.ofFn fun i : Fin m ↦ (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod *ᵥ
        (fun j ↦ (σ ^ m) (v j)) := by
  have hring : ∀ (k : ℕ) (z : L), ((σ : L →+* L) ^ k) z = (σ ^ k) z := fun k z ↦ by
    induction k with
    | zero => rfl
    | succ k ihk => rw [pow_succ', pow_succ']; exact congrArg σ ihk
  induction m generalizing v with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, list_prod_ofFn_succ, ← Matrix.mulVec_mulVec]
    congr 1; ext j
    simp only [companionStep, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul, Fin.val_last]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hring, pow_succ, AlgEquiv.mul_apply]

private lemma companionStep_zero_row (f : LinearizedPoly K L σ) (hk : 0 < sigmaDeg f)
    (u : Fin (sigmaDeg f) → L) :
    companionStep f u ⟨0, hk⟩ =
      (-f.coeff ⟨0, lt_of_lt_of_le hk (sigmaDeg_lt f).le⟩ /
        f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩) *
        σ (u ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩) := by
  let last : Fin (sigmaDeg f) := ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩
  simp only [companionStep, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single last]
  · rw [companionMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h (by simp [last]; omega)).elim)]
  · intro j _ hj
    have hj_ne : j.1 + 1 ≠ sigmaDeg f := fun h ↦ hj (Fin.ext (by simp [last]; omega))
    have h0_ne : (0 : ℕ) ≠ j.1 + 1 := by omega
    rw [companionMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h0_ne h).elim), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma companionStep_succ_row (f : LinearizedPoly K L σ) {r : ℕ}
    (hr : r + 1 < sigmaDeg f) (u : Fin (sigmaDeg f) → L) :
    companionStep f u ⟨r + 1, hr⟩ =
      σ (u ⟨r, by omega⟩) +
        (-f.coeff ⟨r + 1, lt_of_lt_of_le hr (sigmaDeg_lt f).le⟩ /
          f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩) *
          σ (u ⟨sigmaDeg f - 1, Nat.sub_lt (by omega) one_pos⟩) := by
  have hk : 0 < sigmaDeg f := by omega
  let last : Fin (sigmaDeg f) := ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩
  let rFin : Fin (sigmaDeg f) := ⟨r, by omega⟩
  have hr_last : rFin ≠ last := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [rFin, last] at hv; omega
  simp only [companionStep, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), add_comm]
  congr 1
  · rw [Finset.sum_eq_single rFin]
    · have hr_ne : rFin.1 + 1 ≠ sigmaDeg f := by simp [rFin]; omega
      rw [companionMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hr_ne h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul]
    · intro j hj hjr
      have hj_last : j ≠ last := Finset.ne_of_mem_erase hj
      have hj_ne : j.1 + 1 ≠ sigmaDeg f := fun h ↦ hj_last (Fin.ext (by simp [last]; omega))
      have hjr_ne : r + 1 ≠ j.1 + 1 := fun h ↦ hjr (Fin.ext (by simp [rFin]; omega))
      rw [companionMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ (hj_ne h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hjr_ne h).elim), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hr_last, Finset.mem_univ _⟩)).elim
  · rw [companionMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h (by simp [last]; omega)).elim)]

private noncomputable def toFixed (f : LinearizedPoly K L σ) (w : L) :
    Fin (sigmaDeg f) → L :=
  fun j ↦ -∑ m : Fin (sigmaDeg f - j.1),
    (σ ^ (-(m.1 + 1 : ℤ)))
      (f.coeff ⟨j.1 + 1 + m.1, by
        have := j.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ * w)

private lemma toFixed_last (f : LinearizedPoly K L σ) (hk : 0 < sigmaDeg f) (w : L) :
    σ (toFixed f w ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩) =
      -(f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * w) := by
  let last : Fin (sigmaDeg f) := ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩
  have h1 : sigmaDeg f - last.1 = 1 := by simp [last]; omega
  have hsum : toFixed f w last =
      -(σ ^ (-1 : ℤ)) (f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * w) := by
    rw [toFixed]; congr 1
    rw [Fintype.sum_equiv (Fin.castOrderIso h1).toEquiv _
      (fun _ ↦ (σ ^ (-1 : ℤ)) (f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * w)) fun m ↦ ?_]
    · exact Fin.sum_univ_one _
    · have hexp : -(m.1 + 1 : ℤ) = -1 := by omega
      have hcoeff : f.coeff ⟨last.1 + 1 + m.1, by
          have := last.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ =
          f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ :=
        congrArg f.coeff (Fin.ext (by simp [last]; omega))
      rw [hexp, hcoeff]
  change σ (toFixed f w last) = _
  rw [hsum, map_neg, ← AlgEquiv.mul_apply, zpow_neg_one, mul_inv_cancel, AlgEquiv.one_apply]

private noncomputable def fromFixed (f : LinearizedPoly K L σ)
    (hk : 0 < sigmaDeg f) (v : Fin (sigmaDeg f) → L) : L :=
  -(f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩)⁻¹ *
    σ (v ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩)

private lemma fromFixed_toFixed (f : LinearizedPoly K L σ) (hf : f ≠ 0)
    (hk : 0 < sigmaDeg f) (w : L) :
    fromFixed f hk (toFixed f w) = w := by
  have hfk : f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ ≠ 0 := coeff_sigmaDeg_ne_zero hf
  rw [fromFixed, toFixed_last f hk w]; field_simp

private lemma toFixed_fromFixed (f : LinearizedPoly K L σ) (hf : f ≠ 0)
    (hk : 0 < sigmaDeg f) {v : Fin (sigmaDeg f) → L} (hv : companionStep f v = v) :
    toFixed f (fromFixed f hk v) = v := by
  have hfk : f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ ≠ 0 := coeff_sigmaDeg_ne_zero hf
  let last : Fin (sigmaDeg f) := ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩
  have hlast_mul : ∀ (s : ℕ) (hs : s < sigmaDeg f),
      (-f.coeff ⟨s, lt_of_lt_of_le hs (sigmaDeg_lt f).le⟩ /
        f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩) * σ (v last) =
      f.coeff ⟨s, lt_of_lt_of_le hs (sigmaDeg_lt f).le⟩ * fromFixed f hk v := by
    intro s hs
    change _ = f.coeff _ * (-(f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩)⁻¹ * σ (v last))
    field_simp
  suffices h : ∀ (d : ℕ) (j : Fin (sigmaDeg f)), sigmaDeg f - 1 - j.1 = d →
      v j = toFixed f (fromFixed f hk v) j by
    ext j; exact (h (sigmaDeg f - 1 - j.1) j rfl).symm
  intro d
  induction d with
  | zero =>
    intro j hj
    have hj_last : j = last := Fin.ext (by simp [last]; omega)
    subst hj_last
    have h1 : sigmaDeg f - last.1 = 1 := by simp [last]; omega
    rw [toFixed]
    have hsum : (∑ m : Fin (sigmaDeg f - last.1), (σ ^ (-(m.1 + 1 : ℤ)))
        (f.coeff ⟨last.1 + 1 + m.1, by
          have := last.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ *
          fromFixed f hk v)) =
        (σ ^ (-1 : ℤ)) (f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * fromFixed f hk v) := by
      rw [Fintype.sum_equiv (Fin.castOrderIso h1).toEquiv _
        (fun _ ↦ (σ ^ (-1 : ℤ)) (f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * fromFixed f hk v))
        fun m ↦ ?_]
      · exact Fin.sum_univ_one _
      · have hexp : -(m.1 + 1 : ℤ) = -1 := by omega
        have hcoeff : f.coeff ⟨last.1 + 1 + m.1, by
            have := last.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ =
            f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ :=
          congrArg f.coeff (Fin.ext (by simp [last]; omega))
        rw [hexp, hcoeff]
    rw [hsum]
    have hprod : f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ * fromFixed f hk v = -σ (v last) := by
      change f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ *
        (-(f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩)⁻¹ * σ (v last)) = -σ (v last)
      field_simp
    rw [hprod, map_neg, neg_neg, ← AlgEquiv.mul_apply, zpow_neg_one, inv_mul_cancel,
      AlgEquiv.one_apply]
  | succ d ih =>
    intro j hj
    have hj1_lt : j.1 + 1 < sigmaDeg f := by omega
    let j1 : Fin (sigmaDeg f) := ⟨j.1 + 1, hj1_lt⟩
    have hj1_val : j1.1 = j.1 + 1 := rfl
    have hvj1 : v j1 = toFixed f (fromFixed f hk v) j1 := ih j1 (by simp [j1]; omega)
    have hrow : v j1 = σ (v j) +
        f.coeff ⟨j.1 + 1, lt_of_lt_of_le hj1_lt (sigmaDeg_lt f).le⟩ *
          fromFixed f hk v := by
      have hstep := congrFun hv j1
      rw [companionStep_succ_row f hj1_lt, hlast_mul (j.1 + 1) hj1_lt] at hstep
      exact hstep.symm
    have hvj_eq : v j = (σ ^ (-1 : ℤ)) (v j1) -
        (σ ^ (-1 : ℤ)) (f.coeff ⟨j.1 + 1, lt_of_lt_of_le hj1_lt (sigmaDeg_lt f).le⟩ *
          fromFixed f hk v) := by
      have hsub : σ (v j) = v j1 -
          f.coeff ⟨j.1 + 1, lt_of_lt_of_le hj1_lt (sigmaDeg_lt f).le⟩ *
            fromFixed f hk v := eq_sub_of_add_eq hrow.symm
      apply_fun (σ ^ (-1 : ℤ)) at hsub
      rwa [map_sub, ← AlgEquiv.mul_apply, zpow_neg_one, inv_mul_cancel, AlgEquiv.one_apply] at hsub
    rw [hvj_eq, hvj1]
    have hsub : sigmaDeg f - j.1 = (sigmaDeg f - (j.1 + 1)) + 1 := by omega
    have hrhs : toFixed f (fromFixed f hk v) j =
        -(∑ m : Fin ((sigmaDeg f - (j.1 + 1)) + 1), (σ ^ (-(m.1 + 1 : ℤ)))
          (f.coeff ⟨j.1 + 1 + m.1, by
            have := j.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ *
            fromFixed f hk v)) := by
      rw [toFixed]; congr 1
      exact Fintype.sum_equiv (Fin.castOrderIso hsub).toEquiv _ _ (fun _ ↦ rfl)
    rw [hrhs, Fin.sum_univ_succ, neg_add]
    simp only [Fin.val_zero, Nat.add_zero, Nat.cast_zero, zero_add, Fin.val_succ]
    rw [sub_eq_add_neg, add_comm]; congr 1
    rw [toFixed, map_neg, map_sum]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : (⟨j1.1 + 1 + m.1, by
        have := j1.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ :
        Fin (Module.finrank K L)) =
        ⟨j.1 + 1 + (m.1 + 1), by
          have := j.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ :=
      Fin.ext (by dsimp [j1]; omega)
    rw [hidx, zpow_neg_one_zpow_neg_nat]

private noncomputable def fixedSubmodule (f : LinearizedPoly K L σ) :
    Submodule K (Fin (sigmaDeg f) → L) where
  carrier := { v | companionStep f v = v }
  zero_mem' := companionStep_zero f
  add_mem' {u v} hu hv := by
    change companionStep f (u + v) = u + v; rw [companionStep_add, hu, hv]
  smul_mem' c {v} hv := by
    change companionStep f (c • v) = c • v
    have hsmul : c • v = algebraMap K L c • v := by ext i; exact Algebra.smul_def c (v i)
    rw [hsmul, companionStep_smul, σ.commutes, hv]

section GaloisHelpers

variable [IsGalois K L]

private lemma companionStep_iterate_finrank (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (v : Fin (sigmaDeg f) → L) :
    (companionStep f)^[Module.finrank K L] v =
      (List.ofFn fun i : Fin (Module.finrank K L) ↦
        (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod *ᵥ v := by
  rw [companionStep_iterate]
  congr 1; ext j; rw [pow_finrank_eq_one hσ, AlgEquiv.one_apply]

private lemma eval_adjoint_eq_sum (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (w : L) :
    eval (adjoint f) w =
      ∑ r : Fin (sigmaDeg f + 1),
        (σ ^ (-(r.1 : ℤ)))
          (f.coeff ⟨r.1, lt_of_lt_of_le r.isLt (sigmaDeg_lt f)⟩ * w) := by
  rw [eval_apply]
  have h1 : (∑ i : Fin (Module.finrank K L), (adjoint f).coeff i * (σ ^ i.1) w) =
      ∑ r : Fin (Module.finrank K L), (σ ^ (-(r.1 : ℤ))) (f.coeff r * w) := by
    refine Fintype.sum_equiv (Equiv.neg (Fin (Module.finrank K L))) _ _ fun i ↦ ?_
    have hi : i.1 = (-((-i).1 : ℤ)).natMod (Module.finrank K L) := by
      rw [← val_neg_eq_natMod Module.finrank_pos (-i), neg_neg]
    rw [Equiv.neg_apply, adjoint_coeff, ← map_mul, hi, ← zpow_eq_pow_natMod hσ]
  rw [h1]
  let ι : Fin (sigmaDeg f + 1) ↪ Fin (Module.finrank K L) := Fin.castLEEmb (sigmaDeg_lt f)
  calc ∑ r : Fin (Module.finrank K L), (σ ^ (-(r.1 : ℤ))) (f.coeff r * w)
    _ = ∑ r ∈ Finset.univ.map ι, (σ ^ (-(r.1 : ℤ))) (f.coeff r * w) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        have hgt : sigmaDeg f < r.1 := by
          by_contra! hle
          exact hr (Finset.mem_map.mpr ⟨⟨r.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _,
            by ext; simp [ι]⟩)
        rw [coeff_eq_zero_of_sigmaDeg_lt hgt, zero_mul, map_zero]
    _ = _ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hι : ι r = ⟨r.1, lt_of_lt_of_le r.isLt (sigmaDeg_lt f)⟩ := by ext; simp [ι]
        simp [hι]

private lemma companionStep_toFixed (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (hf : f ≠ 0) (hk : 0 < sigmaDeg f)
    {w : L} (hw : eval (adjoint f) w = 0) :
    companionStep f (toFixed f w) = toFixed f w := by
  have hfk : f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ ≠ 0 := coeff_sigmaDeg_ne_zero hf
  have hlast_mul : ∀ (s : ℕ) (hs : s < sigmaDeg f),
      (-f.coeff ⟨s, lt_of_lt_of_le hs (sigmaDeg_lt f).le⟩ /
        f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩) *
        σ (toFixed f w ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩) =
      f.coeff ⟨s, lt_of_lt_of_le hs (sigmaDeg_lt f).le⟩ * w := by
    intro s hs; rw [toFixed_last f hk]; field_simp
  ext i
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi_eq : i = ⟨0, hk⟩ := Fin.ext hi0
    subst hi_eq
    rw [companionStep_zero_row f hk, hlast_mul 0 hk, toFixed]
    rw [eval_adjoint_eq_sum hσ, Fin.sum_univ_succ] at hw
    simp only [Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, AlgEquiv.one_apply,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] at hw
    have hw' : f.coeff ⟨0, lt_of_lt_of_le hk (sigmaDeg_lt f).le⟩ * w +
        ∑ m : Fin (sigmaDeg f), (σ ^ (-(m.1 + 1 : ℤ)))
          (f.coeff ⟨0 + 1 + m.1, by
            have := m.isLt; have := sigmaDeg_lt f; omega⟩ * w) = 0 := by
      rw [← hw]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hidx : (⟨0 + 1 + m.1, by have := m.isLt; have := sigmaDeg_lt f; omega⟩ :
          Fin (Module.finrank K L)) =
          ⟨m.1 + 1, lt_of_lt_of_le m.succ.isLt (sigmaDeg_lt f)⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
    exact eq_neg_of_add_eq_zero_left hw'
  · obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
    have hr : r + 1 < sigmaDeg f := by have := i.isLt; omega
    have hi_eq : i = ⟨r + 1, hr⟩ := Fin.ext hr_eq
    subst hi_eq
    rw [companionStep_succ_row f hr, hlast_mul (r + 1) hr]
    have hσ_r : σ (toFixed f w ⟨r, by omega⟩) =
        -(f.coeff ⟨r + 1, lt_of_lt_of_le hr (sigmaDeg_lt f).le⟩ * w) +
          toFixed f w ⟨r + 1, hr⟩ := by
      rw [toFixed, map_neg, map_sum]
      have hsub : sigmaDeg f - r = (sigmaDeg f - (r + 1)) + 1 := by omega
      have hre : (∑ m : Fin (sigmaDeg f - r), σ ((σ ^ (-(m.1 + 1 : ℤ)))
          (f.coeff ⟨r + 1 + m.1, by
            have := m.isLt; have := sigmaDeg_lt f; omega⟩ * w))) =
          ∑ m : Fin ((sigmaDeg f - (r + 1)) + 1), (σ ^ (-(m.1 : ℤ)))
            (f.coeff ⟨r + 1 + m.1, by
              have := m.isLt; have := sigmaDeg_lt f; omega⟩ * w) := by
        refine Fintype.sum_equiv (Fin.castOrderIso hsub).toEquiv _ _ fun m ↦ ?_
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
        exact zpow_succ_neg_nat σ m.1 _
      rw [hre, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Nat.cast_zero, neg_zero, zpow_zero,
        AlgEquiv.one_apply, Fin.val_succ]
      rw [neg_add]; congr 1; rw [toFixed]; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hidx : (⟨r + 1 + (m.1 + 1), by
          have := m.isLt; have := sigmaDeg_lt f; omega⟩ : Fin (Module.finrank K L)) =
          ⟨(r + 1 : ℕ) + 1 + m.1, by
            have := m.isLt; have := sigmaDeg_lt f; omega⟩ := Fin.ext (by dsimp; omega)
      have hexp : -((m.1 + 1 : ℕ) : ℤ) = -((m.1 : ℤ) + 1) := by omega
      rw [hidx, hexp]
    rw [hσ_r, neg_add_cancel_comm]

private lemma eval_adjoint_fromFixed (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (hf : f ≠ 0) (hk : 0 < sigmaDeg f)
    {v : Fin (sigmaDeg f) → L} (hv : companionStep f v = v) :
    eval (adjoint f) (fromFixed f hk v) = 0 := by
  have hfk : f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩ ≠ 0 := coeff_sigmaDeg_ne_zero hf
  let last : Fin (sigmaDeg f) := ⟨sigmaDeg f - 1, Nat.sub_lt hk one_pos⟩
  have h0 : v ⟨0, hk⟩ =
      f.coeff ⟨0, lt_of_lt_of_le hk (sigmaDeg_lt f).le⟩ * fromFixed f hk v := by
    have hstep := congrFun hv ⟨0, hk⟩
    rw [companionStep_zero_row f hk] at hstep
    have hmul : (-f.coeff ⟨0, lt_of_lt_of_le hk (sigmaDeg_lt f).le⟩ /
        f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩) * σ (v last) =
        f.coeff ⟨0, lt_of_lt_of_le hk (sigmaDeg_lt f).le⟩ * fromFixed f hk v := by
      change _ = f.coeff _ * (-(f.coeff ⟨sigmaDeg f, sigmaDeg_lt f⟩)⁻¹ * σ (v last))
      field_simp
    exact hstep.symm.trans hmul
  have hto : v ⟨0, hk⟩ = toFixed f (fromFixed f hk v) ⟨0, hk⟩ := by
    rw [toFixed_fromFixed f hf hk hv]
  rw [eval_adjoint_eq_sum hσ, Fin.sum_univ_succ]
  have hsum : (∑ m : Fin (sigmaDeg f), (σ ^ (-((m.succ).1 : ℤ)))
      (f.coeff ⟨(m.succ).1, lt_of_lt_of_le (m.succ).isLt (sigmaDeg_lt f)⟩ *
        fromFixed f hk v)) = -v ⟨0, hk⟩ := by
    rw [hto, toFixed, neg_neg]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : (⟨(m.succ).1, lt_of_lt_of_le (m.succ).isLt (sigmaDeg_lt f)⟩ :
        Fin (Module.finrank K L)) =
        ⟨0 + 1 + m.1, by have := m.isLt; have := sigmaDeg_lt f; omega⟩ :=
      Fin.ext (by simp [Nat.add_comm])
    have hexp : -((m.succ).1 : ℤ) = -(m.1 + 1 : ℤ) := by simp
    rw [hidx, hexp]
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, AlgEquiv.one_apply]
  rw [hsum, ← h0, add_neg_cancel]

private noncomputable def kerAdjointEquivFixed (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (hf : f ≠ 0) (hk : 0 < sigmaDeg f) :
    LinearMap.ker (eval (adjoint f)) ≃ₗ[K] fixedSubmodule f where
  toFun w := ⟨toFixed f w.1, companionStep_toFixed hσ f hf hk w.2⟩
  invFun v := ⟨fromFixed f hk v.1, eval_adjoint_fromFixed hσ f hf hk v.2⟩
  left_inv w := Subtype.ext (fromFixed_toFixed f hf hk w.1)
  right_inv v := Subtype.ext (toFixed_fromFixed f hf hk v.2)
  map_add' w₁ w₂ := by
    ext j
    simp only [Submodule.coe_add, toFixed, Pi.add_apply, mul_add, map_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c w := by
    ext j
    simp only [SetLike.val_smul, RingHom.id_apply, toFixed, Pi.smul_apply,
      Algebra.smul_def, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomm : (σ ^ (-(m.1 + 1 : ℤ))) (algebraMap K L c) = algebraMap K L c :=
      AlgEquiv.commutes _ c
    have heq : f.coeff ⟨j.1 + 1 + m.1, by
          have := j.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ *
        (algebraMap K L c * w.1) =
        algebraMap K L c * (f.coeff ⟨j.1 + 1 + m.1, by
          have := j.isLt; have := m.isLt; have := sigmaDeg_lt f; omega⟩ * w.1) := by ring
    rw [heq, map_mul, hcomm]

private lemma linearIndependent_of_companionStep_eq (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) {ι : Type*} {u : ι → (Fin (sigmaDeg f) → L)}
    (hKu : LinearIndependent K u) (huT : ∀ i, companionStep f (u i) = u i) :
    LinearIndependent L u := by
  classical
  rw [linearIndependent_iff']
  suffices h : ∀ (m : ℕ) (s : Finset ι) (c : ι → L),
      s.card ≤ m → ∑ i ∈ s, c i • u i = 0 → ∀ i ∈ s, c i = 0 from
    fun s c hsum i hi ↦ h s.card s c le_rfl hsum i hi
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s c hcard hsum i₀ hi₀
    by_contra hc₀
    let d : ι → L := fun i ↦ (c i₀)⁻¹ * c i
    have hd₀ : d i₀ = 1 := inv_mul_cancel₀ hc₀
    have hd_sum : ∑ i ∈ s, d i • u i = 0 := by
      have h1 : (∑ i ∈ s, d i • u i) = (c i₀)⁻¹ • ∑ i ∈ s, c i • u i := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul]
      rw [h1, hsum, smul_zero]
    have hσd_sum : ∑ i ∈ s, σ (d i) • u i = 0 := by
      have hT0 : companionStep f (∑ i ∈ s, d i • u i) = 0 := by
        rw [hd_sum, companionStep_zero]
      rw [companionStep_sum] at hT0
      refine Eq.trans ?_ hT0
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [companionStep_smul, huT i]
    have hdiff_sum : ∑ i ∈ s.erase i₀, (d i - σ (d i)) • u i = 0 := by
      have h1 : (∑ i ∈ s, (d i - σ (d i)) • u i) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hd_sum, hσd_sum, sub_zero]
      rw [← Finset.add_sum_erase s _ hi₀, hd₀, map_one, sub_self, zero_smul, zero_add] at h1
      exact h1
    have hcard_lt : (s.erase i₀).card < m :=
      (Finset.card_erase_lt_of_mem hi₀).trans_le hcard
    have hfixed : ∀ i ∈ s, σ (d i) = d i := by
      intro i hi
      by_cases hii₀ : i = i₀
      · subst hii₀; rw [hd₀, map_one]
      · have hi_erase : i ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hi⟩
        exact (sub_eq_zero.mp (ih _ hcard_lt (s.erase i₀) (fun j ↦ d j - σ (d j)) le_rfl
          hdiff_sum i hi_erase)).symm
    have hex : ∀ i : ι, ∃ a : K, i ∈ s → algebraMap K L a = d i := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨a, ha⟩ := (fixed_iff_mem_range_algebraMap hσ (d i)).mp (hfixed i hi)
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h ↦ (hi h).elim⟩
    choose a ha using hex
    have ha_sum : ∑ i ∈ s, a i • u i = 0 := by
      rw [← hd_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← ha i hi, algebraMap_smul]
    have ha₀ : a i₀ = 0 := (linearIndependent_iff'.mp hKu) s a ha_sum i₀ hi₀
    exact one_ne_zero (show (1 : L) = 0 by rw [← hd₀, ← ha i₀ hi₀, ha₀, map_zero])

private lemma mem_span_of_iterate_finrank_eq (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) {u : Fin (sigmaDeg f) → L}
    (hu : (companionStep f)^[Module.finrank K L] u = u) :
    u ∈ Submodule.span L (fixedSubmodule f : Set (Fin (sigmaDeg f) → L)) := by
  set n := Module.finrank K L
  have hn_pos : 0 < n := Module.finrank_pos
  let P : L → (Fin (sigmaDeg f) → L) := fun c ↦ ∑ j : Fin n, (companionStep f)^[j.1] (c • u)
  have hP_mem : ∀ c : L, P c ∈ fixedSubmodule f := by
    intro c; change companionStep f (P c) = P c; rw [companionStep_sum]
    have hshift : (∑ j : Fin n, companionStep f ((companionStep f)^[j.1] (c • u))) =
        ∑ j : Fin n, (companionStep f)^[j.1 + 1] (c • u) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Function.iterate_succ_apply' (companionStep f) j.1 (c • u)]
    rw [hshift]
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hre_lhs : (∑ j : Fin n, (companionStep f)^[j.1 + 1] (c • u)) =
        ∑ j : Fin (n' + 1), (companionStep f)^[j.1 + 1] (c • u) :=
      Fintype.sum_equiv (Fin.castOrderIso hn').toEquiv _ _ fun _ ↦ rfl
    have hre_rhs : P c = ∑ j : Fin (n' + 1), (companionStep f)^[j.1] (c • u) :=
      Fintype.sum_equiv (Fin.castOrderIso hn').toEquiv _ _ fun _ ↦ rfl
    rw [hre_lhs, hre_rhs, Fin.sum_univ_castSucc, Fin.sum_univ_succ, add_comm]
    congr 1
    simp only [Fin.val_last, Fin.val_zero, Function.iterate_zero, id_eq]
    change (companionStep f)^[n'.succ] (c • u) = c • u
    rw [← hn', companionStep_iterate_smul, pow_finrank_eq_one hσ, AlgEquiv.one_apply, hu]
  have hP_expand : ∀ c : L, P c = ∑ j : Fin n, (σ ^ j.1) c • (companionStep f)^[j.1] u := by
    intro c; refine Finset.sum_congr rfl fun j _ ↦ companionStep_iterate_smul f j.1 c u
  let b : Module.Basis (Fin n) K L := Module.finBasis K L
  let B : Matrix (Fin n) (Fin n) L := Matrix.of fun j i ↦ (σ ^ j.1) (b i)
  have hBT_inj : Function.Injective Bᵀ.mulVec := by
    intro u₁ u₂ hu
    let c : Fin n → L := u₁ - u₂
    have hc : Bᵀ *ᵥ c = 0 := by simp [c, Matrix.mulVec_sub, hu]
    have hφ0 : (∑ j : Fin n, c j • (σ ^ j.1 : L ≃ₐ[K] L).toLinearMap) = 0 := by
      apply b.ext; intro i
      have hci := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, B,
        Pi.zero_apply] at hci
      simpa [LinearMap.sum_apply, LinearMap.smul_apply, mul_comm] using hci
    have hli : LinearIndependent L (fun j : Fin n ↦ (σ ^ j.1 : L ≃ₐ[K] L).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap K L L).comp
        (fun j : Fin n ↦ (σ ^ j.1 : L ≃ₐ[K] L).toAlgHom)
        (fun i j hij ↦ pow_injOn_fin hσ (AlgEquiv.coe_toAlgHom_injective hij))
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli c hφ0))
  have hBT_unit : IsUnit Bᵀ := Matrix.mulVec_injective_iff_isUnit.mp hBT_inj
  have hB_det : IsUnit B.det := by
    rw [← Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det Bᵀ).mp hBT_unit
  let e0 : Fin n := ⟨0, hn_pos⟩
  let v0 : Fin n → L := Pi.single e0 1
  let lam : Fin n → L := B⁻¹ *ᵥ v0
  have hBlam : B *ᵥ lam = v0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec]
  have hu_eq : ∑ i : Fin n, lam i • P (b i) = u := by
    simp_rw [hP_expand, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hsum_j : (∑ j : Fin n, ∑ i : Fin n, (lam i * (σ ^ j.1) (b i)) •
        (companionStep f)^[j.1] u) =
        ∑ j : Fin n, v0 j • (companionStep f)^[j.1] u := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1
      have hrow := congrFun hBlam j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B] at hrow
      simpa [mul_comm] using hrow
    rw [hsum_j, Finset.sum_eq_single e0]
    · simp [v0, e0]
    · intro j _ hj; simp [v0, Pi.single_eq_of_ne hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [← hu_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (lam i) (Submodule.subset_span (hP_mem _))

private lemma finrank_fixedSubmodule_eq_finrank_ker (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) :
    Module.finrank K (fixedSubmodule f) =
      Module.finrank L (LinearMap.ker
        ((List.ofFn fun i : Fin (Module.finrank K L) ↦
          (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod - 1).mulVecLin) := by
  let M := (List.ofFn fun i : Fin (Module.finrank K L) ↦
    (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod
  let V : Submodule L (Fin (sigmaDeg f) → L) := LinearMap.ker (M - 1).mulVecLin
  have hmem_V : ∀ v : Fin (sigmaDeg f) → L,
      v ∈ V ↔ (companionStep f)^[Module.finrank K L] v = v := by
    intro v; change (M - 1) *ᵥ v = 0 ↔ _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, companionStep_iterate_finrank hσ]
  let bVT := Module.finBasis K (fixedSubmodule f)
  let φ : Fin (Module.finrank K (fixedSubmodule f)) → (Fin (sigmaDeg f) → L) :=
    fun i ↦ (bVT i : Fin (sigmaDeg f) → L)
  have hKφ : LinearIndependent K φ :=
    bVT.linearIndependent.map' (fixedSubmodule f).subtype (Submodule.ker_subtype _)
  have hLφ : LinearIndependent L φ :=
    linearIndependent_of_companionStep_eq hσ f hKφ fun i ↦ (bVT i).2
  have hV_eq : V = Submodule.span L (Set.range φ) := by
    apply le_antisymm
    · intro u hu
      have hu_span : u ∈ Submodule.span L (fixedSubmodule f : Set (Fin (sigmaDeg f) → L)) :=
        mem_span_of_iterate_finrank_eq hσ f ((hmem_V u).mp hu)
      refine Submodule.span_le.mpr (fun v hv ↦ ?_) hu_span
      have hv_eq : v = ∑ i, algebraMap K L (bVT.repr ⟨v, hv⟩ i) • φ i := by
        have h1 := congrArg Subtype.val (bVT.sum_repr ⟨v, hv⟩).symm
        rw [Submodule.coe_sum] at h1
        refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [SetLike.val_smul, algebraMap_smul]
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (algebraMap K L (bVT.repr ⟨v, hv⟩ i))
          (Submodule.subset_span (Set.mem_range_self i))
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, hmem_V]
      have hstep : companionStep f (φ i) = φ i := (bVT i).2
      have hiter : ∀ m : ℕ, (companionStep f)^[m] (φ i) = φ i := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]
      exact hiter (Module.finrank K L)
  change Module.finrank K (fixedSubmodule f) = Module.finrank L V
  rw [hV_eq, finrank_span_eq_card hLφ, Fintype.card_fin]

end GaloisHelpers

end CompanionProofHelpers

/-- **McGuire--Sheekey companion matrix theorem**: for any nonzero $\sigma$-polynomial
$f \in \mathrm{LinearizedPoly}(K, L, \sigma)$ over a cyclic Galois extension $L / K$ generated by
$\sigma$,
$$\mathrm{rk}(f) = [L : K] - \deg_\sigma(f) +
  \mathrm{rank}_L\Bigl(\prod_{i=0}^{[L : K] - 1} C_f^{\sigma^i} - I_{\deg_\sigma(f)}\Bigr).$$ -/
theorem rank_eq_sub_sigmaDeg_add_rank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (hf : f ≠ 0) :
    rk f = Module.finrank K L - sigmaDeg f +
      ((List.ofFn fun i : Fin (Module.finrank K L) ↦
        (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod - 1).rank := by
  rcases Nat.eq_zero_or_pos (sigmaDeg f) with hk0 | hk_pos
  · have hrank0 : ((List.ofFn fun i : Fin (Module.finrank K L) ↦
        (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod - 1).rank = 0 := by
      have hle := Matrix.rank_le_width
        ((List.ofFn fun i : Fin (Module.finrank K L) ↦
          (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod - 1)
      exact Nat.eq_zero_of_le_zero (hle.trans_eq hk0)
    have hf0 : f.coeff ⟨0, Module.finrank_pos⟩ ≠ 0 := by
      have h := coeff_sigmaDeg_ne_zero hf
      have hfin : (⟨sigmaDeg f, sigmaDeg_lt f⟩ : Fin (Module.finrank K L)) =
          ⟨0, Module.finrank_pos⟩ := Fin.ext hk0
      rwa [hfin] at h
    have hvan : ∀ i : Fin (Module.finrank K L), 0 < i.1 → f.coeff i = 0 :=
      sigmaDeg_eq_zero_iff.mp hk0
    have heval : ∀ x : L, eval f x = f.coeff ⟨0, Module.finrank_pos⟩ * x := by
      intro x
      rw [eval_apply, Finset.sum_eq_single ⟨0, Module.finrank_pos⟩]
      · simp
      · intro i _ hi
        have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
        rw [hvan i hipos, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hrange : LinearMap.range (eval f) = ⊤ := by
      rw [eq_top_iff]; intro y _
      refine ⟨(f.coeff ⟨0, Module.finrank_pos⟩)⁻¹ * y, ?_⟩
      rw [heval, mul_inv_cancel_left₀ hf0]
    have hsub0 : Module.finrank K L - sigmaDeg f = Module.finrank K L := by rw [hk0, Nat.sub_zero]
    rw [rk_def, endRk_def, hrange, finrank_top, hsub0, hrank0, add_zero]
  · let M := (List.ofFn fun i : Fin (Module.finrank K L) ↦
      (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod
    have hrk_adj : rk f = Module.finrank K (LinearMap.range (eval (adjoint f))) := by
      rw [← rk_adjoint hσ f, rk_def, endRk_def]
    have hrn_eval := LinearMap.finrank_range_add_finrank_ker (eval (adjoint f))
    have hker_eq : Module.finrank K (LinearMap.ker (eval (adjoint f))) =
        Module.finrank K (fixedSubmodule f) :=
      (kerAdjointEquivFixed hσ f hf hk_pos).finrank_eq
    have hdesc : Module.finrank K (fixedSubmodule f) =
        Module.finrank L (LinearMap.ker (M - 1).mulVecLin) :=
      finrank_fixedSubmodule_eq_finrank_ker hσ f
    have hrn_mat := LinearMap.finrank_range_add_finrank_ker (M - 1).mulVecLin
    have hmat_rk : Module.finrank L (LinearMap.range (M - 1).mulVecLin) = (M - 1).rank := rfl
    have hmat_dom : Module.finrank L (Fin (sigmaDeg f) → L) = sigmaDeg f := by simp
    have hk_lt : sigmaDeg f < Module.finrank K L := sigmaDeg_lt f
    change rk f = Module.finrank K L - sigmaDeg f + (M - 1).rank
    omega

/-- Maximal-nullity criterion: for any nonzero $\sigma$-polynomial $f$,
$\mathrm{rk}(f) = [L : K] - \deg_\sigma(f)$ if and only if
$\prod_{i=0}^{[L : K] - 1} C_f^{\sigma^i} = I_{\deg_\sigma(f)}$. -/
theorem rank_eq_sub_sigmaDeg_iff_prod_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : IsGaloisGenerator K L σ)
    (f : LinearizedPoly K L σ) (hf : f ≠ 0) :
    rk f = Module.finrank K L - sigmaDeg f ↔
      (List.ofFn fun i : Fin (Module.finrank K L) ↦
        (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod = 1 := by
  let M := (List.ofFn fun i : Fin (Module.finrank K L) ↦
    (companionMatrix f).map (σ ^ i.1 : L →+* L)).prod
  change rk f = Module.finrank K L - sigmaDeg f ↔ M = 1
  rw [rank_eq_sub_sigmaDeg_add_rank hσ f hf]
  change Module.finrank K L - sigmaDeg f + (M - 1).rank = Module.finrank K L - sigmaDeg f ↔ M = 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrk0 : (M - 1).rank = 0 := by omega
    have hrange0 : LinearMap.range (M - 1).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk0
    apply sub_eq_zero.mp
    ext i j
    have hcol := congrFun
      ((Submodule.eq_bot_iff _).mp hrange0 _ (LinearMap.mem_range_self _ (Pi.single j 1))) i
    by_cases hij : i = j
    · subst hij; simpa [Matrix.mulVec, dotProduct] using hcol
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, hij, hji] using hcol
  · rw [h, sub_self, Matrix.rank_zero, add_zero]

end CompanionMatrixAndRank

/-! ### 2. Concrete Witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section ConcreteWitnesses

open Polynomial

private noncomputable abbrev gf4Poly : (ZMod 2)[X] := X ^ 2 + X + 1

private instance instFiniteGF4RF : Finite (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  Module.finite_of_finite (ZMod 2)

private instance instIsGaloisGF4RF :
    IsGalois (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  inferInstance

private lemma gf4_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F] : (1 : F) + 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) F), ← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]

private lemma gf4_self_add {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : x + x = 0 := by
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [gf4_char_two, zero_mul]

private lemma gf4_neg_eq_self {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : -x = x := by
  calc -x = -x + (x + x) := by rw [gf4_self_add, add_zero]
    _ = x := by ring

private lemma gf4Poly_natDegree : gf4Poly.natDegree = 2 := by
  dsimp [gf4Poly]; rw [add_assoc]; compute_degree!

private lemma gf4Poly_monic : gf4Poly.Monic := by
  dsimp [gf4Poly]; rw [add_assoc]; monicity!

private lemma irreducible_gf4Poly : Irreducible gf4Poly := by
  have hdeg := gf4Poly_natDegree
  rw [gf4Poly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  rw [mem_roots gf4Poly_monic.ne_zero, IsRoot.def] at ha
  have h0 : Polynomial.eval a (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := ha
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h0
  fin_cases a <;> revert h0 <;> decide

private lemma gf4_finrank : Module.finrank (ZMod 2) (SplittingField gf4Poly) = 2 := by
  let K4 := AdjoinRoot gf4Poly
  have : Fact (Irreducible gf4Poly) := ⟨irreducible_gf4Poly⟩
  let β := AdjoinRoot.root gf4Poly
  have hβ0 : β ^ 2 + β + 1 = 0 := by simpa using AdjoinRoot.eval₂_root gf4Poly
  have hsplits : Splits (gf4Poly.map (algebraMap (ZMod 2) K4)) := by
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot.mpr (by rw [IsRoot.def]; simpa using hβ0) :
      (X - C β) ∣ gf4Poly.map (algebraMap (ZMod 2) K4))
    have hq_ne : q ≠ 0 := by
      rintro rfl; rw [mul_zero] at hq
      exact (gf4Poly_monic.map (algebraMap (ZMod 2) K4)).ne_zero hq
    have hq_deg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [natDegree_map, gf4Poly_natDegree, natDegree_mul (X_sub_C_ne_zero β) hq_ne,
        natDegree_X_sub_C] at h1
      omega
    rw [hq]; exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))
  have hadj : Algebra.adjoin (ZMod 2) (gf4Poly.rootSet K4) = ⊤ := by
    rw [eq_top_iff]; intro x hx; clear hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ ?_ n)
      exact Algebra.subset_adjoin ((mem_rootSet_of_ne gf4Poly_monic.ne_zero).mpr
        (by simpa [aeval_def] using hβ0))
  have his : IsSplittingField (ZMod 2) K4 gf4Poly := ⟨hsplits, hadj⟩
  let e : K4 ≃ₐ[ZMod 2] SplittingField gf4Poly := IsSplittingField.algEquiv K4 gf4Poly
  rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis gf4Poly_monic.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim gf4Poly_monic.ne_zero, gf4Poly_natDegree]

private lemma exists_root_gf4Poly :
    ∃ α : SplittingField gf4Poly, α ^ 2 = α + 1 ∧ α ≠ 0 := by
  let F4 := SplittingField gf4Poly
  have hsplits : Splits (gf4Poly.map (algebraMap (ZMod 2) F4)) := SplittingField.splits gf4Poly
  have hcard : (gf4Poly.map (algebraMap (ZMod 2) F4)).roots.card = 2 := by
    rw [← hsplits.natDegree_eq_card_roots, natDegree_map, gf4Poly_natDegree]
  have hpos : 0 < (gf4Poly.map (algebraMap (ZMod 2) F4)).roots.card := by omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
  rw [mem_roots (gf4Poly_monic.map _).ne_zero, IsRoot.def] at hα
  have h0 : α ^ 2 + α + 1 = 0 := by simpa using hα
  have hsq : α ^ 2 = α + 1 := by
    calc α ^ 2 = (α ^ 2 + α + 1) + (α + 1) - (α + α) - (1 + 1) := by ring
      _ = α + 1 := by rw [h0, gf4_self_add α, gf4_char_two]; ring
  have hne0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, zero_add] at hsq; exact zero_ne_one hsq
  exact ⟨α, hsq, hne0⟩

private lemma list_prod_ofFn_congr {α : Type*} [Monoid α] {m n : ℕ} (h : m = n)
    (g : Fin m → α) :
    (List.ofFn g).prod = (List.ofFn fun i : Fin n ↦ g (Fin.cast h.symm i)).prod := by
  subst h; rfl

/-- Concrete witness over $\mathbb{F}_4 / \mathbb{F}_2$ verifying `companionMatrix` and
`rank_eq_sub_sigmaDeg_add_rank` on both a $\sigma$-degree-$1$ element
$f_1 = \sigma + \alpha \cdot 1$ (with $\alpha^2 + \alpha + 1 = 0$, $\mathrm{rk}(f_1) = 1$, and
norm-companion product equal to $I_1$) and a $\sigma$-degree-$0$ element $f_0 = \alpha \cdot 1$
(with $\mathrm{rk}(f_0) = 2$). -/
theorem exists_companionMatrix_rank_witness_gf4 :
    ∃ (σ : SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]) ≃ₐ[ZMod 2]
        SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X]))
      (f₁ f₀ : LinearizedPoly (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) σ)
      (hdeg₁ : sigmaDeg f₁ = 1),
      IsGaloisGenerator (ZMod 2) (SplittingField (X ^ 2 + X + 1 : (ZMod 2)[X])) σ ∧
      sigmaDeg f₀ = 0 ∧
      f₁ ≠ 0 ∧ f₀ ≠ 0 ∧
      (companionMatrix f₁ ⟨0, hdeg₁ ▸ zero_lt_one⟩ ⟨0, hdeg₁ ▸ zero_lt_one⟩) ^ 2 +
        companionMatrix f₁ ⟨0, hdeg₁ ▸ zero_lt_one⟩ ⟨0, hdeg₁ ▸ zero_lt_one⟩ + 1 = 0 ∧
      rk f₁ = 1 ∧ rk f₀ = 2 := by
  let F4 := SplittingField gf4Poly
  let σ := frobeniusAlgEquiv (ZMod 2) F4
  have hgen := isGaloisGenerator_frobeniusAlgEquiv (ZMod 2) F4
  obtain ⟨α, hα_sq, hα0⟩ := exists_root_gf4Poly
  let f₁ : LinearizedPoly (ZMod 2) F4 σ := frobMonomial 1 1 + frobMonomial 0 α
  let f₀ : LinearizedPoly (ZMod 2) F4 σ := frobMonomial 0 α
  have hfr : Module.finrank (ZMod 2) F4 = 2 := gf4_finrank
  have h0_lt : (0 : ℕ) < Module.finrank (ZMod 2) F4 := by omega
  have h1_lt : (1 : ℕ) < Module.finrank (ZMod 2) F4 := by omega
  have hmod0 : (0 : ℤ).natMod (Module.finrank (ZMod 2) F4) = 0 := rfl
  have hmod1 : (1 : ℤ).natMod (Module.finrank (ZMod 2) F4) = 1 := by rw [hfr]; decide
  have hf₁_coeff0 : f₁.coeff ⟨0, h0_lt⟩ = α := by simp [f₁, hmod0, hmod1]
  have hf₁_coeff1 : f₁.coeff ⟨1, h1_lt⟩ = 1 := by simp [f₁, hmod0, hmod1]
  have hdeg₁ : sigmaDeg f₁ = 1 := by
    rw [sigmaDeg_eq_iff zero_lt_one h1_lt]
    exact ⟨by rw [hf₁_coeff1]; exact one_ne_zero, fun i hi ↦ by have := i.isLt; omega⟩
  have hf₀_coeff0 : f₀.coeff ⟨0, h0_lt⟩ = α := by simp [f₀, hmod0]
  have hdeg₀ : sigmaDeg f₀ = 0 := by
    rw [sigmaDeg_eq_zero_iff]
    intro i hi
    have hi_lt : i.1 < 2 := i.isLt.trans_eq hfr
    have hi1 : (⟨1, h1_lt⟩ : Fin (Module.finrank (ZMod 2) F4)) = i :=
      Fin.ext (by change 1 = i.1; omega)
    rw [← hi1]; simp [f₀, hmod0]
  have hf₁_ne : f₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun p : LinearizedPoly (ZMod 2) F4 σ ↦ p.coeff ⟨1, h1_lt⟩) h
    rw [zero_coeff, hf₁_coeff1] at this; exact one_ne_zero this
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun p : LinearizedPoly (ZMod 2) F4 σ ↦ p.coeff ⟨0, h0_lt⟩) h
    rw [zero_coeff, hf₀_coeff0] at this; exact hα0 this
  have h0_deg₁ : 0 < sigmaDeg f₁ := by omega
  have hcomp : companionMatrix f₁ ⟨0, h0_deg₁⟩ ⟨0, h0_deg₁⟩ = α := by
    rw [companionMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h (by simp [hdeg₁])).elim)]
    have hc0 : f₁.coeff ⟨0, lt_of_lt_of_le h0_deg₁ (sigmaDeg_lt f₁).le⟩ = α := hf₁_coeff0
    have hc1 : f₁.coeff ⟨sigmaDeg f₁, sigmaDeg_lt f₁⟩ = 1 := by
      have hidx : (⟨sigmaDeg f₁, sigmaDeg_lt f₁⟩ : Fin (Module.finrank (ZMod 2) F4)) =
          ⟨1, h1_lt⟩ := Fin.ext hdeg₁
      rw [hidx, hf₁_coeff1]
    rw [hc0, hc1, div_one, gf4_neg_eq_self]
  have hpoly : α ^ 2 + α + 1 = 0 := by
    calc α ^ 2 + α + 1 = (α + 1) + α + 1 := by rw [hα_sq]
      _ = (α + α) + (1 + 1) := by ring
      _ = 0 := by rw [gf4_self_add, gf4_char_two, add_zero]
  have hrk₁ : rk f₁ = 1 := by
    have hsub1 : Module.finrank (ZMod 2) F4 - sigmaDeg f₁ = 1 := by rw [hfr, hdeg₁]
    rw [rank_eq_sub_sigmaDeg_add_rank hgen f₁ hf₁_ne, hsub1]
    have hprod1 : (List.ofFn fun i : Fin (Module.finrank (ZMod 2) F4) ↦
        (companionMatrix f₁).map (σ ^ i.1 : F4 →+* F4)).prod = 1 := by
      rw [list_prod_ofFn_congr hfr]
      ext r c
      have hr0 : r = ⟨0, h0_deg₁⟩ := Fin.ext (by omega)
      have hc0 : c = ⟨0, h0_deg₁⟩ := Fin.ext (by omega)
      subst hr0 hc0
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one, Matrix.mul_apply, Finset.sum_eq_single ⟨0, h0_deg₁⟩]
      · simp only [Matrix.map_apply, Fin.val_cast, hcomp, Matrix.one_apply_eq]
        change (σ ^ 0) α * (σ ^ 1) α = 1
        rw [pow_zero, AlgEquiv.one_apply, pow_one]
        change α * frobeniusAlgEquiv (ZMod 2) F4 α = 1
        rw [frobeniusAlgEquiv_apply, Nat.card_zmod 2, hα_sq]
        calc α * (α + 1) = α ^ 2 + α := by ring
          _ = (α + 1) + α := by rw [hα_sq]
          _ = (α + α) + 1 := by ring
          _ = 1 := by rw [gf4_self_add, zero_add]
      · intro j _ hj; exfalso; apply hj; exact Fin.ext (by omega)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hprod1, sub_self, Matrix.rank_zero]
  have hrk₀ : rk f₀ = 2 := by
    have hsub0 : Module.finrank (ZMod 2) F4 - sigmaDeg f₀ = 2 := by rw [hfr, hdeg₀]
    rw [rank_eq_sub_sigmaDeg_add_rank hgen f₀ hf₀_ne, hsub0]
    have hle : ((List.ofFn fun i : Fin (Module.finrank (ZMod 2) F4) ↦
        (companionMatrix f₀).map (σ ^ i.1 : F4 →+* F4)).prod - 1).rank ≤ sigmaDeg f₀ :=
      Matrix.rank_le_width _
    rw [Nat.eq_zero_of_le_zero (hle.trans_eq hdeg₀)]
  exact ⟨σ, f₁, f₀, hdeg₁, hgen, hdeg₀, hf₁_ne, hf₀_ne, hcomp ▸ hpoly, hrk₁, hrk₀⟩

end ConcreteWitnesses

end LinearizedRankMetric
