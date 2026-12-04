module

public import PaperLib.Algebra.ClusterAlgebra.ClusterConeDisjoint
public import PaperLib.Algebra.ClusterScattering.ScatteringSignCoherence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cluster-Cone Determination, Finite-Fan Coverage, and Source Restriction

Establishes three structural properties of skew-symmetric cluster fans used in the backward
direction of the Fomin--Zelevinsky finite-type classification:

1. **Cluster-cone determination (`exists_perm_cMatrix_of_clusterCone_eq`)**:
   Two mutation words with equal cluster cones have row-permuted $c$-matrices.
2. **Finite-fan coverage (`exists_clusterCone_of_finite_cMatrix`)**:
   When a skew-symmetric exchange matrix `B₀` has only finitely many reachable $c$-matrices,
   every rational vector outside the finitely many $c$-vector hyperplanes lies in some cluster cone.
3. **Source restriction (`source_pos_cone_cMatrix_finite`)**:
   If `k` is a source of a skew-symmetric matrix `B` and the induced submatrix on `{x // x ≠ k}`
   has finitely many reachable $c$-matrices, then only finitely many $c$-matrices of `B` have
   cluster cone contained in `{q | 0 < q k}`.

## Main results

* `PaperLib.ClusterAlgebra.exists_perm_cMatrix_of_clusterCone_eq`
* `PaperLib.ClusterAlgebra.exists_clusterCone_of_finite_cMatrix`
* `PaperLib.ClusterAlgebra.source_pos_cone_cMatrix_finite`

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Theorem 1.4. DOI: `10.1007/s00222-003-0302-y`.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. **31** (2018), no. 2, 497–608. DOI: `10.1090/jams/890`.
-/

public section

open Matrix TauCeti

namespace PaperLib.ClusterAlgebra

/-! ### 0. Skew-Symmetry and `ratRow` Helpers -/

section Helpers

private lemma isSkewSymmetrizer_one_of_skew {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) :
    B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := one_pos
  mul_apply i j := by
    have h := congrFun (congrFun hSkew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega

private lemma skew_apply {I : Type*} {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) (i j : I) :
    B j i = -B i j := by
  have h := congrFun (congrFun hSkew i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma skew_squareMatrixMutation {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hSkew : Bᵀ = -B) (k : I) : (squareMatrixMutation B k)ᵀ = -squareMatrixMutation B k := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  by_cases hi : i = k
  · subst hi; simp [skew_apply hSkew j i]
  · by_cases hj : j = k
    · subst hj; simp [skew_apply hSkew j i]
    · rw [squareMatrixMutation_apply_of_ne hj hi, squareMatrixMutation_apply_of_ne hi hj,
        skew_apply hSkew i j, skew_apply hSkew k j, skew_apply hSkew i k,
        posPart_neg, negPart_neg, posPart_neg, negPart_neg]
      ring

private lemma skew_matrixAtWord {I : Type*} [DecidableEq I] {B : Matrix I I ℤ}
    (hSkew : Bᵀ = -B) (w : List I) : (matrixAtWord B w)ᵀ = -matrixAtWord B w := by
  induction w using List.reverseRecOn with
  | nil => simpa [matrixAtWord_nil] using hSkew
  | append_singleton w k ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton]
    exact skew_squareMatrixMutation ih k

private lemma weightedDotQ_one_add_right {I : Type*} [Fintype I] (v x y : I → ℚ) :
    weightedDotQ (fun _ ↦ 1) v (x + y) =
      weightedDotQ (fun _ ↦ 1) v x + weightedDotQ (fun _ ↦ 1) v y := by
  simp only [weightedDotQ_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma weightedDotQ_one_smul_right {I : Type*} [Fintype I] (v : I → ℚ) (c : ℚ)
    (x : I → ℚ) :
    weightedDotQ (fun _ ↦ 1) v (c • x) = c * weightedDotQ (fun _ ↦ 1) v x := by
  simp only [weightedDotQ_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma weightedDotQ_one_eq_dotProduct {I : Type*} [Fintype I] (v x : I → ℚ) :
    weightedDotQ (fun _ ↦ 1) v x = v ⬝ᵥ x := by
  simp [weightedDotQ_def, dotProduct]

private lemma ratRow_eq_cast {I : Type*} (C : Matrix I I ℤ) (i : I) :
    ratRow C i = fun j ↦ (C i j : ℚ) := by
  ext j; exact ratRow_apply C i j

private lemma cMatrix_det_unit {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) :
    ∃ M : Matrix I I ℤ, (ySeedAtWord B₀ w).cMatrix * M = 1 := by
  set C := (ySeedAtWord B₀ w).cMatrix
  have hdet : C.det = (-1 : ℤ) ^ w.length := det_cMatrix_ySeedAtWord B₀ w
  have hsq : C.det * C.det = 1 := by
    rw [hdet, ← mul_pow]; simp
  refine ⟨C.det • C.adjugate, ?_⟩
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]

end Helpers

/-! ### 1. Equal Cluster Cones Imply Row-Permuted `c`-Matrices -/

section ConeToCMatrix

/-- If two mutation words for `B₀` have the same cluster cone (with weight `d = 1`), then their
`c`-matrices differ by a row permutation. -/
theorem exists_perm_cMatrix_of_clusterCone_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {w₁ w₂ : List I}
    (hEq : clusterCone (fun _ ↦ 1) B₀ w₁ = clusterCone (fun _ ↦ 1) B₀ w₂) :
    ∃ σ : Equiv.Perm I, ∀ i : I,
      (ySeedAtWord B₀ w₁).cMatrix i = (ySeedAtWord B₀ w₂).cMatrix (σ i) := by
  set C₁ := (ySeedAtWord B₀ w₁).cMatrix
  set C₂ := (ySeedAtWord B₀ w₂).cMatrix
  have hd : ∀ _ : I, 0 < (1 : ℤ) := fun _ ↦ one_pos
  obtain ⟨p, hp₁⟩ := clusterCone_nonempty hd B₀ w₁
  have hp₂ : p ∈ clusterCone (fun _ ↦ 1) B₀ w₂ := hEq ▸ hp₁
  have hrow_ex : ∀ i : I, ∃ r : I, C₁ i = C₂ r := by
    intro i
    obtain ⟨q₀, hq₀⟩ := clusterFacet_nonempty hd B₀ w₁ i
    have hq₀_nonneg : ∀ q : I → ℚ, q ∈ clusterFacet (fun _ ↦ 1) B₀ w₁ i →
        ∀ r : I, 0 ≤ weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) q := by
      intro q hq r
      by_contra hneg
      push Not at hneg
      set a := weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) q
      set b := weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) p
      have hb : 0 < b := (mem_clusterCone_iff.mp hp₂) r
      set ε : ℚ := (-a) / (2 * b)
      have hε : 0 < ε := div_pos (neg_pos.mpr hneg) (by linarith)
      have hmem₁ : q + ε • p ∈ clusterCone (fun _ ↦ 1) B₀ w₁ := by
        rw [mem_clusterCone_iff]
        intro j
        rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right]
        have hjp : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) p := (mem_clusterCone_iff.mp hp₁) j
        by_cases hji : j = i
        · subst hji; rw [(mem_clusterFacet_iff.mp hq).1, zero_add]; exact mul_pos hε hjp
        · have hjq : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) q :=
            (mem_clusterFacet_iff.mp hq).2 j hji
          linarith [mul_pos hε hjp]
      have hmem₂ : q + ε • p ∈ clusterCone (fun _ ↦ 1) B₀ w₂ := hEq ▸ hmem₁
      have hpos := (mem_clusterCone_iff.mp hmem₂) r
      rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right] at hpos
      have hval : a + ε * b = a / 2 := by
        simp only [ε]; field_simp; ring
      linarith
    have hq₀_not : q₀ ∉ clusterCone (fun _ ↦ 1) B₀ w₂ := by
      rw [← hEq, mem_clusterCone_iff]
      intro hall
      have h1 := hall i
      have h2 := (mem_clusterFacet_iff.mp hq₀).1
      linarith
    rw [mem_clusterCone_iff] at hq₀_not
    push Not at hq₀_not
    obtain ⟨r, hr_le⟩ := hq₀_not
    have hr_zero : weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) q₀ = 0 :=
      le_antisymm hr_le (hq₀_nonneg q₀ hq₀ r)
    have hker : ∀ x : I → ℚ, weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) x = 0 →
        weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) x = 0 := by
      intro x hx
      let g : I → ℚ := fun j ↦
        if j = i then 1
        else weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) q₀ /
          (2 * (|weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) x| + 1))
      have hg_pos : ∀ j : I, 0 < g j := by
        intro j
        by_cases hji : j = i
        · simp [g, hji]
        · simp only [g, hji, ↓reduceIte]
          exact div_pos ((mem_clusterFacet_iff.mp hq₀).2 j hji)
            (by linarith [abs_nonneg (weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) x)])
      let t : ℚ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ g
      have ht_pos : 0 < t := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hg_pos j
      have ht_le : ∀ j : I, t ≤ g j := fun j ↦ Finset.inf'_le g (Finset.mem_univ j)
      have hfac : ∀ s : ℚ, |s| ≤ t → q₀ + s • x ∈ clusterFacet (fun _ ↦ 1) B₀ w₁ i := by
        intro s hs
        rw [mem_clusterFacet_iff]
        refine ⟨?_, fun j hji ↦ ?_⟩
        · rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right,
            (mem_clusterFacet_iff.mp hq₀).1, hx, mul_zero, add_zero]
        · rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right]
          have hqpos : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) q₀ :=
            (mem_clusterFacet_iff.mp hq₀).2 j hji
          set α := weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) x
          have htle : |s| ≤ weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) q₀ / (2 * (|α| + 1)) := by
            have := ht_le j
            simpa [g, hji] using hs.trans this
          have hden : 0 < 2 * (|α| + 1) := by linarith [abs_nonneg α]
          have hmul : |s| * (2 * (|α| + 1)) ≤ weightedDotQ (fun _ ↦ 1) (ratRow C₁ j) q₀ :=
            (le_div_iff₀ hden).mp htle
          have hsα : -(s * α) ≤ |s| * |α| := by
            calc -(s * α) ≤ |-(s * α)| := le_abs_self _
              _ = |s * α| := abs_neg _
              _ = |s| * |α| := abs_mul s α
          have h1 : |s| * |α| ≤ |s| * (|α| + 1) := by nlinarith [abs_nonneg s]
          linarith
      have hpos_t := hq₀_nonneg (q₀ + t • x) (hfac t (by rw [abs_of_pos ht_pos])) r
      have hneg_t := hq₀_nonneg (q₀ + (-t) • x) (hfac (-t) (by rw [abs_neg, abs_of_pos ht_pos])) r
      rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right, hr_zero, zero_add] at hpos_t
      rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right, hr_zero, zero_add] at hneg_t
      have hge : 0 ≤ weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) x :=
        nonneg_of_mul_nonneg_right hpos_t ht_pos
      have hle : weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) x ≤ 0 := by
        have : 0 ≤ -(weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) x) :=
          nonneg_of_mul_nonneg_right (by linarith) ht_pos
        linarith
      exact le_antisymm hle hge
    have hp₁_pos : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) p := (mem_clusterCone_iff.mp hp₁) i
    have hp₂_pos : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) p := (mem_clusterCone_iff.mp hp₂) r
    set lam : ℚ := weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) p /
      weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) p
    have hlam_pos : 0 < lam := div_pos hp₂_pos hp₁_pos
    have hprop : ∀ j : I, (C₂ r j : ℚ) = lam * (C₁ i j : ℚ) := by
      intro j
      let ej : I → ℚ := Pi.single j 1
      let x : I → ℚ := ej -
        (weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) ej /
          weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) p) • p
      have hx : weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) x = 0 := by
        have hpne : weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) p ≠ 0 := hp₁_pos.ne'
        simp only [x, sub_eq_add_neg, ← neg_smul, weightedDotQ_one_add_right,
          weightedDotQ_one_smul_right]
        field_simp
        ring
      have hrx := hker x hx
      simp only [x, sub_eq_add_neg, ← neg_smul, weightedDotQ_one_add_right,
        weightedDotQ_one_smul_right] at hrx
      have hej1 : weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) ej = (C₁ i j : ℚ) := by
        simp [weightedDotQ_def, ratRow_apply, ej, Pi.single_apply]
      have hej2 : weightedDotQ (fun _ ↦ 1) (ratRow C₂ r) ej = (C₂ r j : ℚ) := by
        simp [weightedDotQ_def, ratRow_apply, ej, Pi.single_apply]
      rw [hej1, hej2] at hrx
      simp only [lam]
      have hpne : weightedDotQ (fun _ ↦ 1) (ratRow C₁ i) p ≠ 0 := hp₁_pos.ne'
      field_simp at hrx ⊢
      linarith
    obtain ⟨M₁, hM₁⟩ := cMatrix_det_unit B₀ w₁
    obtain ⟨M₂, hM₂⟩ := cMatrix_det_unit B₀ w₂
    let z₁ : ℤ := ∑ j : I, C₂ r j * M₁ j i
    let z₂ : ℤ := ∑ j : I, C₁ i j * M₂ j r
    have hz₁ : (z₁ : ℚ) = lam := by
      have h1 : (∑ j : I, (C₁ i j : ℚ) * (M₁ j i : ℚ)) = 1 := by
        have h := congrFun (congrFun hM₁ i) i
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
        exact_mod_cast h
      calc (z₁ : ℚ) = ∑ j : I, (C₂ r j : ℚ) * (M₁ j i : ℚ) := by simp [z₁]
        _ = ∑ j : I, lam * (C₁ i j : ℚ) * (M₁ j i : ℚ) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hprop j]
        _ = lam * ∑ j : I, (C₁ i j : ℚ) * (M₁ j i : ℚ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = lam := by rw [h1, mul_one]
    have hz₂ : lam * (z₂ : ℚ) = 1 := by
      have h2 : (∑ j : I, (C₂ r j : ℚ) * (M₂ j r : ℚ)) = 1 := by
        have h := congrFun (congrFun hM₂ r) r
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
        exact_mod_cast h
      calc lam * (z₂ : ℚ) = lam * ∑ j : I, (C₁ i j : ℚ) * (M₂ j r : ℚ) := by simp [z₂]
        _ = ∑ j : I, lam * (C₁ i j : ℚ) * (M₂ j r : ℚ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : I, (C₂ r j : ℚ) * (M₂ j r : ℚ) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hprop j]
        _ = 1 := h2
    have hmulZ : z₁ * z₂ = 1 := by
      have : ((z₁ * z₂ : ℤ) : ℚ) = (1 : ℚ) := by push_cast; rw [hz₁, hz₂]
      exact Int.cast_injective this
    have hz₁_pos : 0 < z₁ := by
      have : (0 : ℚ) < (z₁ : ℚ) := hz₁.symm ▸ hlam_pos
      exact_mod_cast this
    have hz₁_one : z₁ = 1 := by
      have hdiv : z₁ ∣ 1 := ⟨z₂, hmulZ.symm⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdiv) with h | h
      · exact h
      · omega
    have hlam_one : lam = 1 := by rw [← hz₁, hz₁_one]; simp
    refine ⟨r, ?_⟩
    ext j
    have hj := hprop j
    rw [hlam_one, one_mul] at hj
    exact (Int.cast_injective hj).symm
  choose f hf using hrow_ex
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    obtain ⟨M₁, hM₁⟩ := cMatrix_det_unit B₀ w₁
    have hrow : C₁ i₁ = C₁ i₂ := by rw [hf i₁, hf i₂, heq]
    have h1 := congrFun (congrFun hM₁ i₁) i₁
    have h2 := congrFun (congrFun hM₁ i₂) i₁
    change ∑ j : I, C₁ i₁ j * M₁ j i₁ = (1 : Matrix I I ℤ) i₁ i₁ at h1
    change ∑ j : I, C₁ i₂ j * M₁ j i₁ = (1 : Matrix I I ℤ) i₂ i₁ at h2
    simp only [Matrix.one_apply_eq] at h1
    by_contra hne
    simp only [Matrix.one_apply_ne (Ne.symm hne)] at h2
    have hsum : ∑ j : I, C₁ i₁ j * M₁ j i₁ = ∑ j : I, C₁ i₂ j * M₁ j i₁ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [congr_fun hrow j]
    omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf⟩

end ConeToCMatrix

/-! ### 2. Finite-Fan Coverage -/

section FiniteFanCoverage

private lemma exists_pos_avoid_hyperplanes {I : Type*} [Fintype I]
    (L : List (I → ℚ)) (hL : ∀ v ∈ L, v ≠ 0) :
    ∃ p : I → ℚ, (∀ i : I, 0 < p i) ∧ ∀ v ∈ L, v ⬝ᵥ p ≠ 0 := by
  classical
  induction L with
  | nil => exact ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ h ↦ by simp at h⟩
  | cons u us ih =>
    have hu : u ≠ 0 := hL u (by simp)
    obtain ⟨p, hp_pos, hp_us⟩ := ih (fun v hv ↦ hL v (by simp [hv]))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    let p' : ℚ → I → ℚ := fun t ↦ p + t • Pi.single i₀ (1 : ℚ)
    have hbad_fin : ∀ v ∈ u :: us, {t : ℚ | v ⬝ᵥ p' t = 0}.Finite := by
      intro v hv
      by_cases hvi : v i₀ = 0
      · have hv_us : v ∈ us := by
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact absurd hvi hi₀
          · exact hmem
        have hne0 : v ⬝ᵥ p ≠ 0 := hp_us v hv_us
        have hempty : {t : ℚ | v ⬝ᵥ p' t = 0} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, p',
            dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
            hvi, mul_zero, add_zero]
          exact hne0
        rw [hempty]
        exact Set.finite_empty
      · have hsing : {t : ℚ | v ⬝ᵥ p' t = 0} = {-(v ⬝ᵥ p) / v i₀} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, p', dotProduct_add,
            dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
          constructor
          · intro h0
            have : t * v i₀ = -(v ⬝ᵥ p) := by linarith
            exact eq_div_of_mul_eq hvi this
          · intro ht
            rw [ht, div_mul_cancel₀ _ hvi]
            ring
        rw [hsing]
        exact Set.finite_singleton _
    have hunion_fin : (⋃ v ∈ (u :: us).toFinset, {t : ℚ | v ⬝ᵥ p' t = 0}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun v hv ↦
        hbad_fin v (List.mem_toFinset.mp hv)
    have hinf : {t : ℚ | 0 < t}.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ)) ?_ ?_
      · intro a b h; exact_mod_cast Nat.succ_injective (Nat.cast_injective h)
      · intro n; exact Set.mem_ofPred_eq.mpr (by positivity)
    obtain ⟨t, ht_pos, ht_good⟩ := (hinf.sdiff hunion_fin).nonempty
    have ht_pos' : 0 < t := ht_pos
    refine ⟨p' t, fun i ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [p', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, mul_one]; linarith [hp_pos i, ht_pos']
      · simp only [hi, ↓reduceIte, mul_zero, add_zero]; exact hp_pos i
    · intro h0
      apply ht_good
      exact Set.mem_iUnion₂.mpr ⟨v, List.mem_toFinset.mpr hv, h0⟩

/-- If `B₀` has finitely many reachable `c`-matrices, then every rational vector off the finitely
many `c`-vector hyperplanes belongs to some cluster cone of `B₀`. -/
theorem exists_clusterCone_of_finite_cMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ}
    (hFin : (Set.range fun w : List I ↦ (ySeedAtWord B₀ w).cMatrix).Finite)
    {q : I → ℚ}
    (hq : ∀ (w : List I) (i : I),
      weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B₀ w).cMatrix i) q ≠ 0) :
    ∃ w : List I, q ∈ clusterCone (fun _ ↦ 1) B₀ w := by
  let S_mat : Finset (Matrix I I ℤ) := hFin.toFinset
  let S_c : Finset (I → ℤ) := S_mat.biUnion fun C ↦ Finset.univ.image fun i ↦ C i
  have hmem_Sc : ∀ (w : List I) (i : I), (ySeedAtWord B₀ w).cMatrix i ∈ S_c := fun w i ↦
    Finset.mem_biUnion.mpr ⟨(ySeedAtWord B₀ w).cMatrix,
      hFin.mem_toFinset.mpr ⟨w, rfl⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hSc_dot_ne : ∀ c ∈ S_c, (fun j ↦ (c j : ℚ)) ⬝ᵥ q ≠ 0 := by
    intro c hc
    obtain ⟨C, hC, hcC⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨w, rfl⟩ := hFin.mem_toFinset.mp hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcC
    have h := hq w i
    rwa [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast] at h
  let pairNormal : (I → ℤ) × (I → ℤ) → (I → ℚ) := fun ⟨c₁, c₂⟩ ↦
    ((fun j ↦ (c₂ j : ℚ)) ⬝ᵥ q) • (fun j ↦ (c₁ j : ℚ)) -
      ((fun j ↦ (c₁ j : ℚ)) ⬝ᵥ q) • (fun j ↦ (c₂ j : ℚ))
  let L : List (I → ℚ) :=
    ((S_c ×ˢ S_c).val.toList.map pairNormal).filter (fun v ↦ v ≠ 0)
  have hL : ∀ v ∈ L, v ≠ 0 := fun v hv ↦ by
    simpa [L] using (List.mem_filter.mp hv).2
  obtain ⟨p, hp_pos, hp_avoid⟩ := exists_pos_avoid_hyperplanes L hL
  have hp_init : p ∈ clusterCone (fun _ ↦ 1) B₀ [] := by
    rw [mem_clusterCone_iff]
    intro i
    simp [weightedDotQ_def, ratRow_apply, ySeedAtWord_nil, initialYSeed_cMatrix,
      Matrix.one_apply, hp_pos i]
  let γ : ℚ → I → ℚ := fun t ↦ (1 - t) • p + t • q
  have hγ_dot : ∀ (c : I → ℤ) (t : ℚ),
      weightedDotQ (fun _ ↦ 1) (fun j ↦ (c j : ℚ)) (γ t) =
        (1 - t) * ((fun j ↦ (c j : ℚ)) ⬝ᵥ p) + t * ((fun j ↦ (c j : ℚ)) ⬝ᵥ q) := by
    intro c t
    rw [weightedDotQ_one_eq_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp [smul_eq_mul]
  let remCross : ℚ → Finset (I → ℤ) := fun t ↦
    S_c.filter fun c ↦
      weightedDotQ (fun _ ↦ 1) (fun j ↦ (c j : ℚ)) (γ t) * ((fun j ↦ (c j : ℚ)) ⬝ᵥ q) < 0
  have hrem_mono : ∀ {t₀ t₁ : ℚ}, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ < 1 → remCross t₁ ⊆ remCross t₀ := by
    intro t₀ t₁ ht₀ hle ht₁ c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    set a := (fun j ↦ (c j : ℚ)) ⬝ᵥ p
    set b := (fun j ↦ (c j : ℚ)) ⬝ᵥ q
    have hft₁ := hc.2
    rw [hγ_dot] at hft₁ ⊢
    set f₀ := (1 - t₀) * a + t₀ * b
    set f₁ := (1 - t₁) * a + t₁ * b
    have hrel : (1 - t₀) * (f₁ * b) = (1 - t₁) * (f₀ * b) + (t₁ - t₀) * b ^ 2 := by
      simp only [f₀, f₁]; ring
    have h1 : 0 < 1 - t₀ := by linarith
    have h2 : 0 < 1 - t₁ := by linarith
    have h3 : 0 ≤ (t₁ - t₀) * b ^ 2 := mul_nonneg (by linarith) (sq_nonneg b)
    have hneg : (1 - t₀) * (f₁ * b) < 0 := mul_neg_of_pos_of_neg h1 hft₁
    have hneg2 : (1 - t₁) * (f₀ * b) < 0 := by linarith
    exact neg_of_mul_neg_right hneg2 h2.le
  suffices hmain : ∀ N : ℕ, ∀ (t₀ : ℚ) (w : List I),
      0 ≤ t₀ → t₀ < 1 → γ t₀ ∈ clusterCone (fun _ ↦ 1) B₀ w →
      (remCross t₀).card ≤ N → ∃ w' : List I, q ∈ clusterCone (fun _ ↦ 1) B₀ w' by
    exact hmain (remCross 0).card 0 [] le_rfl one_pos (by simpa [γ] using hp_init) le_rfl
  intro N
  induction N with
  | zero =>
    intro t₀ w ht₀ ht₀_lt hγ₀ hcard
    refine ⟨w, mem_clusterCone_iff.mpr fun i ↦ ?_⟩
    have hci : (ySeedAtWord B₀ w).cMatrix i ∈ S_c := hmem_Sc w i
    have hpos₀ : 0 < weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B₀ w).cMatrix i) (γ t₀) :=
      (mem_clusterCone_iff.mp hγ₀) i
    have hnot : (ySeedAtWord B₀ w).cMatrix i ∉ remCross t₀ := by
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)]
      simp
    simp only [remCross, Finset.mem_filter, not_and, not_lt] at hnot
    have hnn := hnot hci
    have hne : weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B₀ w).cMatrix i) q ≠ 0 := hq w i
    rw [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast] at hne ⊢
    rw [ratRow_eq_cast] at hpos₀
    have hge : 0 ≤ (fun j ↦ ((ySeedAtWord B₀ w).cMatrix i j : ℚ)) ⬝ᵥ q :=
      nonneg_of_mul_nonneg_right hnn hpos₀
    exact lt_of_le_of_ne hge hne.symm
  | succ N ih =>
    intro t₀ w ht₀ ht₀_lt hγ₀ hcard
    by_cases hq_mem : q ∈ clusterCone (fun _ ↦ 1) B₀ w
    · exact ⟨w, hq_mem⟩
    · rw [mem_clusterCone_iff] at hq_mem
      push Not at hq_mem
      set C := (ySeedAtWord B₀ w).cMatrix
      let negIdx : Finset I := Finset.univ.filter fun i ↦
        weightedDotQ (fun _ ↦ 1) (ratRow C i) q < 0
      have hneg_ne : negIdx.Nonempty := by
        obtain ⟨i, hi⟩ := hq_mem
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_le_of_ne hi (hq w i)⟩⟩
      let tCross : I → ℚ := fun i ↦
        ((fun j ↦ (C i j : ℚ)) ⬝ᵥ p) /
          (((fun j ↦ (C i j : ℚ)) ⬝ᵥ p) - ((fun j ↦ (C i j : ℚ)) ⬝ᵥ q))
      have htCross_bounds : ∀ i ∈ negIdx,
          t₀ < tCross i ∧ tCross i < 1 ∧
          0 < ((fun j ↦ (C i j : ℚ)) ⬝ᵥ p) - ((fun j ↦ (C i j : ℚ)) ⬝ᵥ q) ∧
          weightedDotQ (fun _ ↦ 1) (ratRow C i) (γ (tCross i)) = 0 := by
        intro i hi
        have hqi : (fun j ↦ (C i j : ℚ)) ⬝ᵥ q < 0 := by
          have h := (Finset.mem_filter.mp hi).2
          rwa [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast] at h
        have hγi : 0 < (1 - t₀) * ((fun j ↦ (C i j : ℚ)) ⬝ᵥ p) +
            t₀ * ((fun j ↦ (C i j : ℚ)) ⬝ᵥ q) := by
          have h := (mem_clusterCone_iff.mp hγ₀) i
          rwa [ratRow_eq_cast, hγ_dot] at h
        set a := (fun j ↦ (C i j : ℚ)) ⬝ᵥ p
        set b := (fun j ↦ (C i j : ℚ)) ⬝ᵥ q
        have hden : 0 < a - b := by
          have h1 : 0 < 1 - t₀ := by linarith
          have ha : 0 < a := by nlinarith
          linarith
        have hgt : t₀ < a / (a - b) := (lt_div_iff₀ hden).mpr (by nlinarith)
        have hlt : a / (a - b) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
        have hzero : weightedDotQ (fun _ ↦ 1) (ratRow C i) (γ (a / (a - b))) = 0 := by
          rw [ratRow_eq_cast, hγ_dot]
          have hden_ne : a - b ≠ 0 := hden.ne'
          field_simp
          ring
        exact ⟨hgt, hlt, hden, hzero⟩
      obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image negIdx tCross hneg_ne
      obtain ⟨htk_gt, htk_lt, hden_k, htk_zero⟩ := htCross_bounds k hk_mem
      set tk := tCross k
      have hqk_neg : (fun m ↦ (C k m : ℚ)) ⬝ᵥ q < 0 := by
        have h := (Finset.mem_filter.mp hk_mem).2
        rwa [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast] at h
      have hpos_ne : ∀ j : I, j ≠ k → 0 < weightedDotQ (fun _ ↦ 1) (ratRow C j) (γ tk) := by
        intro j hjk
        by_cases hj_neg : j ∈ negIdx
        · obtain ⟨_, _, hden_j, _⟩ := htCross_bounds j hj_neg
          have hle : tk ≤ tCross j := hk_min j hj_neg
          have hne : tk ≠ tCross j := by
            intro heq
            have hlin : pairNormal (C k, C j) ≠ 0 := by
              intro h0
              obtain ⟨M, hM⟩ := cMatrix_det_unit B₀ w
              have hCj_q : (fun m ↦ (C j m : ℚ)) ⬝ᵥ q ≠ 0 := hSc_dot_ne _ (hmem_Sc w j)
              have hsum : ∑ m : I, pairNormal (C k, C j) m * (M m k : ℚ) = 0 := by
                simp [h0]
              have h1 : ∑ m : I, (C k m : ℚ) * (M m k : ℚ) = 1 := by
                have h := congrFun (congrFun hM k) k
                simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
                exact_mod_cast h
              have h2 : ∑ m : I, (C j m : ℚ) * (M m k : ℚ) = 0 := by
                have h := congrFun (congrFun hM j) k
                simp only [Matrix.mul_apply, Matrix.one_apply_ne hjk] at h
                exact_mod_cast h
              have hexp : ∑ m : I, pairNormal (C k, C j) m * (M m k : ℚ) =
                  ((fun m ↦ (C j m : ℚ)) ⬝ᵥ q) * 1 -
                    ((fun m ↦ (C k m : ℚ)) ⬝ᵥ q) * 0 := by
                simp only [pairNormal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
                  Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc, h1, h2]
              rw [hexp, mul_one, mul_zero, sub_zero] at hsum
              exact hCj_q hsum
            have hmemL : pairNormal (C k, C j) ∈ L := by
              simp only [L, List.mem_filter, List.mem_map, decide_eq_true_eq]
              refine ⟨⟨(C k, C j), ?_, rfl⟩, hlin⟩
              exact Multiset.mem_toList.mpr
                (Finset.mem_val.mpr (Finset.mem_product.mpr ⟨hmem_Sc w k, hmem_Sc w j⟩))
            have hne0 := hp_avoid _ hmemL
            have hdot_zero : pairNormal (C k, C j) ⬝ᵥ p = 0 := by
              set ak := (fun m ↦ (C k m : ℚ)) ⬝ᵥ p
              set bk := (fun m ↦ (C k m : ℚ)) ⬝ᵥ q
              set aj := (fun m ↦ (C j m : ℚ)) ⬝ᵥ p
              set bj := (fun m ↦ (C j m : ℚ)) ⬝ᵥ q
              have hcross : ak * (aj - bj) = aj * (ak - bk) := by
                have heq' : ak / (ak - bk) = aj / (aj - bj) := heq
                rwa [div_eq_div_iff hden_k.ne' hden_j.ne'] at heq'
              have hd : pairNormal (C k, C j) ⬝ᵥ p = bj * ak - bk * aj := by
                simp only [pairNormal, sub_dotProduct, smul_dotProduct, smul_eq_mul, ak, bk, aj, bj]
              rw [hd]; linarith
            exact hne0 hdot_zero
          have hlt : tk < tCross j := lt_of_le_of_ne hle hne
          rw [ratRow_eq_cast, hγ_dot]
          have hmul := (lt_div_iff₀ hden_j).mp hlt
          linarith
        · have hqj_pos : 0 < (fun m ↦ (C j m : ℚ)) ⬝ᵥ q := by
            have hnotlt : ¬ weightedDotQ (fun _ ↦ 1) (ratRow C j) q < 0 := by
              simpa [negIdx] using hj_neg
            have hne : weightedDotQ (fun _ ↦ 1) (ratRow C j) q ≠ 0 := hq w j
            rw [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast] at hnotlt hne
            exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
          have hγj : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C j) (γ t₀) :=
            (mem_clusterCone_iff.mp hγ₀) j
          rw [ratRow_eq_cast, hγ_dot] at hγj ⊢
          set aj := (fun m ↦ (C j m : ℚ)) ⬝ᵥ p
          set bj := (fun m ↦ (C j m : ℚ)) ⬝ᵥ q
          have hcomb : (1 - t₀) * ((1 - tk) * aj + tk * bj) =
              (1 - tk) * ((1 - t₀) * aj + t₀ * bj) + (tk - t₀) * bj := by ring
          have h1 : 0 < 1 - t₀ := by linarith
          have h2 : 0 < (1 - tk) * ((1 - t₀) * aj + t₀ * bj) + (tk - t₀) * bj := by
            nlinarith
          exact pos_of_mul_pos_right (hcomb.symm ▸ h2) h1.le
      set C' := (ySeedAtWord B₀ (w ++ [k])).cMatrix
      have hC'_eq : C' = cMatrixMutation C (ySeedAtWord B₀ w).exchange k := by
        simp only [C', ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, C]
      have hC'k : ∀ t : ℚ, tk < t →
          0 < weightedDotQ (fun _ ↦ 1) (ratRow C' k) (γ t) := by
        intro t ht
        have hrow : C' k = -C k := by
          rw [hC'_eq, cMatrixMutation_apply_same]
        have hneg : weightedDotQ (fun _ ↦ 1) (ratRow C k) (γ t) < 0 := by
          rw [ratRow_eq_cast, hγ_dot]
          have hmul : ((fun m ↦ (C k m : ℚ)) ⬝ᵥ p) <
              t * (((fun m ↦ (C k m : ℚ)) ⬝ᵥ p) - ((fun m ↦ (C k m : ℚ)) ⬝ᵥ q)) :=
            (div_lt_iff₀ hden_k).mp ht
          linarith
        have hrat : ratRow C' k = -ratRow C k := by ext m; simp [ratRow_apply, hrow]
        rw [hrat, weightedDotQ_one_eq_dotProduct, neg_dotProduct]
        rw [weightedDotQ_one_eq_dotProduct] at hneg
        linarith
      have hC'j_at_tk : ∀ j : I, j ≠ k →
          0 < weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ tk) := by
        intro j hjk
        have hrow : ∀ m, C' j m = C j m +
            (cVectorSign (C k) * (ySeedAtWord B₀ w).exchange k j)⁺ * C k m := fun m ↦ by
          rw [hC'_eq, cMatrixMutation_apply_of_ne hjk]
        have hsplit : weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ tk) =
            weightedDotQ (fun _ ↦ 1) (ratRow C j) (γ tk) +
              (((cVectorSign (C k) * (ySeedAtWord B₀ w).exchange k j)⁺ : ℤ) : ℚ) *
                weightedDotQ (fun _ ↦ 1) (ratRow C k) (γ tk) := by
          simp only [weightedDotQ_def, ratRow_apply, hrow, one_mul, Int.cast_one, Int.cast_add,
            Int.cast_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsplit, htk_zero, mul_zero, add_zero]
        exact hpos_ne j hjk
      let bound : I → ℚ := fun j ↦
        if j = k then (1 - tk) / 2
        else weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ tk) /
          (2 * (|((fun m ↦ (C' j m : ℚ)) ⬝ᵥ q) - ((fun m ↦ (C' j m : ℚ)) ⬝ᵥ p)| + 1))
      have hbound_pos : ∀ j : I, 0 < bound j := by
        intro j
        by_cases hjk : j = k
        · simp only [bound, hjk, ↓reduceIte]; linarith
        · simp only [bound, hjk, ↓reduceIte]
          set sl := ((fun m ↦ (C' j m : ℚ)) ⬝ᵥ q) - ((fun m ↦ (C' j m : ℚ)) ⬝ᵥ p)
          exact div_pos (hC'j_at_tk j hjk) (by linarith [abs_nonneg sl])
      let δ : ℚ := Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ bound
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hbound_pos j
      have hδ_le : ∀ j : I, δ ≤ bound j := fun j ↦ Finset.inf'_le bound (Finset.mem_univ j)
      set t₁ := tk + δ
      have ht₁_gt_tk : tk < t₁ := by linarith
      have ht₁_lt_one : t₁ < 1 := by
        have hkδ := hδ_le k
        simp only [bound, ↓reduceIte] at hkδ
        linarith
      have hγ₁ : γ t₁ ∈ clusterCone (fun _ ↦ 1) B₀ (w ++ [k]) := by
        rw [mem_clusterCone_iff]
        intro j
        by_cases hjk : j = k
        · subst hjk; exact hC'k t₁ ht₁_gt_tk
        · have hpos := hC'j_at_tk j hjk
          set slope := ((fun m ↦ (C' j m : ℚ)) ⬝ᵥ q) - ((fun m ↦ (C' j m : ℚ)) ⬝ᵥ p)
          have hdiff : weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ t₁) =
              weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ tk) + δ * slope := by
            rw [ratRow_eq_cast, hγ_dot, hγ_dot]
            simp only [t₁, slope]; ring
          rw [hdiff]
          have hle := hδ_le j
          simp only [bound, hjk, ↓reduceIte] at hle
          have hden : 0 < 2 * (|slope| + 1) := by linarith [abs_nonneg slope]
          have hmul : δ * (2 * (|slope| + 1)) ≤
              weightedDotQ (fun _ ↦ 1) (ratRow C' j) (γ tk) := (le_div_iff₀ hden).mp hle
          have hns : -(δ * slope) ≤ δ * |slope| := by
            have := neg_le_abs slope
            nlinarith
          nlinarith
      have hssub : remCross t₁ ⊂ remCross t₀ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hrem_mono ht₀ (by linarith) ht₁_lt_one, ?_⟩
        intro heq
        have hin₀ : C k ∈ remCross t₀ := by
          rw [Finset.mem_filter]
          refine ⟨hmem_Sc w k, ?_⟩
          have h1 : 0 < weightedDotQ (fun _ ↦ 1) (ratRow C k) (γ t₀) :=
            (mem_clusterCone_iff.mp hγ₀) k
          rw [ratRow_eq_cast] at h1
          exact mul_neg_of_pos_of_neg h1 hqk_neg
        have hin₁ : C k ∈ remCross t₁ := heq ▸ hin₀
        rw [Finset.mem_filter] at hin₁
        have hneg₁ : weightedDotQ (fun _ ↦ 1) (fun m ↦ (C k m : ℚ)) (γ t₁) < 0 := by
          have hpos := hC'k t₁ ht₁_gt_tk
          have hrow : C' k = -C k := by
            rw [hC'_eq, cMatrixMutation_apply_same]
          have hrat : ratRow C' k = -ratRow C k := by ext m; simp [ratRow_apply, hrow]
          rw [hrat, weightedDotQ_one_eq_dotProduct, neg_dotProduct, ratRow_eq_cast] at hpos
          rw [weightedDotQ_one_eq_dotProduct]; linarith
        have hprod_pos : 0 < weightedDotQ (fun _ ↦ 1) (fun m ↦ (C k m : ℚ)) (γ t₁) *
            ((fun m ↦ (C k m : ℚ)) ⬝ᵥ q) := mul_pos_of_neg_of_neg hneg₁ hqk_neg
        linarith [hin₁.2]
      have hcard_lt : (remCross t₁).card < (remCross t₀).card := Finset.card_lt_card hssub
      exact ih t₁ (w ++ [k]) (by linarith) ht₁_lt_one hγ₁ (by omega)

end FiniteFanCoverage

/-! ### 3. Source Restriction to `{j // j ≠ k}` -/

section SourceRestrict

private lemma cVectorSign_restrict_zero {I : Type*} [Fintype I] [DecidableEq I]
    {k : I} {c : I → ℤ} (hck : c k = 0) :
    cVectorSign c = cVectorSign (fun j : {x : I // x ≠ k} ↦ c j.1) := by
  by_cases hpos : ∃ j : I, 0 < c j
  · have hpos' : ∃ j : {x : I // x ≠ k}, 0 < c j.1 := by
      obtain ⟨j, hj⟩ := hpos
      have hjk : j ≠ k := by intro h; subst h; omega
      exact ⟨⟨j, hjk⟩, hj⟩
    rw [cVectorSign_eq_one_iff.mpr hpos, cVectorSign_eq_one_iff.mpr hpos']
  · have hnot' : ¬ ∃ j : {x : I // x ≠ k}, 0 < c j.1 := fun ⟨j, hj⟩ ↦ hpos ⟨j.1, hj⟩
    rw [cVectorSign_eq_neg_one_iff.mpr (by push Not at hpos; exact hpos),
      cVectorSign_eq_neg_one_iff.mpr (by push Not at hnot'; exact hnot')]

private lemma ySeedAtWord_source_restrict {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) {k : I} (hSrc : ∀ j : I, 0 ≤ B k j)
    (u : List {x : I // x ≠ k}) :
    let Bsub : Matrix {x : I // x ≠ k} {x : I // x ≠ k} ℤ := B.submatrix Subtype.val Subtype.val
    let S := ySeedAtWord B (u.map Subtype.val)
    let Ssub := ySeedAtWord Bsub u
    (∀ a b : {x : I // x ≠ k}, S.exchange a.1 b.1 = Ssub.exchange a b) ∧
    (∀ a b : {x : I // x ≠ k}, S.cMatrix a.1 b.1 = Ssub.cMatrix a b) ∧
    (∀ a : {x : I // x ≠ k}, S.cMatrix a.1 k = 0) ∧
    S.cMatrix k = Pi.single k 1 ∧
    (∀ a : {x : I // x ≠ k},
      S.exchange a.1 k = ∑ m : {x : I // x ≠ k}, Ssub.cMatrix a m * B m.1 k) := by
  set Bsub : Matrix {x : I // x ≠ k} {x : I // x ≠ k} ℤ := B.submatrix Subtype.val Subtype.val
  have hSkewSub : Bsubᵀ = -Bsub := by
    ext a b; exact skew_apply hSkew a.1 b.1
  have hBsub_skew : Bsub.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_one_of_skew hSkewSub
  have hB_le : ∀ m : I, B m k ≤ 0 := fun m ↦ by
    have := skew_apply hSkew k m; linarith [hSrc m]
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨fun a b ↦ rfl, fun a b ↦ ?_, fun a ↦ ?_, ?_, fun a ↦ ?_⟩
    · simp only [List.map_nil, ySeedAtWord_nil, initialYSeed_cMatrix, Matrix.one_apply,
        Subtype.val_inj]
    · simp [ySeedAtWord_nil, initialYSeed_cMatrix, a.2]
    · ext j; simp [ySeedAtWord_nil, initialYSeed_cMatrix, Matrix.one_apply, Pi.single_apply,
        eq_comm]
    · simp [ySeedAtWord_nil, initialYSeed_exchange, initialYSeed_cMatrix, Matrix.one_apply]
  | append_singleton u p ih =>
    obtain ⟨hEx, hC, hCk0, hCk_row, hExk⟩ := ih
    set S := ySeedAtWord B (u.map Subtype.val)
    set Ssub := ySeedAtWord Bsub u
    have hmap : (u ++ [p]).map Subtype.val = u.map Subtype.val ++ [p.1] := by simp
    have hS' : ySeedAtWord B ((u ++ [p]).map Subtype.val) = S.mutate p.1 := by
      rw [hmap, ySeedAtWord_append_singleton]
    have hSsub' : ySeedAtWord Bsub (u ++ [p]) = Ssub.mutate p :=
      ySeedAtWord_append_singleton Bsub u p
    have hS_skew : S.exchangeᵀ = -S.exchange := by
      rw [ySeedAtWord_exchange]; exact skew_matrixAtWord hSkew _
    have hsign_eq : cVectorSign (S.cMatrix p.1) = cVectorSign (Ssub.cMatrix p) := by
      have h := cVectorSign_restrict_zero (hCk0 p)
      have hfun : (fun j : {x : I // x ≠ k} ↦ S.cMatrix p.1 j.1) = Ssub.cMatrix p :=
        funext fun j ↦ hC p j
      rwa [hfun] at h
    have hsc_sub : IsSignCoherentVec (Ssub.cMatrix p) :=
      (hasSignCoherentYSeedPattern_iff_forall_word Bsub).mp
        (hasSignCoherentYSeedPattern_of_skewSymmetric hBsub_skew) u p
    have hε_Bpk_le : cVectorSign (S.cMatrix p.1) * S.exchange p.1 k ≤ 0 := by
      rw [hsign_eq, hExk p]
      rcases hsc_sub with hnn | hnp
      · by_cases hpos : ∃ j, 0 < Ssub.cMatrix p j
        · rw [cVectorSign_eq_one_iff.mpr hpos, one_mul]
          exact Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn m) (hB_le m.1)
        · have hzero : Ssub.cMatrix p = 0 := by
            ext j; push Not at hpos; exact le_antisymm (hpos j) (hnn j)
          simp [hzero]
      · rw [cVectorSign_eq_neg_one_iff.mpr hnp, neg_one_mul, neg_nonpos]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg_of_nonpos_of_nonpos (hnp m) (hB_le m.1)
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, ?_, fun a ↦ ?_⟩
    · rw [hS', hSsub', TropicalYSeed.mutate_exchange, TropicalYSeed.mutate_exchange]
      by_cases hap : a = p
      · subst hap; simp [hEx]
      · by_cases hbp : b = p
        · subst hbp; simp [hEx]
        · have hap' : a.1 ≠ p.1 := fun h ↦ hap (Subtype.ext h)
          have hbp' : b.1 ≠ p.1 := fun h ↦ hbp (Subtype.ext h)
          rw [squareMatrixMutation_apply_of_ne hap' hbp', squareMatrixMutation_apply_of_ne hap hbp,
            hEx a b, hEx a p, hEx p b]
    · rw [hS', hSsub', TropicalYSeed.mutate_cMatrix, TropicalYSeed.mutate_cMatrix,
        cMatrixMutation_apply, cMatrixMutation_apply]
      by_cases hap : a = p
      · subst hap; simp [hC]
      · have hap' : a.1 ≠ p.1 := fun h ↦ hap (Subtype.ext h)
        simp [hap, hap', hC, hEx, hsign_eq]
    · rw [hS', TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply]
      by_cases hap : a = p
      · subst hap; simp [hCk0 a]
      · have hap' : a.1 ≠ p.1 := fun h ↦ hap (Subtype.ext h)
        simp [hap', hCk0 a, hCk0 p]
    · rw [hS', TropicalYSeed.mutate_cMatrix]
      ext j
      rw [cMatrixMutation_apply_of_ne (Ne.symm p.2)]
      have hpos0 : (cVectorSign (S.cMatrix p.1) * S.exchange p.1 k)⁺ = 0 :=
        posPart_eq_zero.mpr hε_Bpk_le
      rw [hpos0, zero_mul, add_zero, hCk_row]
    · rw [hS', hSsub', TropicalYSeed.mutate_exchange, TropicalYSeed.mutate_cMatrix]
      by_cases hap : a = p
      · subst hap
        simp only [squareMatrixMutation_apply_row, cMatrixMutation_apply_same, Pi.neg_apply,
          neg_mul, Finset.sum_neg_distrib, hExk a]
      · have hap' : a.1 ≠ p.1 := fun h ↦ hap (Subtype.ext h)
        have hkp' : k ≠ p.1 := Ne.symm p.2
        rw [squareMatrixMutation_apply_of_ne hap' hkp']
        have hsum_step : ∑ m : {x : I // x ≠ k},
            cMatrixMutation Ssub.cMatrix Ssub.exchange p a m * B m.1 k =
            S.exchange a.1 k + (cVectorSign (Ssub.cMatrix p) * Ssub.exchange p a)⁺ *
              S.exchange p.1 k := by
          simp only [cMatrixMutation_apply_of_ne hap, add_mul, Finset.sum_add_distrib, ← hExk a]
          congr 1
          rw [hExk p, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum_step, ← hEx p a, ← hsign_eq]
        have hpa : S.exchange p.1 a.1 = -S.exchange a.1 p.1 := skew_apply hS_skew a.1 p.1
        rcases cVectorSign_eq_one_or_neg_one (S.cMatrix p.1) with hs | hs
        · rw [hs] at hε_Bpk_le ⊢
          rw [one_mul] at hε_Bpk_le ⊢
          have hp0 : (S.exchange p.1 k)⁺ = 0 := posPart_eq_zero.mpr hε_Bpk_le
          have hn0 : (S.exchange p.1 k)⁻ = -S.exchange p.1 k := negPart_of_nonpos hε_Bpk_le
          rw [hp0, hn0, hpa, posPart_neg]; ring
        · rw [hs] at hε_Bpk_le ⊢
          have hpk_nn : 0 ≤ S.exchange p.1 k := by linarith
          have hp0 : (S.exchange p.1 k)⁺ = S.exchange p.1 k := posPart_of_nonneg hpk_nn
          have hn0 : (S.exchange p.1 k)⁻ = 0 := negPart_eq_zero.mpr hpk_nn
          rw [hp0, hn0, hpa]; simp

/-- For a source `k` of skew-symmetric `B`, if the induced submatrix on `{x // x ≠ k}` has
finitely many reachable `c`-matrices, then only finitely many `c`-matrices of `B` have cluster
cone inside `{q | 0 < q k}`. -/
theorem source_pos_cone_cMatrix_finite {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℤ} (hSkew : Bᵀ = -B) {k : I} (hSrc : ∀ j : I, 0 ≤ B k j)
    (hSubFin : (Set.range fun u : List {x : I // x ≠ k} ↦
      (ySeedAtWord (B.submatrix Subtype.val Subtype.val) u).cMatrix).Finite) :
    {C : Matrix I I ℤ | ∃ w : List I, (ySeedAtWord B w).cMatrix = C ∧
      ∀ q ∈ clusterCone (fun _ ↦ 1) B w, 0 < q k}.Finite := by
  set Bsub : Matrix {x : I // x ≠ k} {x : I // x ≠ k} ℤ := B.submatrix Subtype.val Subtype.val
  have hB : B.IsSkewSymmetrizer (fun _ ↦ 1) := isSkewSymmetrizer_one_of_skew hSkew
  let F_sub : Set (Matrix I I ℤ) :=
    Set.range fun u : List {x : I // x ≠ k} ↦ (ySeedAtWord B (u.map Subtype.val)).cMatrix
  have hF_sub_fin : F_sub.Finite := by
    let liftMat : Matrix {x : I // x ≠ k} {x : I // x ≠ k} ℤ → Matrix I I ℤ := fun M ↦
      Matrix.of fun i j ↦
        if hi : i = k then (if j = k then 1 else 0)
        else if hj : j = k then 0
        else M ⟨i, hi⟩ ⟨j, hj⟩
    have hsub : F_sub ⊆ liftMat '' Set.range (fun u : List {x : I // x ≠ k} ↦
        (ySeedAtWord Bsub u).cMatrix) := by
      rintro _ ⟨u, rfl⟩
      refine ⟨(ySeedAtWord Bsub u).cMatrix, ⟨u, rfl⟩, ?_⟩
      obtain ⟨_, hC, hCk0, hCk_row, _⟩ := ySeedAtWord_source_restrict hSkew hSrc u
      ext i j
      simp only [liftMat, Matrix.of_apply]
      by_cases hi : i = k
      · subst hi
        simp only [↓reduceDIte, hCk_row, Pi.single_apply, eq_comm]
      · by_cases hj : j = k
        · subst hj
          simp only [hi, ↓reduceDIte, hCk0 ⟨i, hi⟩]
        · simp only [hi, hj, ↓reduceDIte]
          exact (hC ⟨i, hi⟩ ⟨j, hj⟩).symm
    exact (hSubFin.image liftMat).subset hsub
  let F_perm : Set (Matrix I I ℤ) :=
    ⋃ σ : Equiv.Perm I, (fun C : Matrix I I ℤ ↦ Matrix.of fun i j ↦ C (σ i) j) '' F_sub
  have hF_perm_fin : F_perm.Finite := Set.finite_iUnion fun _ ↦ hF_sub_fin.image _
  refine hF_perm_fin.subset ?_
  rintro C ⟨w, rfl, hw_pos⟩
  obtain ⟨q₀, hq₀⟩ := clusterCone_nonempty hB.pos B w
  let S_sub_mat : Finset (Matrix {x : I // x ≠ k} {x : I // x ≠ k} ℤ) := hSubFin.toFinset
  let S_sub_c : Finset ({x : I // x ≠ k} → ℤ) :=
    S_sub_mat.biUnion fun M ↦ Finset.univ.image fun a ↦ M a
  have hSc_ne : ∀ c ∈ S_sub_c, (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ≠ 0 := by
    intro c hc h0
    obtain ⟨M, hM, hcM⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨u, rfl⟩ := hSubFin.mem_toFinset.mp hM
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hcM
    obtain ⟨Minv, hMinv⟩ := cMatrix_det_unit Bsub u
    have hrow0 : ∀ b, (ySeedAtWord Bsub u).cMatrix a b = 0 := fun b ↦
      Int.cast_injective (congr_fun h0 b)
    have h1 := congrFun (congrFun hMinv a) a
    simp [Matrix.mul_apply, hrow0] at h1
  let L_sub : List ({x : I // x ≠ k} → ℚ) :=
    S_sub_c.val.toList.map fun c j ↦ (c j : ℚ)
  have hL_sub : ∀ v ∈ L_sub, v ≠ 0 := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    exact hSc_ne c (Finset.mem_val.mp (Multiset.mem_toList.mp hc))
  obtain ⟨v_sub, _, hv_avoid⟩ := exists_pos_avoid_hyperplanes L_sub hL_sub
  let v : I → ℚ := fun i ↦ if hi : i = k then 0 else v_sub ⟨i, hi⟩
  let g : I → ℚ := fun i ↦
    weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B w).cMatrix i) q₀ /
      (2 * (|weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B w).cMatrix i) v| + 1))
  have hg_pos : ∀ i : I, 0 < g i := fun i ↦
    div_pos ((mem_clusterCone_iff.mp hq₀) i)
      (by linarith [abs_nonneg (weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B w).cMatrix i) v)])
  let δ : ℚ := Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ g
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hg_pos i
  have hbad_fin : ∀ c ∈ S_sub_c,
      {t : ℚ | (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ
        (fun j : {x : I // x ≠ k} ↦ q₀ j.1 + t * v_sub j) = 0}.Finite := by
    intro c hc
    have hvc : (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ v_sub ≠ 0 :=
      hv_avoid _ (List.mem_map.mpr ⟨c, Multiset.mem_toList.mpr (Finset.mem_val.mpr hc), rfl⟩)
    set b0 := (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ (fun j : {x : I // x ≠ k} ↦ q₀ j.1)
    set b1 := (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ v_sub
    have hsing : {t : ℚ | (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ
        (fun j : {x : I // x ≠ k} ↦ q₀ j.1 + t * v_sub j) = 0} = {-b0 / b1} := by
      ext t
      have hexp : (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ
          (fun j : {x : I // x ≠ k} ↦ q₀ j.1 + t * v_sub j) = b0 + t * b1 := by
        simp only [dotProduct, b0, b1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Set.mem_ofPred_eq, hexp, Set.mem_singleton_iff]
      constructor
      · intro h0; exact eq_div_of_mul_eq hvc (by linarith)
      · intro ht; rw [ht, div_mul_cancel₀ _ hvc]; ring
    rw [hsing]; exact Set.finite_singleton _
  have hunion_fin : (⋃ c ∈ S_sub_c, {t : ℚ | (fun j : {x : I // x ≠ k} ↦ (c j : ℚ)) ⬝ᵥ
      (fun j : {x : I // x ≠ k} ↦ q₀ j.1 + t * v_sub j) = 0}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet S_sub_c) hbad_fin
  have hinf : {t : ℚ | 0 < t ∧ t ≤ δ}.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ δ / ((n + 1 : ℕ) : ℚ)) ?_ ?_
    · intro a b h
      have h1 : ((a + 1 : ℕ) : ℚ) = ((b + 1 : ℕ) : ℚ) := by
        have h' := congrArg (fun x ↦ δ / x) h
        have ha : ((a + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hb : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [div_div_cancel₀ hδ_pos.ne', div_div_cancel₀ hδ_pos.ne'] at h'
        exact h'
      exact Nat.succ_injective (Nat.cast_injective h1)
    · intro n
      have hn1 : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact Set.mem_ofPred_eq.mpr ⟨div_pos hδ_pos (by positivity), div_le_self hδ_pos.le hn1⟩
  obtain ⟨t, ⟨ht_pos, ht_le⟩, ht_good⟩ := (hinf.sdiff hunion_fin).nonempty
  set q : I → ℚ := q₀ + t • v
  have hq_mem : q ∈ clusterCone (fun _ ↦ 1) B w := by
    rw [mem_clusterCone_iff]
    intro i
    rw [weightedDotQ_one_add_right, weightedDotQ_one_smul_right]
    have hle := ht_le.trans (Finset.inf'_le g (Finset.mem_univ i))
    set α := weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B w).cMatrix i) v
    have hden : 0 < 2 * (|α| + 1) := by linarith [abs_nonneg α]
    have hmul : t * (2 * (|α| + 1)) ≤
        weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord B w).cMatrix i) q₀ :=
      (le_div_iff₀ hden).mp hle
    have hns : -(t * α) ≤ t * |α| := by have := neg_le_abs α; nlinarith
    nlinarith [(mem_clusterCone_iff.mp hq₀) i]
  have hq_sub_avoid : ∀ (u : List {x : I // x ≠ k}) (a : {x : I // x ≠ k}),
      weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord Bsub u).cMatrix a) (fun j ↦ q j.1) ≠ 0 := by
    intro u a h0
    have hc_mem : (ySeedAtWord Bsub u).cMatrix a ∈ S_sub_c :=
      Finset.mem_biUnion.mpr ⟨(ySeedAtWord Bsub u).cMatrix,
        hSubFin.mem_toFinset.mpr ⟨u, rfl⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    apply ht_good
    refine Set.mem_iUnion₂.mpr ⟨(ySeedAtWord Bsub u).cMatrix a, hc_mem, ?_⟩
    have hq_eq : (fun j : {x : I // x ≠ k} ↦ q j.1) =
        (fun j : {x : I // x ≠ k} ↦ q₀ j.1 + t * v_sub j) := by
      ext j; simp [q, v, j.2]
    rw [weightedDotQ_one_eq_dotProduct, ratRow_eq_cast, hq_eq] at h0
    exact h0
  obtain ⟨u, hu⟩ := exists_clusterCone_of_finite_cMatrix hSubFin hq_sub_avoid
  have hq_mem_u : q ∈ clusterCone (fun _ ↦ 1) B (u.map Subtype.val) := by
    obtain ⟨_, hC, hCk0, hCk_row, _⟩ := ySeedAtWord_source_restrict hSkew hSrc u
    rw [mem_clusterCone_iff]
    intro i
    by_cases hi : i = k
    · subst hi
      have hdot : weightedDotQ (fun _ ↦ 1)
          (ratRow (ySeedAtWord B (u.map Subtype.val)).cMatrix i) q = q i := by
        rw [weightedDotQ_def]
        simp only [ratRow_apply, hCk_row, Pi.single_apply, Int.cast_one, one_mul]
        simp
      rw [hdot]
      exact hw_pos q hq_mem
    · have hdot : weightedDotQ (fun _ ↦ 1)
          (ratRow (ySeedAtWord B (u.map Subtype.val)).cMatrix i) q =
          weightedDotQ (fun _ ↦ 1) (ratRow (ySeedAtWord Bsub u).cMatrix ⟨i, hi⟩)
            (fun j ↦ q j.1) := by
        simp only [weightedDotQ_def, ratRow_apply, one_mul, Int.cast_one]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hCk0 ⟨i, hi⟩, Int.cast_zero,
          zero_mul, zero_add]
        refine Finset.sum_bij' (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun x _ ↦ x.1) ?_ ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩
        · intro x _; rfl
        · intro x _; rfl
        · intro x hx
          have hx' : x ≠ k := (Finset.mem_erase.mp hx).1
          rw [hC ⟨i, hi⟩ ⟨x, hx'⟩]
      rw [hdot]
      exact (mem_clusterCone_iff.mp hu) ⟨i, hi⟩
  obtain ⟨σ, hσ⟩ :=
    (clusterCone_eq_of_inter_nonempty hB w (u.map Subtype.val) ⟨q, hq_mem, hq_mem_u⟩).2
  refine Set.mem_iUnion.mpr ⟨σ, (ySeedAtWord B (u.map Subtype.val)).cMatrix, ⟨u, rfl⟩, ?_⟩
  ext i j
  exact (congr_fun (hσ i) j).symm

end SourceRestrict

end PaperLib.ClusterAlgebra
