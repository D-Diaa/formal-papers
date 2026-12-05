module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFAlgebra.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStability

import PaperLib.Analysis.OperatorAlgebraClassification.InductiveLimit
import Mathlib.Algebra.Order.Star.Pi
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# $K_0$-Continuity and Compact Stabilization of Concrete Bratteli AF $C^*$-Algebras

Establishes ordered $K_0$-continuity for `CStarAlgebra.BratteliAFAlgebra B` and
`CStarAlgebra.CompactStabilization (BratteliAFAlgebra B)`, together with the matrix-amplified
inductive limit structure needed for Elliott's unital and stable classification theorems.

## Main declarations

- **Unital $K_0$-continuity**: `orderedK0BratteliAFEquiv`,
  `orderedK0BratteliAFEquiv_map_bratteliEmbed`, `orderedK0BratteliAFEquiv_k0Unit`,
  `dimensionGroupIsoOfStarAlgEquiv`, `dimensionGroupIsoOfStarAlgEquiv_orderUnit`.
- **Stabilized $K_0$**: `NonUnitalK0.positiveCone`,
  `NonUnitalK0.mem_positiveCone_iff_exists_ofProj`,
  `NonUnitalK0.map_cornerToCompact_mem_positiveCone_iff`,
  `NonUnitalK0.compactStabilizationOrderIso`, `stabilizedK0BratteliAFEquiv`,
  `dimensionGroupIsoOfStabilizedEquiv`.
- **Stabilized inductive system**: `cstarMatrixMapHom`, `multiMatrixAmplifyEquiv`,
  `stabilizedStageEmbed`, `stabilizedStageConnect`, `dense_iUnion_range_stabilizedStageEmbed`,
  `isInductiveLimitCocone_compactStabilization_bratteliAFAlgebra`,
  `stabilizedK0BratteliAFEquiv_map_stabilizedStageEmbed`,
  `orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect`, `stabilizedStageLift`,
  `existsUnique_stabilizedStageLift`.
- **Concrete `[Nontrivial]` witnesses**: `orderedK0BratteliAFEquiv_stationaryAllOnes_witness`,
  `orderedK0BratteliAFEquiv_decoupledDyadic_witness`.
-/

public section
noncomputable section

open Filter
open Order (WithCone)
open StarProjection (OrderedK0 k0Unit k0OfProj)
open CStarMatrix (MultiMatrixCStar orderedK0MultiMatrixIsoPi)
open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Unital $K_0$-Continuity for `BratteliAFAlgebra B` -/

section UnitalK0Continuity

private lemma exists_k0OfProj_eq_of_entry_approx {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (hφ : Function.Injective φ) {n : ℕ}
    (p : Matrix (Fin n) (Fin n) B) (hp : IsStarProjection p) (b : Fin n → Fin n → A)
    (hb : ∀ i j, ‖φ (b i j) - p i j‖ < 1 / (100 * ((n : ℝ) * (n : ℝ) + 1))) :
    ∃ (q : Matrix (Fin n) (Fin n) A) (hq : IsStarProjection q),
      OrderedK0.map φ (k0OfProj q hq) = k0OfProj p hp := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B; let _ := CStarAlgebra.spectralOrderedRing B
  let P : CStarMatrix (Fin n) (Fin n) B := CStarMatrix.ofMatrix p
  have hP : IsStarProjection P := hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := B))
  let X₀ : CStarMatrix (Fin n) (Fin n) A := CStarMatrix.ofMatrix (Matrix.of b)
  let X : CStarMatrix (Fin n) (Fin n) A := ((1 / 2 : ℝ) : ℂ) • (X₀ + star X₀)
  have hX_sa : IsSelfAdjoint X := by
    dsimp only [IsSelfAdjoint, X]
    rw [star_smul, star_add, star_star, add_comm, Complex.star_def, Complex.conj_ofReal]
  let Φ := matrixMapStarAlgHom n φ
  have hΦ_inj : Function.Injective Φ := fun _ _ hM ↦ CStarMatrix.ext fun i j ↦
    hφ (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hM) i) j)
  have hΦX₀ : ‖Φ X₀ - P‖ < 1 / 100 :=
    (cstarMatrix_norm_le_sum _).trans_lt <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hb i j).le).trans_lt (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        rw [div_eq_mul_inv, ← mul_assoc, mul_one, mul_inv_lt_iff₀ (by positivity)]; linarith)
  have hΦX : ‖Φ X - P‖ < 1 / 100 := by
    have heq : Φ X - P = ((1 / 2 : ℝ) : ℂ) • ((Φ X₀ - P) + star (Φ X₀ - P)) := by
      have h12 : ((1 / 2 : ℝ) : ℂ) • (P + P) = P := by
        rw [← two_smul ℂ P, smul_smul]; norm_num
      dsimp only [X]
      rw [map_smul, map_add, map_star, star_sub, hP.isSelfAdjoint.star_eq,
        show Φ X₀ - P + (star (Φ X₀) - P) = (Φ X₀ + star (Φ X₀)) - (P + P) by abel,
        smul_sub, h12]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖(Φ X₀ - P) + star (Φ X₀ - P)‖ ≤ 2 * ‖Φ X₀ - P‖ :=
      (norm_add_le _ _).trans (by rw [norm_star]; linarith)
    linarith
  have hP_norm : ‖P‖ ≤ 1 := by
    have : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← CStarRing.norm_star_mul_self, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    nlinarith [norm_nonneg P]
  have hΦX_norm : ‖Φ X‖ ≤ 101 / 100 := by
    have := norm_add_le P (Φ X - P); rw [add_sub_cancel] at this; linarith
  have hΦX_sq : ‖(Φ X) ^ 2 - Φ X‖ < 4 / 100 := by
    rw [show (Φ X) ^ 2 - Φ X = (Φ X - P) * Φ X + P * (Φ X - P) - (Φ X - P) by
      rw [sq, sub_mul, mul_sub, hP.isIdempotentElem.eq]; abel]
    have := norm_sub_le ((Φ X - P) * Φ X + P * (Φ X - P)) (Φ X - P)
    have := norm_add_le ((Φ X - P) * Φ X) (P * (Φ X - P))
    have := norm_mul_le (Φ X - P) (Φ X); have := norm_mul_le P (Φ X - P)
    nlinarith [norm_nonneg (Φ X - P), norm_nonneg (Φ X), norm_nonneg P]
  have hX_sq : ‖X ^ 2 - X‖ < 1 / 4 := by
    have hn : ‖Φ (X ^ 2 - X)‖ = ‖X ^ 2 - X‖ :=
      NonUnitalStarAlgHom.norm_map Φ.toNonUnitalStarAlgHom hΦ_inj (X ^ 2 - X)
    rw [map_sub, map_pow] at hn; linarith
  let Q := nearProjection X
  let q := (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := A)).symm Q
  have hq : IsStarProjection q :=
    (isStarProjection_nearProjection X).map
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := A)).symm
  have hdist : ‖Φ Q - P‖ < 1 := by
    have h1 : ‖Φ Q - Φ X‖ ≤ 2 * ‖(Φ X) ^ 2 - Φ X‖ := by
      rw [show Φ Q = nearProjection (Φ X) from map_nearProjection Φ hX_sa hX_sq]
      exact norm_nearProjection_sub_le (hX_sa.map Φ) (by linarith)
    have := norm_add_le (Φ Q - Φ X) (Φ X - P); rw [sub_add_sub_cancel] at this; linarith
  refine ⟨q, hq, ?_⟩
  rw [OrderedK0.map_k0OfProj]
  exact k0OfProj_eq_of_norm_sub_lt_one _ hp
    (by rwa [show CStarMatrix.ofMatrix (q.map φ) = Φ Q from CStarMatrix.ext fun _ _ ↦ rfl])

section LiveReduction
variable (B : Order.BratteliDiagram)

private def liveSet (k : ℕ) : Finset (Fin (B.rank k)) := by
  classical exact Finset.univ.filter fun j ↦ bratteliEmbed B k (Pi.single j 1) ≠ 0

private abbrev LiveStage (k : ℕ) : Type :=
  ∀ j : liveSet B k, CStarMatrix (Fin (B.stageDim k j.1)) (Fin (B.stageDim k j.1)) ℂ

private def liveProj (k : ℕ) : BratteliStage B k →⋆ₐ[ℂ] LiveStage B k where
  toFun x j := x j.1; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl

private def liveIncl (k : ℕ) : LiveStage B k →⋆ₙₐ[ℂ] BratteliStage B k where
  toFun y j := if h : j ∈ liveSet B k then y ⟨j, h⟩ else 0
  map_smul' _ _ := funext fun j ↦ by by_cases h : j ∈ liveSet B k <;> simp [h]
  map_zero' := funext fun j ↦ by by_cases h : j ∈ liveSet B k <;> simp [h]
  map_add' _ _ := funext fun j ↦ by by_cases h : j ∈ liveSet B k <;> simp [h]
  map_mul' _ _ := funext fun j ↦ by by_cases h : j ∈ liveSet B k <;> simp [h]
  map_star' _ := funext fun j ↦ by by_cases h : j ∈ liveSet B k <;> simp [h]

private lemma map_liveIncl_liveProj_of_kill {A : Type*} [Ring A] (k : ℕ)
    (f : BratteliStage B k →+* A) (hf : ∀ j ∉ liveSet B k, f (Pi.single j 1) = 0)
    (x : BratteliStage B k) : f (liveIncl B k (liveProj B k x)) = f x := by
  suffices h : f (x - liveIncl B k (liveProj B k x)) = 0 by
    rw [map_sub, sub_eq_zero] at h; exact h.symm
  have hsub : x - liveIncl B k (liveProj B k x) =
      ∑ j : Fin (B.rank k), if j ∈ liveSet B k then 0 else x * Pi.single j 1 := by
    funext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.sub_apply]; by_cases hi : i ∈ liveSet B k
      · simp only [hi, ↓reduceIte, Pi.zero_apply, liveIncl, NonUnitalStarAlgHom.coe_mk, ↓reduceDIte]
        exact sub_self _
      · simp only [hi, ↓reduceIte, Pi.mul_apply, Pi.single_eq_same, mul_one, liveIncl,
          NonUnitalStarAlgHom.coe_mk, ↓reduceDIte, sub_zero]
    · intro j _ hji; by_cases hj : j ∈ liveSet B k <;> simp [hj, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsub, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by by_cases hj : j ∈ liveSet B k <;> simp [hj, map_mul, hf]

private lemma bratteliEmbed_liveIncl_liveProj (k : ℕ) (x : BratteliStage B k) :
    bratteliEmbed B k (liveIncl B k (liveProj B k x)) = bratteliEmbed B k x :=
  map_liveIncl_liveProj_of_kill B k (bratteliEmbed B k).toRingHom
    (fun j hj ↦ by classical simpa [liveSet] using hj) x

private def liveEmbed (k : ℕ) : LiveStage B k →⋆ₐ[ℂ] BratteliAFAlgebra B where
  toFun y := bratteliEmbed B k (liveIncl B k y)
  map_one' := (bratteliEmbed_liveIncl_liveProj B k 1).trans (map_one _)
  map_mul' _ _ := by simp only [map_mul]
  map_zero' := by simp only [map_zero]
  map_add' _ _ := by simp only [map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
    exact congrArg (c • ·) ((bratteliEmbed_liveIncl_liveProj B k 1).trans (map_one _))
  map_star' _ := by simp only [map_star]

private lemma liveEmbed_injective (k : ℕ) : Function.Injective (liveEmbed B k) := by
  refine (injective_iff_map_eq_zero (liveEmbed B k)).mpr fun y hy ↦ funext fun j ↦
    CStarMatrix.ext fun a b ↦ ?_
  have hsum : ∑ c : Fin (B.stageDim k j.1),
      (Pi.single j.1 (CStarMatrix.stdBasis c a) : BratteliStage B k) * liveIncl B k y *
        (Pi.single j.1 (CStarMatrix.stdBasis b c) : BratteliStage B k) =
      (y j a b) • (Pi.single j.1 1 : BratteliStage B k) := by
    funext i; rw [Finset.sum_apply]; by_cases hij : i = j.1
    · subst hij
      have hterm (c : Fin (B.stageDim k j.1)) :
          (((Pi.single j.1 (CStarMatrix.stdBasis c a) : BratteliStage B k) * liveIncl B k y *
            (Pi.single j.1 (CStarMatrix.stdBasis b c) : BratteliStage B k)) j.1) =
          (y j a b) • CStarMatrix.stdBasis c c := by
        simp only [Pi.mul_apply, Pi.single_eq_same, liveIncl, NonUnitalStarAlgHom.coe_mk, j.2,
          ↓reduceDIte]
        refine CStarMatrix.ext fun r s ↦ ?_
        simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply, CStarMatrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp),
          Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]
        by_cases hrc : c = r <;> by_cases hsc : c = s <;> simp [hrc, hsc]
      simp_rw [hterm, ← Finset.smul_sum, CStarMatrix.one_eq_sum_stdBasis]; simp
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hij, smul_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.mul_apply, Pi.single_eq_of_ne hij]
  have hmap := congrArg (bratteliEmbed B k) hsum
  simp only [map_sum, map_mul, map_smul, show bratteliEmbed B k (liveIncl B k y) = 0 from hy,
    mul_zero, zero_mul, Finset.sum_const_zero] at hmap
  exact (smul_eq_zero.mp hmap.symm).resolve_right (by classical simpa [liveSet] using j.2)

private def liveConnect {m n : ℕ} (hmn : m ≤ n) : LiveStage B m →⋆ₐ[ℂ] LiveStage B n where
  toFun y := liveProj B n (bratteliConnect B hmn (liveIncl B m y))
  map_one' := liveEmbed_injective B n <| by
    change bratteliEmbed B n (liveIncl B n (liveProj B n (bratteliConnect B hmn (liveIncl B m 1))))
      = liveEmbed B n 1
    rw [bratteliEmbed_liveIncl_liveProj, bratteliEmbed_bratteliConnect,
      show (1 : LiveStage B m) = liveProj B m 1 from rfl, bratteliEmbed_liveIncl_liveProj,
      map_one, map_one]
  map_mul' _ _ := by simp only [map_mul]
  map_zero' := by simp only [map_zero]
  map_add' _ _ := by simp only [map_add]
  commutes' c := liveEmbed_injective B n <| by
    change bratteliEmbed B n (liveIncl B n (liveProj B n (bratteliConnect B hmn _))) = _
    rw [bratteliEmbed_liveIncl_liveProj, bratteliEmbed_bratteliConnect,
      show liveIncl B m (algebraMap ℂ (LiveStage B m) c) = c • liveIncl B m (liveProj B m 1) by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]; rfl,
      map_smul, bratteliEmbed_liveIncl_liveProj, map_one, Algebra.algebraMap_eq_smul_one,
      map_smul, map_one]
  map_star' _ := by simp only [map_star]

private lemma liveEmbed_liveConnect {m n : ℕ} (hmn : m ≤ n) (y : LiveStage B m) :
    liveEmbed B n (liveConnect B hmn y) = liveEmbed B m y := by
  change bratteliEmbed B n (liveIncl B n (liveProj B n (bratteliConnect B hmn (liveIncl B m y))))
    = _
  rw [bratteliEmbed_liveIncl_liveProj, bratteliEmbed_bratteliConnect]; rfl

private lemma liveConnect_liveProj {m n : ℕ} (hmn : m ≤ n) (x : BratteliStage B m) :
    liveConnect B hmn (liveProj B m x) = liveProj B n (bratteliConnect B hmn x) :=
  liveEmbed_injective B n <| by
    rw [liveEmbed_liveConnect]
    exact (bratteliEmbed_liveIncl_liveProj B m x).trans
      ((bratteliEmbed_bratteliConnect B hmn x).symm.trans
        (bratteliEmbed_liveIncl_liveProj B n _).symm)

private lemma dense_iUnion_range_liveEmbed : Dense (⋃ k : ℕ, Set.range (liveEmbed B k)) :=
  (dense_iUnion_range_bratteliEmbed B).mono fun _ hz ↦ by
    rcases Set.mem_iUnion.mp hz with ⟨k, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k, liveProj B k x, bratteliEmbed_liveIncl_liveProj B k x⟩

private lemma exists_stage_kill_dead (k : ℕ) :
    ∃ (M : ℕ) (hkM : k ≤ M), ∀ x : BratteliStage B k,
      bratteliConnect B hkM (liveIncl B k (liveProj B k x)) = bratteliConnect B hkM x := by
  have hkill : ∀ j ∉ liveSet B k,
      ∃ (m : ℕ) (hkm : k ≤ m), bratteliConnect B hkm (Pi.single j 1) = 0 := fun j hj ↦ by
    have hinf : ⨅ m : {m : ℕ // k ≤ m}, ‖bratteliConnect B m.2 (Pi.single j 1)‖ = 0 := by
      rw [← norm_bratteliEmbed, (by classical simpa [liveSet] using hj :
        bratteliEmbed B k (Pi.single j 1) = 0), norm_zero]
    have : Nonempty {m : ℕ // k ≤ m} := ⟨⟨k, le_rfl⟩⟩
    obtain ⟨⟨m, hkm⟩, hlt⟩ := exists_lt_of_ciInf_lt (by rw [hinf]; exact zero_lt_one)
    refine ⟨m, hkm, norm_eq_zero.mp ?_⟩
    have hp := (⟨funext fun i ↦ match eq_or_ne i j with
          | .inl rfl => by simp | .inr h => by simp [h],
        funext fun i ↦ match eq_or_ne i j with
          | .inl rfl => by simp | .inr h => by simp [h]⟩ :
        IsStarProjection (Pi.single j 1 : BratteliStage B k)).map (bratteliConnect B hkm)
    have : ‖bratteliConnect B hkm (Pi.single j 1)‖ * ‖bratteliConnect B hkm (Pi.single j 1)‖ =
        ‖bratteliConnect B hkm (Pi.single j 1)‖ := by
      rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    nlinarith [norm_nonneg (bratteliConnect B hkm (Pi.single j 1))]
  classical
  let mOf : Fin (B.rank k) → ℕ := fun j ↦ if hj : j ∉ liveSet B k then (hkill j hj).choose else k
  refine ⟨max k (Finset.univ.sup mOf), le_max_left _ _,
    map_liveIncl_liveProj_of_kill B k (bratteliConnect B (le_max_left _ _)).toRingHom fun j hj ↦ ?_⟩
  have hmle : (hkill j hj).choose ≤ max k (Finset.univ.sup mOf) := by
    have h1 := (Finset.le_sup (f := mOf) (Finset.mem_univ j)).trans (le_max_right k _)
    dsimp only [mOf] at h1; simp only [hj, not_false_eq_true, ↓reduceDIte] at h1; exact h1
  change bratteliConnect B (le_max_left _ _) (Pi.single j 1) = 0
  rw [← bratteliConnect_apply_bratteliConnect B (hkill j hj).choose_spec.choose hmle,
    (hkill j hj).choose_spec.choose_spec, map_zero]

private lemma exists_liveStage_approx {ι : Type*} [Finite ι]
    (a : ι → BratteliAFAlgebra B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (b : ι → LiveStage B k), ∀ i, ‖liveEmbed B k (b i) - a i‖ < ε := by
  have hex : ∀ i : ι, ∃ k : ℕ, ∃ y : LiveStage B k, ‖liveEmbed B k y - a i‖ < ε := fun i ↦ by
    obtain ⟨_, hball, hz⟩ := Metric.dense_iff.mp (dense_iUnion_range_liveEmbed B) (a i) ε hε
    rcases Set.mem_iUnion.mp hz with ⟨k, y, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball; exact ⟨k, y, hball⟩
  choose ks ys hys using hex; obtain ⟨K, hK⟩ := (Set.finite_range ks).bddAbove
  exact ⟨K, fun i ↦ liveConnect B (hK ⟨i, rfl⟩) (ys i),
    fun i ↦ by rw [liveEmbed_liveConnect]; exact hys i⟩

end LiveReduction

section UnitalGeneral
variable (B : Order.BratteliDiagram)

private lemma orderedK0_map_bratteliEmbed_connect {m n : ℕ} (hmn : m ≤ n)
    (g : OrderedK0 (BratteliStage B m)) :
    OrderedK0.map (bratteliEmbed B n) (OrderedK0.map (bratteliConnect B hmn) g) =
      OrderedK0.map (bratteliEmbed B m) g :=
  DFunLike.congr_fun (orderedK0_map_comp_eq (bratteliEmbed B n) (bratteliConnect B hmn)
    (bratteliEmbed B m) (bratteliEmbed_bratteliConnect B hmn)) g

private lemma orderedK0_map_bratteliConnect_trans {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k)
    (g : OrderedK0 (BratteliStage B m)) :
    OrderedK0.map (bratteliConnect B hnk) (OrderedK0.map (bratteliConnect B hmn) g) =
      OrderedK0.map (bratteliConnect B (hmn.trans hnk)) g :=
  DFunLike.congr_fun (orderedK0_map_comp_eq (bratteliConnect B hnk) (bratteliConnect B hmn)
    (bratteliConnect B (hmn.trans hnk)) (bratteliConnect_apply_bratteliConnect B hmn hnk)) g

/-- Every positive $K_0$-class in `BratteliAFAlgebra B` lifts to a finite stage. -/
theorem exists_mem_positiveCone_bratteliEmbed {g : OrderedK0 (BratteliAFAlgebra B)}
    (hg : g ∈ StarProjection.positiveCone (BratteliAFAlgebra B)) :
    ∃ (k : ℕ) (g₀ : OrderedK0 (BratteliStage B k)),
      g₀ ∈ StarProjection.positiveCone (BratteliStage B k) ∧
        OrderedK0.map (bratteliEmbed B k) g₀ = g := by
  obtain ⟨n, p, hp, rfl⟩ := StarProjection.mem_positiveCone_iff_exists_proj.mp hg
  obtain ⟨k, b, hb⟩ := exists_liveStage_approx B (fun ij : Fin n × Fin n ↦ p ij.1 ij.2)
    (show (0 : ℝ) < 1 / (100 * ((n : ℝ) * (n : ℝ) + 1)) by positivity)
  obtain ⟨q, hq, hq_eq⟩ := exists_k0OfProj_eq_of_entry_approx (liveEmbed B k)
    (liveEmbed_injective B k) p hp (fun i j ↦ b (i, j)) (fun i j ↦ hb (i, j))
  refine ⟨k, k0OfProj (q.map (liveIncl B k))
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hq),
    StarProjection.k0OfProj_mem_positiveCone _ _, ?_⟩
  rw [OrderedK0.map_k0OfProj] at hq_eq ⊢; exact hq_eq

/-- Surjectivity of $K_0$-continuity for `BratteliAFAlgebra B`. -/
theorem exists_mem_orderedK0_bratteliEmbed (g : OrderedK0 (BratteliAFAlgebra B)) :
    ∃ (k : ℕ) (g₀ : OrderedK0 (BratteliStage B k)), OrderedK0.map (bratteliEmbed B k) g₀ = g := by
  obtain ⟨a, ha, b, hb, rfl⟩ := StarProjection.exists_eq_sub_mem_positiveCone g
  obtain ⟨k₁, a₁, -, ha₁⟩ := exists_mem_positiveCone_bratteliEmbed B ha
  obtain ⟨k₂, b₂, -, hb₂⟩ := exists_mem_positiveCone_bratteliEmbed B hb
  exact ⟨max k₁ k₂, OrderedK0.map (bratteliConnect B (le_max_left k₁ k₂)) a₁ -
      OrderedK0.map (bratteliConnect B (le_max_right k₁ k₂)) b₂, by
    rw [map_sub, orderedK0_map_bratteliEmbed_connect, orderedK0_map_bratteliEmbed_connect,
      ha₁, hb₂]⟩

/-- Eventual injectivity of $K_0$-continuity for `BratteliAFAlgebra B`. -/
theorem exists_eq_orderedK0_bratteliConnect {k : ℕ} {g₁ g₂ : OrderedK0 (BratteliStage B k)}
    (h : OrderedK0.map (bratteliEmbed B k) g₁ = OrderedK0.map (bratteliEmbed B k) g₂) :
    ∃ (m : ℕ) (hkm : k ≤ m),
      OrderedK0.map (bratteliConnect B hkm) g₁ = OrderedK0.map (bratteliConnect B hkm) g₂ := by
  let x₁ := (NK0.unitalEquiv (LiveStage B k)).symm (OrderedK0.map (liveProj B k) g₁)
  let x₂ := (NK0.unitalEquiv (LiveStage B k)).symm (OrderedK0.map (liveProj B k) g₂)
  have hnk : NK0.map (liveEmbed B k).toNonUnitalStarAlgHom x₁ =
      NK0.map (liveEmbed B k).toNonUnitalStarAlgHom x₂ := (NK0.unitalEquiv _).injective <| by
    rw [NK0.unitalEquiv_map, NK0.unitalEquiv_map]; simp only [x₁, x₂, AddEquiv.apply_symm_apply]
    have hc := orderedK0_map_comp_eq (liveEmbed B k) (liveProj B k) (bratteliEmbed B k)
      (bratteliEmbed_liveIncl_liveProj B k)
    rw [show OrderedK0.map (liveEmbed B k) _ = _ from DFunLike.congr_fun hc g₁,
      show OrderedK0.map (liveEmbed B k) _ = _ from DFunLike.congr_fun hc g₂, h]
  obtain ⟨n, hkn, hn⟩ := exists_eq_nk0_of_dense_union
    (fun j ↦ (liveEmbed B j).toNonUnitalStarAlgHom) (liveEmbed_injective B)
    (fun h' ↦ (liveConnect B h').toNonUnitalStarAlgHom)
    (fun h' ↦ NonUnitalStarAlgHom.ext fun y ↦ liveEmbed_liveConnect B h' y)
    (dense_iUnion_range_liveEmbed B) hnk
  have hlive : OrderedK0.map (liveProj B n) (OrderedK0.map (bratteliConnect B hkn) g₁) =
      OrderedK0.map (liveProj B n) (OrderedK0.map (bratteliConnect B hkn) g₂) := by
    have hval := congrArg (NK0.unitalEquiv (LiveStage B n)) hn
    rw [NK0.unitalEquiv_map, NK0.unitalEquiv_map] at hval
    simp only [x₁, x₂, AddEquiv.apply_symm_apply] at hval
    have heq := (orderedK0_map_comp_eq (liveConnect B hkn) (liveProj B k)
      ((liveProj B n).comp (bratteliConnect B hkn)) (liveConnect_liveProj B hkn)).trans
      (orderedK0_map_comp_eq (liveProj B n) (bratteliConnect B hkn)
        ((liveProj B n).comp (bratteliConnect B hkn)) (fun _ ↦ rfl)).symm
    have h1 := DFunLike.congr_fun heq g₁; have h2 := DFunLike.congr_fun heq g₂
    simp only [AddMonoidHom.comp_apply] at h1 h2; rwa [h1, h2] at hval
  obtain ⟨M, hnM, hkill⟩ := exists_stage_kill_dead B n
  have hstep (g : OrderedK0 (BratteliStage B k)) :
      OrderedK0.map (bratteliConnect B (hkn.trans hnM)) g =
        OrderedK0.map ((bratteliConnect B hnM).toNonUnitalStarAlgHom.comp (liveIncl B n))
          (OrderedK0.map (liveProj B n) (OrderedK0.map (bratteliConnect B hkn) g)) := by
    rw [← orderedK0_map_bratteliConnect_trans B hkn hnM g]
    exact (DFunLike.congr_fun (orderedK0_map_comp_eq
      ((bratteliConnect B hnM).toNonUnitalStarAlgHom.comp (liveIncl B n)) (liveProj B n)
      (bratteliConnect B hnM) hkill) _).symm
  exact ⟨M, hkn.trans hnM, by rw [hstep g₁, hstep g₂, hlive]⟩

/-- The positive cone `StarProjection.positiveCone (BratteliAFAlgebra B)` is pointed. -/
theorem isPointed_positiveCone_bratteliAFAlgebra :
    (StarProjection.positiveCone (BratteliAFAlgebra B)).IsPointed := by
  intro g hg hng
  obtain ⟨k₁, a₁, ha₁, rfl⟩ := exists_mem_positiveCone_bratteliEmbed B hg
  obtain ⟨k₂, b₂, hb₂, hnb⟩ := exists_mem_positiveCone_bratteliEmbed B hng
  let a := OrderedK0.map (bratteliConnect B (le_max_left k₁ k₂)) a₁
  let b := OrderedK0.map (bratteliConnect B (le_max_right k₁ k₂)) b₂
  obtain ⟨m, hkm, hm⟩ := exists_eq_orderedK0_bratteliConnect B (show
    OrderedK0.map (bratteliEmbed B (max k₁ k₂)) (a + b) = OrderedK0.map (bratteliEmbed B _) 0 by
    rw [map_add, map_zero, orderedK0_map_bratteliEmbed_connect, orderedK0_map_bratteliEmbed_connect,
      hnb, add_neg_cancel])
  rw [map_add, map_zero] at hm
  have hz : OrderedK0.map (bratteliConnect B hkm) a = 0 :=
    (CStarMatrix.instFactIsPointedPositiveConeMultiMatrix (B.stageDim m)).out _
      (OrderedK0.map_mem_positiveCone _ (OrderedK0.map_mem_positiveCone _ ha₁))
      (by rw [← eq_neg_of_add_eq_zero_right hm]
          exact OrderedK0.map_mem_positiveCone _ (OrderedK0.map_mem_positiveCone _ hb₂))
  rw [← orderedK0_map_bratteliEmbed_connect B ((le_max_left k₁ k₂).trans hkm) a₁,
    ← orderedK0_map_bratteliConnect_trans B (le_max_left k₁ k₂) hkm a₁]
  change OrderedK0.map (bratteliEmbed B m) (OrderedK0.map (bratteliConnect B hkm) a) = 0
  rw [hz, map_zero]

/-- Pointedness `Fact` instance for `StarProjection.positiveCone (BratteliAFAlgebra B)`. -/
instance instFactIsPointedPositiveConeBratteliAFAlgebra :
    Fact (StarProjection.positiveCone (BratteliAFAlgebra B)).IsPointed :=
  ⟨isPointed_positiveCone_bratteliAFAlgebra B⟩

end UnitalGeneral

section UnitalIso
variable {B : Order.BratteliDiagram} (hB : B.IsUnital)
include hB

/-- Every stage matrix size of a unital Bratteli diagram is nonzero (`NeZero`). -/
lemma neZero_stageDim (n : ℕ) (i : Fin (B.rank n)) : NeZero (B.stageDim n i) :=
  ⟨by have := B.one_le_stageDim hB n i; omega⟩

private lemma orderedK0MultiMatrixIsoPi_map_bratteliConnect {m n : ℕ} (hmn : m ≤ n)
    [∀ i, NeZero (B.stageDim m i)] [∀ j, NeZero (B.stageDim n j)]
    (g : OrderedK0 (BratteliStage B m)) :
    orderedK0MultiMatrixIsoPi (B.stageDim n)
        (WithCone.toCone _ (OrderedK0.map (bratteliConnect B hmn) g)) =
      Order.simplicialTransMap B.rank B.intMult m n hmn
        (orderedK0MultiMatrixIsoPi (B.stageDim m) (WithCone.toCone _ g)) := by
  suffices ∀ (k : ℕ) (hmk : m ≤ k) [∀ j, NeZero (B.stageDim k j)],
      orderedK0MultiMatrixIsoPi (B.stageDim k)
          (WithCone.toCone _ (OrderedK0.map (bratteliConnect B hmk) g)) =
        Order.simplicialTransMap B.rank B.intMult m k hmk
          (orderedK0MultiMatrixIsoPi (B.stageDim m) (WithCone.toCone _ g)) from this n hmn
  intro k hmk; induction k, hmk using Nat.le_induction with
  | base =>
    intro _; rw [bratteliConnect_refl, orderedK0_map_eq_id (StarAlgHom.id ℂ _) fun _ ↦ rfl,
      AddMonoidHom.id_apply, Order.simplicialTransMap_apply, Order.simplicialTransMatrix_self,
      Matrix.one_mulVec]
  | succ k hle ih =>
    intro _; have _ : ∀ j, NeZero (B.stageDim k j) := neZero_stageDim hB k
    rw [show OrderedK0.map (bratteliConnect B (Nat.le_succ_of_le hle)) g =
        OrderedK0.map (bratteliStep B k) (OrderedK0.map (bratteliConnect B hle) g) by
        rw [← bratteliConnect_succ, orderedK0_map_bratteliConnect_trans]]
    exact (CStarMatrix.orderedK0MultiMatrixIsoPi_map_bratteliMultiMatrixHom
      (c := B.stageDim k) (b := B.stageDim (k + 1)) (B.mult k) (fun _ ↦ rfl) _).trans (by
        rw [ih, Order.simplicialTransMap_apply, Order.simplicialTransMap_apply,
          Order.simplicialTransMatrix_succ_of_le B.rank B.intMult hle, ← Matrix.mulVec_mulVec]
        rfl)

private def limitGroupToOrderedK0 : B.LimitGroup →+ OrderedK0 (BratteliAFAlgebra B) :=
  (DirectLimit.Module.lift ℤ ℕ (fun k ↦ Fin (B.rank k) → ℤ)
    (Order.simplicialTransMap B.rank B.intMult)
    (fun k ↦ have _ := neZero_stageDim hB k
      ((OrderedK0.map (bratteliEmbed B k)).comp ((WithCone.ofCone _).toAddMonoidHom.comp
        (orderedK0MultiMatrixIsoPi (B.stageDim k)).symm.toAddEquiv.toAddMonoidHom)).toIntLinearMap)
    (fun i j hij x ↦ by
      have _ := neZero_stageDim hB i; have _ := neZero_stageDim hB j
      set g := WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi (B.stageDim i)).symm x)
      have hmap := orderedK0MultiMatrixIsoPi_map_bratteliConnect hB hij g
      rw [show orderedK0MultiMatrixIsoPi (B.stageDim i) (WithCone.toCone _ g) = x
        by simp [g]] at hmap
      change OrderedK0.map (bratteliEmbed B j)
          (WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi (B.stageDim j)).symm _)) = _
      rw [← hmap, OrderAddMonoidIso.symm_apply_apply, WithCone.ofCone_toCone,
        orderedK0_map_bratteliEmbed_connect]; rfl)).toAddMonoidHom

private lemma limitGroupToOrderedK0_simplicialOf (k : ℕ) [∀ i, NeZero (B.stageDim k i)]
    (x : Fin (B.rank k) → ℤ) :
    limitGroupToOrderedK0 hB (Order.simplicialOf B.rank B.intMult k x) =
      OrderedK0.map (bratteliEmbed B k)
        (WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi (B.stageDim k)).symm x)) := by
  simp only [limitGroupToOrderedK0, Order.simplicialOf_def, LinearMap.toAddMonoidHom_coe,
    DirectLimit.Module.lift_of]; rfl

private lemma limitGroupToOrderedK0_bijective : Function.Bijective (limitGroupToOrderedK0 hB) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨k, x, rfl⟩ := Order.exists_simplicialOf B.rank B.intMult z
    have _ := neZero_stageDim hB k; rw [limitGroupToOrderedK0_simplicialOf] at hz
    obtain ⟨m, hkm, hm⟩ := exists_eq_orderedK0_bratteliConnect B (hz.trans (map_zero _).symm)
    have _ := neZero_stageDim hB m; rw [map_zero] at hm
    have htr := orderedK0MultiMatrixIsoPi_map_bratteliConnect hB hkm
      (WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi (B.stageDim k)).symm x))
    rw [hm, map_zero, map_zero, WithCone.toCone_ofCone, OrderAddMonoidIso.apply_symm_apply] at htr
    rw [← Order.simplicialOf_transMap B.rank B.intMult hkm x, ← htr, map_zero]
  · obtain ⟨k, g₀, rfl⟩ := exists_mem_orderedK0_bratteliEmbed B g; have _ := neZero_stageDim hB k
    exact ⟨Order.simplicialOf B.rank B.intMult k
      (orderedK0MultiMatrixIsoPi (B.stageDim k) (WithCone.toCone _ g₀)), by
      rw [limitGroupToOrderedK0_simplicialOf, OrderAddMonoidIso.symm_apply_apply,
        WithCone.ofCone_toCone]⟩

private lemma limitGroupToOrderedK0_mem_positiveCone_iff (z : B.LimitGroup) :
    limitGroupToOrderedK0 hB z ∈ StarProjection.positiveCone (BratteliAFAlgebra B) ↔
      z ∈ B.limitCone := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨k, g₀, hg₀, hmap⟩ := exists_mem_positiveCone_bratteliEmbed B hz
    have _ := neZero_stageDim hB k
    let x := orderedK0MultiMatrixIsoPi (B.stageDim k) (WithCone.toCone _ g₀)
    have hx_nn : x ∈ Order.stdSimplicialCone (B.rank k) := fun i ↦ by
      have hle := (OrderIsoClass.map_le_map_iff (orderedK0MultiMatrixIsoPi (B.stageDim k))).mpr
        (WithCone.nonneg_iff_mem.mpr hg₀)
      rw [map_zero] at hle; exact hle i
    exact Order.mem_simplicialLimitCone_iff.mpr ⟨k, x, hx_nn,
      ((limitGroupToOrderedK0_bijective hB).1 (by
        rw [limitGroupToOrderedK0_simplicialOf, OrderAddMonoidIso.symm_apply_apply,
          WithCone.ofCone_toCone, hmap])).symm⟩
  · obtain ⟨k, x, hx, rfl⟩ := Order.mem_simplicialLimitCone_iff.mp hz
    have _ := neZero_stageDim hB k; rw [limitGroupToOrderedK0_simplicialOf]
    refine OrderedK0.map_mem_positiveCone _ (WithCone.nonneg_iff_mem.mp ?_)
    have hle := (OrderIsoClass.map_le_map_iff (orderedK0MultiMatrixIsoPi (B.stageDim k)).symm).mpr
      (show (0 : Fin (B.rank k) → ℤ) ≤ x from hx)
    rwa [map_zero] at hle

/-- **Unital $K_0$-continuity for `BratteliAFAlgebra B`**: canonical order-preserving additive
group isomorphism `(K_0(BratteliAFAlgebra B), K_0(BratteliAFAlgebra B)_+) ≃+o B.DimensionGroup`. -/
def orderedK0BratteliAFEquiv :
    WithCone (StarProjection.positiveCone (BratteliAFAlgebra B)) ≃+o B.DimensionGroup :=
  (WithCone.orderAddMonoidIsoMk
    (AddEquiv.ofBijective (limitGroupToOrderedK0 hB) (limitGroupToOrderedK0_bijective hB))
    (limitGroupToOrderedK0_mem_positiveCone_iff hB)).symm

/-- Inverse stage evaluation of `orderedK0BratteliAFEquiv hB` on `B.stageOrderHom n v`. -/
@[simp] theorem orderedK0BratteliAFEquiv_symm_stageOrderHom (n : ℕ) [∀ i, NeZero (B.stageDim n i)]
    (v : Fin (B.rank n) → ℤ) :
    (orderedK0BratteliAFEquiv hB).symm (B.stageOrderHom n v) =
      WithCone.toCone _ (OrderedK0.map (bratteliEmbed B n)
        (WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi (B.stageDim n)).symm v))) := by
  change WithCone.toCone _ (limitGroupToOrderedK0 hB (Order.simplicialOf B.rank B.intMult n v)) = _
  rw [limitGroupToOrderedK0_simplicialOf]

/-- Stage compatibility of `orderedK0BratteliAFEquiv hB` with `bratteliEmbed B n`. -/
@[simp] theorem orderedK0BratteliAFEquiv_map_bratteliEmbed (n : ℕ) [∀ i, NeZero (B.stageDim n i)]
    (g : OrderedK0 (BratteliStage B n)) :
    orderedK0BratteliAFEquiv hB (WithCone.toCone _ (OrderedK0.map (bratteliEmbed B n) g)) =
      B.stageOrderHom n (orderedK0MultiMatrixIsoPi (B.stageDim n) (WithCone.toCone _ g)) :=
  (orderedK0BratteliAFEquiv hB).symm.injective <| by
    change (orderedK0BratteliAFEquiv hB).symm (orderedK0BratteliAFEquiv hB _) =
      (orderedK0BratteliAFEquiv hB).symm _
    rw [OrderAddMonoidIso.symm_apply_apply, orderedK0BratteliAFEquiv_symm_stageOrderHom,
      OrderAddMonoidIso.symm_apply_apply, WithCone.ofCone_toCone]

/-- Unit preservation of `orderedK0BratteliAFEquiv hB`: `[1]_0` maps to `B.orderUnit`. -/
@[simp] theorem orderedK0BratteliAFEquiv_k0Unit :
    orderedK0BratteliAFEquiv hB (WithCone.toCone _ (k0Unit (BratteliAFAlgebra B))) =
      B.orderUnit := by
  have _ := neZero_stageDim hB 0
  rw [← OrderedK0.map_k0Unit (bratteliEmbed B 0), orderedK0BratteliAFEquiv_map_bratteliEmbed hB 0,
    CStarMatrix.orderedK0MultiMatrixIsoPi_k0Unit (B.stageDim 0)]; rfl

end UnitalIso

private lemma congrStarAlgEquiv_k0Unit {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    [Module ℂ A] [Module ℂ B] (e : A ≃⋆ₐ[ℂ] B) :
    OrderedK0.congrStarAlgEquiv e (k0Unit A) = k0Unit B := by
  rw [OrderedK0.congrStarAlgEquiv_apply, OrderedK0.map_k0Unit]

/-- Unital $*$-isomorphisms induce pointed ordered group isomorphisms on `DimensionGroup`. -/
@[expose] def dimensionGroupIsoOfStarAlgEquiv {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂) :
    B₁.DimensionGroup ≃+o B₂.DimensionGroup :=
  (orderedK0BratteliAFEquiv hB₁).symm.trans <|
    (WithCone.orderAddMonoidIsoMk (OrderedK0.congrStarAlgEquiv e)
      (fun _ ↦ OrderedK0.congrStarAlgEquiv_mem_positiveCone_iff e)).trans
    (orderedK0BratteliAFEquiv hB₂)

/-- Definitional unfolding of `dimensionGroupIsoOfStarAlgEquiv`. -/
lemma dimensionGroupIsoOfStarAlgEquiv_def {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂) :
    dimensionGroupIsoOfStarAlgEquiv hB₁ hB₂ e =
      (orderedK0BratteliAFEquiv hB₁).symm.trans
        ((WithCone.orderAddMonoidIsoMk (OrderedK0.congrStarAlgEquiv e)
          (fun _ ↦ OrderedK0.congrStarAlgEquiv_mem_positiveCone_iff e)).trans
          (orderedK0BratteliAFEquiv hB₂)) := rfl

/-- Evaluation of `dimensionGroupIsoOfStarAlgEquiv`. -/
@[simp] theorem dimensionGroupIsoOfStarAlgEquiv_apply {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂)
    (g : OrderedK0 (BratteliAFAlgebra B₁)) :
    dimensionGroupIsoOfStarAlgEquiv hB₁ hB₂ e
        (orderedK0BratteliAFEquiv hB₁ (WithCone.toCone _ g)) =
      orderedK0BratteliAFEquiv hB₂ (WithCone.toCone _ (OrderedK0.congrStarAlgEquiv e g)) := by
  dsimp only [dimensionGroupIsoOfStarAlgEquiv, OrderAddMonoidIso.trans_apply]
  rw [OrderAddMonoidIso.symm_apply_apply, WithCone.orderAddMonoidIsoMk_toCone]

/-- `dimensionGroupIsoOfStarAlgEquiv` preserves the distinguished order unit. -/
@[simp] theorem dimensionGroupIsoOfStarAlgEquiv_orderUnit {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : BratteliAFAlgebra B₁ ≃⋆ₐ[ℂ] BratteliAFAlgebra B₂) :
    dimensionGroupIsoOfStarAlgEquiv hB₁ hB₂ e B₁.orderUnit = B₂.orderUnit := by
  rw [← orderedK0BratteliAFEquiv_k0Unit hB₁, dimensionGroupIsoOfStarAlgEquiv_apply,
    congrStarAlgEquiv_k0Unit e, orderedK0BratteliAFEquiv_k0Unit hB₂]

end UnitalK0Continuity

/-! ### Section 2: Stabilized / Non-Unital $K_0$ Order Isomorphism -/

section StabilizedK0Continuity
namespace NonUnitalK0

/-- Canonical positive cone on `NonUnitalK0 A`, pulled back from `Unitization ℂ A`. -/
@[expose] def positiveCone (A : Type*) [NonUnitalCStarAlgebra A] : AddSubmonoid (NonUnitalK0 A) :=
  (StarProjection.positiveCone (Unitization ℂ A)).comap (incl A)

/-- Definitional unfolding of `NonUnitalK0.positiveCone`. -/
lemma positiveCone_def (A : Type*) [NonUnitalCStarAlgebra A] :
    positiveCone A = (StarProjection.positiveCone (Unitization ℂ A)).comap (incl A) := rfl

/-- Membership in `NonUnitalK0.positiveCone A` is membership of `x.val` in the unitization cone. -/
@[simp] lemma mem_positiveCone_iff {A : Type*} [NonUnitalCStarAlgebra A] (x : NonUnitalK0 A) :
    x ∈ positiveCone A ↔ x.val ∈ StarProjection.positiveCone (Unitization ℂ A) := Iff.rfl

/-- Every matrix projection class `NonUnitalK0.ofProj p hp` lies in `NonUnitalK0.positiveCone A`. -/
lemma ofProj_mem_positiveCone {A : Type*} [NonUnitalCStarAlgebra A] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) : ofProj p hp ∈ positiveCone A :=
  StarProjection.k0OfProj_mem_positiveCone _ _

private lemma matrix_complex_eq_zero_of_k0OfProj_eq_zero {n : ℕ}
    (q : Matrix (Fin n) (Fin n) ℂ) (hq : IsStarProjection q) (h0 : k0OfProj q hq = 0) : q = 0 := by
  have htr : q.trace = 0 := by
    let P := StarProjection.MatrixProjection.mk q hq
    have hnat : (StarProjection.projectionMonoidComplexEquivNat
        (StarProjection.ProjectionMonoid.mk P) : ℤ) = 0 := by
      simpa [StarProjection.k0OfProj_def, P] using
        congrArg (fun y ↦ StarProjection.orderedK0ComplexIsoInt (WithCone.toCone _ y)) h0
    have hc := StarProjection.natCast_projectionMonoidComplexEquivNat
      (StarProjection.ProjectionMonoid.mk P)
    rw [show StarProjection.projectionMonoidComplexEquivNat (StarProjection.ProjectionMonoid.mk P)
        = 0 by exact_mod_cast hnat, Nat.cast_zero,
      StarProjection.ProjectionMonoid.traceHom_mk] at hc
    exact hc.symm
  have hqsa : qᴴ = q := by rw [← Matrix.star_eq_conjTranspose, hq.isSelfAdjoint.star_eq]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖q i j‖ ^ 2 = 0 := by
    rw [← show (qᴴ * q).trace.re = 0 by rw [hqsa, hq.isIdempotentElem.eq, htr, Complex.zero_re],
      Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap : q j i = star (q i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hqsa j) i).symm
    change ‖q i j‖ ^ 2 = (star (q j i) * q j i).re
    rw [hswap, star_star, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    Finset.sum_nonneg fun s _ ↦ sq_nonneg ‖q r s‖).mp hsum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg ‖q i s‖).mp hi j (Finset.mem_univ j)))

/-- `NonUnitalK0.positiveCone A` consists precisely of matrix projection classes `ofProj p hp`. -/
theorem mem_positiveCone_iff_exists_ofProj {A : Type*} [NonUnitalCStarAlgebra A]
    (x : NonUnitalK0 A) :
    x ∈ positiveCone A ↔
      ∃ (n : ℕ) (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p), ofProj p hp = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, p, hp, hx⟩ ↦ hx ▸ ofProj_mem_positiveCone p hp⟩
  obtain ⟨n, q, hq, hqeq⟩ := StarProjection.mem_positiveCone_iff_exists_proj.mp hx
  have hfst0 : q.map (unitizationFst A) = 0 := matrix_complex_eq_zero_of_k0OfProj_eq_zero _
    (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hq)
    (by rw [← OrderedK0.map_k0OfProj (φ := unitizationFst A) q hq, hqeq, incl_apply, x.val_mem])
  let p : Matrix (Fin n) (Fin n) A := q.map (·.snd)
  have hp_map : p.map (Unitization.inrNonUnitalStarAlgHom ℂ A) = q := Matrix.ext fun i j ↦ by
    have hfst : (q i j).fst = 0 := by
      simpa [Matrix.map_apply, unitizationFst_apply] using congrFun (congrFun hfst0 i) j
    have := (Unitization.inl_fst_add_inr_snd_eq (q i j)).symm
    rw [hfst, Unitization.inl_zero, zero_add] at this; exact this.symm
  have hp : IsStarProjection p := ⟨Matrix.ext fun i j ↦ Unitization.inr_injective (R := ℂ) (by
      have h1 := congrFun (congrFun hq.isIdempotentElem.eq i) j; rw [← hp_map] at h1
      change (Unitization.inrNonUnitalStarAlgHom ℂ A) ((p * p) i j) = _
      rw [Matrix.mul_apply, map_sum]; simp only [map_mul]; simpa [Matrix.mul_apply] using h1),
    Matrix.ext fun i j ↦ Unitization.inr_injective (R := ℂ) (by
      have h1 := congrFun (congrFun hq.isSelfAdjoint.star_eq i) j; rw [← hp_map] at h1
      rw [Matrix.star_apply, Unitization.inr_star]; simpa [Matrix.star_apply] using h1)⟩
  refine ⟨n, p, hp, NonUnitalK0.ext ?_⟩
  change k0OfProj (p.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) _ = x.val
  simpa only [hp_map, incl_apply] using hqeq

/-- Every non-unital $*$-homomorphism preserves `NonUnitalK0.positiveCone`. -/
lemma map_mem_positiveCone {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) {x : NonUnitalK0 A} (hx : x ∈ positiveCone A) : map φ x ∈ positiveCone B :=
  OrderedK0.map_mem_positiveCone (Unitization.starMap φ) hx

/-- Non-unital $*$-isomorphisms preserve and reflect `NonUnitalK0.positiveCone`. -/
lemma congr_mem_positiveCone_iff {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (x : NonUnitalK0 A) : congr e x ∈ positiveCone B ↔ x ∈ positiveCone A :=
  ⟨fun h ↦ by
    have h' : (congr e).symm (congr e x) ∈ positiveCone A :=
      map_mem_positiveCone (starAlgEquivToNonUnital e.symm) h
    rwa [AddEquiv.symm_apply_apply] at h', map_mem_positiveCone (starAlgEquivToNonUnital e)⟩

/-- For unital `D`, `NonUnitalK0.unitalEquiv D` identifies the positive cones. -/
lemma unitalEquiv_mem_positiveCone_iff {D : Type*} [CStarAlgebra D] (x : OrderedK0 D) :
    unitalEquiv D x ∈ positiveCone D ↔ x ∈ StarProjection.positiveCone D := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ OrderedK0.map_mem_positiveCone _ hx⟩
  have h1 : OrderedK0.map (unitizationSndEquivHom D)
      (OrderedK0.map (Unitization.inrNonUnitalStarAlgHom ℂ D) x) ∈ StarProjection.positiveCone D :=
    OrderedK0.map_mem_positiveCone (unitizationSndEquivHom D) hx
  have h2 := DFunLike.congr_fun (orderedK0_map_comp_eq_id (unitizationSndEquivHom D)
    (Unitization.inrNonUnitalStarAlgHom ℂ D) (fun a ↦ by simp)) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h2; rwa [h2] at h1

/-- For unital `D`, `CompactStabilization.cornerToCompact D` preserves and reflects `positiveCone`.
-/
theorem map_cornerToCompact_mem_positiveCone_iff {D : Type*} [CStarAlgebra D] (x : NonUnitalK0 D) :
    map (CompactStabilization.cornerToCompact D) x ∈ positiveCone (CompactStabilization D) ↔
      x ∈ positiveCone D := by
  refine ⟨fun hx ↦ ?_, map_mem_positiveCone _⟩
  let _ := CStarAlgebra.spectralOrder D; let _ := CStarAlgebra.spectralOrderedRing D
  obtain ⟨m, p, hp, hpeq⟩ := (mem_positiveCone_iff_exists_ofProj _).mp hx
  let δ : ℝ := 1 / (100 * ((m : ℝ) * (m : ℝ) + 1))
  have hex : ∀ ij : Fin m × Fin m, ∃ X : FinMat D,
      ‖CompactStabilization.ofFinMat D X - p ij.1 ij.2‖ < δ := fun ij ↦ by
    obtain ⟨_, hball, ⟨X, rfl⟩⟩ := Metric.dense_iff.mp
      (CompactStabilization.denseRange_ofFinMat D) (p ij.1 ij.2) δ (by positivity)
    rw [Metric.mem_ball, dist_eq_norm] at hball; exact ⟨X, hball⟩
  choose Xs hXs using hex
  let N : ℕ := max 1 (Finset.univ.sup fun ij : Fin m × Fin m ↦ (Xs ij).bound)
  have _ : NeZero N := ⟨by omega⟩
  let φN := Unitization.starMap (CompactStabilization.cornerMat D N)
  obtain ⟨q, hq, hq_eq⟩ := exists_k0OfProj_eq_of_entry_approx φN
    (Unitization.starMap_injective (CompactStabilization.cornerMat_injective D N))
    (p.map (Unitization.inrNonUnitalStarAlgHom ℂ (CompactStabilization D)))
    (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp)
    (fun i j ↦ ((Xs (i, j)).toMatrix N : Unitization ℂ (CStarMatrix (Fin N) (Fin N) D)))
    (fun i j ↦ by
      rw [Matrix.map_apply]
      change ‖Unitization.starMap (CompactStabilization.cornerMat D N)
        ((Xs (i, j)).toMatrix N : Unitization ℂ _) - (p i j : Unitization ℂ _)‖ < δ
      rw [Unitization.starMap_inr, ← Unitization.inr_sub, Unitization.norm_inr,
        show CompactStabilization.cornerMat D N ((Xs (i, j)).toMatrix N) =
          CompactStabilization.ofFinMat D (Xs (i, j)) from
          congrArg (CompactStabilization.ofFinMat D) (FinMat.ofMatrix_toMatrix
            ((Finset.le_sup (f := fun ij : Fin m × Fin m ↦ (Xs ij).bound)
              (Finset.mem_univ (i, j))).trans (le_max_right _ _)))]
      exact hXs (i, j))
  let z : NonUnitalK0 (CStarMatrix (Fin N) (Fin N) D) :=
    ⟨k0OfProj q hq, by
      have hc := DFunLike.congr_fun (orderedK0_map_comp_eq (unitizationFst (CompactStabilization D))
        φN (unitizationFst _) (fun y ↦ DFunLike.congr_fun (unitizationFst_comp_starMap _ _) y))
        (k0OfProj q hq)
      simp only [AddMonoidHom.comp_apply] at hc
      rw [AddMonoidHom.mem_ker, ← hc, hq_eq]; exact (ofProj p hp).val_mem⟩
  have hcm_inj : Function.Injective (map (CompactStabilization.cornerMat D N)) := by
    have hcb : Function.Bijective
        ((map (CompactStabilization.cornerMat D N)).comp (map (cornerInclusion D N))) := by
      rw [← map_comp, CompactStabilization.cornerMat_comp_cornerInclusion]
      exact map_cornerToCompact_bijective D
    exact ((Function.Bijective.of_comp_iff _ (map_cornerInclusion_bijective_nonunital D N)).mp
      (by simpa [AddMonoidHom.coe_comp] using hcb)).1
  have hz_x : map (cornerInclusion D N) x = z := (hcm_inj <| by
    rw [← AddMonoidHom.comp_apply, ← map_comp, CompactStabilization.cornerMat_comp_cornerInclusion]
    exact (show map (CompactStabilization.cornerMat D N) z = ofProj p hp from
      NonUnitalK0.ext hq_eq).trans hpeq).symm
  obtain ⟨_, P, hP, hPeq⟩ := StarProjection.mem_positiveCone_iff_exists_proj.mp <|
    (unitalEquiv_mem_positiveCone_iff _).mp (by
      rw [AddEquiv.apply_symm_apply]
      exact (mem_positiveCone_iff z).mpr (StarProjection.k0OfProj_mem_positiveCone q hq))
  have hx_eq : (unitalEquiv D).symm x = flattenOrderedK0 D N ((unitalEquiv _).symm z) := by
    have hnat : OrderedK0.map (cornerInclusion D N) ((unitalEquiv D).symm x) =
        (unitalEquiv _).symm z := (unitalEquiv _).injective <| by
      rw [← unitalEquiv_natural, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hz_x]
    rw [← hnat]; exact (DFunLike.congr_fun (flattenOrderedK0_comp_cornerInclusion D N) _).symm
  rw [← AddEquiv.apply_symm_apply (unitalEquiv D) x, unitalEquiv_mem_positiveCone_iff, hx_eq,
    ← hPeq, flattenOrderedK0_k0OfProj]
  exact StarProjection.k0OfProj_mem_positiveCone _ _

/-- Pointedness of `NonUnitalK0.positiveCone (CompactStabilization D)`. -/
theorem isPointed_positiveCone_compactStabilization {D : Type*} [CStarAlgebra D]
    (hD : (StarProjection.positiveCone D).IsPointed) :
    (positiveCone (CompactStabilization D)).IsPointed := by
  intro g hg hng; obtain ⟨x, rfl⟩ := (map_cornerToCompact_bijective D).2 g
  have hx0 : x = 0 := (unitalEquiv D).symm.injective <| by
    rw [map_zero]
    refine hD _ ((unitalEquiv_mem_positiveCone_iff _).mp ?_)
      ((unitalEquiv_mem_positiveCone_iff _).mp ?_)
    · rw [AddEquiv.apply_symm_apply]; exact (map_cornerToCompact_mem_positiveCone_iff x).mp hg
    · rw [map_neg, AddEquiv.apply_symm_apply]
      exact (map_cornerToCompact_mem_positiveCone_iff (-x)).mp (by rwa [map_neg])
  rw [hx0, map_zero]

section OrderIso
variable (D : Type*) [CStarAlgebra D] [hD : Fact (StarProjection.positiveCone D).IsPointed]

/-- Pointedness `Fact` instance for `NonUnitalK0.positiveCone (CompactStabilization D)`. -/
instance instFactIsPointedPositiveConeCompactStabilization :
    Fact (positiveCone (CompactStabilization D)).IsPointed :=
  ⟨isPointed_positiveCone_compactStabilization hD.out⟩

/-- **Ordered compact stability for $K_0$**: `(K_0(K ⊗ D), +) ≃+o (K_0(D), +)`. -/
@[expose] def compactStabilizationOrderIso :
    WithCone (positiveCone (CompactStabilization D)) ≃+o WithCone (StarProjection.positiveCone D) :=
  (WithCone.orderAddMonoidIsoMk
    ((unitalEquiv D).trans (AddEquiv.ofBijective (map (CompactStabilization.cornerToCompact D))
      (map_cornerToCompact_bijective D)))
    (fun x ↦ (map_cornerToCompact_mem_positiveCone_iff (unitalEquiv D x)).trans
      (unitalEquiv_mem_positiveCone_iff x))).symm

/-- Inverse evaluation of `compactStabilizationOrderIso D`. -/
@[simp] theorem compactStabilizationOrderIso_symm_toCone (x : OrderedK0 D) :
    (compactStabilizationOrderIso D).symm (WithCone.toCone _ x) =
      WithCone.toCone _ (map (CompactStabilization.cornerToCompact D) (unitalEquiv D x)) := rfl

/-- Evaluation of `compactStabilizationOrderIso D` on the image of `cornerToCompact D`. -/
@[simp] theorem compactStabilizationOrderIso_map_cornerToCompact (x : OrderedK0 D) :
    compactStabilizationOrderIso D
        (WithCone.toCone _ (map (CompactStabilization.cornerToCompact D) (unitalEquiv D x))) =
      WithCone.toCone _ x :=
  (compactStabilizationOrderIso D).symm.injective <| by
    change (compactStabilizationOrderIso D).symm (compactStabilizationOrderIso D _) =
      (compactStabilizationOrderIso D).symm _
    rw [OrderAddMonoidIso.symm_apply_apply, compactStabilizationOrderIso_symm_toCone]

end OrderIso
end NonUnitalK0

/-- **Stabilized $K_0$-continuity**: `(K_0(K ⊗ BratteliAFAlgebra B), +) ≃+o B.DimensionGroup`. -/
@[expose] def stabilizedK0BratteliAFEquiv {B : Order.BratteliDiagram} (hB : B.IsUnital) :
    WithCone (NonUnitalK0.positiveCone (CompactStabilization (BratteliAFAlgebra B))) ≃+o
      B.DimensionGroup :=
  (NonUnitalK0.compactStabilizationOrderIso (BratteliAFAlgebra B)).trans
    (orderedK0BratteliAFEquiv hB)

/-- `stabilizedK0BratteliAFEquiv` agrees with `orderedK0BratteliAFEquiv` along `cornerToCompact`. -/
@[simp] theorem stabilizedK0BratteliAFEquiv_map_cornerToCompact {B : Order.BratteliDiagram}
    (hB : B.IsUnital) (x : OrderedK0 (BratteliAFAlgebra B)) :
    stabilizedK0BratteliAFEquiv hB (WithCone.toCone _ (NonUnitalK0.map
        (CompactStabilization.cornerToCompact _)
        (NonUnitalK0.unitalEquiv (BratteliAFAlgebra B) x))) =
      orderedK0BratteliAFEquiv hB (WithCone.toCone _ x) := by
  dsimp only [stabilizedK0BratteliAFEquiv, OrderAddMonoidIso.trans_apply]
  rw [NonUnitalK0.compactStabilizationOrderIso_map_cornerToCompact]

/-- **Stable functoriality**: any non-unital $*$-isomorphism between compact stabilizations
induces an unpointed ordered group isomorphism `B₁.DimensionGroup ≃+o B₂.DimensionGroup`. -/
@[expose] def dimensionGroupIsoOfStabilizedEquiv {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂)) : B₁.DimensionGroup ≃+o B₂.DimensionGroup :=
  (stabilizedK0BratteliAFEquiv hB₁).symm.trans <|
    (WithCone.orderAddMonoidIsoMk (NonUnitalK0.congr e)
      (NonUnitalK0.congr_mem_positiveCone_iff e)).trans
    (stabilizedK0BratteliAFEquiv hB₂)

/-- Definitional unfolding of `dimensionGroupIsoOfStabilizedEquiv`. -/
lemma dimensionGroupIsoOfStabilizedEquiv_def {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂)) :
    dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e =
      (stabilizedK0BratteliAFEquiv hB₁).symm.trans
        ((WithCone.orderAddMonoidIsoMk (NonUnitalK0.congr e)
          (NonUnitalK0.congr_mem_positiveCone_iff e)).trans
          (stabilizedK0BratteliAFEquiv hB₂)) := rfl

/-- Evaluation of `dimensionGroupIsoOfStabilizedEquiv`. -/
@[simp] theorem dimensionGroupIsoOfStabilizedEquiv_apply {B₁ B₂ : Order.BratteliDiagram}
    (hB₁ : B₁.IsUnital) (hB₂ : B₂.IsUnital)
    (e : CompactStabilization (BratteliAFAlgebra B₁) ≃⋆ₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B₂))
    (g : NonUnitalK0 (CompactStabilization (BratteliAFAlgebra B₁))) :
    dimensionGroupIsoOfStabilizedEquiv hB₁ hB₂ e
        (stabilizedK0BratteliAFEquiv hB₁ (WithCone.toCone _ g)) =
      stabilizedK0BratteliAFEquiv hB₂ (WithCone.toCone _ (NonUnitalK0.congr e g)) := by
  dsimp only [dimensionGroupIsoOfStabilizedEquiv, OrderAddMonoidIso.trans_apply]
  rw [OrderAddMonoidIso.symm_apply_apply, WithCone.orderAddMonoidIsoMk_toCone]

end StabilizedK0Continuity

/-! ### Section 3: Matrix-Amplified Inductive System for `CompactStabilization` -/

section StabilizedInductiveSystem

/-- Entrywise matrix amplification `M_k(A) →⋆ₙₐ[ℂ] M_k(B)` of a non-unital $*$-homomorphism. -/
@[expose] def cstarMatrixMapHom {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (k : ℕ) (φ : A →⋆ₙₐ[ℂ] B) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) B where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ φ (M i j)
  map_smul' _ _ := by ext i j; simp
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  map_mul' _ _ := by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply, map_star]

/-- Entrywise evaluation of `cstarMatrixMapHom`. -/
@[simp] lemma cstarMatrixMapHom_apply {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (k : ℕ) (φ : A →⋆ₙₐ[ℂ] B)
    (M : CStarMatrix (Fin k) (Fin k) A) (i j : Fin k) :
    cstarMatrixMapHom k φ M i j = φ (M i j) := rfl

/-- `cstarMatrixMapHom` preserves composition. -/
lemma cstarMatrixMapHom_comp {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (k : ℕ) (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    cstarMatrixMapHom k (ψ.comp φ) = (cstarMatrixMapHom k ψ).comp (cstarMatrixMapHom k φ) :=
  NonUnitalStarAlgHom.ext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl

/-- `cstarMatrixMapHom` commutes with `padZeroHom`. -/
lemma cstarMatrixMapHom_comp_padZeroHom {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {m n : ℕ} (h : m ≤ n) (φ : A →⋆ₙₐ[ℂ] B) :
    (cstarMatrixMapHom n φ).comp (padZeroHom h A) = (padZeroHom h B).comp (cstarMatrixMapHom m φ) :=
  NonUnitalStarAlgHom.ext fun _ ↦ CStarMatrix.ext fun i j ↦ by
    simp only [NonUnitalStarAlgHom.comp_apply, cstarMatrixMapHom_apply, padZeroHom_apply]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj]

private lemma cstarMatrixMapHom_cornerInclusion {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (k : ℕ) [NeZero k] (φ : A →⋆ₙₐ[ℂ] B) (a : A) :
    cstarMatrixMapHom k φ (cornerInclusion A k a) = cornerInclusion B k (φ a) :=
  CStarMatrix.ext fun _ _ ↦ by
    simp only [cstarMatrixMapHom_apply, cornerInclusion_apply]; split_ifs <;> simp

private lemma padZeroHom_cornerInclusion {A : Type*} [NonUnitalCStarAlgebra A]
    {k l : ℕ} (hkl : k ≤ l) [NeZero k] [NeZero l] (a : A) :
    padZeroHom hkl A (cornerInclusion A k a) = cornerInclusion A l a :=
  CStarMatrix.ext fun r s ↦ by
    simp only [padZeroHom_apply, cornerInclusion_apply]
    by_cases h0 : r = 0 ∧ s = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [Nat.pos_of_ne_zero (NeZero.ne k)]
    · simp only [h0, ↓reduceIte]; split_ifs with hr hs h1
      · exact absurd ⟨Fin.ext (by simpa using congrArg Fin.val h1.1),
          Fin.ext (by simpa using congrArg Fin.val h1.2)⟩ h0
      · rfl
      · rfl
      · rfl

/-- Canonical $*$-isomorphism `M_k(MultiMatrixCStar d) ≃⋆ₐ[ℂ] MultiMatrixCStar (k * d ·)`. -/
@[expose] def multiMatrixAmplifyEquiv {r : ℕ} (k : ℕ) (d : Fin r → ℕ) :
    CStarMatrix (Fin k) (Fin k) (MultiMatrixCStar d) ≃⋆ₐ[ℂ]
      MultiMatrixCStar (fun i ↦ k * d i) where
  toFun M i := CStarMatrix.ofMatrix <| Matrix.of fun a b ↦
    M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 i
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
  invFun N := CStarMatrix.ofMatrix <| Matrix.of fun r₁ r₂ i ↦
    CStarMatrix.ofMatrix <| Matrix.of fun p q ↦
      N i (finProdFinEquiv (r₁, p)) (finProdFinEquiv (r₂, q))
  left_inv _ := CStarMatrix.ext fun _ _ ↦ funext fun _ ↦ CStarMatrix.ext fun _ _ ↦ by
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  right_inv _ := funext fun _ ↦ CStarMatrix.ext fun _ _ ↦ by
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_mul' M₁ M₂ := funext fun i ↦ CStarMatrix.ext fun a b ↦ by
    rw [Pi.mul_apply, CStarMatrix.mul_apply]
    change (∑ c : Fin k, M₁ (finProdFinEquiv.symm a).1 c * M₂ c (finProdFinEquiv.symm b).1) i
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 = _
    rw [Finset.sum_apply, CStarMatrix.sum_apply]; symm
    refine (Equiv.sum_comp finProdFinEquiv _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Pi.mul_apply, CStarMatrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  map_add' _ _ := funext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl
  map_star' _ := funext fun _ ↦ CStarMatrix.ext fun _ _ ↦ rfl

/-- Entrywise evaluation of `multiMatrixAmplifyEquiv`. -/
@[simp] lemma multiMatrixAmplifyEquiv_apply {r : ℕ} (k : ℕ) (d : Fin r → ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (MultiMatrixCStar d)) (i : Fin r) (a b : Fin (k * d i)) :
    multiMatrixAmplifyEquiv k d M i a b =
      M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 i
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

/-- Entrywise evaluation of `(multiMatrixAmplifyEquiv k d).symm`. -/
@[simp] lemma multiMatrixAmplifyEquiv_symm_apply {r : ℕ} (k : ℕ) (d : Fin r → ℕ)
    (N : MultiMatrixCStar (fun i ↦ k * d i)) (r₁ r₂ : Fin k) (i : Fin r) (p q : Fin (d i)) :
    (multiMatrixAmplifyEquiv k d).symm N r₁ r₂ i p q =
      N i (finProdFinEquiv (r₁, p)) (finProdFinEquiv (r₂, q)) := rfl

section StageSystem
variable (B : Order.BratteliDiagram)

/-- Canonical embedding `MultiMatrixCStar (fun i ↦ k * B.stageDim n i) →⋆ₙₐ[ℂ] K ⊗ AF(B)`. -/
@[expose] def stabilizedStageEmbed (n k : ℕ) :
    MultiMatrixCStar (fun i ↦ k * B.stageDim n i) →⋆ₙₐ[ℂ]
      CompactStabilization (BratteliAFAlgebra B) :=
  ((CompactStabilization.cornerMat (BratteliAFAlgebra B) k).comp
    (cstarMatrixMapHom k (bratteliEmbed B n).toNonUnitalStarAlgHom)).comp
    (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv k (B.stageDim n)).symm)

/-- Definitional unfolding of `stabilizedStageEmbed`. -/
lemma stabilizedStageEmbed_def (n k : ℕ) :
    stabilizedStageEmbed B n k =
      ((CompactStabilization.cornerMat (BratteliAFAlgebra B) k).comp
        (cstarMatrixMapHom k (bratteliEmbed B n).toNonUnitalStarAlgHom)).comp
        (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv k (B.stageDim n)).symm) := rfl

/-- Pointwise evaluation of `stabilizedStageEmbed`. -/
lemma stabilizedStageEmbed_apply (n k : ℕ)
    (x : MultiMatrixCStar (fun i ↦ k * B.stageDim n i)) :
    stabilizedStageEmbed B n k x =
      CompactStabilization.cornerMat (BratteliAFAlgebra B) k
        (cstarMatrixMapHom k (bratteliEmbed B n).toNonUnitalStarAlgHom
          ((multiMatrixAmplifyEquiv k (B.stageDim n)).symm x)) := rfl

/-- Connecting non-unital $*$-homomorphism between matrix-amplified stages `(m, k)` and `(n, l)`. -/
@[expose] def stabilizedStageConnect {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l) :
    MultiMatrixCStar (fun i ↦ k * B.stageDim m i) →⋆ₙₐ[ℂ]
      MultiMatrixCStar (fun i ↦ l * B.stageDim n i) :=
  ((starAlgEquivToNonUnital (multiMatrixAmplifyEquiv l (B.stageDim n))).comp
    ((padZeroHom hkl (BratteliStage B n)).comp
      (cstarMatrixMapHom k (bratteliConnect B hmn).toNonUnitalStarAlgHom))).comp
    (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv k (B.stageDim m)).symm)

/-- Definitional unfolding of `stabilizedStageConnect`. -/
lemma stabilizedStageConnect_def {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l) :
    stabilizedStageConnect B hmn hkl =
      ((starAlgEquivToNonUnital (multiMatrixAmplifyEquiv l (B.stageDim n))).comp
        ((padZeroHom hkl (BratteliStage B n)).comp
          (cstarMatrixMapHom k (bratteliConnect B hmn).toNonUnitalStarAlgHom))).comp
        (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv k (B.stageDim m)).symm) := rfl

/-- Pointwise evaluation of `stabilizedStageConnect`. -/
lemma stabilizedStageConnect_apply {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l)
    (x : MultiMatrixCStar (fun i ↦ k * B.stageDim m i)) :
    stabilizedStageConnect B hmn hkl x =
      multiMatrixAmplifyEquiv l (B.stageDim n)
        (padZeroHom hkl (BratteliStage B n)
          (cstarMatrixMapHom k (bratteliConnect B hmn).toNonUnitalStarAlgHom
            ((multiMatrixAmplifyEquiv k (B.stageDim m)).symm x))) := rfl

/-- Self-connecting stabilized stage homomorphism is the identity. -/
@[simp] lemma stabilizedStageConnect_refl (n k : ℕ) :
    stabilizedStageConnect B (le_refl n) (le_refl k) =
      NonUnitalStarAlgHom.id ℂ (MultiMatrixCStar (fun i ↦ k * B.stageDim n i)) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    dsimp only [stabilizedStageConnect, NonUnitalStarAlgHom.comp_apply,
      starAlgEquivToNonUnital_apply]
    rw [show padZeroHom (le_refl k) (BratteliStage B n)
        (cstarMatrixMapHom k (bratteliConnect B (le_refl n)).toNonUnitalStarAlgHom
          ((multiMatrixAmplifyEquiv k (B.stageDim n)).symm x)) =
        (multiMatrixAmplifyEquiv k (B.stageDim n)).symm x from
      CStarMatrix.ext fun _ _ ↦ by simp [padZeroHom_apply, bratteliConnect_refl],
      StarAlgEquiv.apply_symm_apply]; rfl

/-- Functoriality of `stabilizedStageConnect` under composition. -/
lemma stabilizedStageConnect_comp {m₁ m₂ m₃ k₁ k₂ k₃ : ℕ}
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ m₃) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ k₃) :
    (stabilizedStageConnect B hm₂ hk₂).comp (stabilizedStageConnect B hm₁ hk₁) =
      stabilizedStageConnect B (hm₁.trans hm₂) (hk₁.trans hk₂) :=
  NonUnitalStarAlgHom.ext fun x ↦ by
    dsimp only [stabilizedStageConnect, NonUnitalStarAlgHom.comp_apply,
      starAlgEquivToNonUnital_apply]
    rw [StarAlgEquiv.symm_apply_apply]; congr 1
    have h1 := DFunLike.congr_fun
      (cstarMatrixMapHom_comp_padZeroHom hk₁ (bratteliConnect B hm₂).toNonUnitalStarAlgHom)
      (cstarMatrixMapHom k₁ (bratteliConnect B hm₁).toNonUnitalStarAlgHom
        ((multiMatrixAmplifyEquiv k₁ (B.stageDim m₁)).symm x))
    simp only [NonUnitalStarAlgHom.comp_apply] at h1; rw [h1]
    refine CStarMatrix.ext fun r s ↦ ?_
    simp only [padZeroHom_apply, cstarMatrixMapHom_apply]
    by_cases hr2 : r.1 < k₂ <;> by_cases hs2 : s.1 < k₂
    · by_cases hr1 : r.1 < k₁ <;> by_cases hs1 : s.1 < k₁ <;>
        simp [hr2, hs2, hr1, hs1, bratteliConnect_apply_bratteliConnect]
    · simp [hr2, hs2, show ¬ s.1 < k₁ by omega]
    · simp [hr2, show ¬ r.1 < k₁ by omega]
    · simp [hr2, show ¬ r.1 < k₁ by omega]

/-- Stage embeddings commute with `stabilizedStageConnect`. -/
@[simp] theorem stabilizedStageEmbed_stabilizedStageConnect {m n k l : ℕ}
    (hmn : m ≤ n) (hkl : k ≤ l) (x : MultiMatrixCStar (fun i ↦ k * B.stageDim m i)) :
    stabilizedStageEmbed B n l (stabilizedStageConnect B hmn hkl x) =
      stabilizedStageEmbed B m k x := by
  dsimp only [stabilizedStageEmbed, stabilizedStageConnect, NonUnitalStarAlgHom.comp_apply,
    starAlgEquivToNonUnital_apply]
  rw [StarAlgEquiv.symm_apply_apply]
  let M := cstarMatrixMapHom k (bratteliConnect B hmn).toNonUnitalStarAlgHom
    ((multiMatrixAmplifyEquiv k (B.stageDim m)).symm x)
  have h1 := DFunLike.congr_fun
    (cstarMatrixMapHom_comp_padZeroHom hkl (bratteliEmbed B n).toNonUnitalStarAlgHom) M
  have h2 := DFunLike.congr_fun
    (CompactStabilization.cornerMat_comp_padZeroHom (A := BratteliAFAlgebra B) hkl)
    (cstarMatrixMapHom k (bratteliEmbed B n).toNonUnitalStarAlgHom M)
  simp only [NonUnitalStarAlgHom.comp_apply] at h1 h2
  change CompactStabilization.cornerMat (BratteliAFAlgebra B) l
    (cstarMatrixMapHom l (bratteliEmbed B n).toNonUnitalStarAlgHom (padZeroHom hkl _ M)) = _
  rw [h1, h2]; congr 1; exact CStarMatrix.ext fun _ _ ↦ bratteliEmbed_bratteliConnect B hmn _

/-- Norm-density of the diagonal matrix-amplified finite stages `(n, n + 1)` in `K ⊗ AF(B)`. -/
theorem dense_iUnion_range_stabilizedStageEmbed_diag :
    Dense (⋃ n : ℕ, Set.range (stabilizedStageEmbed B n (n + 1))) := by
  rw [Metric.dense_iff]; intro z ε hε
  obtain ⟨_, hball, ⟨X, rfl⟩⟩ := Metric.dense_iff.mp
    (CompactStabilization.denseRange_ofFinMat (BratteliAFAlgebra B)) z (ε / 2) (half_pos hε)
  rw [Metric.mem_ball, dist_eq_norm] at hball
  let k := X.bound; let δ : ℝ := ε / (2 * ((k : ℝ) * (k : ℝ) + 1))
  obtain ⟨m, b, hb⟩ := exists_liveStage_approx B
    (fun rs : Fin k × Fin k ↦ X.toMatrix k rs.1 rs.2) (by positivity : 0 < δ)
  let M : CStarMatrix (Fin k) (Fin k) (BratteliStage B m) :=
    CStarMatrix.ofMatrix <| Matrix.of fun r s ↦ liveIncl B m (b (r, s))
  let x := multiMatrixAmplifyEquiv k (B.stageDim m) M; let N := max m k
  refine ⟨stabilizedStageEmbed B N (N + 1)
      (stabilizedStageConnect B (le_max_left m k) (Nat.le_succ_of_le (le_max_right m k)) x),
    ?_, Set.mem_iUnion.mpr ⟨N, _, rfl⟩⟩
  rw [stabilizedStageEmbed_stabilizedStageConnect, Metric.mem_ball, dist_eq_norm]
  have hdiff : ‖stabilizedStageEmbed B m k x -
      CompactStabilization.ofFinMat (BratteliAFAlgebra B) X‖ < ε / 2 := by
    rw [show CompactStabilization.ofFinMat (BratteliAFAlgebra B) X =
        CompactStabilization.cornerMat (BratteliAFAlgebra B) k (X.toMatrix k) from
      congrArg (CompactStabilization.ofFinMat _) (FinMat.ofMatrix_toMatrix le_rfl).symm]
    dsimp only [stabilizedStageEmbed, NonUnitalStarAlgHom.comp_apply, starAlgEquivToNonUnital_apply,
      x]
    rw [StarAlgEquiv.symm_apply_apply, ← map_sub,
      NonUnitalStarAlgHom.norm_map (CompactStabilization.cornerMat (BratteliAFAlgebra B) k)
        (CompactStabilization.cornerMat_injective _ k)]
    exact (cstarMatrix_norm_le_sum _).trans_lt <|
      (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ (hb (r, s)).le).trans_lt (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          δ]
        rw [div_eq_mul_inv, ← mul_assoc, mul_inv_lt_iff₀ (by positivity)]; nlinarith)
  have := norm_add_le (stabilizedStageEmbed B m k x - CompactStabilization.ofFinMat _ X)
    (CompactStabilization.ofFinMat _ X - z)
  rw [sub_add_sub_cancel] at this; linarith

/-- Norm-density of the doubly-indexed matrix-amplified finite stages `(n, k)` in `K ⊗ AF(B)`. -/
theorem dense_iUnion_range_stabilizedStageEmbed :
    Dense (⋃ (n : ℕ) (k : ℕ), Set.range (stabilizedStageEmbed B n k)) :=
  (dense_iUnion_range_stabilizedStageEmbed_diag B).mono fun _ hz ↦ by
    rcases Set.mem_iUnion.mp hz with ⟨n, x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨n + 1, x, rfl⟩⟩

/-- Exact asymptotic norm formula for `stabilizedStageEmbed B m (m + 1)`. -/
theorem norm_stabilizedStageEmbed_diag (m : ℕ)
    (x : MultiMatrixCStar (fun i ↦ (m + 1) * B.stageDim m i)) :
    ‖stabilizedStageEmbed B m (m + 1) x‖ =
      ⨅ n : {n : ℕ // m ≤ n}, ‖stabilizedStageConnect B n.2 (Nat.succ_le_succ n.2) x‖ := by
  have : Nonempty {n : ℕ // m ≤ n} := ⟨⟨m, le_rfl⟩⟩
  refine le_antisymm (le_ciInf fun n ↦ by
    rw [← stabilizedStageEmbed_stabilizedStageConnect B n.2 (Nat.succ_le_succ n.2) x]
    exact NonUnitalStarAlgHom.norm_apply_le _ _) ?_
  obtain ⟨M, hmM, hkill⟩ := exists_stage_kill_dead B m
  refine (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨M, hmM⟩).trans (le_of_eq ?_)
  let Y := (multiMatrixAmplifyEquiv (m + 1) (B.stageDim m)).symm x
  have hL : ‖stabilizedStageConnect B hmM (Nat.succ_le_succ hmM) x‖ =
      ‖cstarMatrixMapHom (m + 1) (bratteliConnect B hmM).toNonUnitalStarAlgHom Y‖ := by
    dsimp only [stabilizedStageConnect, NonUnitalStarAlgHom.comp_apply]
    rw [NonUnitalStarAlgHom.norm_map
        (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv (M + 1) (B.stageDim M)))
        (multiMatrixAmplifyEquiv (M + 1) (B.stageDim M)).injective, norm_padZeroHom]; rfl
  rw [hL, stabilizedStageEmbed_apply, NonUnitalStarAlgHom.norm_map
      (CompactStabilization.cornerMat (BratteliAFAlgebra B) (m + 1))
      (CompactStabilization.cornerMat_injective _ _) _]
  let Z := cstarMatrixMapHom (m + 1) (liveProj B m).toNonUnitalStarAlgHom Y
  have hZ_conn : cstarMatrixMapHom (m + 1) (bratteliConnect B hmM).toNonUnitalStarAlgHom Y =
      cstarMatrixMapHom (m + 1)
        ((bratteliConnect B hmM).toNonUnitalStarAlgHom.comp (liveIncl B m)) Z :=
    CStarMatrix.ext fun r s ↦ (hkill (Y r s)).symm
  have hZ_emb : cstarMatrixMapHom (m + 1) (bratteliEmbed B m).toNonUnitalStarAlgHom Y =
      cstarMatrixMapHom (m + 1) (liveEmbed B m).toNonUnitalStarAlgHom Z :=
    CStarMatrix.ext fun r s ↦ (bratteliEmbed_liveIncl_liveProj B m (Y r s)).symm
  have hinj1 : Function.Injective (cstarMatrixMapHom (m + 1)
      ((bratteliConnect B hmM).toNonUnitalStarAlgHom.comp (liveIncl B m))) := fun _ _ hA ↦
    CStarMatrix.ext fun r s ↦ liveEmbed_injective B m <| by
      have h' := congrArg (bratteliEmbed B M)
        (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hA) r) s)
      change bratteliEmbed B m (liveIncl B m _) = bratteliEmbed B m (liveIncl B m _)
      simpa [bratteliEmbed_bratteliConnect] using h'
  have hinj2 : Function.Injective
      (cstarMatrixMapHom (m + 1) (liveEmbed B m).toNonUnitalStarAlgHom) := fun _ _ hA ↦
    CStarMatrix.ext fun r s ↦ liveEmbed_injective B m
      (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hA) r) s)
  rw [hZ_conn, hZ_emb, NonUnitalStarAlgHom.norm_map _ hinj1, NonUnitalStarAlgHom.norm_map _ hinj2]

/-- The diagonal matrix-amplified stages form a $C^*$-inductive limit cocone for `K ⊗ AF(B)`. -/
theorem isInductiveLimitCocone_compactStabilization_bratteliAFAlgebra :
    PaperLib.CStarAlgebra.IsInductiveLimitCocone
      (fun _ _ h ↦ stabilizedStageConnect B h (Nat.succ_le_succ h))
      (fun n ↦ stabilizedStageEmbed B n (n + 1)) :=
  ⟨fun _ _ h a ↦ stabilizedStageEmbed_stabilizedStageConnect B h (Nat.succ_le_succ h) a,
   norm_stabilizedStageEmbed_diag B, dense_iUnion_range_stabilizedStageEmbed_diag B⟩

end StageSystem

private def amplifyCorner {r : ℕ} (k : ℕ) [NeZero k] (d : Fin r → ℕ) :
    MultiMatrixCStar d →⋆ₙₐ[ℂ] MultiMatrixCStar (fun i ↦ k * d i) :=
  (starAlgEquivToNonUnital (multiMatrixAmplifyEquiv k d)).comp
    (cornerInclusion (MultiMatrixCStar d) k)

private lemma orderedK0AddEquivInt_padZeroHom {m n : ℕ} (h : m ≤ n) [NeZero m] [NeZero n]
    (g : OrderedK0 (CStarMatrix (Fin m) (Fin m) ℂ)) :
    CStarMatrix.orderedK0AddEquivInt n (OrderedK0.map (padZeroHom h ℂ) g) =
      CStarMatrix.orderedK0AddEquivInt m g := by
  suffices (CStarMatrix.orderedK0AddEquivInt n).toAddMonoidHom.comp
      (OrderedK0.map (padZeroHom h ℂ)) =
      (CStarMatrix.orderedK0AddEquivInt m).toAddMonoidHom from DFunLike.congr_fun this g
  refine OrderedK0.hom_ext fun z ↦ StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, OrderedK0.map_toOrderedK0,
    StarProjection.ProjectionMonoid.map_mk, CStarMatrix.orderedK0AddEquivInt_toOrderedK0]
  have hc : (CStarMatrix.projectionMonoidEquivNat n (StarProjection.ProjectionMonoid.mk
      (StarProjection.MatrixProjection.mk (P.proj.map (padZeroHom h ℂ))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (padZeroHom h ℂ)
          P.isStarProjection))) : ℂ) =
      (CStarMatrix.projectionMonoidEquivNat m (StarProjection.ProjectionMonoid.mk P) : ℂ) := by
    rw [CStarMatrix.natCast_projectionMonoidEquivNat_mk,
      CStarMatrix.natCast_projectionMonoidEquivNat_mk]
    have htr : ∀ {k : ℕ} (M : Matrix (Fin P.size) (Fin P.size) (CStarMatrix (Fin k) (Fin k) ℂ)),
        (CStarMatrix.flattenRect M).trace = ∑ i : Fin P.size, ∑ a : Fin k, M i i a a := fun M ↦ by
      rw [Matrix.trace]; refine (Equiv.sum_comp finProdFinEquiv _).symm.trans ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.diag, CStarMatrix.flattenRect_apply]
    refine (htr (P.proj.map (padZeroHom h ℂ))).trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (htr P.proj).symm)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n ↦ a.1 < m),
      Finset.sum_eq_zero (s := Finset.univ.filter fun a : Fin n ↦ ¬ a.1 < m)
        fun a ha ↦ by simp [padZeroHom_apply, (Finset.mem_filter.mp ha).2], add_zero]
    exact (Finset.sum_nbij (fun a : Fin m ↦ Fin.castLE h a)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a _ ↦ by simp [padZeroHom_apply, a.2])).symm
  exact_mod_cast hc

private lemma orderedK0MultiMatrixIsoPi_map_amplifyCorner {r : ℕ} (k : ℕ) [NeZero k]
    (d : Fin r → ℕ) [∀ i, NeZero (d i)] [∀ i, NeZero (k * d i)]
    (g : OrderedK0 (MultiMatrixCStar d)) :
    orderedK0MultiMatrixIsoPi (fun i ↦ k * d i)
        (WithCone.toCone _ (OrderedK0.map (amplifyCorner k d) g)) =
      orderedK0MultiMatrixIsoPi d (WithCone.toCone _ g) := by
  ext j
  rw [CStarMatrix.orderedK0MultiMatrixIsoPi_toCone_apply,
    CStarMatrix.orderedK0MultiMatrixIsoPi_toCone_apply]
  have hle : d j ≤ k * d j := Nat.le_mul_of_pos_left (d j) (Nat.pos_of_ne_zero (NeZero.ne k))
  let π₁ := StarProjection.ProjectionMonoid.piEvalStarRingHom
    (fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) j
  let π₂ := StarProjection.ProjectionMonoid.piEvalStarRingHom
    (fun i ↦ CStarMatrix (Fin (k * d i)) (Fin (k * d i)) ℂ) j
  let f : MultiMatrixCStar d →⋆ₙₐ[ℂ] CStarMatrix (Fin (k * d j)) (Fin (k * d j)) ℂ :=
    { toFun x := padZeroHom hle ℂ (x j)
      map_smul' c x := map_smul (padZeroHom hle ℂ) c (x j)
      map_zero' := map_zero _, map_add' _ _ := map_add _ _ _,
      map_mul' _ _ := map_mul _ _ _, map_star' _ := map_star _ _ }
  have hcomm : ∀ x : MultiMatrixCStar d, π₂ (amplifyCorner k d x) = f x := fun x ↦
    CStarMatrix.ext fun a b ↦ by
      change multiMatrixAmplifyEquiv k d (cornerInclusion _ k x) j a b = padZeroHom hle ℂ (x j) a b
      rw [multiMatrixAmplifyEquiv_apply, cornerInclusion_apply, padZeroHom_apply]
      have hd_pos : 0 < d j := Nat.pos_of_ne_zero (NeZero.ne (d j))
      have hdiv (c : Fin (k * d j)) : (finProdFinEquiv.symm c).1 = 0 ↔ c.1 < d j := by
        simp [Fin.ext_iff, finProdFinEquiv_symm_apply, Nat.div_eq_zero_iff, hd_pos.ne']
      by_cases ha : a.1 < d j
      · by_cases hb : b.1 < d j
        · simp only [ha, hb, ↓reduceDIte, (hdiv a).mpr ha, (hdiv b).mpr hb, and_self, ↓reduceIte]
          exact congrArg₂ (x j) (Fin.ext (Nat.mod_eq_of_lt ha)) (Fin.ext (Nat.mod_eq_of_lt hb))
        · simp only [ha, hb, ↓reduceDIte, (hdiv b).not.mpr hb, and_false, ↓reduceIte,
            Pi.zero_apply, CStarMatrix.zero_apply]
      · simp only [ha, ↓reduceDIte, (hdiv a).not.mpr ha, false_and, ↓reduceIte,
          Pi.zero_apply, CStarMatrix.zero_apply]
  have h1 := DFunLike.congr_fun (orderedK0_map_comp_eq π₂ (amplifyCorner k d) f hcomm) g
  have h2 := DFunLike.congr_fun (orderedK0_map_comp_eq (padZeroHom hle ℂ) π₁ f (fun _ ↦ rfl)) g
  simp only [AddMonoidHom.comp_apply] at h1 h2; rw [h1, ← h2, orderedK0AddEquivInt_padZeroHom]

private lemma exists_preimage_amplifyCorner {r : ℕ} (k : ℕ) [NeZero k] (d : Fin r → ℕ)
    [∀ i, NeZero (d i)] [∀ i, NeZero (k * d i)]
    (g : OrderedK0 (MultiMatrixCStar (fun i ↦ k * d i))) :
    ∃ g₀ : OrderedK0 (MultiMatrixCStar d), OrderedK0.map (amplifyCorner k d) g₀ = g :=
  ⟨WithCone.ofCone _ ((orderedK0MultiMatrixIsoPi d).symm
      (orderedK0MultiMatrixIsoPi (fun i ↦ k * d i) (WithCone.toCone _ g))),
    (WithCone.toCone _).injective <| (orderedK0MultiMatrixIsoPi (fun i ↦ k * d i)).injective <| by
      change orderedK0MultiMatrixIsoPi (fun i ↦ k * d i) _ = _
      rw [orderedK0MultiMatrixIsoPi_map_amplifyCorner]; simp⟩

/-- Exact $K_0$-compatibility of `stabilizedStageEmbed B n k` with `stabilizedK0BratteliAFEquiv`. -/
@[simp] theorem stabilizedK0BratteliAFEquiv_map_stabilizedStageEmbed {B : Order.BratteliDiagram}
    (hB : B.IsUnital) (n k : ℕ) [NeZero k] [∀ i, NeZero (k * B.stageDim n i)]
    (g : OrderedK0 (MultiMatrixCStar (fun i ↦ k * B.stageDim n i))) :
    stabilizedK0BratteliAFEquiv hB (WithCone.toCone _ (NonUnitalK0.map (stabilizedStageEmbed B n k)
        (NonUnitalK0.unitalEquiv _ g))) =
      B.stageOrderHom n
        (orderedK0MultiMatrixIsoPi (fun i ↦ k * B.stageDim n i) (WithCone.toCone _ g)) := by
  have _ := neZero_stageDim hB n
  obtain ⟨g₀, rfl⟩ := exists_preimage_amplifyCorner k (B.stageDim n) g
  have hcomp : (stabilizedStageEmbed B n k).comp (amplifyCorner k (B.stageDim n)) =
      (CompactStabilization.cornerToCompact (BratteliAFAlgebra B)).comp
        (bratteliEmbed B n).toNonUnitalStarAlgHom := NonUnitalStarAlgHom.ext fun x ↦ by
    dsimp only [stabilizedStageEmbed, amplifyCorner, NonUnitalStarAlgHom.comp_apply,
      starAlgEquivToNonUnital_apply]
    rw [StarAlgEquiv.symm_apply_apply, cstarMatrixMapHom_cornerInclusion]
    exact DFunLike.congr_fun
      (CompactStabilization.cornerMat_comp_cornerInclusion (A := BratteliAFAlgebra B) k) _
  rw [← NonUnitalK0.unitalEquiv_natural, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp, hcomp,
    NonUnitalK0.map_comp, AddMonoidHom.comp_apply, NonUnitalK0.unitalEquiv_natural,
    stabilizedK0BratteliAFEquiv_map_cornerToCompact,
    show OrderedK0.map (bratteliEmbed B n).toNonUnitalStarAlgHom g₀ =
      OrderedK0.map (bratteliEmbed B n) g₀ from
      DFunLike.congr_fun (OrderedK0.map_congr fun _ ↦ rfl) g₀,
    orderedK0BratteliAFEquiv_map_bratteliEmbed, orderedK0MultiMatrixIsoPi_map_amplifyCorner]

/-- $K_0$-action of `stabilizedStageConnect B hmn hkl` under `orderedK0MultiMatrixIsoPi`. -/
@[simp] theorem orderedK0MultiMatrixIsoPi_map_stabilizedStageConnect {B : Order.BratteliDiagram}
    (hB : B.IsUnital) {m n k l : ℕ} (hmn : m ≤ n) (hkl : k ≤ l) [NeZero k] [NeZero l]
    [∀ i, NeZero (k * B.stageDim m i)] [∀ j, NeZero (l * B.stageDim n j)]
    (g : OrderedK0 (MultiMatrixCStar (fun i ↦ k * B.stageDim m i))) :
    orderedK0MultiMatrixIsoPi (fun j ↦ l * B.stageDim n j)
        (WithCone.toCone _ (OrderedK0.map (stabilizedStageConnect B hmn hkl) g)) =
      Order.simplicialTransMap B.rank B.intMult m n hmn
        (orderedK0MultiMatrixIsoPi (fun i ↦ k * B.stageDim m i) (WithCone.toCone _ g)) := by
  have _ := neZero_stageDim hB m; have _ := neZero_stageDim hB n
  obtain ⟨g₀, rfl⟩ := exists_preimage_amplifyCorner k (B.stageDim m) g
  have hcomm : ∀ x : BratteliStage B m,
      stabilizedStageConnect B hmn hkl (amplifyCorner k (B.stageDim m) x) =
        amplifyCorner l (B.stageDim n) (bratteliConnect B hmn x) := fun x ↦ by
    dsimp only [stabilizedStageConnect, amplifyCorner, NonUnitalStarAlgHom.comp_apply,
      starAlgEquivToNonUnital_apply]
    rw [StarAlgEquiv.symm_apply_apply, cstarMatrixMapHom_cornerInclusion,
      padZeroHom_cornerInclusion]; rfl
  have h1 := DFunLike.congr_fun (orderedK0_map_comp_eq (stabilizedStageConnect B hmn hkl)
    (amplifyCorner k (B.stageDim m))
    ((amplifyCorner l (B.stageDim n)).comp (bratteliConnect B hmn).toNonUnitalStarAlgHom) hcomm) g₀
  have h2 := DFunLike.congr_fun (orderedK0_map_comp_eq (amplifyCorner l (B.stageDim n))
    (bratteliConnect B hmn)
    ((amplifyCorner l (B.stageDim n)).comp (bratteliConnect B hmn).toNonUnitalStarAlgHom)
    (fun _ ↦ rfl)) g₀
  simp only [AddMonoidHom.comp_apply] at h1 h2
  rw [h1, ← h2, orderedK0MultiMatrixIsoPi_map_amplifyCorner,
    orderedK0MultiMatrixIsoPi_map_bratteliConnect hB hmn,
    orderedK0MultiMatrixIsoPi_map_amplifyCorner]

/-- Extensionality for non-unital $*$-homomorphisms out of `K ⊗ AF(B)`. -/
theorem compactStabilization_bratteliAF_hom_ext {B : Order.BratteliDiagram} {C : Type*}
    [NonUnitalCStarAlgebra C] {f g : CompactStabilization (BratteliAFAlgebra B) →⋆ₙₐ[ℂ] C}
    (h : ∀ n x, f (stabilizedStageEmbed B n (n + 1) x) = g (stabilizedStageEmbed B n (n + 1) x)) :
    f = g :=
  NonUnitalStarAlgHom.ext fun z ↦ congrFun (Continuous.ext_on
    (dense_iUnion_range_stabilizedStageEmbed_diag B) (map_continuous f) (map_continuous g)
    fun _ hy ↦ by rcases Set.mem_iUnion.mp hy with ⟨n, x, rfl⟩; exact h n x) z

section StabilizedLift
variable (B : Order.BratteliDiagram) {C : Type*} [NonUnitalCStarAlgebra C]
variable (φ : ∀ n k, MultiMatrixCStar (fun i ↦ k * B.stageDim n i) →⋆ₙₐ[ℂ] C)

private def stabilizedDiagFun
    (y : ↥(⋃ n : ℕ, Set.range (stabilizedStageEmbed B n (n + 1)))) : C :=
  φ (Set.mem_iUnion.mp y.2).choose ((Set.mem_iUnion.mp y.2).choose + 1)
    (Set.mem_iUnion.mp y.2).choose_spec.choose

private def stabilizedDiagExtend : CompactStabilization (BratteliAFAlgebra B) → C :=
  (dense_iUnion_range_stabilizedStageEmbed_diag B).extend (stabilizedDiagFun B φ)

section Compatible
variable (hφ : ∀ ⦃m n k l : ℕ⦄ (hmn : m ≤ n) (hkl : k ≤ l) (x),
  φ n l (stabilizedStageConnect B hmn hkl x) = φ m k x)
include hφ

private lemma norm_sub_stabilizedDiag_le {n₁ n₂ : ℕ}
    (x₁ : MultiMatrixCStar (fun i ↦ (n₁ + 1) * B.stageDim n₁ i))
    (x₂ : MultiMatrixCStar (fun i ↦ (n₂ + 1) * B.stageDim n₂ i)) :
    ‖φ n₁ (n₁ + 1) x₁ - φ n₂ (n₂ + 1) x₂‖ ≤
      ‖stabilizedStageEmbed B n₁ (n₁ + 1) x₁ - stabilizedStageEmbed B n₂ (n₂ + 1) x₂‖ := by
  let N := max n₁ n₂
  rw [← hφ (le_max_left n₁ n₂) (Nat.succ_le_succ (le_max_left n₁ n₂)) x₁,
    ← hφ (le_max_right n₁ n₂) (Nat.succ_le_succ (le_max_right n₁ n₂)) x₂,
    ← stabilizedStageEmbed_stabilizedStageConnect B (le_max_left n₁ n₂)
      (Nat.succ_le_succ (le_max_left n₁ n₂)) x₁,
    ← stabilizedStageEmbed_stabilizedStageConnect B (le_max_right n₁ n₂)
      (Nat.succ_le_succ (le_max_right n₁ n₂)) x₂,
    ← map_sub, ← map_sub, norm_stabilizedStageEmbed_diag]
  have : Nonempty {m : ℕ // N ≤ m} := ⟨⟨N, le_rfl⟩⟩
  exact le_ciInf fun ⟨m, hNm⟩ ↦ by
    rw [← hφ hNm (Nat.succ_le_succ hNm)]; exact NonUnitalStarAlgHom.norm_apply_le _ _

private lemma stabilizedDiagFun_eval (n : ℕ)
    (x : MultiMatrixCStar (fun i ↦ (n + 1) * B.stageDim n i)) :
    stabilizedDiagFun B φ ⟨stabilizedStageEmbed B n (n + 1) x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩ =
      φ n (n + 1) x := by
  have hmem : stabilizedStageEmbed B n (n + 1) x ∈
      ⋃ m : ℕ, Set.range (stabilizedStageEmbed B m (m + 1)) := Set.mem_iUnion.mpr ⟨n, x, rfl⟩
  have h0 := norm_sub_stabilizedDiag_le B φ hφ (Set.mem_iUnion.mp hmem).choose_spec.choose x
  rw [(Set.mem_iUnion.mp hmem).choose_spec.choose_spec, sub_self, norm_zero] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

private lemma lipschitz_stabilizedDiagFun : LipschitzWith 1 (stabilizedDiagFun B φ) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    obtain ⟨n₁, x₁, hx₁⟩ := Set.mem_iUnion.mp y₁.2; obtain ⟨n₂, x₂, hx₂⟩ := Set.mem_iUnion.mp y₂.2
    rw [show y₁ = ⟨stabilizedStageEmbed B n₁ (n₁ + 1) x₁, Set.mem_iUnion.mpr ⟨n₁, x₁, rfl⟩⟩ from
        Subtype.ext hx₁.symm,
      show y₂ = ⟨stabilizedStageEmbed B n₂ (n₂ + 1) x₂, Set.mem_iUnion.mpr ⟨n₂, x₂, rfl⟩⟩ from
        Subtype.ext hx₂.symm,
      stabilizedDiagFun_eval B φ hφ, stabilizedDiagFun_eval B φ hφ, dist_eq_norm, NNReal.coe_one,
      one_mul, Subtype.dist_eq, dist_eq_norm]
    exact norm_sub_stabilizedDiag_le B φ hφ x₁ x₂

private lemma stabilizedDiagExtend_apply (n : ℕ)
    (x : MultiMatrixCStar (fun i ↦ (n + 1) * B.stageDim n i)) :
    stabilizedDiagExtend B φ (stabilizedStageEmbed B n (n + 1) x) = φ n (n + 1) x := by
  have hd := dense_iUnion_range_stabilizedStageEmbed_diag B
  change hd.extend (stabilizedDiagFun B φ)
    (⟨stabilizedStageEmbed B n (n + 1) x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩ :
      ↥(⋃ m : ℕ, Set.range (stabilizedStageEmbed B m (m + 1)))).1 = _
  rw [hd.extend_of_ind (lipschitz_stabilizedDiagFun B φ hφ).uniformContinuous,
    stabilizedDiagFun_eval B φ hφ]

/-- Universal property of `CompactStabilization (BratteliAFAlgebra B)`: extends any compatible
family of stage homomorphisms `φ n k` to `CompactStabilization (BratteliAFAlgebra B) →⋆ₙₐ[ℂ] C`. -/
def stabilizedStageLift : CompactStabilization (BratteliAFAlgebra B) →⋆ₙₐ[ℂ] C := by
  have hd := dense_iUnion_range_stabilizedStageEmbed_diag B
  have hF_cont : Continuous (stabilizedDiagExtend B φ) :=
    (hd.uniformContinuous_extend (lipschitz_stabilizedDiagFun B φ hφ).uniformContinuous).continuous
  have hF_eq := stabilizedDiagExtend_apply B φ hφ
  have hbin (opA : CompactStabilization (BratteliAFAlgebra B) →
        CompactStabilization (BratteliAFAlgebra B) → CompactStabilization (BratteliAFAlgebra B))
      (opC : C → C → C) (hA : Continuous (Function.uncurry opA))
      (hC : Continuous (Function.uncurry opC))
      (hstage : ∀ n x y, stabilizedDiagExtend B φ (opA (stabilizedStageEmbed B n (n + 1) x)
        (stabilizedStageEmbed B n (n + 1) y)) = opC (stabilizedDiagExtend B φ
        (stabilizedStageEmbed B n (n + 1) x)) (stabilizedDiagExtend B φ
        (stabilizedStageEmbed B n (n + 1) y))) a b :
      stabilizedDiagExtend B φ (opA a b) =
        opC (stabilizedDiagExtend B φ a) (stabilizedDiagExtend B φ b) :=
    eqOn_closure₂ (f := fun x y ↦ stabilizedDiagExtend B φ (opA x y))
      (g := fun x y ↦ opC (stabilizedDiagExtend B φ x) (stabilizedDiagExtend B φ y))
      (fun _ hx _ hy ↦ by
        obtain ⟨n₁, x₁, rfl⟩ := Set.mem_iUnion.mp hx; obtain ⟨n₂, x₂, rfl⟩ := Set.mem_iUnion.mp hy
        rw [← stabilizedStageEmbed_stabilizedStageConnect B (le_max_left n₁ n₂)
            (Nat.succ_le_succ (le_max_left n₁ n₂)) x₁,
          ← stabilizedStageEmbed_stabilizedStageConnect B (le_max_right n₁ n₂)
            (Nat.succ_le_succ (le_max_right n₁ n₂)) x₂]
        exact hstage (max n₁ n₂) _ _)
      (hF_cont.comp hA)
      (hC.comp ((hF_cont.comp continuous_fst).prodMk (hF_cont.comp continuous_snd)))
      a (hd a) b (hd b)
  have hunary (fA : CompactStabilization (BratteliAFAlgebra B) →
        CompactStabilization (BratteliAFAlgebra B)) (fC : C → C)
      (hA : Continuous fA) (hC : Continuous fC)
      (hstage : ∀ n x, stabilizedDiagExtend B φ (fA (stabilizedStageEmbed B n (n + 1) x)) =
        fC (stabilizedDiagExtend B φ (stabilizedStageEmbed B n (n + 1) x))) a :
      stabilizedDiagExtend B φ (fA a) = fC (stabilizedDiagExtend B φ a) :=
    congrFun (Continuous.ext_on hd (hF_cont.comp hA) (hC.comp hF_cont) fun _ hy ↦ by
      obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.mp hy; exact hstage n x) a
  exact
    { toFun := stabilizedDiagExtend B φ
      map_zero' := by rw [← map_zero (stabilizedStageEmbed B 0 1), hF_eq, map_zero]
      map_add' := hbin (· + ·) (· + ·) continuous_add continuous_add fun n x y ↦ by
        rw [← map_add, hF_eq, hF_eq, hF_eq, map_add]
      map_mul' := hbin (· * ·) (· * ·) continuous_mul continuous_mul fun n x y ↦ by
        rw [← map_mul, hF_eq, hF_eq, hF_eq, map_mul]
      map_smul' := fun c ↦ hunary (c • ·) (c • ·) (continuous_const_smul c)
        (continuous_const_smul c) fun n x ↦ by rw [← map_smul, hF_eq, hF_eq, map_smul]
      map_star' := hunary star star continuous_star continuous_star fun n x ↦ by
        rw [← map_star, hF_eq, hF_eq, map_star] }

/-- Evaluating `stabilizedStageLift` on any stage `(n, k)` recovers `φ n k`. -/
@[simp] theorem stabilizedStageLift_stabilizedStageEmbed (n k : ℕ)
    (x : MultiMatrixCStar (fun i ↦ k * B.stageDim n i)) :
    stabilizedStageLift B φ hφ (stabilizedStageEmbed B n k x) = φ n k x := by
  rw [← stabilizedStageEmbed_stabilizedStageConnect B (le_max_left n k)
      (Nat.le_succ_of_le (le_max_right n k)) x,
    ← hφ (le_max_left n k) (Nat.le_succ_of_le (le_max_right n k)) x]
  exact stabilizedDiagExtend_apply B φ hφ (max n k) _

/-- Existence and uniqueness of the universal extension `stabilizedStageLift`. -/
theorem existsUnique_stabilizedStageLift :
    ∃! Φ : CompactStabilization (BratteliAFAlgebra B) →⋆ₙₐ[ℂ] C,
      ∀ n k x, Φ (stabilizedStageEmbed B n k x) = φ n k x :=
  ⟨stabilizedStageLift B φ hφ, stabilizedStageLift_stabilizedStageEmbed B φ hφ, fun _ hΦ ↦
    compactStabilization_bratteliAF_hom_ext fun n x ↦
      (hΦ n (n + 1) x).trans (stabilizedStageLift_stabilizedStageEmbed B φ hφ n (n + 1) x).symm⟩

end Compatible
end StabilizedLift
end StabilizedInductiveSystem

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for `orderedK0BratteliAFEquiv` on `stationaryAllOnesBratteli`.
-/
theorem orderedK0BratteliAFEquiv_stationaryAllOnes_witness :
    Nontrivial (BratteliAFAlgebra Order.stationaryAllOnesBratteli) ∧
      Nontrivial (CompactStabilization (BratteliAFAlgebra Order.stationaryAllOnesBratteli)) ∧
      orderedK0BratteliAFEquiv Order.isUnital_stationaryAllOnesBratteli
        (WithCone.toCone _ (k0Unit (BratteliAFAlgebra Order.stationaryAllOnesBratteli))) =
        Order.stationaryAllOnesBratteli.orderUnit ∧
      Order.stationaryAllOnesBratteli.orderUnit ≠ 0 := by
  refine ⟨inferInstance, inferInstance,
    orderedK0BratteliAFEquiv_k0Unit Order.isUnital_stationaryAllOnesBratteli, fun h0 ↦ ?_⟩
  have _ : Nontrivial Order.stationaryAllOnesBratteli.DimensionGroup :=
    Order.instNontrivialStationaryAllOnesDimensionGroup
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Order.stationaryAllOnesBratteli.DimensionGroup
  have hunit := Order.stationaryAllOnesBratteli.isOrderUnit_orderUnit
    Order.isUnital_stationaryAllOnesBratteli
  obtain ⟨_, hlo_x, hhi_x⟩ := hunit.exists_neg_nsmul_le_and_le_nsmul x
  obtain ⟨_, hlo_y, hhi_y⟩ := hunit.exists_neg_nsmul_le_and_le_nsmul y
  simp only [h0, smul_zero, neg_zero] at hlo_x hhi_x hlo_y hhi_y
  exact hxy ((le_antisymm hhi_x hlo_x).trans (le_antisymm hhi_y hlo_y).symm)

/-- Concrete `[Nontrivial]` witness for `orderedK0BratteliAFEquiv` on `decoupledDyadicBratteli`:
faithfully transports a nonzero positive $K_0$-class that is not an order unit. -/
theorem orderedK0BratteliAFEquiv_decoupledDyadic_witness :
    Nontrivial (BratteliAFAlgebra Order.decoupledDyadicBratteli) ∧
      ∃ g : OrderedK0 (BratteliAFAlgebra Order.decoupledDyadicBratteli),
        g ∈ StarProjection.positiveCone (BratteliAFAlgebra Order.decoupledDyadicBratteli) ∧
          g ≠ 0 ∧ ¬ Order.IsOrderUnit
            (orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli
              (WithCone.toCone _ g)) := by
  obtain ⟨hpos, hnot_unit⟩ := Order.pos_and_not_isOrderUnit_decoupledDyadicBratteli
  let e₀ := Order.decoupledDyadicBratteli.stageOrderHom 0
    (Pi.single (⟨0, Nat.zero_lt_two⟩ : Fin (Order.decoupledDyadicBratteli.rank 0)) 1)
  let g : OrderedK0 (BratteliAFAlgebra Order.decoupledDyadicBratteli) :=
    WithCone.ofCone _ ((orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli).symm e₀)
  have heval : orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli
      (WithCone.toCone _ g) = e₀ := by simp [g]
  refine ⟨inferInstance, g, ?_, fun hg0 ↦ ?_, by rwa [heval]⟩
  · refine WithCone.nonneg_iff_mem.mp ?_
    have hle : orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli 0 ≤
        orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli (WithCone.toCone _ g) := by
      rw [map_zero, heval]; exact hpos.le
    exact (OrderIsoClass.map_le_map_iff
      (orderedK0BratteliAFEquiv Order.isUnital_decoupledDyadicBratteli)).mp hle
  · have he0 : e₀ = 0 := by rw [← heval, hg0, map_zero, map_zero]
    exact hpos.ne' he0

end Witnesses

end CStarAlgebra
