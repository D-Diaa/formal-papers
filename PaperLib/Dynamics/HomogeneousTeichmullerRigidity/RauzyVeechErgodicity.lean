module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVeechSimplex

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Positive-Block Rauzy–Veech Recurrence and Generic Unique Ergodicity

Completes the Kerckhoff–Veech unique ergodicity proof on `Dynamics.ietPositiveCone n` (`2 ≤ n`):

1. **Positive-block recurrence and exponential decay**: attaching a finite positive transition
   matrix from a finite set `rvPosMats hn` to each balanced subcylinder from
   `Dynamics.exists_prefixFree_balanced` gives a uniform positive proportion `η > 0` of every
   cylinder hitting `rvPosMats hn`; finite truncation, uniform-depth padding, and positive scalar
   invariance prove that the non-hitting set after any depth `N` has Lebesgue measure zero on
   `ietPositiveCone n`.
2. **Unified a.e. and Baire-residual unique ergodicity**: combining full-measure open positive-hit
   cones with infinite Rauzy–Veech inducibility, infinite pigeonhole on `rvPosMats hn`, and Veech's
   criterion (`Dynamics.isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle`) yields both
   `Dynamics.ae_isUniquelyErgodicIET_of_isIrreducibleIETPerm` and
   `Dynamics.uniquelyErgodic_mem_residual_of_isIrreducibleIETPerm`.

## Main declarations

- `Dynamics.ae_isUniquelyErgodicIET_of_isIrreducibleIETPerm`: Lebesgue a.e. unique ergodicity for
  every irreducible permutation on `Fin n` (`2 ≤ n`).
- `Dynamics.uniquelyErgodic_mem_residual_of_isIrreducibleIETPerm`: Baire residuality of unique
  ergodicity in `ietPositiveCone n` for every irreducible permutation on `Fin n` (`2 ≤ n`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

namespace Dynamics

/-! ### 1. Positive-Block Recurrence and Exponential Decay -/

section PositiveBlockRecurrence

private lemma map_intCast_mul_erg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private abbrev IrredPair (n : ℕ) := {π : PermPair (Fin n) // IsIrreduciblePermPair π}

private lemma finite_irredPair (n : ℕ) : Finite (IrredPair n) := by
  have hfin : Finite (PermPair (Fin n)) :=
    Finite.of_injective (fun σ : PermPair (Fin n) ↦ (σ.top, σ.bot))
      fun _ _ h ↦ PermPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact Subtype.finite

private noncomputable def rvPosPath {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (π : IrredPair n) :
    List Bool :=
  Classical.choose (exists_pos_rvPath π.2 (by simpa using hn))

private lemma rvPosPath_spec {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (π : IrredPair n)
    (i j : Fin n) : 1 ≤ rvPathMat π.1 (rvPosPath hn π) i j :=
  Classical.choose_spec (exists_pos_rvPath π.2 (by simpa using hn)) i j

private lemma rvPosPath_length_pos {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (π : IrredPair n) :
    0 < (rvPosPath hn π).length := by
  by_contra h0
  have hnil : rvPosPath hn π = [] := List.eq_nil_of_length_eq_zero (by omega)
  have h1 := rvPosPath_spec hn π ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [hnil, rvPathMat_nil_of_decidableEq, Matrix.one_apply] at h1
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [hne] at h1

private noncomputable def rvPosMat {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (π : IrredPair n) :
    Matrix (Fin n) (Fin n) ℤ :=
  rvPathMat π.1 (rvPosPath hn π)

private noncomputable def rvPosMats {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) :
    Set (Matrix (Fin n) (Fin n) ℤ) :=
  Set.range (rvPosMat hn)

private lemma finite_rvPosMats {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) :
    (rvPosMats hn).Finite := by
  have : Finite (IrredPair n) := finite_irredPair n
  exact Set.finite_range _

private lemma one_le_of_mem_rvPosMats {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : M ∈ rvPosMats hn) (i j : Fin n) :
    1 ≤ M i j := by
  obtain ⟨π, rfl⟩ := hM
  exact rvPosPath_spec hn π i j

private def rvHitSet {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) (π₀ : PermPair (Fin n)) (N : ℕ) :
    Set (Fin n → ℝ) :=
  {x | ∃ p₁ p₂ : List Bool, N ≤ p₁.length ∧ 0 < p₂.length ∧
    rvPathMat (rvPathPerm π₀ p₁) p₂ ∈ rvPosMats hn ∧ x ∈ rvCone π₀ (p₁ ++ p₂)}

private lemma isOpen_rvHitSet {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) {π₀ : PermPair (Fin n)}
    (hπ₀ : IsIrreduciblePermPair π₀) (N : ℕ) :
    IsOpen (rvHitSet hn π₀ N) := by
  have heq : rvHitSet hn π₀ N =
      ⋃ p₁ : List Bool, ⋃ p₂ : List Bool,
        ⋃ (_ : N ≤ p₁.length ∧ 0 < p₂.length ∧ rvPathMat (rvPathPerm π₀ p₁) p₂ ∈ rvPosMats hn),
          rvCone π₀ (p₁ ++ p₂) := by
    ext x
    simp only [rvHitSet, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact exists_congr fun p₁ ↦ exists_congr fun p₂ ↦ by tauto
  rw [heq]
  exact isOpen_iUnion fun p₁ ↦ isOpen_iUnion fun p₂ ↦ isOpen_iUnion fun _ ↦
    isOpen_rvCone hπ₀ hn (p₁ ++ p₂)

private lemma rvHitSet_smul_mem {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n) {π₀ : PermPair (Fin n)}
    {N : ℕ} {x : Fin n → ℝ} {c : ℝ} (hc : 0 < c) :
    c • x ∈ rvHitSet hn π₀ N ↔ x ∈ rvHitSet hn π₀ N := by
  simp only [rvHitSet, Set.mem_ofPred_eq]
  exact exists_congr fun p₁ ↦ exists_congr fun p₂ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ rvCone_smul_mem hc

private def allPaths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | d + 1 => (allPaths d).image (false :: ·) ∪ (allPaths d).image (true :: ·)

private lemma mem_allPaths_iff (d : ℕ) (q : List Bool) :
    q ∈ allPaths d ↔ q.length = d := by
  induction d generalizing q with
  | zero =>
    simp [allPaths, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [allPaths, Finset.mem_union, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> simp [(ih r).mp hr]
    · intro hlen
      cases q with
      | nil => simp at hlen
      | cons b r =>
        cases b
        · left; exact ⟨r, (ih r).mpr (by simpa using hlen), rfl⟩
        · right; exact ⟨r, (ih r).mpr (by simpa using hlen), rfl⟩

private lemma isPrefixFree_allPaths (d : ℕ) : IsPrefixFree (allPaths d : Set (List Bool)) := by
  intro q₁ hq₁ q₂ hq₂ hpref
  have h1 : q₁.length = d := (mem_allPaths_iff d q₁).mp hq₁
  have h2 : q₂.length = d := (mem_allPaths_iff d q₂).mp hq₂
  obtain ⟨t, ht⟩ := hpref
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
    have hl := congrArg List.length ht
    rw [List.length_append, h1, h2] at hl
    omega)
  simpa [ht0] using ht

private lemma rvTruncCone_subset_allPaths_union {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) (p : List Bool) (d : ℕ) :
    rvTruncCone π₀ p ⊆
      (⋃ q ∈ allPaths d, rvTruncCone π₀ (p ++ q)) ∪
        {x | IsPosLengthVec x ∧ ¬ IsInfinitelyRauzyInducible π₀ x} := by
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  intro x hx
  have hx_pos : IsPosLengthVec x :=
    rvCone_subset_ietPositiveCone hπ₀ hn p (mem_rvTruncCone_iff.mp hx).1
  by_cases hind : IsInfinitelyRauzyInducible π₀ x
  · left
    obtain ⟨v, hv_pos, hxv⟩ := mem_rvCone_iff.mp (mem_rvTruncCone_iff.mp hx).1
    have hv_ind : IsInfinitelyRauzyInducible (rvPathPerm π₀ p) v :=
      (isInfinitelyRauzyInducible_rvPathMat_mulVec_iff hπ₀ hm p hv_pos).mp (hxv ▸ hind)
    have hπp : IsIrreduciblePermPair (rvPathPerm π₀ p) :=
      isIrreduciblePermPair_rvPathPerm hπ₀ hm p
    let q := rvOrbitPath d (rvPathPerm π₀ p) v
    have hq_mem : q ∈ allPaths d := (mem_allPaths_iff d q).mpr (length_rvOrbitPath d _ v)
    refine Set.mem_biUnion hq_mem (mem_rvTruncCone_iff.mpr
      ⟨mem_rvCone_iff.mpr ⟨rauzyVeechLenIter d (rvPathPerm π₀ p) v,
        hv_ind.isPosLengthVec hπp hm d, ?_⟩, (mem_rvTruncCone_iff.mp hx).2⟩)
    rw [rvPathMat_append, map_intCast_mul_erg, ← Matrix.mulVec_mulVec, rvPathMat_rvOrbitPath,
      hv_ind.cocycle_mulVec_lenIter hπp hm d, hxv]
  · right
    exact ⟨hx_pos, hind⟩

private lemma volume_rvTruncCone_eq_sum_allPaths {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) (p : List Bool) (d : ℕ) :
    volume (rvTruncCone π₀ p) = ∑ q ∈ allPaths d, volume (rvTruncCone π₀ (p ++ q)) := by
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨H, _, hH_null, hH_sub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
  have hsum : volume (⋃ q ∈ allPaths d, rvTruncCone π₀ (p ++ q)) =
      ∑ q ∈ allPaths d, volume (rvTruncCone π₀ (p ++ q)) :=
    measure_biUnion_finset (isPrefixFree_pairwiseDisjoint hπ₀ hn p (isPrefixFree_allPaths d))
      fun q _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet
  rw [← hsum]
  refine le_antisymm ?_ (measure_mono (Set.iUnion₂_subset fun q _ ↦
    rvTruncCone_append_subset hπ₀ hn p q))
  have hsub := (rvTruncCone_subset_allPaths_union hn hπ₀ p d).trans
    (Set.union_subset_union_right _ hH_sub)
  calc volume (rvTruncCone π₀ p)
      ≤ volume ((⋃ q ∈ allPaths d, rvTruncCone π₀ (p ++ q)) ∪
          ⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_mono hsub
    _ ≤ volume (⋃ q ∈ allPaths d, rvTruncCone π₀ (p ++ q)) +
          volume (⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_union_le _ _
    _ = volume (⋃ q ∈ allPaths d, rvTruncCone π₀ (p ++ q)) := by rw [hH_null, add_zero]

private lemma exists_uniform_posHit_decay {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ (N : ℕ) (p : List Bool), N ≤ p.length →
        ∃ (D : ℕ) (Miss : Finset (List Bool)),
          Miss ⊆ allPaths D ∧
          (∀ t ∈ allPaths D, t ∉ Miss → rvTruncCone π₀ (p ++ t) ⊆ rvHitSet hn π₀ N) ∧
          ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) ≤
            ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p) := by
  classical
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨C, δ, hC1, hδ_pos, hδ_le, hbal⟩ := exists_prefixFree_balanced hn hπ₀
  have : Finite (IrredPair n) := finite_irredPair n
  let colSet : Finset ℝ :=
    (Set.finite_range fun x : IrredPair n × Fin n ↦ (rvColSum (rvPosMat hn x.1) x.2 : ℝ)).toFinset
  let K₀ : ℝ := (insert (1 : ℝ) colSet).max' (Finset.insert_nonempty _ _)
  have hK₀_ge : 1 ≤ K₀ := Finset.le_max' _ _ (Finset.mem_insert_self 1 colSet)
  have hK₀_ub : ∀ (π : IrredPair n) (j : Fin n), (rvColSum (rvPosMat hn π) j : ℝ) ≤ K₀ := by
    intro π j
    refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
    exact (Set.Finite.mem_toFinset _).mpr ⟨(π, j), rfl⟩
  let η : ℝ := δ * (C * K₀)⁻¹ ^ n
  have hCK_ge : 1 ≤ C * K₀ := one_le_mul_of_one_le_of_one_le hC1 hK₀_ge
  have hinv_nn : (0 : ℝ) ≤ (C * K₀)⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr (by linarith)) n
  have hinv_le : (C * K₀)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hCK_ge)
  have hη_pos : 0 < η := mul_pos hδ_pos (pow_pos (inv_pos.mpr (by linarith)) n)
  have hη_le : η ≤ 1 := by dsimp only [η]; nlinarith
  refine ⟨η, hη_pos, hη_le, fun N p hpN ↦ ?_⟩
  obtain ⟨Γ, hΓ_pf, hΓ_bal, hΓ_vol⟩ := hbal p
  let extPath : List Bool → List Bool := fun r ↦
    r ++ rvPosPath hn ⟨rvPathPerm π₀ (p ++ r), isIrreduciblePermPair_rvPathPerm hπ₀ hm (p ++ r)⟩
  let Γ_hit : Set (List Bool) := extPath '' Γ
  have hext_eq_of_pref : ∀ r₁ ∈ Γ, ∀ r₂ ∈ Γ, extPath r₁ <+: extPath r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hpref
    have hp1 : r₁ <+: extPath r₂ := (List.prefix_append r₁ _).trans hpref
    rcases le_total r₁.length r₂.length with hle | hle
    · obtain ⟨t₁, ht₁⟩ := hp1
      dsimp only [extPath] at ht₁
      have htake : r₂.take r₁.length = r₁ := by
        have h := List.take_append_of_le_length (l₁ := r₂)
          (l₂ := rvPosPath hn
            ⟨rvPathPerm π₀ (p ++ r₂), isIrreduciblePermPair_rvPathPerm hπ₀ hm (p ++ r₂)⟩) hle
        rw [← h, ← ht₁]; exact List.take_left
      exact hΓ_pf r₁ hr₁ r₂ hr₂ (htake ▸ List.take_prefix _ _)
    · obtain ⟨t₁, ht₁⟩ := hp1
      dsimp only [extPath] at ht₁
      have htake : r₁.take r₂.length = r₂ := by
        have h := List.take_append_of_le_length (l₁ := r₁) (l₂ := t₁) hle
        rw [← h, ht₁]; exact List.take_left
      exact (hΓ_pf r₂ hr₂ r₁ hr₁ (htake ▸ List.take_prefix _ _)).symm
  have hΓhit_pf : IsPrefixFree Γ_hit := by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hpref
    rw [hext_eq_of_pref r₁ hr₁ r₂ hr₂ hpref]
  have hΓhit_vol : ENNReal.ofReal η * volume (rvTruncCone π₀ p) ≤
      ∑' q : Γ_hit, volume (rvTruncCone π₀ (p ++ q.1)) := by
    rw [← measure_biUnion (Set.to_countable Γ_hit)
      (isPrefixFree_pairwiseDisjoint hπ₀ hn p hΓhit_pf)
      (fun q _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet)]
    have hext_inj : Set.InjOn extPath Γ := fun r₁ hr₁ r₂ hr₂ heq ↦
      hext_eq_of_pref r₁ hr₁ r₂ hr₂ (heq ▸ List.prefix_rfl)
    have hvol_each : ∀ r : Γ,
        ENNReal.ofReal ((C * K₀)⁻¹ ^ n) * volume (rvTruncCone π₀ (p ++ r.1)) ≤
          volume (rvTruncCone π₀ (p ++ extPath r.1)) := fun r ↦ by
      let π' : IrredPair n :=
        ⟨rvPathPerm π₀ (p ++ r.1), isIrreduciblePermPair_rvPathPerm hπ₀ hm (p ++ r.1)⟩
      refine volume_rvTruncCone_ge_of_colSum_le hπ₀ hn (p ++ r.1) (p ++ extPath r.1)
        (by linarith) fun j ↦ ?_
      have hmat_eq :
          rvPathMat π₀ (p ++ extPath r.1) = rvPathMat π₀ (p ++ r.1) * rvPosMat hn π' := by
        dsimp only [extPath, rvPosMat, π']
        rw [← List.append_assoc, rvPathMat_append]
      rw [hmat_eq, rvColSum_mul, Int.cast_sum]
      have hpos_nn : (0 : ℝ) ≤ (rvColSum (rvPosMat hn π') j : ℝ) := by
        have h1 : (1 : ℤ) ≤ rvColSum (rvPathMat π'.1 (rvPosPath hn π')) j :=
          one_le_rvColSum_rvPathMat π'.2 hm (rvPosPath hn π') j
        exact_mod_cast (show (0 : ℤ) ≤ rvColSum (rvPathMat π'.1 (rvPosPath hn π')) j by omega)
      have hB_nn : (0 : ℝ) ≤ (rvColSum (rvPathMat π₀ (p ++ r.1)) j : ℝ) := by
        have h1 : (1 : ℤ) ≤ rvColSum (rvPathMat π₀ (p ++ r.1)) j :=
          one_le_rvColSum_rvPathMat hπ₀ hm (p ++ r.1) j
        exact_mod_cast (show (0 : ℤ) ≤ rvColSum (rvPathMat π₀ (p ++ r.1)) j by omega)
      calc ∑ k : Fin n, ((rvColSum (rvPathMat π₀ (p ++ r.1)) k * rvPosMat hn π' k j : ℤ) : ℝ)
          = ∑ k : Fin n, (rvColSum (rvPathMat π₀ (p ++ r.1)) k : ℝ) *
              (rvPosMat hn π' k j : ℝ) := by
            simp only [Int.cast_mul]
        _ ≤ ∑ k : Fin n, (rvMaxColSum (rvPathMat π₀ (p ++ r.1)) : ℝ) *
              (rvPosMat hn π' k j : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
            · exact_mod_cast rvColSum_le_rvMaxColSum (rvPathMat π₀ (p ++ r.1)) k
            · have h1 := rvPosPath_spec hn π' k j
              exact_mod_cast (show (0 : ℤ) ≤ rvPathMat π'.1 (rvPosPath hn π') k j by omega)
        _ = (rvMaxColSum (rvPathMat π₀ (p ++ r.1)) : ℝ) * (rvColSum (rvPosMat hn π') j : ℝ) := by
            rw [← Finset.mul_sum, rvColSum_def, Int.cast_sum]
        _ ≤ (C * (rvColSum (rvPathMat π₀ (p ++ r.1)) j : ℝ)) * K₀ :=
            mul_le_mul (hΓ_bal r.1 r.2 j) (hK₀_ub π' j) hpos_nn (mul_nonneg (by linarith) hB_nn)
        _ = (C * K₀) * (rvColSum (rvPathMat π₀ (p ++ r.1)) j : ℝ) := by ring
    have heq_union : (⋃ q ∈ Γ_hit, rvTruncCone π₀ (p ++ q)) =
        ⋃ r ∈ Γ, rvTruncCone π₀ (p ++ extPath r) := by
      ext x; simp [Γ_hit]
    have hdisj_ext : Γ.PairwiseDisjoint fun r ↦ rvTruncCone π₀ (p ++ extPath r) := by
      intro r₁ hr₁ r₂ hr₂ hne
      exact isPrefixFree_pairwiseDisjoint hπ₀ hn p hΓhit_pf ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        (fun heq ↦ hne (hext_inj hr₁ hr₂ heq))
    rw [heq_union, measure_biUnion (Set.to_countable Γ) hdisj_ext
      (fun r _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet)]
    calc ENNReal.ofReal η * volume (rvTruncCone π₀ p)
        = ENNReal.ofReal ((C * K₀)⁻¹ ^ n) * (ENNReal.ofReal δ * volume (rvTruncCone π₀ p)) := by
          dsimp only [η]
          rw [mul_comm δ, ENNReal.ofReal_mul hinv_nn, mul_assoc]
      _ ≤ ENNReal.ofReal ((C * K₀)⁻¹ ^ n) * volume (⋃ r ∈ Γ, rvTruncCone π₀ (p ++ r)) := by gcongr
      _ = ENNReal.ofReal ((C * K₀)⁻¹ ^ n) * ∑' r : Γ, volume (rvTruncCone π₀ (p ++ r.1)) := by
          rw [measure_biUnion (Set.to_countable Γ) (isPrefixFree_pairwiseDisjoint hπ₀ hn p hΓ_pf)
            (fun r _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet)]
      _ = ∑' r : Γ, ENNReal.ofReal ((C * K₀)⁻¹ ^ n) * volume (rvTruncCone π₀ (p ++ r.1)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' r : Γ, volume (rvTruncCone π₀ (p ++ extPath r.1)) := tsum_le_tsum hvol_each
  -- Finite truncation of `Γ_hit`
  have hlt_sup : ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) <
      ⨆ F₀ : Finset Γ_hit, ∑ q ∈ F₀, volume (rvTruncCone π₀ (p ++ q.1)) := by
    rw [← tsum_eq_iSup_sum]
    have hlt_coeff : ENNReal.ofReal (η / 2) < ENNReal.ofReal η :=
      (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr (by linarith)
    have hstrict : ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) <
        ENNReal.ofReal η * volume (rvTruncCone π₀ p) := by
      rw [mul_comm (ENNReal.ofReal (η / 2)), mul_comm (ENNReal.ofReal η)]
      exact ENNReal.mul_lt_mul_right (volume_rvTruncCone_pos hπ₀ hn p).ne'
        (volume_rvTruncCone_ne_top hπ₀ hn p) hlt_coeff
    exact hstrict.trans_le hΓhit_vol
  obtain ⟨F₀, hF₀⟩ := lt_iSup_iff.mp hlt_sup
  let F : Finset (List Bool) := F₀.image Subtype.val
  have hF_sub : (F : Set (List Bool)) ⊆ Γ_hit := by
    intro q hq
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact q'.2
  have hF_pf : IsPrefixFree (F : Set (List Bool)) := fun q₁ hq₁ q₂ hq₂ ↦
    hΓhit_pf q₁ (hF_sub hq₁) q₂ (hF_sub hq₂)
  have hF_vol : ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) ≤
      volume (⋃ q ∈ F, rvTruncCone π₀ (p ++ q)) := by
    rw [measure_biUnion_finset (isPrefixFree_pairwiseDisjoint hπ₀ hn p hF_pf)
      (fun q _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet),
      Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    exact hF₀.le
  -- Uniform-depth padding to `D := F.sup List.length`
  let D : ℕ := F.sup List.length
  let Hit : Finset (List Bool) := (allPaths D).filter fun t ↦ ∃ q ∈ F, q <+: t
  let Miss : Finset (List Bool) := (allPaths D).filter fun t ↦ ¬ ∃ q ∈ F, q <+: t
  have hHit_in : ∀ t ∈ Hit, rvTruncCone π₀ (p ++ t) ⊆ rvHitSet hn π₀ N := by
    intro t ht x hx
    obtain ⟨_, q, hqF, hqt⟩ := Finset.mem_filter.mp ht
    obtain ⟨r, _, rfl⟩ := hF_sub hqF
    obtain ⟨u, rfl⟩ := hqt
    let πr : IrredPair n :=
      ⟨rvPathPerm π₀ (p ++ r), isIrreduciblePermPair_rvPathPerm hπ₀ hm (p ++ r)⟩
    have hx_sub : x ∈ rvCone π₀ ((p ++ r) ++ rvPosPath hn πr) := by
      have heq_p : p ++ (extPath r ++ u) = ((p ++ r) ++ rvPosPath hn πr) ++ u := by
        dsimp only [extPath, πr]; simp [List.append_assoc]
      exact rvCone_append_subset hπ₀ hn _ u (heq_p ▸ (mem_rvTruncCone_iff.mp hx).1)
    exact ⟨p ++ r, rvPosPath hn πr, by simp only [List.length_append]; omega,
      rvPosPath_length_pos hn πr, ⟨πr, rfl⟩, hx_sub⟩
  have hF_le_Hit : volume (⋃ q ∈ F, rvTruncCone π₀ (p ++ q)) ≤
      ∑ t ∈ Hit, volume (rvTruncCone π₀ (p ++ t)) := by
    obtain ⟨H, _, hH_null, hH_sub⟩ :=
      exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
    have hsub : (⋃ q ∈ F, rvTruncCone π₀ (p ++ q)) ⊆
        (⋃ t ∈ Hit, rvTruncCone π₀ (p ++ t)) ∪ ⋃ i : ℕ, (H i : Set (Fin n → ℝ)) := by
      rintro x hx
      obtain ⟨q, hqF, hxq⟩ := Set.mem_iUnion₂.mp hx
      have hq_le : q.length ≤ D := Finset.le_sup (f := List.length) hqF
      have hstep := rvTruncCone_subset_allPaths_union hn hπ₀ (p ++ q) (D - q.length) hxq
      rcases hstep with hmem | hbad
      · left
        obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hmem
        have hu_len : u.length = D - q.length := (mem_allPaths_iff _ u).mp hu
        have hqu_mem : q ++ u ∈ Hit := by
          refine Finset.mem_filter.mpr ⟨(mem_allPaths_iff D (q ++ u)).mpr ?_, q, hqF,
            List.prefix_append q u⟩
          simp only [List.length_append, hu_len]; omega
        rw [List.append_assoc] at hxu
        exact Set.mem_biUnion hqu_mem hxu
      · right
        exact hH_sub hbad
    have hHit_sum : volume (⋃ t ∈ Hit, rvTruncCone π₀ (p ++ t)) =
        ∑ t ∈ Hit, volume (rvTruncCone π₀ (p ++ t)) :=
      measure_biUnion_finset
        ((isPrefixFree_pairwiseDisjoint hπ₀ hn p (isPrefixFree_allPaths D)).subset
          (Finset.filter_subset _ _))
        fun t _ ↦ (isOpen_rvTruncCone hπ₀ hn _).measurableSet
    rw [← hHit_sum]
    calc volume (⋃ q ∈ F, rvTruncCone π₀ (p ++ q))
        ≤ volume ((⋃ t ∈ Hit, rvTruncCone π₀ (p ++ t)) ∪
            ⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_mono hsub
      _ ≤ volume (⋃ t ∈ Hit, rvTruncCone π₀ (p ++ t)) +
            volume (⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_union_le _ _
      _ = volume (⋃ t ∈ Hit, rvTruncCone π₀ (p ++ t)) := by rw [hH_null, add_zero]
  have hsum_split : ∑ t ∈ Hit, volume (rvTruncCone π₀ (p ++ t)) +
      ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) = volume (rvTruncCone π₀ p) := by
    rw [Finset.sum_filter_add_sum_filter_not, volume_rvTruncCone_eq_sum_allPaths hn hπ₀ p D]
  have hMiss_le : ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) ≤
      ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p) := by
    have hV_eq : ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) +
        ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p) = volume (rvTruncCone π₀ p) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      have h1 : η / 2 + (1 - η / 2) = 1 := by ring
      rw [h1, ENNReal.ofReal_one, one_mul]
    have hineq : ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) +
        ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) ≤
        ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) +
        ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p) := by
      calc ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) +
            ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t))
          ≤ ∑ t ∈ Hit, volume (rvTruncCone π₀ (p ++ t)) +
            ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) := by
            gcongr; exact hF_vol.trans hF_le_Hit
        _ = volume (rvTruncCone π₀ p) := hsum_split
        _ = ENNReal.ofReal (η / 2) * volume (rvTruncCone π₀ p) +
            ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p) := hV_eq.symm
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_rvTruncCone_ne_top hπ₀ hn p))).mp hineq
  refine ⟨D, Miss, Finset.filter_subset _ _, fun t ht hnotM ↦ ?_, hMiss_le⟩
  have ht_Hit : t ∈ Hit := by
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    by_contra hno
    exact hnotM (Finset.mem_filter.mpr ⟨ht, hno⟩)
  exact hHit_in t ht_Hit

private lemma volume_ietPositiveCone_diff_rvHitSet_eq_zero {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {π₀ : PermPair (Fin n)} (hπ₀ : IsIrreduciblePermPair π₀) (N : ℕ) :
    volume (ietPositiveCone n ∩ (rvHitSet hn π₀ N)ᶜ) = 0 := by
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨H, _, hH_null, hH_sub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
  obtain ⟨η, hη_pos, hη_le, hdecay⟩ := exists_uniform_posHit_decay hn hπ₀
  have hiter : ∀ r : ℕ, ∀ p : List Bool, N ≤ p.length →
      volume (rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) ≤
        ENNReal.ofReal ((1 - η / 2) ^ r) * volume (rvTruncCone π₀ p) := by
    intro r
    induction r with
    | zero =>
      intro p _
      simp only [pow_zero, ENNReal.ofReal_one, one_mul]
      exact measure_mono Set.inter_subset_left
    | succ m ih =>
      intro p hpN
      obtain ⟨D, Miss, _, hHit_sub, hMiss_vol⟩ := hdecay N p hpN
      have hsub : rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ ⊆
          (⋃ t ∈ Miss, rvTruncCone π₀ (p ++ t) ∩ (rvHitSet hn π₀ N)ᶜ) ∪
            ⋃ i : ℕ, (H i : Set (Fin n → ℝ)) := by
        rintro x ⟨hxp, hxnot⟩
        rcases rvTruncCone_subset_allPaths_union hn hπ₀ p D hxp with hmem | hbad
        · left
          obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
          have htM : t ∈ Miss := by
            by_contra hnotM
            exact hxnot (hHit_sub t ht hnotM hxt)
          exact Set.mem_biUnion htM ⟨hxt, hxnot⟩
        · right
          exact hH_sub hbad
      calc volume (rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ)
          ≤ volume ((⋃ t ∈ Miss, rvTruncCone π₀ (p ++ t) ∩ (rvHitSet hn π₀ N)ᶜ) ∪
              ⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_mono hsub
        _ ≤ volume (⋃ t ∈ Miss, rvTruncCone π₀ (p ++ t) ∩ (rvHitSet hn π₀ N)ᶜ) +
              volume (⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_union_le _ _
        _ = volume (⋃ t ∈ Miss, rvTruncCone π₀ (p ++ t) ∩ (rvHitSet hn π₀ N)ᶜ) := by
            rw [hH_null, add_zero]
        _ ≤ ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t) ∩ (rvHitSet hn π₀ N)ᶜ) :=
            measure_biUnion_finset_le Miss _
        _ ≤ ∑ t ∈ Miss, ENNReal.ofReal ((1 - η / 2) ^ m) * volume (rvTruncCone π₀ (p ++ t)) := by
            refine Finset.sum_le_sum fun t _ ↦ ih (p ++ t) ?_
            simp only [List.length_append]; omega
        _ = ENNReal.ofReal ((1 - η / 2) ^ m) * ∑ t ∈ Miss, volume (rvTruncCone π₀ (p ++ t)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal ((1 - η / 2) ^ m) *
              (ENNReal.ofReal (1 - η / 2) * volume (rvTruncCone π₀ p)) := by gcongr
        _ = ENNReal.ofReal ((1 - η / 2) ^ (m + 1)) * volume (rvTruncCone π₀ p) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (by linarith) m), pow_succ]
  have hzero_p : ∀ p : List Bool, N ≤ p.length →
      volume (rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) = 0 := fun p hpN ↦ by
    have htend_real : Tendsto (fun r : ℕ ↦ (1 - η / 2) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have htend : Tendsto (fun r : ℕ ↦
        ENNReal.ofReal ((1 - η / 2) ^ r) * volume (rvTruncCone π₀ p)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ENNReal.ofReal 0 * volume (rvTruncCone π₀ p) := by simp
      rw [h0]
      exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0 |>.comp htend_real)
        (Or.inr (volume_rvTruncCone_ne_top hπ₀ hn p))
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun r ↦ hiter r p hpN)) bot_le
  have hzero_unit : volume (rvUnitSimplex n ∩ (rvHitSet hn π₀ N)ᶜ) = 0 := by
    have hsub : rvUnitSimplex n ∩ (rvHitSet hn π₀ N)ᶜ ⊆
        (⋃ p ∈ allPaths N, rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) ∪
          ⋃ i : ℕ, (H i : Set (Fin n → ℝ)) := by
      rintro x ⟨hxu, hxnot⟩
      have hxp : x ∈ rvTruncCone π₀ [] := by rwa [rvTruncCone_nil]
      rcases rvTruncCone_subset_allPaths_union hn hπ₀ [] N hxp with hmem | hbad
      · left
        obtain ⟨p, hp, hxp'⟩ := Set.mem_iUnion₂.mp hmem
        exact Set.mem_biUnion hp ⟨by simpa using hxp', hxnot⟩
      · right
        exact hH_sub hbad
    refine le_antisymm ?_ bot_le
    calc volume (rvUnitSimplex n ∩ (rvHitSet hn π₀ N)ᶜ)
        ≤ volume ((⋃ p ∈ allPaths N, rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) ∪
            ⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_mono hsub
      _ ≤ volume (⋃ p ∈ allPaths N, rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) +
            volume (⋃ i : ℕ, (H i : Set (Fin n → ℝ))) := measure_union_le _ _
      _ = volume (⋃ p ∈ allPaths N, rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) := by
          rw [hH_null, add_zero]
      _ ≤ ∑ p ∈ allPaths N, volume (rvTruncCone π₀ p ∩ (rvHitSet hn π₀ N)ᶜ) :=
          measure_biUnion_finset_le (allPaths N) _
      _ = 0 := Finset.sum_eq_zero fun p hp ↦ hzero_p p ((mem_allPaths_iff N p).mp hp).ge
  have hcone_sub : ietPositiveCone n ∩ (rvHitSet hn π₀ N)ᶜ ⊆
      ⋃ m : ℕ, ((m + 1 : ℝ) • (rvUnitSimplex n ∩ (rvHitSet hn π₀ N)ᶜ)) := by
    rintro l ⟨hl_pos, hl_not⟩
    let m : ℕ := Nat.floor (∑ i : Fin n, l i)
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hsum_lt : ∑ i : Fin n, l i < (m + 1 : ℝ) := Nat.lt_floor_add_one _
    refine Set.mem_iUnion.mpr ⟨m, (m + 1 : ℝ)⁻¹ • l,
      ⟨mem_rvUnitSimplex_iff.mpr ⟨fun j ↦ mul_pos (inv_pos.mpr hm_pos) (hl_pos j), ?_⟩, ?_⟩,
      smul_inv_smul₀ hm_pos.ne' l⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [inv_mul_lt_iff₀ hm_pos, mul_one]
      exact hsum_lt
    · intro hhit
      exact hl_not ((rvHitSet_smul_mem hn (inv_pos.mpr hm_pos)).mp hhit)
  refine measure_mono_null hcone_sub (measure_iUnion_null fun m ↦ ?_)
  rw [Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ))
    (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ)), hzero_unit, mul_zero]

end PositiveBlockRecurrence

/-! ### 2. Unified A.e. and Baire-Residual Unique Ergodicity -/

section UniqueErgodicityMain

private lemma isUniquelyErgodicIET_of_inducible_and_forall_rvHitSet {n : ℕ} [Nonempty (Fin n)]
    (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)} (hirr : IsIrreducibleIETPerm σ) {l : Fin n → ℝ}
    (hl : IsPosLengthVec l) (hind : IsInfinitelyRauzyInducible (stdPermPair σ) l)
    (hhit : ∀ N : ℕ, l ∈ rvHitSet hn (stdPermPair σ) N) :
    IsUniquelyErgodicIET σ l hl := by
  let π₀ := stdPermPair σ
  have hπ₀ : IsIrreduciblePermPair π₀ := hirr
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hblock_ex : ∀ N : ℕ, ∃ ab : ℕ × ℕ,
      N ≤ ab.1 ∧ ab.1 < ab.2 ∧ rauzyVeechCocycleMatrix ab.1 ab.2 π₀ l ∈ rvPosMats hn := by
    intro N
    obtain ⟨p₁, p₂, hp₁N, hp₂_pos, hmat_mem, hcone⟩ := hhit N
    obtain ⟨v, hv_pos, hlv⟩ := mem_rvCone_iff.mp hcone
    have horb := (rauzyVeechIter_of_rvPathMat_mulVec hπ₀ hm (p₁ ++ p₂) hv_pos).2.2.1
    rw [hlv, List.length_append] at horb
    have horb₁ : rvOrbitPath p₁.length π₀ l = p₁ := by
      have htake := rvOrbitPath_take_of_le (Nat.le_add_right p₁.length p₂.length) π₀ l
      rw [horb, List.take_left] at htake
      exact htake.symm
    have horb₂ : rvOrbitPath p₂.length (rauzyVeechPermIter p₁.length π₀ l)
        (rauzyVeechLenIter p₁.length π₀ l) = p₂ := by
      rw [rvOrbitPath_add, horb₁] at horb
      exact List.append_cancel_left horb
    have hperm₁ : rauzyVeechPermIter p₁.length π₀ l = rvPathPerm π₀ p₁ := by
      rw [← rvPathPerm_rvOrbitPath, horb₁]
    refine ⟨(p₁.length, p₁.length + p₂.length), hp₁N, by omega, ?_⟩
    rw [rauzyVeechCocycleMatrix_add_shift, ← rvPathMat_rvOrbitPath, horb₂, hperm₁]
    exact hmat_mem
  let nextBlock : ℕ → ℕ × ℕ := fun N ↦ Classical.choose (hblock_ex N)
  have hnext_spec : ∀ N : ℕ, N ≤ (nextBlock N).1 ∧ (nextBlock N).1 < (nextBlock N).2 ∧
      rauzyVeechCocycleMatrix (nextBlock N).1 (nextBlock N).2 π₀ l ∈ rvPosMats hn :=
    fun N ↦ Classical.choose_spec (hblock_ex N)
  let seq : ℕ → ℕ × ℕ := Nat.rec (nextBlock 0) fun _ prev ↦ nextBlock prev.2
  have hseq_lt : ∀ k : ℕ, (seq k).1 < (seq k).2 := fun k ↦ by
    cases k with
    | zero => exact (hnext_spec 0).2.1
    | succ r => exact (hnext_spec (seq r).2).2.1
  have hseq_step : ∀ k : ℕ, (seq k).2 ≤ (seq (k + 1)).1 := fun k ↦ (hnext_spec (seq k).2).1
  have hseq_mem : ∀ k : ℕ, rauzyVeechCocycleMatrix (seq k).1 (seq k).2 π₀ l ∈ rvPosMats hn := by
    intro k
    cases k with
    | zero => exact (hnext_spec 0).2.2
    | succ r => exact (hnext_spec (seq r).2).2.2
  have hseq_mono : ∀ i j : ℕ, i < j → (seq i).2 ≤ (seq j).1 := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    rw [hd]
    clear hij hd
    induction d with
    | zero => exact hseq_step i
    | succ r ih =>
      exact ih.trans ((hseq_lt (i + 1 + r)).le.trans (hseq_step (i + 1 + r)))
  have : Finite (rvPosMats hn) := (finite_rvPosMats hn).to_subtype
  let f : ℕ → rvPosMats hn := fun k ↦
    ⟨rauzyVeechCocycleMatrix (seq k).1 (seq k).2 π₀ l, hseq_mem k⟩
  obtain ⟨M, hM_inf⟩ := Finite.exists_infinite_fiber f
  have hM_set : (f ⁻¹' {M}).Infinite := Set.infinite_coe_iff.mp hM_inf
  let nextIdx : ℕ → ℕ := fun m ↦ Classical.choose (hM_set.exists_gt m)
  have hnextIdx_mem : ∀ m : ℕ, nextIdx m ∈ f ⁻¹' {M} :=
    fun m ↦ (Classical.choose_spec (hM_set.exists_gt m)).1
  have hnextIdx_gt : ∀ m : ℕ, m < nextIdx m :=
    fun m ↦ (Classical.choose_spec (hM_set.exists_gt m)).2
  let φ : ℕ → ℕ := Nat.rec (nextIdx 0) fun _ prev ↦ nextIdx prev
  have hφ_mem : ∀ k : ℕ, f (φ k) = M := fun k ↦ by
    cases k with
    | zero => exact Set.mem_singleton_iff.mp (hnextIdx_mem 0)
    | succ r => exact Set.mem_singleton_iff.mp (hnextIdx_mem (φ r))
  have hφ_lt : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦ hnextIdx_gt (φ k)
  rw [isUniquelyErgodicIET_iff, ietEquiv_toFun_eq]
  exact isUniquelyErgodic_ietRestrictedMap_of_pos_cocycle hπ₀ hm hind
    (one_le_of_mem_rvPosMats hn M.2)
    (fun k ↦ hseq_lt (φ k))
    (fun k ↦ hseq_mono (φ k) (φ (k + 1)) (hφ_lt k))
    (fun k ↦ congrArg Subtype.val (hφ_mem k))

/-- For every `n ≥ 2` and irreducible permutation `σ`, Lebesgue almost every positive length vector
yields a uniquely ergodic interval exchange transformation. -/
theorem ae_isUniquelyErgodicIET_of_isIrreducibleIETPerm {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hirr : IsIrreducibleIETPerm σ) :
    ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, IsUniquelyErgodicIET σ l hl := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let π₀ := stdPermPair σ
  have hπ₀ : IsIrreduciblePermPair π₀ := hirr
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨H, _, hH_null, hH_sub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
  have hae_ind : ∀ᵐ l : Fin n → ℝ ∂volume,
      ∀ hl : IsPosLengthVec l, IsInfinitelyRauzyInducible π₀ l := by
    rw [eventually_iff, mem_ae_iff]
    refine measure_mono_null (fun l hl ↦ ?_) hH_null
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hl
    obtain ⟨hpos, hnot⟩ := hl
    exact hH_sub ⟨hpos, hnot⟩
  have hae_hit : ∀ N : ℕ, ∀ᵐ l : Fin n → ℝ ∂volume,
      ∀ hl : IsPosLengthVec l, l ∈ rvHitSet hn π₀ N := fun N ↦ by
    rw [eventually_iff, mem_ae_iff]
    have heq : ({l : Fin n → ℝ | ∀ _ : IsPosLengthVec l, l ∈ rvHitSet hn π₀ N})ᶜ =
        ietPositiveCone n ∩ (rvHitSet hn π₀ N)ᶜ := by
      ext l
      simp [mem_ietPositiveCone_iff]
    rw [heq]
    exact volume_ietPositiveCone_diff_rvHitSet_eq_zero hn hπ₀ N
  filter_upwards [hae_ind, ae_all_iff.mpr hae_hit] with l hind hhit hl
  exact isUniquelyErgodicIET_of_inducible_and_forall_rvHitSet hn hirr hl (hind hl)
    (fun N ↦ hhit N hl)

/-- For every `n ≥ 2` and irreducible permutation `σ`, the set of uniquely ergodic positive length
vectors is Baire residual in `ietPositiveCone n`. -/
theorem uniquelyErgodic_mem_residual_of_isIrreducibleIETPerm {n : ℕ} (hn : 2 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hirr : IsIrreducibleIETPerm σ) :
    {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.1 l.2} ∈ residual (ietPositiveCone n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let π₀ := stdPermPair σ
  have hπ₀ : IsIrreduciblePermPair π₀ := hirr
  have hm : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨H, hH_proper, _, hH_sub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ₀ hm
  have hH_res : (⋂ i : ℕ, {l : ietPositiveCone n | l.1 ∉ (H i : Set (Fin n → ℝ))}) ∈
      residual (ietPositiveCone n) := by
    refine countable_iInter_mem.mpr fun i ↦ residual_of_dense_open ?_ ?_
    · have heq : {l : ietPositiveCone n | l.1 ∉ (H i : Set (Fin n → ℝ))} =
          Subtype.val ⁻¹' (H i : Set (Fin n → ℝ))ᶜ := rfl
      rw [heq]
      exact (Submodule.isClosed_of_finiteDimensional (H i)).isOpen_compl.preimage
        continuous_subtype_val
    · refine dense_ietPositiveCone_of_ae_volume
        (P := fun l _ ↦ l ∉ (H i : Set (Fin n → ℝ))) ?_
      rw [eventually_iff, mem_ae_iff]
      refine measure_mono_null (fun l hl ↦ ?_)
        (Measure.addHaar_submodule volume (H i) (hH_proper i))
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hl
      exact hl.2
  have hind_res : {l : ietPositiveCone n | IsInfinitelyRauzyInducible π₀ l.1} ∈
      residual (ietPositiveCone n) := by
    refine mem_of_superset hH_res fun l hl ↦ ?_
    by_contra hnot
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hH_sub ⟨l.2, hnot⟩)
    exact (Set.mem_iInter.mp hl i) hi
  have hhit_res : ∀ N : ℕ, {l : ietPositiveCone n | l.1 ∈ rvHitSet hn π₀ N} ∈
      residual (ietPositiveCone n) := fun N ↦ by
    refine residual_of_dense_open ?_ ?_
    · exact (isOpen_rvHitSet hn hπ₀ N).preimage continuous_subtype_val
    · refine dense_ietPositiveCone_of_ae_volume (P := fun l _ ↦ l ∈ rvHitSet hn π₀ N) ?_
      rw [eventually_iff, mem_ae_iff]
      have heq : ({l : Fin n → ℝ | ∀ _ : IsPosLengthVec l, l ∈ rvHitSet hn π₀ N})ᶜ =
          ietPositiveCone n ∩ (rvHitSet hn π₀ N)ᶜ := by
        ext l
        simp [mem_ietPositiveCone_iff]
      rw [heq]
      exact volume_ietPositiveCone_diff_rvHitSet_eq_zero hn hπ₀ N
  refine mem_of_superset (inter_mem hind_res (countable_iInter_mem.mpr hhit_res)) ?_
  rintro l ⟨hind, hhit⟩
  exact isUniquelyErgodicIET_of_inducible_and_forall_rvHitSet hn hirr l.2 hind
    (fun N ↦ Set.mem_iInter.mp hhit N)

end UniqueErgodicityMain

end Dynamics
