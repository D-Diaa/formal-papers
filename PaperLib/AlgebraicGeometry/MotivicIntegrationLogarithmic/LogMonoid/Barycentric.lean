module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# Barycentric Star-Subdivision of the Open Positive Tropical Orthant

This module provides the standalone combinatorial bijection `barycentricInteriorEquiv` decomposing
strictly positive integer weight vectors `k : I → ℕ` on a nonempty finite index set `I` into their
nonempty argmin stratum `S = {i : I | k i = min_j k j}`, their positive minimal coordinate
`m = min_j k j > 0` along the barycentric ray `m • 1_I`, and their residual boundary vector
`k' = k - m • 1_I` vanishing on `S` and strictly positive outside `S`.

## Main declarations

- `barycentricInteriorEquiv`: barycentric star-subdivision equivalence decomposing
  `{k : I → ℕ // ∀ i, 0 < k i}` by argmin stratum, minimal ray multiplicity, and residual vector.
- `barycentricInteriorEquiv_symm_apply`, `barycentricInteriorEquiv_min_eq`,
  `barycentricInteriorEquiv_residual_apply`, `barycentricInteriorEquiv_min_add_residual`,
  `barycentricInteriorEquiv_min_le`, `mem_barycentricInteriorEquiv_support_iff`: simp and evaluation
  API for `barycentricInteriorEquiv`.
- `barycentricInteriorEquiv_finTwo_witness`: explicit `[Nontrivial]` decomposition witness on
  `Fin 2`.
-/

@[expose] public section

section BarycentricInterior

private lemma barycentricSigma_ext {I : Type*}
    {p q : Σ S : {S : Finset I // S.Nonempty},
      {m : ℕ // 0 < m} ×
        {k' : I → ℕ // (∀ i ∈ S.1, k' i = 0) ∧ (∀ i ∉ S.1, 0 < k' i)}}
    (hS : p.1.1 = q.1.1) (hm : p.2.1.1 = q.2.1.1) (hk' : p.2.2.1 = q.2.2.1) :
    p = q := by
  rcases p with ⟨⟨S₁, hS₁⟩, ⟨m₁, hm₁⟩, ⟨k₁, hk₁⟩⟩
  rcases q with ⟨⟨S₂, hS₂⟩, ⟨m₂, hm₂⟩, ⟨k₂, hk₂⟩⟩
  dsimp only at hS hm hk'
  subst hS hm hk'
  rfl

/-- **Barycentric star-subdivision bijection on the interior tropical orthant**: every strictly
positive integer vector `k : I → ℕ` (`∀ i, 0 < k i`) on a nonempty finite index set `I` decomposes
uniquely into:
1. the nonempty argmin stratum `S = {i : I | k i = min_j k j}` (`{S : Finset I // S.Nonempty}`),
2. the positive minimal coordinate `m = min_j k j > 0` along the barycentric ray `m • 1_I`, and
3. the residual boundary vector `k' = k - m • 1_I` vanishing on `S` and strictly positive outside
   `S`, so that `k i = m + k' i` for every `i : I`. -/
noncomputable def barycentricInteriorEquiv {I : Type*} [Fintype I] [Nonempty I] :
    {k : I → ℕ // ∀ i, 0 < k i} ≃
      Σ S : {S : Finset I // S.Nonempty},
        {m : ℕ // 0 < m} ×
          {k' : I → ℕ // (∀ i ∈ S.1, k' i = 0) ∧ (∀ i ∉ S.1, 0 < k' i)} where
  toFun k :=
    let m : ℕ := (Finset.univ.image k.1).min' (Finset.univ_nonempty.image k.1)
    let S : Finset I :=
      @Finset.filter I (fun i ↦ k.1 i = m) (Classical.decPred _) Finset.univ
    ⟨⟨S, by
      rcases Finset.mem_image.mp
          (Finset.min'_mem (Finset.univ.image k.1) (Finset.univ_nonempty.image k.1)) with
        ⟨i₀, hi₀_univ, hi₀⟩
      exact ⟨i₀, @Finset.mem_filter I _ (Classical.decPred _) _ _ |>.mpr ⟨hi₀_univ, hi₀⟩⟩⟩,
     ⟨m, by
      rcases Finset.mem_image.mp
          (Finset.min'_mem (Finset.univ.image k.1) (Finset.univ_nonempty.image k.1)) with
        ⟨i₀, _, hi₀⟩
      change 0 < (Finset.univ.image k.1).min' (Finset.univ_nonempty.image k.1)
      rw [← hi₀]
      exact k.2 i₀⟩,
     ⟨fun i ↦ k.1 i - m,
      ⟨fun i hi ↦ by
        have hik : k.1 i = m :=
          (@Finset.mem_filter I _ (Classical.decPred _) _ _ |>.mp hi).2
        exact Nat.sub_eq_zero_of_le hik.le,
       fun i hi ↦ by
        have hle : m ≤ k.1 i :=
          Finset.min'_le (Finset.univ.image k.1) (k.1 i)
            (Finset.mem_image_of_mem k.1 (Finset.mem_univ i))
        have hne : m ≠ k.1 i := fun h ↦
          hi (@Finset.mem_filter I _ (Classical.decPred _) _ _ |>.mpr
            ⟨Finset.mem_univ i, h.symm⟩)
        exact Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne)⟩⟩⟩
  invFun p :=
    ⟨fun i ↦ p.2.1.1 + p.2.2.1 i, fun i ↦ Nat.add_pos_left p.2.1.2 (p.2.2.1 i)⟩
  left_inv k := by
    ext i
    exact Nat.add_sub_of_le
      (Finset.min'_le (Finset.univ.image k.1) (k.1 i)
        (Finset.mem_image_of_mem k.1 (Finset.mem_univ i)))
  right_inv := by
    rintro ⟨⟨S, hS⟩, ⟨m, hm⟩, ⟨k', hk'0, hk'pos⟩⟩
    have hmin :
        (Finset.univ.image (fun i ↦ m + k' i)).min'
          (Finset.univ_nonempty.image (fun i ↦ m + k' i)) = m := by
      apply le_antisymm
      · obtain ⟨i₀, hi₀⟩ := hS
        have hle :
            (Finset.univ.image (fun i ↦ m + k' i)).min'
              (Finset.univ_nonempty.image (fun i ↦ m + k' i)) ≤ m + k' i₀ :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
        rwa [hk'0 i₀ hi₀, add_zero] at hle
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact Nat.le_add_right m (k' i)
    refine barycentricSigma_ext ?_ hmin ?_
    · ext i
      dsimp only
      rw [@Finset.mem_filter I _ (Classical.decPred _)]
      simp only [Finset.mem_univ, true_and, hmin]
      refine ⟨fun h ↦ by_contra fun hiS ↦ ?_, fun hiS ↦ by rw [hk'0 i hiS, add_zero]⟩
      have hpos := hk'pos i hiS
      omega
    · ext i
      dsimp only
      rw [hmin, Nat.add_sub_cancel_left]

/-- Inverse evaluation of `barycentricInteriorEquiv`: reconstructing the interior vector at `i` adds
the barycentric ray multiplicity `m` and the residual coordinate `k' i`. -/
@[simp, grind =]
theorem barycentricInteriorEquiv_symm_apply {I : Type*} [Fintype I] [Nonempty I]
    (p : Σ S : {S : Finset I // S.Nonempty},
      {m : ℕ // 0 < m} × {k' : I → ℕ // (∀ i ∈ S.1, k' i = 0) ∧ (∀ i ∉ S.1, 0 < k' i)})
    (i : I) : ((barycentricInteriorEquiv.symm p).1 i) = p.2.1.1 + p.2.2.1 i := rfl

/-- Forward minimal coordinate of `barycentricInteriorEquiv`: `m = min_j k j`. -/
theorem barycentricInteriorEquiv_min_eq {I : Type*} [Fintype I] [Nonempty I]
    (k : {k : I → ℕ // ∀ i, 0 < k i}) :
    (barycentricInteriorEquiv k).2.1.1 =
      (Finset.univ.image k.1).min' (Finset.univ_nonempty.image k.1) :=
  rfl

/-- Forward residual coordinate of `barycentricInteriorEquiv`: `k' i = k i - m`. -/
@[grind =]
theorem barycentricInteriorEquiv_residual_apply {I : Type*} [Fintype I] [Nonempty I]
    (k : {k : I → ℕ // ∀ i, 0 < k i}) (i : I) :
    (barycentricInteriorEquiv k).2.2.1 i = k.1 i - (barycentricInteriorEquiv k).2.1.1 := rfl

/-- Barycentric coordinate decomposition: `m + k' i = k i` for every `i : I`. -/
@[simp]
theorem barycentricInteriorEquiv_min_add_residual {I : Type*} [Fintype I] [Nonempty I]
    (k : {k : I → ℕ // ∀ i, 0 < k i}) (i : I) :
    (barycentricInteriorEquiv k).2.1.1 + (barycentricInteriorEquiv k).2.2.1 i = k.1 i :=
  congrFun (congrArg Subtype.val (barycentricInteriorEquiv.symm_apply_apply k)) i

/-- The barycentric ray coordinate `m = (barycentricInteriorEquiv k).2.1.1` is a lower bound for
every coordinate `k i`. -/
theorem barycentricInteriorEquiv_min_le {I : Type*} [Fintype I] [Nonempty I]
    (k : {k : I → ℕ // ∀ i, 0 < k i}) (i : I) :
    (barycentricInteriorEquiv k).2.1.1 ≤ k.1 i :=
  Finset.min'_le (Finset.univ.image k.1) (k.1 i)
    (Finset.mem_image_of_mem k.1 (Finset.mem_univ i))

/-- An index `i : I` belongs to the argmin stratum `(barycentricInteriorEquiv k).1.1` if and only if
`k i` attains the minimal coordinate `(barycentricInteriorEquiv k).2.1.1`. -/
@[simp, grind =]
theorem mem_barycentricInteriorEquiv_support_iff {I : Type*} [Fintype I] [Nonempty I]
    (k : {k : I → ℕ // ∀ i, 0 < k i}) (i : I) :
    i ∈ (barycentricInteriorEquiv k).1.1 ↔ k.1 i = (barycentricInteriorEquiv k).2.1.1 := by
  change i ∈ @Finset.filter I _ (Classical.decPred _) Finset.univ ↔ _
  rw [@Finset.mem_filter I _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

/-- Explicit `[Nontrivial]` positive witness on `Fin 2`: under `barycentricInteriorEquiv`, the
strictly positive weight vector `k = ![2, 5]` decomposes into argmin stratum `{0}`, barycentric ray
multiplicity `2`, and residual boundary vector `![0, 3]`. -/
theorem barycentricInteriorEquiv_finTwo_witness :
    let k : {k : Fin 2 → ℕ // ∀ i, 0 < k i} :=
      ⟨![2, 5], Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
    (barycentricInteriorEquiv k).1.1 = {(0 : Fin 2)} ∧
      (barycentricInteriorEquiv k).2.1.1 = 2 ∧
      (barycentricInteriorEquiv k).2.2.1 = ![0, 3] := by
  intro k
  let p : Σ S : {S : Finset (Fin 2) // S.Nonempty},
      {m : ℕ // 0 < m} ×
        {k' : Fin 2 → ℕ // (∀ i ∈ S.1, k' i = 0) ∧ (∀ i ∉ S.1, 0 < k' i)} :=
    ⟨⟨{0}, Finset.singleton_nonempty 0⟩, ⟨2, by omega⟩,
      ⟨![0, 3],
        ⟨fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; rfl,
         fun i hi ↦ by
          match i with
          | ⟨0, _⟩ => exact absurd (Finset.mem_singleton_self 0) hi
          | ⟨1, _⟩ => exact Nat.zero_lt_succ 2⟩⟩⟩
  have hpk : barycentricInteriorEquiv.symm p = k := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hkp : barycentricInteriorEquiv k = p := by
    rw [← hpk, Equiv.apply_symm_apply]
  rw [hkp]
  exact ⟨rfl, rfl, rfl⟩

end BarycentricInterior
