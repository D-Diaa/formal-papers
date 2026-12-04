module

public import PaperLib.AlgebraicTopology.SimplicialSet.MinimalKan
public import PaperLib.CategoryTheory.HigherToposAlgebra.RealizationCW
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.Topology.Category.TopCat.MappingSpace

/-!
# Finite Product and Pullback Realization of Simplicial Sets

This module proves that geometric realization `SSet.toTop` commutes with finite products and
pullbacks along finite simplicial sets, yielding explicit homeomorphisms `SSet.toTopProdHomeo`,
`SSet.toTopPullbackHomeo`, and `SSet.sfToTopFibHomeo`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology HomotopicalAlgebra

universe u

namespace SSet

section ProductPullback

/-- Canonical comparison map `|X ⊗ Y| ⟶ |X| ⊗ |Y|`. -/
noncomputable def toTopProdMap (X Y : SSet.{u}) : |X ⊗ Y| ⟶ |X| ⊗ |Y| :=
  lift (toTop.map (fst X Y)) (toTop.map (snd X Y))

private lemma stdSimplex_weights_map_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (w : StdSimplex ℝ α) (j : β) :
    (StdSimplex.map f w).weights j = ∑ k ∈ Finset.univ.filter (fun k ↦ f k = j), w.weights k := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Finsupp.single_apply]

private lemma exists_stdSimplex_prod_lift (p q : ℕ)
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    ∃ (d : ℕ) (a : ⦋d⦌ ⟶ ⦋p⦌) (b : ⦋d⦌ ⟶ ⦋q⦌) (u : StdSimplex ℝ (Fin (d + 1))),
      StdSimplex.map a u = s ∧ StdSimplex.map b u = t := by
  suffices h : ∀ N p q, p + q = N → ∀ (s : StdSimplex ℝ (Fin (p + 1)))
      (t : StdSimplex ℝ (Fin (q + 1))),
      ∃ (d : ℕ) (a : ⦋d⦌ ⟶ ⦋p⦌) (b : ⦋d⦌ ⟶ ⦋q⦌) (u : StdSimplex ℝ (Fin (d + 1))),
        StdSimplex.map a u = s ∧ StdSimplex.map b u = t from h (p + q) p q rfl s t
  intro N
  induction N with
  | zero =>
    intro p q hpq s t
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    exact ⟨0, 𝟙 _, 𝟙 _, s, by simp, Subsingleton.elim _ _⟩
  | succ N ih =>
    intro p q hpq s t
    cases p with
    | zero =>
      refine ⟨q, SimplexCategory.const ⦋q⦌ ⦋0⦌ 0, 𝟙 ⦋q⦌, t, Subsingleton.elim _ _, by simp⟩
    | succ p =>
      cases q with
      | zero =>
        refine ⟨p + 1, 𝟙 ⦋p + 1⦌, SimplexCategory.const ⦋p + 1⦌ ⦋0⦌ 0, s,
          by simp, Subsingleton.elim _ _⟩
      | succ q =>
        have step {p' q' : ℕ} (hpq' : p' + (q' + 1) = N)
            (s' : StdSimplex ℝ (Fin (p' + 2))) (t' : StdSimplex ℝ (Fin (q' + 2)))
            (hle : s'.weights 0 ≤ t'.weights 0) :
            ∃ (d : ℕ) (a : ⦋d⦌ ⟶ ⦋p' + 1⦌) (b : ⦋d⦌ ⟶ ⦋q' + 1⦌)
              (u : StdSimplex ℝ (Fin (d + 1))),
              StdSimplex.map a u = s' ∧ StdSimplex.map b u = t' := by
          by_cases h1 : s'.weights 0 = 1
          · have ht1 : t'.weights 0 = 1 := le_antisymm (t'.weights_apply_le_one 0) (h1 ▸ hle)
            refine ⟨0, SimplexCategory.const ⦋0⦌ ⦋p' + 1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋q' + 1⦌ 0,
              StdSimplex.single 0, ?_, ?_⟩
            · ext i
              rw [StdSimplex.map_single]
              change (Finsupp.single (0 : Fin (p' + 2)) (1 : ℝ)) i = s'.weights i
              by_cases hi : i = 0
              · subst hi; simp [h1]
              · have h0 : s'.weights i = 0 := by
                  have hsum := s'.total_of_fintype
                  rw [Fin.sum_univ_succ, h1] at hsum
                  have htail : ∑ k : Fin (p' + 1), s'.weights k.succ = 0 := by linarith
                  obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
                  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ s'.weights_nonneg _).1
                    htail k (Finset.mem_univ k)
                simp [Ne.symm hi, h0]
            · ext j
              rw [StdSimplex.map_single]
              change (Finsupp.single (0 : Fin (q' + 2)) (1 : ℝ)) j = t'.weights j
              by_cases hj : j = 0
              · subst hj; simp [ht1]
              · have h0 : t'.weights j = 0 := by
                  have hsum := t'.total_of_fintype
                  rw [Fin.sum_univ_succ, ht1] at hsum
                  have htail : ∑ k : Fin (q' + 1), t'.weights k.succ = 0 := by linarith
                  obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
                  exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ t'.weights_nonneg _).1
                    htail k (Finset.mem_univ k)
                simp [Ne.symm hj, h0]
          · have hlt : s'.weights 0 < 1 := lt_of_le_of_ne (s'.weights_apply_le_one 0) h1
            have hrem : 0 < 1 - s'.weights 0 := sub_pos.2 hlt
            let s1 : StdSimplex ℝ (Fin (p' + 1)) :=
              { weights := Finsupp.equivFunOnFinite.symm fun i ↦
                  s'.weights i.succ / (1 - s'.weights 0)
                nonneg := fun i ↦ div_nonneg (s'.weights_nonneg _) hrem.le
                total := by
                  rw [Finsupp.sum_fintype _ _ (by simp)]
                  change ∑ i : Fin (p' + 1), s'.weights i.succ / (1 - s'.weights 0) = 1
                  rw [← Finset.sum_div]
                  have hsum := s'.total_of_fintype
                  rw [Fin.sum_univ_succ] at hsum
                  rw [show ∑ i : Fin (p' + 1), s'.weights i.succ = 1 - s'.weights 0 by linarith,
                    div_self hrem.ne'] }
            let ft1 : Fin (q' + 2) → ℝ :=
              Fin.cases ((t'.weights 0 - s'.weights 0) / (1 - s'.weights 0))
                fun k ↦ t'.weights k.succ / (1 - s'.weights 0)
            let t1 : StdSimplex ℝ (Fin (q' + 2)) :=
              { weights := Finsupp.equivFunOnFinite.symm ft1
                nonneg := fun j ↦ by
                  change 0 ≤ ft1 j
                  refine Fin.cases (div_nonneg (sub_nonneg.2 hle) hrem.le)
                    (fun k ↦ div_nonneg (t'.weights_nonneg _) hrem.le) j
                total := by
                  rw [Finsupp.sum_fintype _ _ (by simp)]
                  change ∑ j : Fin (q' + 2), ft1 j = 1
                  rw [Fin.sum_univ_succ]
                  simp only [ft1, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div, ← add_div]
                  have hsum := t'.total_of_fintype
                  rw [Fin.sum_univ_succ] at hsum
                  rw [show (t'.weights 0 - s'.weights 0) + ∑ k : Fin (q' + 1), t'.weights k.succ =
                    1 - s'.weights 0 by linarith, div_self hrem.ne'] }
            obtain ⟨d, a1, b1, u1, ha1, hb1⟩ := ih p' (q' + 1) hpq' s1 t1
            let a : ⦋d + 1⦌ ⟶ ⦋p' + 1⦌ := SimplexCategory.Hom.mk
              ⟨Fin.cases 0 fun k ↦ (a1.toOrderHom k).succ, by
                intro x y
                refine Fin.cases (fun _ ↦ by simp) (fun x' ↦ Fin.cases
                  (fun hxy ↦ (Nat.not_lt_zero _ hxy).elim)
                  (fun y' hxy ↦ Fin.succ_le_succ_iff.2
                    (a1.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hxy))) y) x⟩
            let b : ⦋d + 1⦌ ⟶ ⦋q' + 1⦌ := SimplexCategory.Hom.mk
              ⟨Fin.cases 0 fun k ↦ b1.toOrderHom k, by
                intro x y
                refine Fin.cases (fun _ ↦ by simp) (fun x' ↦ Fin.cases
                  (fun hxy ↦ (Nat.not_lt_zero _ hxy).elim)
                  (fun y' hxy ↦ b1.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hxy)) y) x⟩
            let fu : Fin (d + 2) → ℝ :=
              Fin.cases (s'.weights 0) fun r ↦ (1 - s'.weights 0) * u1.weights r
            let u : StdSimplex ℝ (Fin (d + 2)) :=
              { weights := Finsupp.equivFunOnFinite.symm fu
                nonneg := fun k ↦ by
                  change 0 ≤ fu k
                  refine Fin.cases (s'.weights_nonneg 0)
                    (fun r ↦ mul_nonneg hrem.le (u1.weights_nonneg r)) k
                total := by
                  rw [Finsupp.sum_fintype _ _ (by simp)]
                  change ∑ k : Fin (d + 2), fu k = 1
                  rw [Fin.sum_univ_succ]
                  simp only [fu, Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum,
                    u1.total_of_fintype, mul_one]
                  ring }
            have ha0 : a (0 : Fin (d + 2)) = 0 := rfl
            have haS (k : Fin (d + 1)) : a k.succ = (a1 k).succ := rfl
            have hb0 : b (0 : Fin (d + 2)) = 0 := rfl
            have hbS (k : Fin (d + 1)) : b k.succ = b1 k := rfl
            have hu0 : u.weights 0 = s'.weights 0 := rfl
            have huS (k : Fin (d + 1)) : u.weights k.succ = (1 - s'.weights 0) * u1.weights k := rfl
            refine ⟨d + 1, a, b, u, ?_, ?_⟩
            · ext i
              rw [stdSimplex_weights_map_eq_sum, Finset.sum_filter, Fin.sum_univ_succ]
              refine Fin.cases ?_ (fun i' ↦ ?_) i
              · simp [ha0, haS, hu0, Fin.succ_ne_zero]
              · have h0 : a (0 : Fin (d + 2)) ≠ i'.succ := by
                  rw [ha0]; exact (Fin.succ_ne_zero i').symm
                simp only [h0, ↓reduceIte, zero_add]
                have hterm : ∀ k : Fin (d + 1),
                    (if a k.succ = i'.succ then u.weights k.succ else 0) =
                    (1 - s'.weights 0) * (if a1 k = i' then u1.weights k else 0) := by
                  intro k
                  rw [haS, huS]
                  simp only [Fin.succ_inj]
                  by_cases hk : a1 k = i' <;> simp [hk]
                simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
                have h1' := congrArg (fun x : StdSimplex ℝ (Fin (p' + 1)) ↦ x.weights i') ha1
                rw [stdSimplex_weights_map_eq_sum] at h1'
                rw [h1']
                change (1 - s'.weights 0) * (s'.weights i'.succ / (1 - s'.weights 0)) = _
                exact mul_div_cancel₀ _ hrem.ne'
            · ext j
              rw [stdSimplex_weights_map_eq_sum, Finset.sum_filter, Fin.sum_univ_succ]
              have hterm : ∀ k : Fin (d + 1),
                  (if b k.succ = j then u.weights k.succ else 0) =
                  (1 - s'.weights 0) * (if b1 k = j then u1.weights k else 0) := by
                intro k
                rw [hbS, huS]
                by_cases hk : b1 k = j <;> simp [hk]
              simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_filter]
              have h1' := congrArg (fun x : StdSimplex ℝ (Fin (q' + 2)) ↦ x.weights j) hb1
              rw [stdSimplex_weights_map_eq_sum] at h1'
              rw [h1']
              refine Fin.cases ?_ (fun j' ↦ ?_) j
              · rw [hb0, hu0]
                simp only [↓reduceIte]
                change s'.weights 0 +
                  (1 - s'.weights 0) * ((t'.weights 0 - s'.weights 0) / (1 - s'.weights 0)) = _
                rw [mul_div_cancel₀ _ hrem.ne']
                ring
              · have h0 : b (0 : Fin (d + 2)) ≠ j'.succ := by
                  rw [hb0]; exact (Fin.succ_ne_zero j').symm
                simp only [h0, ↓reduceIte, zero_add]
                change (1 - s'.weights 0) * (t'.weights j'.succ / (1 - s'.weights 0)) = _
                exact mul_div_cancel₀ _ hrem.ne'
        by_cases hle : s.weights 0 ≤ t.weights 0
        · exact step (by omega) s t hle
        · obtain ⟨d, b, a, u, hb, ha⟩ := step (by omega) t s (le_of_not_ge hle)
          exact ⟨d, a, b, u, ha, hb⟩

/-- Comonotonic uniqueness (Fréchet–Hoeffding): a distribution supported on a chain in
`Fin (p + 1) × Fin (q + 1)` is uniquely determined by its two marginals. -/
private lemma prodStdSimplex_map_eq_of_marginals {p q n₁ n₂ : ℕ}
    {x₁ : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n₁⦌} {x₂ : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n₂⦌}
    {w₁ : StdSimplex ℝ (Fin (n₁ + 1))} {w₂ : StdSimplex ℝ (Fin (n₂ + 1))}
    (h1 : StdSimplex.map (stdSimplex.objEquiv x₁.1) w₁ =
      StdSimplex.map (stdSimplex.objEquiv x₂.1) w₂)
    (h2 : StdSimplex.map (stdSimplex.objEquiv x₁.2) w₁ =
      StdSimplex.map (stdSimplex.objEquiv x₂.2) w₂) :
    StdSimplex.map (prodStdSimplex.objEquiv x₁) w₁ =
      StdSimplex.map (prodStdSimplex.objEquiv x₂) w₂ := by
  let μ₁ := StdSimplex.map (prodStdSimplex.objEquiv x₁) w₁
  let μ₂ := StdSimplex.map (prodStdSimplex.objEquiv x₂) w₂
  have hcdf_eq {n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1)))
      (a : Fin (p + 1)) (b : Fin (q + 1)) :
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1 ≤ a ∧ ij.2 ≤ b),
          (StdSimplex.map (prodStdSimplex.objEquiv x) w).weights ij =
        min (∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i ≤ a),
              (StdSimplex.map (stdSimplex.objEquiv x.1) w).weights i)
            (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ j ≤ b),
              (StdSimplex.map (stdSimplex.objEquiv x.2) w).weights j) := by
    let S₁ := Finset.univ.filter (fun k : Fin (n + 1) ↦ (stdSimplex.objEquiv x.1) k ≤ a)
    let S₂ := Finset.univ.filter (fun k : Fin (n + 1) ↦ (stdSimplex.objEquiv x.2) k ≤ b)
    have hL : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1 ≤ a ∧ ij.2 ≤ b),
        (StdSimplex.map (prodStdSimplex.objEquiv x) w).weights ij =
        ∑ k ∈ S₁ ∩ S₂, w.weights k := by
      simp_rw [stdSimplex_weights_map_eq_sum]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, S₁, S₂]
        constructor
        · rintro ⟨ij, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨prodStdSimplex.objEquiv x k, ⟨h1, h2⟩, rfl⟩
      · intro ij₁ _ ij₂ _ hne
        exact Finset.disjoint_left.2 fun k hk₁ hk₂ ↦
          hne ((Finset.mem_filter.1 hk₁).2.symm.trans (Finset.mem_filter.1 hk₂).2)
    have hR1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + 1) ↦ i ≤ a),
        (StdSimplex.map (stdSimplex.objEquiv x.1) w).weights i = ∑ k ∈ S₁, w.weights k := by
      simp_rw [stdSimplex_weights_map_eq_sum]
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp [S₁]
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.2 fun k hk₁ hk₂ ↦
          hne ((Finset.mem_filter.1 hk₁).2.symm.trans (Finset.mem_filter.1 hk₂).2)
    have hR2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ j ≤ b),
        (StdSimplex.map (stdSimplex.objEquiv x.2) w).weights j = ∑ k ∈ S₂, w.weights k := by
      simp_rw [stdSimplex_weights_map_eq_sum]
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp [S₂]
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.2 fun k hk₁ hk₂ ↦
          hne ((Finset.mem_filter.1 hk₁).2.symm.trans (Finset.mem_filter.1 hk₂).2)
    rw [hL, hR1, hR2]
    have hcomp : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
      by_cases hsub : S₁ ⊆ S₂
      · exact Or.inl hsub
      · right
        rw [Finset.not_subset] at hsub
        obtain ⟨k₁, hk₁, hk₁'⟩ := hsub
        intro k₂ hk₂
        have hk₂_le : k₂ ≤ k₁ := by
          by_contra hlt
          have hle : k₁ ≤ k₂ := le_of_not_ge hlt
          have h2le : (stdSimplex.objEquiv x.2) k₁ ≤ b :=
            le_trans ((stdSimplex.objEquiv x.2).toOrderHom.monotone hle)
              (Finset.mem_filter.1 hk₂).2
          exact hk₁' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2le⟩)
        have h1le : (stdSimplex.objEquiv x.1) k₂ ≤ a :=
          le_trans ((stdSimplex.objEquiv x.1).toOrderHom.monotone hk₂_le)
            (Finset.mem_filter.1 hk₁).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1le⟩
    rcases hcomp with hsub | hsub
    · rw [Finset.inter_eq_left.2 hsub, min_eq_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ w.weights_nonneg _)]
    · rw [Finset.inter_eq_right.2 hsub, min_eq_right
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ w.weights_nonneg _)]
  have hcdf (a : Fin (p + 1)) (b : Fin (q + 1)) :
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1 ≤ a ∧ ij.2 ≤ b),
          μ₁.weights ij =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1 ≤ a ∧ ij.2 ≤ b),
          μ₂.weights ij := by
    rw [hcdf_eq x₁ w₁ a b, hcdf_eq x₂ w₂ a b, h1, h2]
  have hpt : ∀ (m : ℕ) (a : Fin (p + 1)) (b : Fin (q + 1)),
      a.1 + b.1 = m → μ₁.weights (a, b) = μ₂.weights (a, b) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b hab
      let B := Finset.univ.filter (fun ij : Fin (p + 1) × Fin (q + 1) ↦ ij.1 ≤ a ∧ ij.2 ≤ b)
      have hmem : (a, b) ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, le_rfl⟩
      have hsplit (μ : StdSimplex ℝ (Fin (p + 1) × Fin (q + 1))) :
          ∑ ij ∈ B, μ.weights ij = μ.weights (a, b) + ∑ ij ∈ B.erase (a, b), μ.weights ij :=
        (Finset.add_sum_erase B μ.weights hmem).symm
      have hrest : ∑ ij ∈ B.erase (a, b), μ₁.weights ij = ∑ ij ∈ B.erase (a, b), μ₂.weights ij := by
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hne : ij ≠ (a, b) := (Finset.mem_erase.1 hij).1
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (Finset.mem_erase.1 hij).2).2
        have hlt : ij.1.1 + ij.2.1 < m := by
          have h1' : ij.1.1 ≤ a.1 := h1
          have h2' : ij.2.1 ≤ b.1 := h2
          have hneq : ij.1.1 ≠ a.1 ∨ ij.2.1 ≠ b.1 := by
            by_contra hall
            push Not at hall
            exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
          omega
        exact ih (ij.1.1 + ij.2.1) hlt ij.1 ij.2 rfl
      have htot := hcdf a b
      rw [hsplit μ₁, hsplit μ₂, hrest] at htot
      linarith
  ext ⟨a, b⟩
  exact hpt (a.1 + b.1) a b rfl

private lemma isIso_toTopProdMap_stdSimplex (p q : ℕ) :
    IsIso (toTopProdMap (Δ[p] : SSet.{u}) Δ[q]) := by
  have hbij : Function.Bijective (toTopProdMap (Δ[p] : SSet.{u}) Δ[q]) := by
    have heval {n : ℕ} (x : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
        toTopProdMap Δ[p] Δ[q] (toTopObjMk x w) =
          (⦋p⦌.toTopHomeo.symm (StdSimplex.map (stdSimplex.objEquiv x.1) w),
            ⦋q⦌.toTopHomeo.symm (StdSimplex.map (stdSimplex.objEquiv x.2) w)) := by
      apply Prod.ext
      · change toTop.map (fst Δ[p] Δ[q]) (toTopObjMk x w) = _
        rw [toTop_map_toTopObjMk]
        have hx : (fst (Δ[p] : SSet.{u}) Δ[q]).app (op ⦋n⦌) x =
            (Δ[p] : SSet.{u}).map (stdSimplex.objEquiv x.1).op
              (stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) := by
          apply stdSimplex.objEquiv.injective
          change stdSimplex.objEquiv x.1 = stdSimplex.objEquiv x.1 ≫ 𝟙 ⦋p⦌
          rw [Category.comp_id]
        rw [hx, toTopObjMk_map, toTopObjMk_stdSimplex_eq]
      · change toTop.map (snd Δ[p] Δ[q]) (toTopObjMk x w) = _
        rw [toTop_map_toTopObjMk]
        have hx : (snd (Δ[p] : SSet.{u}) Δ[q]).app (op ⦋n⦌) x =
            (Δ[q] : SSet.{u}).map (stdSimplex.objEquiv x.2).op
              (stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
          apply stdSimplex.objEquiv.injective
          change stdSimplex.objEquiv x.2 = stdSimplex.objEquiv x.2 ≫ 𝟙 ⦋q⦌
          rw [Category.comp_id]
        rw [hx, toTopObjMk_map, toTopObjMk_stdSimplex_eq]
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
    · obtain ⟨σ₁, w₁, rfl⟩ := exists_toTopObjMk_nonDegenerate _ z₁
      obtain ⟨σ₂, w₂, rfl⟩ := exists_toTopObjMk_nonDegenerate _ z₂
      rw [heval, heval] at hz
      have h1 := ⦋p⦌.toTopHomeo.symm.injective (congrArg Prod.fst hz)
      have h2 := ⦋q⦌.toTopHomeo.symm.injective (congrArg Prod.snd hz)
      exact prodStdSimplex.toTopObjMk_eq_of_map_eq (prodStdSimplex_map_eq_of_marginals h1 h2)
    · obtain ⟨d, fa, fb, u, ha, hb⟩ :=
        exists_stdSimplex_prod_lift p q (⦋p⦌.toTopHomeo a) (⦋q⦌.toTopHomeo b)
      let x : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋d⦌ :=
        (stdSimplex.objEquiv.symm fa, stdSimplex.objEquiv.symm fb)
      refine ⟨toTopObjMk x u, ?_⟩
      rw [heval]
      simp [x, ha, hb]
      rfl
  have hfin : SSet.Finite ((Δ[p] : SSet.{u}) ⊗ Δ[q]) := by
    refine SSet.finite_of_hasDimensionLT _ (p + q + 1) fun i hi ↦ ?_
    exact Finite.of_injective (f := Subtype.val) Subtype.val_injective
  have hc : CompactSpace |((Δ[p] : SSet.{u}) ⊗ Δ[q])| := sf_compactSpace_toTop_fin _
  have ht2 : T2Space ↑(|(Δ[p] : SSet.{u})| ⊗ |(Δ[q] : SSet.{u})|) :=
    inferInstanceAs (T2Space (|(Δ[p] : SSet.{u})| × |(Δ[q] : SSet.{u})|))
  let e : ↑|((Δ[p] : SSet.{u}) ⊗ Δ[q])| ≃ₜ ↑(|(Δ[p] : SSet.{u})| ⊗ |(Δ[q] : SSet.{u})|) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
      (toTopProdMap (Δ[p] : SSet.{u}) Δ[q]).hom.continuous
  refine ⟨⟨(TopCat.isoOfHomeo e).inv, ?_, ?_⟩⟩
  · ext x; exact e.symm_apply_apply x
  · apply TopCat.hom_ext; ext x; exact e.apply_symm_apply x

private lemma isIso_natTrans_of_isIso_stdSimplex {F G : SSet.{u} ⥤ TopCat.{u}}
    [PreservesColimitsOfSize.{0, u} F] [PreservesColimitsOfSize.{0, u} G] (α : F ⟶ G)
    (h : ∀ n : ℕ, IsIso (α.app (Δ[n] : SSet.{u}))) (X : SSet.{u}) : IsIso (α.app X) := by
  have : IsIso (Functor.whiskerLeft (CostructuredArrow.proj uliftYoneda X ⋙ uliftYoneda) α) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun j ↦ h j.left.len
  exact isIso_app_coconePt_of_preservesColimit _ α _ (denseAtUliftYoneda X)

/-- For any simplicial set `X` and any finite simplicial set `Y`, `|X ⊗ Y| ⟶ |X| ⊗ |Y|` is an
isomorphism in `TopCat.{u}`. -/
theorem isIso_toTopProdMap_of_finite_right (X Y : SSet.{u}) [Y.Finite] :
    IsIso (toTopProdMap X Y) := by
  have hStep2 (p : ℕ) (Z : SSet.{u}) : IsIso (toTopProdMap (Δ[p] : SSet.{u}) Z) := by
    have hcomp : CompactSpace |(Δ[p] : SSet.{u})| := sf_compactSpace_toTop_fin _
    have hloc : LocallyCompactSpace |(Δ[p] : SSet.{u})| := inferInstance
    let _ : Closed |(Δ[p] : SSet.{u})| := TopCat.closed |(Δ[p] : SSet.{u})|
    let _ : (tensorLeft |(Δ[p] : SSet.{u})|).IsLeftAdjoint :=
      (TopCat.tensorLeftAdjunction |(Δ[p] : SSet.{u})|).isLeftAdjoint
    let α : tensorLeft (Δ[p] : SSet.{u}) ⋙ toTop ⟶ toTop ⋙ tensorLeft |(Δ[p] : SSet.{u})| :=
      { app Z := toTopProdMap Δ[p] Z
        naturality Z₁ Z₂ f := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [toTopProdMap, ← Functor.map_comp]
          · simp [toTopProdMap, ← Functor.map_comp] }
    exact isIso_natTrans_of_isIso_stdSimplex α (fun q ↦ isIso_toTopProdMap_stdSimplex p q) Z
  have hcompY : CompactSpace |Y| := sf_compactSpace_toTop_fin Y
  have hlocY : LocallyCompactSpace |Y| := inferInstance
  let _ : Closed |Y| := TopCat.closed |Y|
  let _ : (tensorRight |Y|).IsLeftAdjoint :=
    ((TopCat.tensorLeftAdjunction |Y|).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight |Y|)).isLeftAdjoint
  let β : tensorRight Y ⋙ toTop ⟶ toTop ⋙ tensorRight |Y| :=
    { app Z := toTopProdMap Z Y
      naturality Z₁ Z₂ f := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [toTopProdMap, ← Functor.map_comp]
        · simp [toTopProdMap, ← Functor.map_comp] }
  exact isIso_natTrans_of_isIso_stdSimplex β (fun p ↦ hStep2 p Y) X

/-- Homeomorphism `|X ⊗ Y| ≃ₜ |X| × |Y|` for any simplicial set `X` and finite simplicial
set `Y`. -/
noncomputable def toTopProdHomeo (X Y : SSet.{u}) [Y.Finite] : |X ⊗ Y| ≃ₜ |X| × |Y| :=
  have : IsIso (toTopProdMap X Y) := isIso_toTopProdMap_of_finite_right X Y
  TopCat.homeoOfIso (asIso (toTopProdMap X Y))

@[simp]
lemma toTopProdHomeo_apply (X Y : SSet.{u}) [Y.Finite] (z : |X ⊗ Y|) :
    toTopProdHomeo X Y z = (toTop.map (fst X Y) z, toTop.map (snd X Y) z) := by
  change (toTopProdMap X Y) z = _
  apply Prod.ext
  · change (fst |X| |Y|) (toTopProdMap X Y z) = _
    rw [← ConcreteCategory.comp_apply, toTopProdMap, lift_fst]
  · change (snd |X| |Y|) (toTopProdMap X Y z) = _
    rw [← ConcreteCategory.comp_apply, toTopProdMap, lift_snd]

private lemma monotone_eq_of_stdSimplex_map_eq_interior {d r : ℕ} {φ ψ : ⦋d⦌ ⟶ ⦋r⦌}
    {u : StdSimplex ℝ (Fin (d + 1))} (hu : ∀ t, 0 < u.weights t)
    (heq : StdSimplex.map φ u = StdSimplex.map ψ u) : φ = ψ := by
  have hpref (c : Fin (r + 1)) :
      ∑ t ∈ Finset.univ.filter (fun t ↦ φ.toOrderHom t ≤ c), u.weights t =
        ∑ t ∈ Finset.univ.filter (fun t ↦ ψ.toOrderHom t ≤ c), u.weights t := by
    have hside (θ : ⦋d⦌ ⟶ ⦋r⦌) :
        ∑ t ∈ Finset.univ.filter (fun t ↦ θ.toOrderHom t ≤ c), u.weights t =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j ≤ c),
            (StdSimplex.map θ u).weights j := by
      simp_rw [stdSimplex_weights_map_eq_sum]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          exists_eq_right']
        rfl
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.2 fun t ht₁ ht₂ ↦
          hne ((Finset.mem_filter.1 ht₁).2.symm.trans (Finset.mem_filter.1 ht₂).2)
    rw [hside φ, hside ψ, heq]
  have hset (c : Fin (r + 1)) :
      Finset.univ.filter (fun t ↦ φ.toOrderHom t ≤ c) =
        Finset.univ.filter (fun t ↦ ψ.toOrderHom t ≤ c) := by
    let S₁ := Finset.univ.filter (fun t ↦ φ.toOrderHom t ≤ c)
    let S₂ := Finset.univ.filter (fun t ↦ ψ.toOrderHom t ≤ c)
    have hinit (θ : ⦋d⦌ ⟶ ⦋r⦌) {a b : Fin (d + 1)} (hab : a ≤ b) (hb : θ.toOrderHom b ≤ c) :
        θ.toOrderHom a ≤ c := le_trans (θ.toOrderHom.monotone hab) hb
    have hsub : S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
      by_cases h1 : S₁ ⊆ S₂
      · exact Or.inl h1
      · right
        rw [Finset.not_subset] at h1
        obtain ⟨a, ha₁, ha₂⟩ := h1
        intro b hb₂
        by_contra hb₁
        have hba : b ≤ a := by
          by_contra hlt
          have hab : a ≤ b := le_of_not_ge hlt
          exact ha₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            hinit ψ hab (Finset.mem_filter.1 hb₂).2⟩)
        exact hb₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hinit φ hba (Finset.mem_filter.1 ha₁).2⟩)
    rcases hsub with hsub | hsub
    · by_contra hne
      obtain ⟨x, hx₂, hx₁⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      have hlt : ∑ t ∈ S₁, u.weights t < ∑ t ∈ S₂, u.weights t := by
        rw [← Finset.sum_sdiff hsub]
        have hpos : 0 < ∑ t ∈ S₂ \ S₁, u.weights t :=
          Finset.sum_pos (fun t _ ↦ hu t) ⟨x, Finset.mem_sdiff.2 ⟨hx₂, hx₁⟩⟩
        linarith
      linarith [hpref c]
    · by_contra hne
      obtain ⟨x, hx₁, hx₂⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne⟩)
      have hlt : ∑ t ∈ S₂, u.weights t < ∑ t ∈ S₁, u.weights t := by
        rw [← Finset.sum_sdiff hsub]
        have hpos : 0 < ∑ t ∈ S₁ \ S₂, u.weights t :=
          Finset.sum_pos (fun t _ ↦ hu t) ⟨x, Finset.mem_sdiff.2 ⟨hx₁, hx₂⟩⟩
        linarith
      linarith [hpref c]
  ext t
  refine congrArg Fin.val (le_antisymm ?_ ?_)
  · have ht : t ∈ Finset.univ.filter (fun s ↦ ψ.toOrderHom s ≤ ψ.toOrderHom t) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ t, le_rfl⟩
    rw [← hset (ψ.toOrderHom t)] at ht
    exact (Finset.mem_filter.1 ht).2
  · have ht : t ∈ Finset.univ.filter (fun s ↦ φ.toOrderHom s ≤ φ.toOrderHom t) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ t, le_rfl⟩
    rw [hset (φ.toOrderHom t)] at ht
    exact (Finset.mem_filter.1 ht).2

private lemma exists_toTopPullbackHomeo {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B) :
    ∃ e : |pullback p f| ≃ₜ {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2},
      ∀ x, (e x).1 = (toTop.map (pullback.fst p f) x, toTop.map (pullback.snd p f) x) := by
  let incl : pullback p f ⟶ E ⊗ Y := lift (pullback.fst p f) (pullback.snd p f)
  have hmono : Mono incl := by
    refine ⟨fun {Z} g₁ g₂ h ↦ pullback.hom_ext ?_ ?_⟩
    · simpa [incl] using congrArg (· ≫ fst E Y) h
    · simpa [incl] using congrArg (· ≫ snd E Y) h
  have hce : Topology.IsClosedEmbedding (toTop.map incl) :=
    isClosedEmbedding_toTop_map_of_mono incl
  let ψ : |pullback p f| → |E| × |Y| := fun z ↦ (toTop.map (pullback.fst p f) z,
    toTop.map (pullback.snd p f) z)
  have hψ_eq : ψ = toTopProdHomeo E Y ∘ toTop.map incl := by
    ext z
    · change toTop.map (pullback.fst p f) z = toTop.map (fst E Y) (toTop.map incl z)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; simp [incl]
    · change toTop.map (pullback.snd p f) z = toTop.map (snd E Y) (toTop.map incl z)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; simp [incl]
  have hψ_emb : Topology.IsClosedEmbedding ψ := by
    rw [hψ_eq]
    exact (toTopProdHomeo E Y).isClosedEmbedding.comp hce
  have hmem (z : |pullback p f|) : toTop.map p (ψ z).1 = toTop.map f (ψ z).2 := by
    simp only [ψ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition]
  have hsurj : ∀ z : {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2},
      ∃ x : |pullback p f|, ψ x = z.1 := by
    rintro ⟨⟨e, y⟩, hpy⟩
    obtain ⟨σE, wE, hwE, rfl, -⟩ := existsUnique_nonDegenerate_interior E e
    obtain ⟨σY, wY, hwY, rfl, -⟩ := existsUnique_nonDegenerate_interior Y y
    obtain ⟨r₁, α, hα, ⟨τ₁, hnd₁⟩, hτ₁⟩ := B.exists_nonDegenerate (p.app (op ⦋σE.dim⦌) σE.simplex)
    obtain ⟨r₂, β, hβ, ⟨τ₂, hnd₂⟩, hτ₂⟩ := B.exists_nonDegenerate (f.app (op ⦋σY.dim⦌) σY.simplex)
    have hint_epi {m r : ℕ} (θ : ⦋m⦌ ⟶ ⦋r⦌) [Epi θ] {w : StdSimplex ℝ (Fin (m + 1))}
        (hw : ∀ i, 0 < w.weights i) : ∀ j, 0 < (StdSimplex.map θ w).weights j := fun j ↦ by
      obtain ⟨i, hi⟩ := SimplexCategory.epi_iff_surjective.1 ‹_› j
      rw [stdSimplex_weights_map_eq_sum]
      exact lt_of_lt_of_le (hw i)
        (Finset.single_le_sum (fun x _ ↦ w.weights_nonneg x)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
    have hpeq : toTopObjMk τ₁ (StdSimplex.map α wE) = toTopObjMk τ₂ (StdSimplex.map β wY) := by
      rw [← toTopObjMk_map, ← hτ₁, ← toTop_map_toTopObjMk, hpy, toTop_map_toTopObjMk, hτ₂,
        toTopObjMk_map]
    obtain ⟨σB, wB, hwB, hσB, huniq⟩ := existsUnique_nonDegenerate_interior B
      (toTopObjMk τ₂ (StdSimplex.map β wY))
    obtain ⟨h1, hw1⟩ := huniq (N.mk τ₁ hnd₁) (StdSimplex.map α wE) (hint_epi α hwE) hpeq
    obtain ⟨h2, hw2⟩ := huniq (N.mk τ₂ hnd₂) (StdSimplex.map β wY) (hint_epi β hwY) rfl
    have hτeq : N.mk τ₁ hnd₁ = N.mk τ₂ hnd₂ := h1.trans h2.symm
    cases hτeq
    have hwαβ : StdSimplex.map α wE = StdSimplex.map β wY := by
      have h1' : (congrArg (fun s : B.N ↦ s.dim) h1 ▸ StdSimplex.map α wE) = wB := hw1
      have h2' : (congrArg (fun s : B.N ↦ s.dim) h2 ▸ StdSimplex.map β wY) = wB := hw2
      have hdim : congrArg (fun s : B.N ↦ s.dim) h1 = congrArg (fun s : B.N ↦ s.dim) h2 :=
        Subsingleton.elim _ _
      rw [hdim] at h1'
      generalize congrArg (fun s : B.N ↦ s.dim) h2 = hdeg at h1' h2'
      cases hdeg
      exact h1'.trans h2'.symm
    obtain ⟨d, γ₁, γ₂, u, hγ₁, hγ₂⟩ := exists_stdSimplex_prod_lift σE.dim σY.dim wE wY
    let supp := u.weights.support
    have hsupp_ne : supp.Nonempty := u.support_weights_nonempty
    let k := supp.card - 1
    have hcard : supp.card = k + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 hsupp_ne)).symm
    let eSupp := supp.orderIsoOfFin hcard
    let ι : ⦋k⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk ⟨fun t ↦ (eSupp t).1, fun _ _ h ↦ eSupp.monotone h⟩
    let u' : StdSimplex ℝ (Fin (k + 1)) :=
      { weights := Finsupp.equivFunOnFinite.symm fun t ↦ u.weights (eSupp t).1
        nonneg := fun t ↦ u.weights_nonneg _
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          change ∑ t : Fin (k + 1), u.weights (eSupp t).1 = 1
          have hsum := u.total
          rw [Finsupp.sum] at hsum
          rw [← hsum]
          exact Finset.sum_nbij (fun t ↦ (eSupp t).1) (fun t _ ↦ (eSupp t).2)
            (fun _ _ _ _ h ↦ eSupp.injective (Subtype.ext h))
            (fun x hx ↦ ⟨eSupp.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ rfl) }
    have hu' : ∀ t, 0 < u'.weights t := fun t ↦ by
      change 0 < u.weights (eSupp t).1
      exact lt_of_le_of_ne (u.weights_nonneg _) (Ne.symm (Finsupp.mem_support_iff.1 (eSupp t).2))
    have hmap_ι : StdSimplex.map ι u' = u := by
      ext j
      by_cases hj : j ∈ supp
      · rw [StdSimplex.weights_map]
        have hinj : Function.Injective ι.toOrderHom := fun _ _ h ↦ eSupp.injective (Subtype.ext h)
        have hjeq : ι.toOrderHom (eSupp.symm ⟨j, hj⟩) = j := by
          change (eSupp (eSupp.symm ⟨j, hj⟩)).1 = j; simp
        change (Finsupp.mapDomain ι.toOrderHom u'.weights) j = u.weights j
        rw [← hjeq, Finsupp.mapDomain_apply_of_injective hinj]
        change u.weights (eSupp (eSupp.symm ⟨j, hj⟩)).1 = u.weights (eSupp (eSupp.symm ⟨j, hj⟩)).1
        rfl
      · rw [stdSimplex_weights_map_eq_sum]
        have h0 : u.weights j = 0 := by simpa [supp] using hj
        rw [h0]
        apply Finset.sum_eq_zero
        intro t ht
        exfalso
        exact hj ((Finset.mem_filter.1 ht).2 ▸ (eSupp t).2)
    let δ₁ : ⦋k⦌ ⟶ ⦋σE.dim⦌ := ι ≫ γ₁
    let δ₂ : ⦋k⦌ ⟶ ⦋σY.dim⦌ := ι ≫ γ₂
    have hδ₁ : StdSimplex.map δ₁ u' = wE := by
      change StdSimplex.map (γ₁ ∘ ι) u' = wE
      rw [StdSimplex.map_comp, hmap_ι, hγ₁]
    have hδ₂ : StdSimplex.map δ₂ u' = wY := by
      change StdSimplex.map (γ₂ ∘ ι) u' = wY
      rw [StdSimplex.map_comp, hmap_ι, hγ₂]
    have hcomp_eq : δ₁ ≫ α = δ₂ ≫ β := by
      refine monotone_eq_of_stdSimplex_map_eq_interior hu' ?_
      change StdSimplex.map (α ∘ δ₁) u' = StdSimplex.map (β ∘ δ₂) u'
      rw [StdSimplex.map_comp, StdSimplex.map_comp, hδ₁, hδ₂, hwαβ]
    let xE : E _⦋k⦌ := E.map δ₁.op σE.simplex
    let xY : Y _⦋k⦌ := Y.map δ₂.op σY.simplex
    have hpx : p.app (op ⦋k⦌) xE = f.app (op ⦋k⦌) xY := by
      have h1 : p.app (op ⦋k⦌) xE = B.map δ₁.op (p.app (op ⦋σE.dim⦌) σE.simplex) := by
        simp [xE]
      have h2 : f.app (op ⦋k⦌) xY = B.map δ₂.op (f.app (op ⦋σY.dim⦌) σY.simplex) := by
        simp [xY]
      rw [h1, h2, hτ₁, hτ₂, ← ConcreteCategory.comp_apply, ← B.map_comp,
        ← ConcreteCategory.comp_apply, ← B.map_comp, ← op_comp, ← op_comp, hcomp_eq]
    have hpb_cond : yonedaEquiv.symm xE ≫ p = yonedaEquiv.symm xY ≫ f := by
      apply yonedaEquiv.injective
      simpa [yonedaEquiv_comp] using hpx
    let σPB : (pullback p f) _⦋k⦌ := yonedaEquiv
      (pullback.lift (yonedaEquiv.symm xE) (yonedaEquiv.symm xY) hpb_cond)
    refine ⟨toTopObjMk σPB u', ?_⟩
    apply Prod.ext
    · change toTop.map (pullback.fst p f) (toTopObjMk σPB u') = toTopObjMk σE.simplex wE
      rw [toTop_map_toTopObjMk]
      have hf1 : (pullback.fst p f).app (op ⦋k⦌) σPB = xE := by
        have := yonedaEquiv_comp
          (pullback.lift (yonedaEquiv.symm xE) (yonedaEquiv.symm xY) hpb_cond) (pullback.fst p f)
        simpa [σPB] using this.symm
      rw [hf1, toTopObjMk_map, hδ₁]
    · change toTop.map (pullback.snd p f) (toTopObjMk σPB u') = toTopObjMk σY.simplex wY
      rw [toTop_map_toTopObjMk]
      have hf2 : (pullback.snd p f).app (op ⦋k⦌) σPB = xY := by
        have := yonedaEquiv_comp
          (pullback.lift (yonedaEquiv.symm xE) (yonedaEquiv.symm xY) hpb_cond) (pullback.snd p f)
        simpa [σPB] using this.symm
      rw [hf2, toTopObjMk_map, hδ₂]
  let φ : |pullback p f| → {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2} :=
    fun x ↦ ⟨ψ x, hmem x⟩
  have hφ_emb : Topology.IsEmbedding φ :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 hψ_emb.isEmbedding
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_emb.injective, fun z ↦ let ⟨x, hx⟩ := hsurj z; ⟨x, Subtype.ext hx⟩⟩
  refine ⟨hφ_emb.toHomeomorphOfSurjective hφ_bij.2, fun x ↦ ?_⟩
  simp [φ, ψ]

/-- **Pullback realization along finite simplicial sets**: for any `p : E ⟶ B` and `f : Y ⟶ B` with
`Y.Finite`, `|pullback p f|` is canonically homeomorphic to the topological pullback
`{z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2}`. -/
noncomputable def toTopPullbackHomeo {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B) :
    |pullback p f| ≃ₜ {z : |E| × |Y| // toTop.map p z.1 = toTop.map f z.2} :=
  (exists_toTopPullbackHomeo p f).choose

@[simp]
lemma toTopPullbackHomeo_apply {E B Y : SSet.{u}} [Y.Finite] (p : E ⟶ B) (f : Y ⟶ B)
    (x : |pullback p f|) :
    (toTopPullbackHomeo p f x).1 = (toTop.map (pullback.fst p f) x,
      toTop.map (pullback.snd p f) x) :=
  (exists_toTopPullbackHomeo p f).choose_spec x

/-- Realization commutes with simplicial fibers:
`|fiber p b| ≃ₜ (toTop.map p) ⁻¹' {toTopPoint b}`. -/
noncomputable def sfToTopFibHomeo {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    |(fiber p b : SSet.{u})| ≃ₜ ((toTop.map p) ⁻¹' {toTopPoint b} : Set |E|) := by
  let e1 : (fiber p b : SSet.{u}) ≅ pullback p (const b : Δ[0] ⟶ B) :=
    (fiber.isPullback p b).isoPullback
  let hPB := toTopPullbackHomeo p (const b : Δ[0] ⟶ B)
  have hconst : (const b : Δ[0] ⟶ B).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = b := by
    simp [const]
  let e2 : {z : |E| × |(Δ[0] : SSet.{u})| //
        toTop.map p z.1 = toTop.map (const b : Δ[0] ⟶ B) z.2} ≃ₜ
      ((toTop.map p) ⁻¹' {toTopPoint b} : Set |E|) :=
    { toFun z := ⟨z.1.1, by
        change toTop.map p z.1.1 = toTopPoint b
        rw [z.2]
        have hz2 : z.1.2 = toTopPoint (stdSimplex.obj₀Equiv.symm 0) := Subsingleton.elim _ _
        rw [hz2, toTop_map_toTopPoint, hconst]⟩
      invFun e := ⟨(e.1, toTopPoint (stdSimplex.obj₀Equiv.symm 0)), by
        rw [toTop_map_toTopPoint, hconst]
        exact e.2⟩
      left_inv z := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (TopCat.homeoOfIso (toTop.mapIso e1)).trans (hPB.trans e2)

end ProductPullback

end SSet
