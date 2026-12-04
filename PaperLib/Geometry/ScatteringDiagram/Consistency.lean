module

public import PaperLib.Geometry.ScatteringDiagram.Equivalence

import TauCeti.Algebra.Lie.Rat

/-!
# Chamber Potentials and Commuting Hyperplane Scattering Diagrams

Chamber-potential telescoping criterion for transverse ordered segment and polygonal path products
in `NilpotentBCHGroup`, unconditional Kontsevich--Soibelman consistency across all truncation
orders for commuting hyperplane scattering diagrams, closed-form endpoint exponential formula via
half-sign differences, and domain-authentic planar commuting-hyperplane witnesses.

## Main declarations
* `TauCeti.ScatteringDiagram.orderSegmentProduct_eq_inv_mul_of_potential`,
  `TauCeti.ScatteringDiagram.orderPathProduct_eq_inv_mul_of_potential`,
  `TauCeti.ScatteringDiagram.isConsistentAtOrder_of_potential`
* `TauCeti.ScatteringDiagram.isConsistentAtOrder_of_proj_commuting_hyperplanes`,
  `TauCeti.ScatteringDiagram.orderPathProduct_eq_exp_of_commuting_hyperplanes`,
  `TauCeti.ScatteringDiagram.isConsistentAtOrder_of_commuting_hyperplanes`,
  `TauCeti.ScatteringDiagram.isConsistent_of_commuting_hyperplanes`
* `TauCeti.ScatteringDiagram.same_sign_of_lineMap_ne_zero`,
  `TauCeti.exists_planar_commuting_hyperplane_consistent_scatteringDiagram`
-/

@[expose] public section

open Set
open scoped DirectSum

namespace TauCeti

namespace ScatteringDiagram

/-! ### 1. General Chamber-Potential Criterion for Consistency -/

section SubdivideParam
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R]
  [LieRing L] [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

private lemma exists_subdivide_param_of_two_le_card_crossingParams
    (D : ScatteringDiagram J d hi H) {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) (hcard : 2 ≤ (D.crossingParams hxy).card) :
    ∃ (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hz : AffineMap.lineMap x y s ∉ D.orderSupport k),
      (D.crossingParams (hxy.subdivide_left hs hz)).card < (D.crossingParams hxy).card ∧
      (D.crossingParams (hxy.subdivide_right hs hz)).card < (D.crossingParams hxy).card := by
  have hlen : 2 ≤ (D.crossingParams hxy).sort.length := by rwa [Finset.length_sort]
  cases hsort : (D.crossingParams hxy).sort with
  | nil => rw [hsort] at hlen; simp at hlen
  | cons t₁ rest =>
    cases rest with
    | nil => rw [hsort] at hlen; simp at hlen
    | cons t₂ tail =>
      have hsorted := Finset.sortedLT_sort (D.crossingParams hxy)
      rw [hsort] at hsorted
      have ht₁_mem : t₁ ∈ D.crossingParams hxy := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]; simp
      have ht₂_mem : t₂ ∈ D.crossingParams hxy := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsort]; simp
      have hpw := hsorted.pairwise
      rw [List.pairwise_cons, List.pairwise_cons] at hpw
      have ht₁₂ : t₁ < t₂ := hpw.1 t₂ (by simp)
      have ht₁Ioo := (D.mem_crossingParams_iff.mp ht₁_mem).1
      have ht₂Ioo := (D.mem_crossingParams_iff.mp ht₂_mem).1
      let s : ℝ := (t₁ + t₂) / 2
      have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [s]; linarith [ht₁Ioo.1],
        by dsimp [s]; linarith [ht₂Ioo.2]⟩
      have hgap : ∀ t ∈ D.crossingParams hxy, t ≤ t₁ ∨ t₂ ≤ t := fun t ht ↦ by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hsort] at ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl le_rfl
        · rcases List.mem_cons.mp ht' with rfl | ht''
          · exact Or.inr le_rfl
          · exact Or.inr (hpw.2.1 t ht'').le
      have hs_not_cross : s ∉ D.crossingParams hxy := fun hs_in ↦ by
        rcases hgap s hs_in with hle | hge
        · dsimp [s] at hle; linarith
        · dsimp [s] at hge; linarith
      have hz : AffineMap.lineMap x y s ∉ D.orderSupport k := fun hsupp ↦
        hs_not_cross (D.mem_crossingParams_iff_mem_orderSupport.mpr
          ⟨Set.Ioo_subset_Icc_self hs, hsupp⟩)
      let hxz := hxy.subdivide_left hs hz
      let hzy := hxy.subdivide_right hs hz
      have hl (u : ℝ) : AffineMap.lineMap x (AffineMap.lineMap x y s) u =
          AffineMap.lineMap x y (u * s) := by
        simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
      have hr (u : ℝ) : AffineMap.lineMap (AffineMap.lineMap x y s) y u =
          AffineMap.lineMap x y (s + u * (1 - s)) := by
        simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      let e₁ : ℝ ↪ ℝ := ⟨fun u ↦ u * s, fun a b (h : a * s = b * s) ↦
        mul_right_cancel₀ hs.1.ne' h⟩
      let e₂ : ℝ ↪ ℝ := ⟨fun u ↦ s + u * (1 - s),
        fun a b (h : s + a * (1 - s) = s + b * (1 - s)) ↦
          mul_right_cancel₀ h1s.ne' (add_left_cancel h)⟩
      have he₁ : ∀ u : ℝ, e₁ u = u * s := fun _ ↦ rfl
      have he₂ : ∀ u : ℝ, e₂ u = s + u * (1 - s) := fun _ ↦ rfl
      have hsub₁ : (D.crossingParams hxz).map e₁ ⊂ D.crossingParams hxy := by
        refine Finset.ssubset_iff_of_subset (fun t ht ↦ ?_) |>.mpr ⟨t₂, ht₂_mem, fun ht₂_in ↦ ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨huIoo, hsupp⟩ := D.mem_crossingParams_iff.mp hu
          rw [hl] at hsupp; rw [he₁]
          exact D.mem_crossingParams_iff.mpr
            ⟨⟨mul_pos huIoo.1 hs.1, (mul_lt_of_lt_one_left hs.1 huIoo.2).trans hs.2⟩, hsupp⟩
        · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp ht₂_in
          have hmul : u * s < s := (mul_lt_iff_lt_one_left hs.1).mpr
            (D.mem_crossingParams_iff.mp hu).1.2
          rw [he₁] at heq; dsimp [s] at hmul heq; linarith
      have hsub₂ : (D.crossingParams hzy).map e₂ ⊂ D.crossingParams hxy := by
        refine Finset.ssubset_iff_of_subset (fun t ht ↦ ?_) |>.mpr ⟨t₁, ht₁_mem, fun ht₁_in ↦ ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
          obtain ⟨huIoo, hsupp⟩ := D.mem_crossingParams_iff.mp hu
          rw [hr] at hsupp; rw [he₂]
          exact D.mem_crossingParams_iff.mpr
            ⟨⟨by nlinarith [huIoo.1, hs.1, hs.2], by nlinarith [huIoo.2, hs.2]⟩, hsupp⟩
        · obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp ht₁_in
          have hpos : 0 < u * (1 - s) := mul_pos (D.mem_crossingParams_iff.mp hu).1.1 h1s
          rw [he₂] at heq; have hs_gt : t₁ < s := by dsimp [s]; linarith
          linarith
      exact ⟨s, hs, hz,
        by simpa using Finset.card_lt_card hsub₁,
        by simpa using Finset.card_lt_card hsub₂⟩

end SubdivideParam

section ChamberPotential
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

/-- **Chamber-potential telescoping for segments**: if `Φ : V → Exp(𝔤_{≤ k})` is constant along
zero-crossing order-`k` admissible segments and satisfies `Θ^{(k)}_𝔇(γ_{x, y}(t₀), y - x) =
Φ(x)⁻¹ * Φ(y)` along single-crossing order-`k` admissible segments, then `θ^{(k)}_{x, y}(𝔇) =
Φ(x)⁻¹ * Φ(y)` for every order-`k` admissible segment `(x, y)`. -/
theorem orderSegmentProduct_eq_inv_mul_of_potential (D : ScatteringDiagram J d hi H) (k : ℕ)
    (Φ : V → NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hconst : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y),
      D.crossingParams hxy = ∅ → Φ x = Φ y)
    (hjump : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y) (t₀ : ℝ),
      D.crossingParams hxy = {t₀} →
        D.localWallCrossing k (AffineMap.lineMap x y t₀) (y - x) = (Φ x)⁻¹ * Φ y)
    {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y) :
    D.orderSegmentProduct k x y hxy = (Φ x)⁻¹ * Φ y := by
  have hmain : ∀ (n : ℕ) ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y),
      (D.crossingParams hxy).card ≤ n → D.orderSegmentProduct k x y hxy = (Φ x)⁻¹ * Φ y := by
    intro n
    induction n with
    | zero =>
      intro x y hxy hle
      have hemp : D.crossingParams hxy = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
      rw [D.orderSegmentProduct_eq_one_of_crossingParams_empty hemp, hconst hxy hemp,
        inv_mul_cancel]
    | succ n ih =>
      intro x y hxy hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ih hxy (Nat.lt_succ_iff.mp hlt)
      · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · obtain ⟨t₀, hsing⟩ := Finset.card_eq_one.mp heq
          rw [D.orderSegmentProduct_of_crossingParams_singleton hsing, hjump hxy t₀ hsing]
        · obtain ⟨s, hs, hz, hlt₁, hlt₂⟩ :=
            D.exists_subdivide_param_of_two_le_card_crossingParams hxy (by omega)
          rw [D.orderSegmentProduct_subdivide hxy hs hz,
            ih (hxy.subdivide_left hs hz) (by omega),
            ih (hxy.subdivide_right hs hz) (by omega),
            mul_assoc, mul_inv_cancel_left]
  exact hmain (D.crossingParams hxy).card hxy le_rfl

/-- **Chamber-potential telescoping for polygonal paths**: under the hypotheses of
`orderSegmentProduct_eq_inv_mul_of_potential`, every order-`k` admissible polygonal path `γ` from
`x` (`γ.head? = some x`) to `y` (`γ.getLast? = some y`) satisfies `θ^{(k)}_{γ, 𝔇} =
Φ(x)⁻¹ * Φ(y)`. -/
theorem orderPathProduct_eq_inv_mul_of_potential (D : ScatteringDiagram J d hi H) (k : ℕ)
    (Φ : V → NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hconst : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y),
      D.crossingParams hxy = ∅ → Φ x = Φ y)
    (hjump : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y) (t₀ : ℝ),
      D.crossingParams hxy = {t₀} →
        D.localWallCrossing k (AffineMap.lineMap x y t₀) (y - x) = (Φ x)⁻¹ * Φ y)
    {γ : List V} (hγ : D.IsOrderAdmissiblePath k γ) {x y : V}
    (hx : γ.head? = some x) (hy : γ.getLast? = some y) :
    D.orderPathProduct k γ hγ = (Φ x)⁻¹ * Φ y := by
  induction γ generalizing x with
  | nil => exact (hγ.ne_nil rfl).elim
  | cons p rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy; subst hy
      rw [D.orderPathProduct_singleton, inv_mul_cancel]
    | cons q tail =>
      obtain ⟨hseg, hrest⟩ := D.isOrderAdmissiblePath_cons_cons.mp hγ
      have hy' : (q :: tail).getLast? = some y := by simpa using hy
      rw [D.orderPathProduct_cons_cons,
        D.orderSegmentProduct_eq_inv_mul_of_potential k Φ hconst hjump hseg,
        ih hrest rfl hy', mul_assoc, mul_inv_cancel_left]

/-- **Chamber-potential criterion for `IsConsistentAtOrder`**: existence of a potential `Φ`
satisfying the zero-crossing constancy and single-crossing jump laws implies global consistency at
truncation order `k`. -/
theorem isConsistentAtOrder_of_potential (D : ScatteringDiagram J d hi H) (k : ℕ)
    (Φ : V → NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hconst : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y),
      D.crossingParams hxy = ∅ → Φ x = Φ y)
    (hjump : ∀ ⦃x y : V⦄ (hxy : D.IsOrderAdmissibleSegment k x y) (t₀ : ℝ),
      D.crossingParams hxy = {t₀} →
        D.localWallCrossing k (AffineMap.lineMap x y t₀) (y - x) = (Φ x)⁻¹ * Φ y) :
    D.IsConsistentAtOrder k := by
  intro γ₁ γ₂ h₁ h₂ hhead hlast
  cases γ₁ with
  | nil => exact (h₁.ne_nil rfl).elim
  | cons x tail =>
    have hx₁ : (x :: tail).head? = some x := rfl
    let y := (x :: tail).getLast (List.cons_ne_nil x tail)
    have hy₁ : (x :: tail).getLast? = some y :=
      List.getLast?_eq_some_getLast (List.cons_ne_nil x tail)
    rw [D.orderPathProduct_eq_inv_mul_of_potential k Φ hconst hjump h₁ hx₁ hy₁,
      D.orderPathProduct_eq_inv_mul_of_potential k Φ hconst hjump h₂ (hhead.symm.trans hx₁)
        (hlast.symm.trans hy₁)]

end ChamberPotential

/-! ### 2. Unconditional Consistency of Commuting Hyperplane Diagrams -/

section CommutingHyperplanes
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}

private lemma lie_sum_eq_zero_of_forall {ι₁ ι₂ M : Type*} [LieRing M]
    (A : Finset ι₁) (B : Finset ι₂) (f : ι₁ → M) (g : ι₂ → M) :
    (∀ a ∈ A, ∀ b ∈ B, ⁅f a, g b⁆ = 0) → ⁅∑ a ∈ A, f a, ∑ b ∈ B, g b⁆ = 0 := by
  induction A using Finset.cons_induction with
  | empty => intro _; simp
  | cons a A ha ihA =>
    intro h
    rw [Finset.sum_cons, add_lie, ihA fun u hu v hv ↦ h u (Finset.mem_cons_of_mem hu) v hv,
      add_zero]
    have haB : ∀ b ∈ B, ⁅f a, g b⁆ = 0 := h a (Finset.mem_cons_self a A)
    clear ihA h ha A
    induction B using Finset.cons_induction with
    | empty => simp
    | cons b B _ ihB =>
      rw [Finset.sum_cons, lie_add, haB b (Finset.mem_cons_self b B),
        ihB fun v hv ↦ haB v (Finset.mem_cons_of_mem hv), add_zero]

/-- If a real affine segment `(1 - t) a + t b` has nonzero endpoints and vanishes nowhere on
`(0, 1)`, then `a` and `b` have equal `SignType.sign`. -/
theorem same_sign_of_lineMap_ne_zero {a b : ℝ}
    (h0 : a ≠ 0) (h1 : b ≠ 0) (hmid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * a + t * b ≠ 0) :
    SignType.sign a = SignType.sign b := by
  rcases lt_or_gt_of_ne h0 with ha | ha <;> rcases lt_or_gt_of_ne h1 with hb | hb
  · rw [_root_.sign_neg ha, _root_.sign_neg hb]
  · exfalso
    have hba : 0 < b - a := by linarith
    let t : ℝ := -a / (b - a)
    exact hmid t ⟨div_pos (by linarith) hba, (div_lt_one hba).mpr (by linarith)⟩
      (by dsimp [t]; field_simp; ring)
  · exfalso
    have hab : 0 < a - b := by linarith
    let t : ℝ := a / (a - b)
    exact hmid t ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith)⟩
      (by dsimp [t]; field_simp; ring)
  · rw [_root_.sign_pos ha, _root_.sign_pos hb]

private lemma half_sign_diff_of_crossing {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : (1 - t₀) * a + t₀ * b = 0) (hd : b - a ≠ 0) :
    (2 : ℚ)⁻¹ * ((SignType.sign a : ℤ) - (SignType.sign b : ℤ) : ℚ) =
      (-(SignType.sign (b - a) : ℤ) : ℚ) := by
  have ha_eq : a = -t₀ * (b - a) := by linarith
  have hb_eq : b = (1 - t₀) * (b - a) := by linarith
  have h1t : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have ha_pos : 0 < a := by rw [ha_eq]; nlinarith [ht₀.1]
    have hb_neg : b < 0 := by rw [hb_eq]; nlinarith
    rw [_root_.sign_pos ha_pos, _root_.sign_neg hb_neg, _root_.sign_neg hneg]; norm_num
  · have ha_neg : a < 0 := by rw [ha_eq]; nlinarith [ht₀.1]
    have hb_pos : 0 < b := by rw [hb_eq]; nlinarith
    rw [_root_.sign_neg ha_neg, _root_.sign_pos hb_pos, _root_.sign_pos hpos]; norm_num

private lemma hyperplane_eval_lineMap (m : Λ →+ ℤ) (x y : V) (c t : ℝ) :
    hi.realCharacter m (AffineMap.lineMap x y t) - c =
      (1 - t) * (hi.realCharacter m x - c) + t * (hi.realCharacter m y - c) := by
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private noncomputable def hyperplanePotential (D : ScatteringDiagram J d hi H) (c : J → ℝ)
    (k : ℕ) (p : V) : NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  NilpotentBCHGroup.exp
    (∑ j ∈ D.activeIndices k,
      (-(2 : ℚ)⁻¹ * (SignType.sign (hi.realCharacter (D.wall j).normal p - c j) : ℤ)) •
        ((D.wall j).elem).proj k)

private lemma hyperplanePotential_inv_mul_eq (D : ScatteringDiagram J d hi H) (c : J → ℝ)
    (k : ℕ)
    (hbr : ∀ i_idx j_idx : J, ⁅((D.wall i_idx).elem).proj k, ((D.wall j_idx).elem).proj k⁆ = 0)
    (x y : V) :
    (hyperplanePotential D c k x)⁻¹ * hyperplanePotential D c k y = NilpotentBCHGroup.exp
      (∑ j ∈ D.activeIndices k,
        ((2 : ℚ)⁻¹ * ((SignType.sign (hi.realCharacter (D.wall j).normal x - c j) : ℤ) -
          (SignType.sign (hi.realCharacter (D.wall j).normal y - c j) : ℤ) : ℚ)) •
          ((D.wall j).elem).proj k) := by
  dsimp only [hyperplanePotential]
  rw [NilpotentBCHGroup.inv_exp, NilpotentBCHGroup.exp_mul_exp, ← Finset.sum_neg_distrib]
  rw [bchMul_of_commute (lie_sum_eq_zero_of_forall _ _ _ _ fun i_idx _ j_idx _ ↦ by
    rw [neg_lie, rat_smul_lie, lie_rat_smul, hbr i_idx j_idx, smul_zero, smul_zero, neg_zero]),
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_smul, ← add_smul]; congr 1; ring

private lemma hyperplanePotential_const (D : ScatteringDiagram J d hi H) {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (k : ℕ) {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y)
    (hemp : D.crossingParams hxy = ∅) :
    hyperplanePotential D c k x = hyperplanePotential D c k y := by
  dsimp only [hyperplanePotential]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hx_ne : hi.realCharacter (D.wall j).normal x - c j ≠ 0 := fun h0 ↦
    hxy.1 (D.mem_orderSupport_iff.mpr ⟨j, hj, by rw [hcarrier j]; exact sub_eq_zero.mp h0⟩)
  have hy_ne : hi.realCharacter (D.wall j).normal y - c j ≠ 0 := fun h0 ↦
    hxy.2.1 (D.mem_orderSupport_iff.mpr ⟨j, hj, by rw [hcarrier j]; exact sub_eq_zero.mp h0⟩)
  have hmid : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) * (hi.realCharacter (D.wall j).normal x - c j) +
        t * (hi.realCharacter (D.wall j).normal y - c j) ≠ 0 := fun t ht h0 ↦ by
    rw [← hyperplane_eval_lineMap] at h0
    have hmem : AffineMap.lineMap x y t ∈ (D.wall j).carrier := by
      rw [hcarrier j]; exact sub_eq_zero.mp h0
    exact Finset.notMem_empty t
      (hemp ▸ D.mem_crossingParams_iff.mpr ⟨ht, j, hj, hmem⟩)
  rw [same_sign_of_lineMap_ne_zero hx_ne hy_ne hmid]

private lemma hyperplanePotential_jump (D : ScatteringDiagram J d hi H) {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (k : ℕ)
    (hbr : ∀ i_idx j_idx : J, ⁅((D.wall i_idx).elem).proj k, ((D.wall j_idx).elem).proj k⁆ = 0)
    {x y : V} (hxy : D.IsOrderAdmissibleSegment k x y) (t₀ : ℝ)
    (hsing : D.crossingParams hxy = {t₀}) :
    D.localWallCrossing k (AffineMap.lineMap x y t₀) (y - x) =
      (hyperplanePotential D c k x)⁻¹ * hyperplanePotential D c k y := by
  classical
  have ht₀Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    (D.mem_crossingParams_iff.mp (hsing ▸ Finset.mem_singleton_self t₀)).1
  rw [hyperplanePotential_inv_mul_eq D c k hbr x y, D.localWallCrossing_def]
  congr 1; symm
  refine (Finset.sum_subset (D.activeIndicesAt_subset_activeIndices k (AffineMap.lineMap x y t₀))
      (f := fun j ↦ ((2 : ℚ)⁻¹ *
        ((SignType.sign (hi.realCharacter (D.wall j).normal x - c j) : ℤ) -
          (SignType.sign (hi.realCharacter (D.wall j).normal y - c j) : ℤ) : ℚ)) •
          ((D.wall j).elem).proj k) fun j hj hj_not ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun j hj_at ↦ ?_)
  · have hj_miss : AffineMap.lineMap x y t₀ ∉ (D.wall j).carrier := fun hm ↦
      hj_not (D.mem_activeIndicesAt_iff.mpr ⟨hj, hm⟩)
    have hx_ne : hi.realCharacter (D.wall j).normal x - c j ≠ 0 := fun h0 ↦
      hxy.1 (D.mem_orderSupport_iff.mpr ⟨j, hj, by rw [hcarrier j]; exact sub_eq_zero.mp h0⟩)
    have hy_ne : hi.realCharacter (D.wall j).normal y - c j ≠ 0 := fun h0 ↦
      hxy.2.1 (D.mem_orderSupport_iff.mpr ⟨j, hj, by rw [hcarrier j]; exact sub_eq_zero.mp h0⟩)
    have hmid : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) * (hi.realCharacter (D.wall j).normal x - c j) +
          t * (hi.realCharacter (D.wall j).normal y - c j) ≠ 0 := fun t ht h0 ↦ by
      rw [← hyperplane_eval_lineMap] at h0
      have hmem : AffineMap.lineMap x y t ∈ (D.wall j).carrier := by
        rw [hcarrier j]; exact sub_eq_zero.mp h0
      have ht_eq : t = t₀ := Finset.mem_singleton.mp
        (hsing ▸ D.mem_crossingParams_iff.mpr ⟨ht, j, hj, hmem⟩)
      exact hj_miss (ht_eq ▸ hmem)
    rw [same_sign_of_lineMap_ne_zero hx_ne hy_ne hmid, sub_self, mul_zero, zero_smul]
  · obtain ⟨hj, hmem⟩ := D.mem_activeIndicesAt_iff.mp hj_at
    have hcross : (1 - t₀) * (hi.realCharacter (D.wall j).normal x - c j) +
        t₀ * (hi.realCharacter (D.wall j).normal y - c j) = 0 := by
      rw [← hyperplane_eval_lineMap, sub_eq_zero]
      rwa [hcarrier j, Set.mem_ofPred_eq] at hmem
    have hd_eq : (hi.realCharacter (D.wall j).normal y - c j) -
        (hi.realCharacter (D.wall j).normal x - c j) =
        hi.realCharacter (D.wall j).normal (y - x) := by rw [map_sub]; ring
    have hd_ne : (hi.realCharacter (D.wall j).normal y - c j) -
        (hi.realCharacter (D.wall j).normal x - c j) ≠ 0 := by
      rw [hd_eq]; exact hxy.2.2.2 t₀ (Set.Ioo_subset_Icc_self ht₀Ioo) j hj hmem
    rw [half_sign_diff_of_crossing ht₀Ioo hcross hd_ne, hd_eq, ← Int.cast_neg,
      ← wallCrossingSign_def, Int.cast_smul_eq_zsmul]

/-- If every wall carrier of `𝔇` is a full affine hyperplane `{v | (m_j)_ℝ(v) = c_j}` and the
order-`k` Lie projections `((f_i)_k, (f_j)_k)` commute pairwise in `d.truncatedLie ℒ k`, then
`𝔇` is consistent at truncation order `k`. -/
theorem isConsistentAtOrder_of_proj_commuting_hyperplanes (D : ScatteringDiagram J d hi H)
    {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (k : ℕ)
    (hbr : ∀ i_idx j_idx : J, ⁅((D.wall i_idx).elem).proj k, ((D.wall j_idx).elem).proj k⁆ = 0) :
    D.IsConsistentAtOrder k :=
  D.isConsistentAtOrder_of_potential k (hyperplanePotential D c k)
    (fun _ _ hxy hemp ↦ hyperplanePotential_const D hcarrier k hxy hemp)
    (fun _ _ hxy t₀ hsing ↦ hyperplanePotential_jump D hcarrier k hbr hxy t₀ hsing)

/-- **Closed-form endpoint formula for commuting hyperplane diagrams**: if every wall carrier of `𝔇`
is a full affine hyperplane `D_j = {v | (m_j)_ℝ(v) = c_j}` and all wall elements commute pairwise in
`CompletedLie d ℒ`, then along any order-`k` admissible polygonal path `γ` from `x` to `y` the
ordered path product equals
`exp(∑_{j ∈ J_{≤ k}(𝔇)} ((sgn((m_j)_ℝ(x) - c_j) - sgn((m_j)_ℝ(y) - c_j)) / 2) • (f_j)_k)`. -/
theorem orderPathProduct_eq_exp_of_commuting_hyperplanes (D : ScatteringDiagram J d hi H)
    {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (hcomm : ∀ i_idx j_idx : J, ⁅(D.wall i_idx).elem, (D.wall j_idx).elem⁆ = 0)
    (k : ℕ) {γ : List V} (hγ : D.IsOrderAdmissiblePath k γ) {x y : V}
    (hx : γ.head? = some x) (hy : γ.getLast? = some y) :
    D.orderPathProduct k γ hγ = NilpotentBCHGroup.exp
      (∑ j ∈ D.activeIndices k,
        ((2 : ℚ)⁻¹ * ((SignType.sign (hi.realCharacter (D.wall j).normal x - c j) : ℤ) -
          (SignType.sign (hi.realCharacter (D.wall j).normal y - c j) : ℤ) : ℚ)) •
          ((D.wall j).elem).proj k) := by
  have hbr : ∀ i_idx j_idx : J, ⁅((D.wall i_idx).elem).proj k, ((D.wall j_idx).elem).proj k⁆ = 0 :=
    fun i_idx j_idx ↦ by rw [← LieHom.map_lie, hcomm i_idx j_idx, map_zero]
  rw [D.orderPathProduct_eq_inv_mul_of_potential k (hyperplanePotential D c k)
      (fun _ _ hxy hemp ↦ hyperplanePotential_const D hcarrier k hxy hemp)
      (fun _ _ hxy t₀ hsing ↦ hyperplanePotential_jump D hcarrier k hbr hxy t₀ hsing)
      hγ hx hy,
    hyperplanePotential_inv_mul_eq D c k hbr x y]

/-- Every commuting hyperplane scattering diagram is consistent at truncation order `k`. -/
theorem isConsistentAtOrder_of_commuting_hyperplanes (D : ScatteringDiagram J d hi H)
    {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (hcomm : ∀ i_idx j_idx : J, ⁅(D.wall i_idx).elem, (D.wall j_idx).elem⁆ = 0) (k : ℕ) :
    D.IsConsistentAtOrder k :=
  isConsistentAtOrder_of_proj_commuting_hyperplanes D hcarrier k
    fun i_idx j_idx ↦ by rw [← LieHom.map_lie, hcomm i_idx j_idx, map_zero]

/-- **Unconditional consistency of commuting hyperplane diagrams**: if every wall carrier of `𝔇` is
a full affine hyperplane and `[f_i, f_j] = 0` in `CompletedLie d ℒ` for all `i, j ∈ J`, then `𝔇` is
consistent at every truncation order `k ∈ ℕ`. -/
theorem isConsistent_of_commuting_hyperplanes (D : ScatteringDiagram J d hi H)
    {c : J → ℝ}
    (hcarrier : ∀ j : J, (D.wall j).carrier = {v : V | hi.realCharacter (D.wall j).normal v = c j})
    (hcomm : ∀ i_idx j_idx : J, ⁅(D.wall i_idx).elem, (D.wall j_idx).elem⁆ = 0) :
    D.IsConsistent :=
  fun k ↦ D.isConsistentAtOrder_of_commuting_hyperplanes hcarrier hcomm k

end CommutingHyperplanes

end ScatteringDiagram

/-! ### 3. Domain-Authentic Planar Commuting Hyperplane Witness -/

section PlanarCommutingWitness

private def planarCommIntCast : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private lemma isIntegralLattice_planarCommIntCast : Toric.IsIntegralLattice planarCommIntCast :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

private lemma realCharacter_planarCommFstNormal :
    isIntegralLattice_planarCommIntCast.realCharacter rankTwoFstNormal = LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarCommIntCast.eq_realCharacter fun _ ↦ by simp [planarCommIntCast]).symm

/-- Domain-authentic planar `[Nontrivial]` witness (`ℝ × ℝ`, `ℤ × ℤ`, `TropicalVertexLie ℚ`) for
`isConsistent_of_commuting_hyperplanes`: a parallel two-hyperplane diagram (`v = 0` and `v = 1`)
whose wall elements commute and which is globally consistent across all truncation orders while
having non-identity `orderPathProduct` across `v = 0`. -/
theorem exists_planar_commuting_hyperplane_consistent_scatteringDiagram :
    ∃ (i : ℤ × ℤ →+ ℝ × ℝ) (hi : Toric.IsIntegralLattice i)
      (D : ScatteringDiagram (Fin 2) nonnegQuadrantPositiveDegrees hi
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (hγ : D.IsOrderAdmissiblePath 1 [(0, -1), (0, 1 / 2)]),
      D.IsConsistent ∧ D.orderPathProduct 1 [(0, -1), (0, 1 / 2)] hγ ≠ 1 := by
  let hi := isIntegralLattice_planarCommIntCast
  let d := nonnegQuadrantPositiveDegrees
  let H := tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant
  have hm : rankTwoFstNormal ≠ 0 := fun h0 ↦ by simpa using DFunLike.congr_fun h0 (0, 1)
  let f := CompletedLie.ofLie (d := d) (ℒ := tropicalVertexGrade ℚ (ℤ × ℤ) nonnegQuadrant)
    rankTwoFstWallGen
  let w₀ := ScatteringWall.ofHyperplane d hi H rankTwoFstNormal hm 0 f
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H rankTwoFstWallGen_mem_wall)
  let w₁ := ScatteringWall.ofHyperplane d hi H rankTwoFstNormal hm 1 f
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H rankTwoFstWallGen_mem_wall)
  let D : ScatteringDiagram (Fin 2) d hi H := ScatteringDiagram.ofFinite ![w₀, w₁]
  have hcarrier : ∀ j : Fin 2,
      (D.wall j).carrier = {v : ℝ × ℝ | hi.realCharacter (D.wall j).normal v = ![0, 1] j} := by
    intro j; fin_cases j <;> rfl
  have hcomm : ∀ i_idx j_idx : Fin 2, ⁅(D.wall i_idx).elem, (D.wall j_idx).elem⁆ = 0 := by
    intro i_idx j_idx; fin_cases i_idx <;> fin_cases j_idx <;> exact lie_self _
  have hnot_supp : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.2 ≠ 1 → p ∉ D.orderSupport 1 :=
    fun p hp0 hp1 hsupp ↦ by
      obtain ⟨j, _, hmem⟩ := D.mem_orderSupport_iff.mp hsupp
      fin_cases j
      · exact hp0 (by simpa [D, w₀, realCharacter_planarCommFstNormal] using hmem)
      · exact hp1 (by simpa [D, w₁, realCharacter_planarCommFstNormal] using hmem)
  have hγ : D.IsOrderAdmissiblePath 1 [(0, -1), (0, 1 / 2)] := by
    refine D.isOrderAdmissiblePath_cons_cons.mpr
      ⟨⟨hnot_supp _ (by norm_num) (by norm_num), hnot_supp _ (by norm_num) (by norm_num),
        fun t _ hsing ↦ ?_, fun _ _ j _ _ ↦ by
          fin_cases j <;> norm_num [D, w₀, w₁, realCharacter_planarCommFstNormal]⟩,
       D.isOrderAdmissiblePath_singleton.mpr (hnot_supp _ (by norm_num) (by norm_num))⟩
    rcases D.mem_orderSingularLocus_iff.mp hsing with
      ⟨⟨j, _⟩, hfr⟩ | ⟨⟨j₁, _⟩, ⟨j₂, _⟩, hdir, _, _⟩
    · fin_cases j
      · dsimp [D, w₀] at hfr
        rw [ScatteringWall.intrinsicFrontier_hyperplane hi hm 0] at hfr; exact hfr.elim
      · dsimp [D, w₁] at hfr
        rw [ScatteringWall.intrinsicFrontier_hyperplane hi hm 1] at hfr; exact hfr.elim
    · apply hdir
      have hd0 := (D.wall j₁).direction_affineSpan
      have hd1 := (D.wall j₂).direction_affineSpan
      rw [hd0, hd1]; congr 2; fin_cases j₁ <;> fin_cases j₂ <;> rfl
  refine ⟨planarCommIntCast, hi, D, hγ, D.isConsistent_of_commuting_hyperplanes hcarrier hcomm,
    fun hprod1 ↦ ?_⟩
  rw [D.orderPathProduct_eq_exp_of_commuting_hyperplanes hcarrier hcomm 1 hγ
      (x := (0, -1)) (y := (0, 1 / 2)) rfl rfl,
    NilpotentBCHGroup.exp_eq_one_iff] at hprod1
  have hact : D.activeIndices 1 = {0, 1} := by
    ext j; rw [D.mem_activeIndices_iff]
    fin_cases j <;> simpa [D, w₀, w₁, f] using rankTwoFstWallGen_proj_one_ne_zero
  rw [hact, Finset.sum_pair (by decide)] at hprod1
  have hs0_x : SignType.sign (hi.realCharacter (D.wall 0).normal (0, -1) - ![0, 1] 0) = -1 :=
    _root_.sign_neg (by simp [D, w₀, realCharacter_planarCommFstNormal])
  have hs0_y : SignType.sign (hi.realCharacter (D.wall 0).normal (0, 1 / 2) - ![0, 1] 0) = 1 :=
    _root_.sign_pos (by simp [D, w₀, realCharacter_planarCommFstNormal])
  have hs1_x : SignType.sign (hi.realCharacter (D.wall 1).normal (0, -1) - ![0, 1] 1) = -1 :=
    _root_.sign_neg (by simp [D, w₁, realCharacter_planarCommFstNormal])
  have hs1_y : SignType.sign (hi.realCharacter (D.wall 1).normal (0, 1 / 2) - ![0, 1] 1) = -1 :=
    _root_.sign_neg (by simp [D, w₁, realCharacter_planarCommFstNormal]; norm_num)
  rw [hs0_x, hs0_y, hs1_x, hs1_y] at hprod1
  have hsc : ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (1 : ℤ) : ℚ)) • ((D.wall 0).elem).proj 1 +
      ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (-1 : ℤ) : ℚ)) • ((D.wall 1).elem).proj 1 =
      -f.proj 1 := by
    change ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (1 : ℤ) : ℚ)) • f.proj 1 +
      ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (-1 : ℤ) : ℚ)) • f.proj 1 = -f.proj 1
    norm_num
  change ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (1 : ℤ) : ℚ)) • ((D.wall 0).elem).proj 1 +
      ((2 : ℚ)⁻¹ * ((-1 : ℤ) - (-1 : ℤ) : ℚ)) • ((D.wall 1).elem).proj 1 = 0 at hprod1
  rw [hsc, neg_eq_zero] at hprod1
  exact rankTwoFstWallGen_proj_one_ne_zero hprod1

end PlanarCommutingWitness

end TauCeti
