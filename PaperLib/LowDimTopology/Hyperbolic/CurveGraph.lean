module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Pants Decompositions and Hempel's Curve-Graph Distance Bound

This module develops two combinatorial pillars of surface topology on `SimpleGraph`:

1. The sharp Euler-characteristic upper bounds (`r ≤ 2g - 2` pieces and `m ≤ 3g - 3` curves) and
   pair-of-pants characterization (`m = 3g - 3` if and only if every piece has genus `0` and `3`
   boundary components) for cutting a closed surface along pairwise disjoint essential curves.
2. The curve disjointness graph `SimpleGraph.disjointnessGraph`, pullback invariance along
   equivalences (`SimpleGraph.disjointnessGraphComapIso` and `Equiv.isHempelIntersection_iff`),
   Hempel's curve-surgery intersection axioms (`SimpleGraph.IsHempelIntersection`), connectivity of
   the disjointness graph, and the sharp logarithmic distance bound `dist α β ≤ 2 log₂ i(α, β) + 2`.

## Main declarations

- `SimpleGraph.one_le_genus_of_euler_sum_neg`,
  `SimpleGraph.pants_decomposition_card_and_curves_le`,
  `SimpleGraph.pants_decomposition_curves_eq_iff`,
  `SimpleGraph.pants_decomposition_pieces_and_dim_of_max`,
  `SimpleGraph.exists_pants_decomposition_genus_two`: sharp pants-decomposition Euler bounds and
  pair-of-pants characterization (`3g - 3` curves, `2g - 2` pants, simplex dimension `3g - 4`).
- `SimpleGraph.disjointnessGraph`, `SimpleGraph.disjointnessGraph_comap`,
  `SimpleGraph.disjointnessGraphComapIso`: disjointness graph of a symmetric intersection function
  and its pullback isomorphism under equivalences.
- `SimpleGraph.IsHempelIntersection`, `SimpleGraph.isHempelIntersection_iff`,
  `Equiv.isHempelIntersection_iff`: Hempel's once-intersecting and surgery-halving axioms and
  invariance under equivalences.
- `SimpleGraph.reachable_disjointnessGraph`, `SimpleGraph.connected_disjointnessGraph`,
  `SimpleGraph.dist_disjointnessGraph_le_two_mul_log_add_two`,
  `SimpleGraph.dist_disjointnessGraph_le_two_mul_logb_add_two`: walk connectivity and Hempel's
  discrete and real logarithmic distance bounds.
- `SimpleGraph.logGapInter`, `SimpleGraph.isHempelIntersection_logGapInter`,
  `SimpleGraph.exists_logGapInter_values`, `SimpleGraph.not_isHempelIntersection_const_one_int`:
  explicit `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Sharp Euler theorem for pants decompositions -/

section PantsDecomposition

private lemma piece_boundary_le_neg_three_mul_euler {g_k b_k : ℕ}
    (hneg : 2 - 2 * (g_k : ℤ) - (b_k : ℤ) ≤ -1) :
    (b_k : ℤ) ≤ -3 * (2 - 2 * (g_k : ℤ) - (b_k : ℤ)) := by
  omega

/-- Any finite decomposition into pieces of Euler characteristic `2 - 2 * g_k - b_k ≤ -1` whose
Euler characteristics sum to `2 - 2 * g` forces positive surface genus `1 ≤ g`. -/
theorem one_le_genus_of_euler_sum_neg
    {ι : Type*} [Fintype ι] {g : ℕ} (pieceGenus pieceBoundary : ι → ℕ)
    (h_euler : ∑ k, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) = 2 - 2 * (g : ℤ))
    (h_neg : ∀ k, 2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ) ≤ -1) :
    1 ≤ g := by
  have hsum_le : ∑ k : ι, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) ≤
      ∑ _k : ι, (-1 : ℤ) := Finset.sum_le_sum fun k _ ↦ h_neg k
  rw [h_euler, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  omega

/-- **Pants decomposition Euler upper bounds**: if a closed surface of genus `g` is cut along `m`
disjoint simple closed curves into `r = Fintype.card ι` pieces with genera `pieceGenus`, boundary
counts `pieceBoundary`, total boundary count `2 * m`, Euler-characteristic sum `2 - 2 * g`, and no
disk or annulus pieces (`2 - 2 * g_k - b_k ≤ -1`), then `r ≤ 2 * g - 2` and `m ≤ 3 * g - 3`. -/
theorem pants_decomposition_card_and_curves_le
    {ι : Type*} [Fintype ι] {g m : ℕ} (pieceGenus pieceBoundary : ι → ℕ)
    (hb_sum : ∑ k, pieceBoundary k = 2 * m)
    (h_euler : ∑ k, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) = 2 - 2 * (g : ℤ))
    (h_neg : ∀ k, 2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ) ≤ -1) :
    Fintype.card ι ≤ 2 * g - 2 ∧ m ≤ 3 * g - 3 := by
  have hcard : (Fintype.card ι : ℤ) ≤ 2 * (g : ℤ) - 2 := by
    have hsum_le : ∑ k : ι, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) ≤
        ∑ _k : ι, (-1 : ℤ) := Finset.sum_le_sum fun k _ ↦ h_neg k
    rw [h_euler, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    linarith
  have hm_le : (2 * m : ℤ) ≤ 6 * (g : ℤ) - 6 := by
    have hsum_b : ∑ k : ι, (pieceBoundary k : ℤ) ≤
        ∑ k : ι, (-3 * (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ))) :=
      Finset.sum_le_sum fun k _ ↦ piece_boundary_le_neg_three_mul_euler (h_neg k)
    rw [← Nat.cast_sum, hb_sum, ← Finset.mul_sum, h_euler] at hsum_b
    push_cast at hsum_b
    linarith
  exact ⟨by omega, by omega⟩

/-- **Sharp pants decomposition characterization**: under the Euler-characteristic decomposition
hypotheses, the curve count attains `m = 3 * g - 3` if and only if every piece has genus `0` and
`3` boundary components (a pair of pants `Σ_{0,3}`). -/
theorem pants_decomposition_curves_eq_iff
    {ι : Type*} [Fintype ι] {g m : ℕ} (pieceGenus pieceBoundary : ι → ℕ)
    (hb_sum : ∑ k, pieceBoundary k = 2 * m)
    (h_euler : ∑ k, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) = 2 - 2 * (g : ℤ))
    (h_neg : ∀ k, 2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ) ≤ -1) :
    m = 3 * g - 3 ↔ ∀ k, pieceGenus k = 0 ∧ pieceBoundary k = 3 := by
  refine ⟨fun hm k ↦ ?_, fun hall ↦ ?_⟩
  · have hg1 : 1 ≤ g := one_le_genus_of_euler_sum_neg pieceGenus pieceBoundary h_euler h_neg
    have hsum_eq : ∑ i : ι, (pieceBoundary i : ℤ) =
        ∑ i : ι, (-3 * (2 - 2 * (pieceGenus i : ℤ) - (pieceBoundary i : ℤ))) := by
      rw [← Nat.cast_sum, hb_sum, ← Finset.mul_sum, h_euler]
      push_cast
      omega
    have hk_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦
      piece_boundary_le_neg_three_mul_euler (h_neg i)).mp hsum_eq k (Finset.mem_univ k)
    have hk_neg := h_neg k
    omega
  · have h_e : ∑ _k : ι, (-1 : ℤ) = 2 - 2 * (g : ℤ) := by
      rw [← h_euler]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hall k).1, (hall k).2]
      norm_num
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_e
    have h_b : ∑ _k : ι, 3 = 2 * m := by
      rw [← hb_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (hall k).2.symm
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h_b
    omega

/-- When `2 ≤ g` and `m = 3 * g - 3`, the decomposition consists of `Fintype.card ι = 2 * g - 2`
pairs of pants, contains `3 ≤ m` curves, and spans a maximal curve-complex simplex of dimension
`m - 1 = 3 * g - 4`. -/
theorem pants_decomposition_pieces_and_dim_of_max
    {ι : Type*} [Fintype ι] {g m : ℕ} (hg : 2 ≤ g) (pieceGenus pieceBoundary : ι → ℕ)
    (hb_sum : ∑ k, pieceBoundary k = 2 * m)
    (h_euler : ∑ k, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) = 2 - 2 * (g : ℤ))
    (h_neg : ∀ k, 2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ) ≤ -1)
    (hm : m = 3 * g - 3) :
    Fintype.card ι = 2 * g - 2 ∧ 3 ≤ m ∧ m - 1 = 3 * g - 4 := by
  have hall := (pants_decomposition_curves_eq_iff pieceGenus pieceBoundary
    hb_sum h_euler h_neg).mp hm
  have h_e : ∑ _k : ι, (-1 : ℤ) = 2 - 2 * (g : ℤ) := by
    rw [← h_euler]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hall k).1, (hall k).2]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_e
  exact ⟨by omega, by omega, by omega⟩

/-- Non-vacuity witness for the pants decomposition Euler theorem at genus `g = 2` on `Fin 2`. -/
theorem exists_pants_decomposition_genus_two :
    ∃ (pieceGenus pieceBoundary : Fin 2 → ℕ), (∀ k, 1 ≤ pieceBoundary k) ∧
      (∑ k, pieceBoundary k = 2 * 3) ∧
      (∑ k, (2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ)) = 2 - 2 * (2 : ℤ)) ∧
      (∀ k, 2 - 2 * (pieceGenus k : ℤ) - (pieceBoundary k : ℤ) ≤ -1) :=
  ⟨fun _ ↦ 0, fun _ ↦ 3, fun _ ↦ by norm_num, by decide, by decide, fun _ ↦ by norm_num⟩

end PantsDecomposition

/-! ### Disjointness graphs and Hempel's logarithmic distance bound -/

section HempelCurveGraph

/-- The **disjointness graph** (1-skeleton of the curve complex) associated to a symmetric
intersection function `inter : V → V → ℕ`: distinct vertices `α, β` are adjacent iff
`inter α β = 0`. -/
def disjointnessGraph {V : Type*} (inter : V → V → ℕ)
    (h_symm : ∀ α β : V, inter α β = inter β α) : SimpleGraph V where
  Adj α β := α ≠ β ∧ inter α β = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h_symm _ _).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.disjointnessGraph`. -/
lemma disjointnessGraph_def {V : Type*} (inter : V → V → ℕ)
    (h_symm : ∀ α β : V, inter α β = inter β α) :
    disjointnessGraph inter h_symm =
      { Adj := fun α β ↦ α ≠ β ∧ inter α β = 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h_symm _ _).symm.trans h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Two vertices are adjacent in `disjointnessGraph inter h_symm` iff they are distinct and have
zero intersection number. -/
@[simp, grind =]
theorem disjointnessGraph_adj {V : Type*} {inter : V → V → ℕ}
    {h_symm : ∀ α β : V, inter α β = inter β α} {α β : V} :
    (disjointnessGraph inter h_symm).Adj α β ↔ α ≠ β ∧ inter α β = 0 := Iff.rfl

/-- Pulling back `inter` along an injective map `f : V' → V` identifies `disjointnessGraph` with
`SimpleGraph.comap f`. -/
theorem disjointnessGraph_comap {V V' : Type*} {f : V' → V} (hf : Function.Injective f)
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α)
    (h_symm' : ∀ x y : V', inter (f x) (f y) = inter (f y) (f x)) :
    disjointnessGraph (fun x y ↦ inter (f x) (f y)) h_symm' =
      (disjointnessGraph inter h_symm).comap f := by
  ext x y
  simp [hf.ne_iff]

/-- Graph isomorphism induced on `disjointnessGraph` by pulling back `inter` along an equivalence
`e : V' ≃ V`. -/
def disjointnessGraphComapIso {V V' : Type*} (e : V' ≃ V)
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α)
    (h_symm' : ∀ x y : V', inter (e x) (e y) = inter (e y) (e x)) :
    disjointnessGraph (fun x y ↦ inter (e x) (e y)) h_symm' ≃g
      disjointnessGraph inter h_symm where
  toEquiv := e
  map_rel_iff' := by simp [e.injective.ne_iff]

@[simp, grind =]
theorem disjointnessGraphComapIso_apply {V V' : Type*} (e : V' ≃ V)
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α)
    (h_symm' : ∀ x y : V', inter (e x) (e y) = inter (e y) (e x)) (x : V') :
    disjointnessGraphComapIso e inter h_symm h_symm' x = e x := rfl

@[simp, grind =]
theorem disjointnessGraphComapIso_symm_apply {V V' : Type*} (e : V' ≃ V)
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α)
    (h_symm' : ∀ x y : V', inter (e x) (e y) = inter (e y) (e x)) (y : V) :
    (disjointnessGraphComapIso e inter h_symm h_symm').symm y = e.symm y := rfl

@[simp, grind =]
theorem disjointnessGraphComapIso_refl {V : Type*}
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α) :
    disjointnessGraphComapIso (Equiv.refl V) inter h_symm h_symm = Iso.refl := rfl

@[simp, grind =]
theorem disjointnessGraphComapIso_trans {V V' V'' : Type*} (e₁ : V'' ≃ V') (e₂ : V' ≃ V)
    (inter : V → V → ℕ) (h_symm : ∀ α β : V, inter α β = inter β α)
    (h_symm₂ : ∀ x y : V', inter (e₂ x) (e₂ y) = inter (e₂ y) (e₂ x))
    (h_symm₁ : ∀ x y : V'', inter (e₂ (e₁ x)) (e₂ (e₁ y)) = inter (e₂ (e₁ y)) (e₂ (e₁ x))) :
    (disjointnessGraphComapIso e₂ inter h_symm h_symm₂).comp
        (disjointnessGraphComapIso e₁ (fun x y ↦ inter (e₂ x) (e₂ y)) h_symm₂ h_symm₁) =
      disjointnessGraphComapIso (e₁.trans e₂) inter h_symm h_symm₁ := rfl

/-- Mixin class axiomatizing **Hempel's curve-surgery intersection properties** on
`inter : V → V → ℕ`: symmetry, once-intersecting resolution via a mutually disjoint third vertex,
and distance-`≤ 2` surgery halving for `2 ≤ inter α β`. -/
class IsHempelIntersection {V : Type*} (inter : V → V → ℕ) : Prop where
  /-- Symmetry of geometric intersection numbers. -/
  symm : ∀ α β : V, inter α β = inter β α
  /-- Two vertices with `inter α β = 1` admit a third vertex disjoint from both. -/
  step_one : ∀ α β : V, inter α β = 1 → ∃ γ : V, α ≠ γ ∧ γ ≠ β ∧ inter α γ = 0 ∧ inter γ β = 0
  /-- Surgery halving: when `2 ≤ inter α β`, there exists `γ` at extended graph distance `≤ 2`
  from `α` with `inter γ β ≤ inter α β / 2`. -/
  step_halve : ∀ α β : V, 2 ≤ inter α β →
    ∃ γ : V, (disjointnessGraph inter symm).edist α γ ≤ 2 ∧ inter γ β ≤ inter α β / 2

/-- Unpacked characterization of `IsHempelIntersection inter`. -/
@[grind =]
theorem isHempelIntersection_iff {V : Type*} {inter : V → V → ℕ} :
    IsHempelIntersection inter ↔
      ∃ h_symm : ∀ α β : V, inter α β = inter β α,
        (∀ α β : V, inter α β = 1 →
          ∃ γ : V, α ≠ γ ∧ γ ≠ β ∧ inter α γ = 0 ∧ inter γ β = 0) ∧
        (∀ α β : V, 2 ≤ inter α β →
          ∃ γ : V, (disjointnessGraph inter h_symm).edist α γ ≤ 2 ∧
            inter γ β ≤ inter α β / 2) :=
  ⟨fun h ↦ ⟨h.symm, h.step_one, h.step_halve⟩, fun ⟨h_symm, h1, h2⟩ ↦ ⟨h_symm, h1, h2⟩⟩

/-- Pulling back an `IsHempelIntersection` function along `e : V' ≃ V` preserves
`IsHempelIntersection`. -/
theorem IsHempelIntersection.comap_equiv {V V' : Type*} (e : V' ≃ V)
    {inter : V → V → ℕ} [hH : IsHempelIntersection inter] :
    IsHempelIntersection (fun x y ↦ inter (e x) (e y)) where
  symm x y := hH.symm (e x) (e y)
  step_one x y h1 := by
    obtain ⟨γ, hne1, hne2, hi1, hi2⟩ := hH.step_one (e x) (e y) h1
    refine ⟨e.symm γ, fun h ↦ hne1 (by simpa using congrArg e h),
      fun h ↦ hne2 (by simpa using congrArg e h), ?_, ?_⟩
    · simpa using hi1
    · simpa using hi2
  step_halve x y h2 := by
    obtain ⟨γ, hed, hi⟩ := hH.step_halve (e x) (e y) h2
    refine ⟨e.symm γ, ?_, ?_⟩
    · have hiso := (disjointnessGraphComapIso e inter hH.symm
        (fun a b ↦ hH.symm (e a) (e b))).edist_eq x (e.symm γ)
      simp only [disjointnessGraphComapIso_apply, Equiv.apply_symm_apply] at hiso
      exact hiso ▸ hed
    · simpa using hi

/-- Invariance of `IsHempelIntersection` under pullback along any equivalence `e : V' ≃ V`. -/
@[simp]
theorem _root_.Equiv.isHempelIntersection_iff {V V' : Type*} (e : V' ≃ V)
    {inter : V → V → ℕ} :
    IsHempelIntersection (fun x y ↦ inter (e x) (e y)) ↔ IsHempelIntersection inter := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsHempelIntersection.comap_equiv _ _ e inter h⟩
  simpa using @IsHempelIntersection.comap_equiv _ _ e.symm (fun x y ↦ inter (e x) (e y)) h

private theorem edist_disjointnessGraph_le_aux {V : Type*} {inter : V → V → ℕ}
    [hH : IsHempelIntersection inter] :
    ∀ k : ℕ, ∀ α β : V, inter α β ≤ k →
      (disjointnessGraph inter hH.symm).edist α β ≤
        if k = 0 then 1 else ((2 * Nat.log 2 k + 2 : ℕ) : ℕ∞) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α β hle
    rcases eq_or_ne (inter α β) 0 with h0 | hpos
    · by_cases hαβ : α = β
      · subst hαβ
        split_ifs <;> simp
      · have hadj : (disjointnessGraph inter hH.symm).Adj α β := ⟨hαβ, h0⟩
        rw [edist_eq_one_iff_adj.mpr hadj]
        split_ifs
        · exact le_rfl
        · exact mod_cast (by omega : 1 ≤ 2 * Nat.log 2 k + 2)
    · have hk_pos : 0 < k := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) hle
      simp only [hk_pos.ne', ↓reduceIte]
      rcases eq_or_ne (inter α β) 1 with h1 | hge2_ne
      · obtain ⟨γ, hαγ, hγβ, hi1, hi2⟩ := hH.step_one α β h1
        have hadj1 : (disjointnessGraph inter hH.symm).Adj α γ := ⟨hαγ, hi1⟩
        have hadj2 : (disjointnessGraph inter hH.symm).Adj γ β := ⟨hγβ, hi2⟩
        calc (disjointnessGraph inter hH.symm).edist α β
            ≤ (disjointnessGraph inter hH.symm).edist α γ +
                (disjointnessGraph inter hH.symm).edist γ β := SimpleGraph.edist_triangle
          _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr hadj1, edist_eq_one_iff_adj.mpr hadj2]
          _ ≤ ((2 * Nat.log 2 k + 2 : ℕ) : ℕ∞) := mod_cast (by omega : 2 ≤ 2 * Nat.log 2 k + 2)
      · have h2 : 2 ≤ inter α β := by omega
        have hk2 : 2 ≤ k := h2.trans hle
        obtain ⟨γ, hed_αγ, hi_γβ⟩ := hH.step_halve α β h2
        have h_ind := ih (k / 2) (Nat.div_lt_self hk_pos (by decide)) γ β
          (hi_γβ.trans (Nat.div_le_div_right hle))
        simp only [(Nat.div_pos hk2 (by decide)).ne', ↓reduceIte] at h_ind
        calc (disjointnessGraph inter hH.symm).edist α β
            ≤ (disjointnessGraph inter hH.symm).edist α γ +
                (disjointnessGraph inter hH.symm).edist γ β := SimpleGraph.edist_triangle
          _ ≤ 2 + ((2 * Nat.log 2 (k / 2) + 2 : ℕ) : ℕ∞) := add_le_add hed_αγ h_ind
          _ = ((2 * Nat.log 2 k + 2 : ℕ) : ℕ∞) := by
              rw [Nat.log_of_one_lt_of_le (by decide) hk2]
              norm_cast
              ring

/-- Every pair of vertices is joined by a walk in `disjointnessGraph` under
`IsHempelIntersection`. -/
theorem reachable_disjointnessGraph {V : Type*} {inter : V → V → ℕ}
    [hH : IsHempelIntersection inter] (α β : V) :
    (disjointnessGraph inter hH.symm).Reachable α β := by
  rw [← edist_ne_top_iff_reachable]
  refine ne_top_of_le_ne_top ?_ (edist_disjointnessGraph_le_aux (inter α β) α β le_rfl)
  split_ifs
  · exact ENat.one_ne_top
  · exact ENat.natCast_ne_top _

/-- **Connectivity of the curve disjointness graph**: whenever `V` is nonempty and `inter`
satisfies `IsHempelIntersection`, `disjointnessGraph inter` is connected. -/
theorem connected_disjointnessGraph {V : Type*} [Nonempty V] {inter : V → V → ℕ}
    [hH : IsHempelIntersection inter] :
    (disjointnessGraph inter hH.symm).Connected := ⟨reachable_disjointnessGraph⟩

/-- **Hempel's discrete logarithmic distance bound**: for all `α, β : V` with `1 ≤ inter α β`,
`(disjointnessGraph inter IsHempelIntersection.symm).dist α β ≤ 2 * Nat.log 2 (inter α β) + 2`. -/
theorem dist_disjointnessGraph_le_two_mul_log_add_two {V : Type*} {inter : V → V → ℕ}
    [hH : IsHempelIntersection inter] {α β : V} (h : 1 ≤ inter α β) :
    (disjointnessGraph inter hH.symm).dist α β ≤ 2 * Nat.log 2 (inter α β) + 2 := by
  have hreach := reachable_disjointnessGraph (inter := inter) α β
  have hed := edist_disjointnessGraph_le_aux (inter α β) α β le_rfl
  simp only [Nat.pos_iff_ne_zero.mp h, ↓reduceIte, ← hreach.coe_dist_eq_edist] at hed
  exact ENat.natCast_le_natCast.mp hed

/-- **Hempel's real logarithmic distance bound**: for all `α, β : V` with `1 ≤ inter α β`,
`((disjointnessGraph inter IsHempelIntersection.symm).dist α β : ℝ) ≤
  2 * Real.logb 2 (inter α β) + 2`. -/
theorem dist_disjointnessGraph_le_two_mul_logb_add_two {V : Type*} {inter : V → V → ℕ}
    [hH : IsHempelIntersection inter] {α β : V} (h : 1 ≤ inter α β) :
    ((disjointnessGraph inter hH.symm).dist α β : ℝ) ≤ 2 * Real.logb 2 (inter α β) + 2 := by
  have hnat : ((disjointnessGraph inter hH.symm).dist α β : ℝ) ≤
      ((2 * Nat.log 2 (inter α β) + 2 : ℕ) : ℝ) :=
    mod_cast dist_disjointnessGraph_le_two_mul_log_add_two h
  have hlog : (Nat.log 2 (inter α β) : ℝ) ≤ Real.logb 2 (inter α β) := by
    rw [← Real.natFloor_logb_natCast 2 (inter α β)]
    exact Nat.floor_le (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr h))
  push_cast at hnat
  linarith

/-- Explicit exponential-gap intersection function on `ℕ` whose disjointness graph is the infinite
linear path (`n` adjacent to `n + 1`) and whose values attain `0`, `1`, and `2^{d-1} - 1 ≥ 3`. -/
def logGapInter (n m : ℕ) : ℕ := (2 : ℕ) ^ ((n - m) + (m - n)) / 2 - 1

/-- Definitional unfolding of `SimpleGraph.logGapInter`. -/
lemma logGapInter_def (n m : ℕ) : logGapInter n m = (2 : ℕ) ^ ((n - m) + (m - n)) / 2 - 1 := rfl

/-- Self-intersection of `logGapInter` vanishes (`logGapInter n n = 0`). -/
@[simp, grind =]
theorem logGapInter_self (n : ℕ) : logGapInter n n = 0 := by
  simp [logGapInter_def]

/-- Symmetry of `logGapInter`. -/
theorem logGapInter_symm (n m : ℕ) : logGapInter n m = logGapInter m n := by
  rw [logGapInter_def, logGapInter_def, add_comm (n - m) (m - n)]

private lemma logGapInter_adj_succ (a : ℕ) :
    (disjointnessGraph logGapInter logGapInter_symm).Adj a (a + 1) :=
  ⟨by omega, by rw [logGapInter_def, show (a - (a + 1)) + (a + 1 - a) = 1 by omega]; decide⟩

/-- Positive `[Nontrivial]` witness: `logGapInter` on `ℕ` satisfies `IsHempelIntersection`. -/
theorem isHempelIntersection_logGapInter : IsHempelIntersection logGapInter where
  symm := logGapInter_symm
  step_one α β h1 := by
    rw [logGapInter_def] at h1
    have hd : (α - β) + (β - α) = 2 := by
      set d := (α - β) + (β - α)
      rcases d with _ | _ | _ | d
      · simp at h1
      · simp at h1
      · rfl
      · exfalso
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ d + 3)
        omega
    by_cases hle : α ≤ β
    · refine ⟨α + 1, by omega, by omega, (logGapInter_adj_succ α).2, ?_⟩
      rw [logGapInter_def, show (α + 1 - β) + (β - (α + 1)) = 1 by omega]
      decide
    · refine ⟨β + 1, by omega, by omega, ?_, ?_⟩
      · rw [logGapInter_def, show (α - (β + 1)) + (β + 1 - α) = 1 by omega]
        decide
      · rw [logGapInter_symm]
        exact (logGapInter_adj_succ β).2
  step_halve α β h2 := by
    rw [logGapInter_def] at h2
    have hd : 3 ≤ (α - β) + (β - α) := by
      set d := (α - β) + (β - α)
      rcases d with _ | _ | _ | d <;> first | simp at h2 | omega
    by_cases hle : α ≤ β
    · refine ⟨α + 1, ?_, ?_⟩
      · rw [edist_eq_one_iff_adj.mpr (logGapInter_adj_succ α)]
        exact one_le_two
      · rw [logGapInter_def, logGapInter_def]
        set k := β - (α + 1)
        rw [show (α + 1 - β) + (β - (α + 1)) = k by omega,
          show (α - β) + (β - α) = k + 1 by omega, pow_succ]
        omega
    · refine ⟨α - 1, ?_, ?_⟩
      · have hadj : (disjointnessGraph logGapInter logGapInter_symm).Adj α (α - 1) := by
          have h := (logGapInter_adj_succ (α - 1)).symm
          rwa [show α - 1 + 1 = α by omega] at h
        rw [edist_eq_one_iff_adj.mpr hadj]
        exact one_le_two
      · rw [logGapInter_def, logGapInter_def]
        set k := (α - 1) - β
        rw [show (α - 1 - β) + (β - (α - 1)) = k by omega,
          show (α - β) + (β - α) = k + 1 by omega, pow_succ]
        omega

/-- Active branch witness: `logGapInter` on `ℕ` attains intersection values `0`, `1`, and `≥ 2`. -/
theorem exists_logGapInter_values :
    logGapInter 0 1 = 0 ∧ logGapInter 0 2 = 1 ∧ 2 ≤ logGapInter 0 3 := by decide

/-- Negative `[Nontrivial]` witness: the symmetric constant-`1` function on `ℤ` fails
`IsHempelIntersection`. -/
theorem not_isHempelIntersection_const_one_int :
    ¬ IsHempelIntersection (fun (_ _ : ℤ) ↦ (1 : ℕ)) := by
  intro hH
  obtain ⟨_, _, _, h0, _⟩ := hH.step_one 0 1 rfl
  exact one_ne_zero h0

end HempelCurveGraph

end SimpleGraph
