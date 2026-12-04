module

public import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Predecessor-Skipping Coface Retractions and Dimension Factorizations

This module constructs predecessor-skipping coface retractions on standard finite ordinals and in
`SimplexCategory`, establishes the order-theoretic Galois insertions and coinsertions between
coface embeddings (`Fin.succAbove`) and codegeneracy surjections (`Fin.predAbove`), proves
boundary-face pushforward retraction on `Convexity.StdSimplex` and topological simplices, and
derives dimension-comparison coface and codegeneracy factorizations in `SimplexCategory`.

## Main declarations

- `Fin.predSkippingFun`, `Fin.predSkippingOrderHom`,
  `Fin.predSkippingOrderHom_zero_zero`, `Fin.val_predSkippingOrderHom_zero_of_ne_zero`,
  `Fin.val_predSkippingOrderHom_of_ne_zero`,
  `Fin.predSkippingOrderHom_eq_predAboveOrderHom`, `Fin.predSkippingOrderHom_succAbove`,
  `Fin.succAbove_predSkippingOrderHom`: the predecessor-skipping order homomorphism
  `Fin (n + 2) →o Fin (n + 1)`, its guarded piecewise evaluation formulas, its identification with
  `Fin.predAboveOrderHom`, and its retraction and complementary section identities with respect to
  `Fin.succAbove`.
- `Fin.galoisCoinsertionSuccSuccAbovePredAbove`, `Fin.galoisConnection_succ_succAbove_predAbove`,
  `Fin.galoisInsertionPredAboveCastSuccSuccAbove`,
  `Fin.galoisConnection_predAbove_castSucc_succAbove`,
  `Fin.galoisInsertionPredSkippingOrderHomZero`, `Fin.galoisConnection_predSkippingOrderHom_zero`,
  `Fin.galoisCoinsertionSuccAbovePredSkippingOrderHom`,
  `Fin.galoisConnection_succAbove_predSkippingOrderHom`: constructive Galois insertions and
  coinsertions between `Fin.succAbove`, `Fin.predAbove`, and `Fin.predSkippingOrderHom`.
- `Convexity.StdSimplex.map_succAbove_map_predSkippingOrderHom`,
  `SimplexCategory.toTop_map_δ_predSkippingHom`: boundary-face pushforward retraction on algebraic
  and topological standard simplices when the `j`-th barycentric weight vanishes.
- `SimplexCategory.predSkippingHom`, `SimplexCategory.predSkippingHom_eq_σ`,
  `SimplexCategory.δ_comp_predSkippingHom`, `SimplexCategory.splitMonoδ`,
  `SimplexCategory.isSplitMono_δ`, `SimplexCategory.comp_predSkippingHom_eq_factor_δ`,
  `SimplexCategory.comp_predSkippingHom_comp_δ`: predecessor-skipping retractions, canonical
  `CategoryTheory.SplitMono` witnesses for `SimplexCategory.δ`, and explicit coface factorization.
- `SimplexCategory.exists_predSkippingHom_factor_δ_of_le`, `SimplexCategory.factor_δ_of_le`,
  `SimplexCategory.factor_σ_of_not_strictMono`, `SimplexCategory.factor_σ_of_le`,
  `SimplexCategory.eq_id_or_factor_σ_self`, `SimplexCategory.eq_id_or_factor_δ_self`:
  dimension-comparison and endomorphism factorizations through `SimplexCategory.δ` and
  `SimplexCategory.σ`.
-/

public section

universe u

open CategoryTheory Convexity
open scoped Simplicial

namespace Fin

/-- Underlying function of `Fin.predSkippingOrderHom` at `j : Fin (n + 2)`, sending `y` to `y` when
`y < j` or `y = 0`, and to `y - 1` when `j ≤ y` and `1 ≤ y`. -/
@[expose]
def predSkippingFun {n : ℕ} (j y : Fin (n + 2)) : Fin (n + 1) :=
  if h : y.1 < j.1 ∨ y.1 = 0 then
    ⟨y.1, by omega⟩
  else
    ⟨y.1 - 1, by omega⟩

/-- Defining piecewise expression for `Fin.predSkippingFun`. -/
lemma predSkippingFun_def {n : ℕ} (j y : Fin (n + 2)) :
    predSkippingFun j y =
      if h : y.1 < j.1 ∨ y.1 = 0 then ⟨y.1, by omega⟩ else ⟨y.1 - 1, by omega⟩ :=
  rfl

/-- Natural-number value of `Fin.predSkippingFun j y`. -/
@[simp, grind =]
lemma val_predSkippingFun {n : ℕ} (j y : Fin (n + 2)) :
    (predSkippingFun j y).1 = if y.1 < j.1 ∨ y.1 = 0 then y.1 else y.1 - 1 := by
  dsimp only [predSkippingFun]
  split_ifs <;> rfl

/-- The predecessor-skipping order homomorphism `Fin (n + 2) →o Fin (n + 1)` at `j : Fin (n + 2)`,
sending `y` to `y` when `y < j` or `y = 0` and to `y - 1` otherwise, left-inverse to
`Fin.succAbove j`. -/
@[expose]
def predSkippingOrderHom {n : ℕ} (j : Fin (n + 2)) : Fin (n + 2) →o Fin (n + 1) where
  toFun := predSkippingFun j
  monotone' a b hab := by
    rw [Fin.le_iff_val_le_val, val_predSkippingFun, val_predSkippingFun]
    have hab' : a.1 ≤ b.1 := hab
    split_ifs <;> omega

/-- Evaluating `Fin.predSkippingOrderHom j` at `y` yields `Fin.predSkippingFun j y`. -/
lemma predSkippingOrderHom_def {n : ℕ} (j y : Fin (n + 2)) :
    predSkippingOrderHom j y = predSkippingFun j y :=
  rfl

/-- The underlying function of `Fin.predSkippingOrderHom j` is `Fin.predSkippingFun j`. -/
lemma coe_predSkippingOrderHom {n : ℕ} (j : Fin (n + 2)) :
    ⇑(predSkippingOrderHom j) = predSkippingFun j :=
  rfl

/-- Natural-number value of `Fin.predSkippingOrderHom j y`. -/
@[simp, grind =]
lemma val_predSkippingOrderHom {n : ℕ} (j y : Fin (n + 2)) :
    (predSkippingOrderHom j y).1 = if y.1 < j.1 ∨ y.1 = 0 then y.1 else y.1 - 1 :=
  val_predSkippingFun j y

private lemma val_predSkippingOrderHom_eq_ite_aux {n : ℕ} (j y : Fin (n + 2)) :
    (predSkippingOrderHom j y).1 = if y.1 < j.1 then y.1 else y.1 - 1 := by
  rw [val_predSkippingOrderHom]
  split_ifs <;> omega

/-- Evaluating `Fin.predSkippingOrderHom 0` at `0` yields `0`. -/
@[simp, grind =]
lemma predSkippingOrderHom_zero_zero {n : ℕ} :
    predSkippingOrderHom (0 : Fin (n + 2)) 0 = 0 :=
  rfl

/-- For any nonzero `y : Fin (n + 2)`, `(Fin.predSkippingOrderHom 0 y).1 = y.1 - 1`. -/
lemma val_predSkippingOrderHom_zero_of_ne_zero {n : ℕ} {y : Fin (n + 2)} (hy : y ≠ 0) :
    (predSkippingOrderHom (0 : Fin (n + 2)) y).1 = y.1 - 1 := by
  rw [val_predSkippingOrderHom, ite_eq_right]
  rintro (h | h)
  · exact Nat.not_lt_zero _ h
  · exact hy (Fin.ext h)

/-- For any nonzero `j : Fin (n + 2)`, `(Fin.predSkippingOrderHom j y).1` equals `y.1` when
`y.1 < j.1` and `y.1 - 1` otherwise (with `1 ≤ j.1 ≤ y.1` in the second branch). -/
lemma val_predSkippingOrderHom_of_ne_zero {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0)
    (y : Fin (n + 2)) :
    (predSkippingOrderHom j y).1 = if y.1 < j.1 then y.1 else y.1 - 1 := by
  have hor : (y.1 < j.1 ∨ y.1 = 0) ↔ y.1 < j.1 :=
    or_iff_left_of_imp fun hy0 ↦ by rw [hy0]; exact Fin.pos_iff_ne_zero.mpr hj
  simp only [val_predSkippingOrderHom, hor]

/-- At every `j : Fin (n + 2)`, `Fin.predSkippingOrderHom j` coincides with the codegeneracy order
homomorphism `(Fin.predAbove 0 j).predAboveOrderHom`. -/
lemma predSkippingOrderHom_eq_predAboveOrderHom {n : ℕ} (j : Fin (n + 2)) :
    predSkippingOrderHom j = (Fin.predAbove 0 j).predAboveOrderHom := by
  ext y
  rw [val_predSkippingOrderHom_eq_ite_aux, Fin.predAboveOrderHom_coe]
  have hp : ∀ (a : Fin (n + 1)) (b : Fin (n + 2)),
      (a.predAbove b).1 = if a.1 < b.1 then b.1 - 1 else b.1 := by
    intro a b
    by_cases h : a.castSucc < b
    · have h1 : a.1 < b.1 := h
      simp [Fin.predAbove_of_castSucc_lt a b h, h1]
    · have hle : b ≤ a.castSucc := le_of_not_gt h
      have h1 : ¬ a.1 < b.1 := not_lt.mpr hle
      simp [Fin.predAbove_of_le_castSucc a b hle, h1]
  have h0 : (0 : Fin (n + 1)).1 = 0 := rfl
  rw [hp, hp, h0]
  split_ifs <;> omega

/-- `Fin.predSkippingOrderHom j` is a left inverse to `Fin.succAbove j`. -/
@[simp, grind =]
lemma predSkippingOrderHom_succAbove {n : ℕ} (j : Fin (n + 2)) (x : Fin (n + 1)) :
    predSkippingOrderHom j (j.succAbove x) = x := by
  ext
  rw [val_predSkippingOrderHom_eq_ite_aux]
  by_cases hx : x.castSucc < j
  · have hlt : x.1 < j.1 := hx
    simp [Fin.succAbove_of_castSucc_lt j x hx, hlt]
  · have hle : j ≤ x.castSucc := le_of_not_gt hx
    have h1 : j.succAbove x = x.succ := Fin.succAbove_of_le_castSucc j x hle
    have h2 : ¬ x.1 + 1 < j.1 := not_lt.mpr (Nat.le_succ_of_le hle)
    simp [h1, h2]

/-- Away from the omitted index `j`, `Fin.succAbove j` is a left inverse to
`Fin.predSkippingOrderHom j`. -/
lemma succAbove_predSkippingOrderHom {n : ℕ} {j y : Fin (n + 2)} (hy : y ≠ j) :
    j.succAbove (predSkippingOrderHom j y) = y := by
  ext
  by_cases hlt : y.1 < j.1
  · have hcast : (predSkippingOrderHom j y).castSucc < j := by
      rw [Fin.lt_def, Fin.val_castSucc, val_predSkippingOrderHom_eq_ite_aux]
      simp [hlt]
    rw [Fin.succAbove_of_castSucc_lt j _ hcast, Fin.val_castSucc,
      val_predSkippingOrderHom_eq_ite_aux]
    simp [hlt]
  · have hyval : y.1 ≠ j.1 := fun h ↦ hy (Fin.ext h)
    have hle : j ≤ (predSkippingOrderHom j y).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, val_predSkippingOrderHom_eq_ite_aux]
      simp only [hlt, ↓reduceIte]
      omega
    rw [Fin.succAbove_of_le_castSucc j _ hle, Fin.val_succ, val_predSkippingOrderHom_eq_ite_aux]
    simp only [hlt, ↓reduceIte]
    omega

/-- Constructive Galois coinsertion between `i.succ.succAbove` and `i.predAbove` for
`i : Fin (n + 1)`. -/
@[expose]
def galoisCoinsertionSuccSuccAbovePredAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisCoinsertion i.succ.succAbove i.predAbove :=
  GaloisCoinsertion.monotoneIntro i.predAbove_right_monotone (strictMono_succAbove i.succ).monotone
    (fun y ↦ if hy : y = i.succ then by
      subst hy
      rw [predAbove_succ_self, succAbove_of_castSucc_lt _ _ castSucc_lt_succ]
      exact castSucc_le_succ i
    else (succ_succAbove_predAbove hy).le)
    (fun x ↦ by
      have hpred : predSkippingOrderHom i.succ = i.predAboveOrderHom := by
        rw [predSkippingOrderHom_eq_predAboveOrderHom, predAbove_zero_succ]
      exact (DFunLike.congr_fun hpred (i.succ.succAbove x)).symm.trans
        (predSkippingOrderHom_succAbove i.succ x))

/-- Choice function of `Fin.galoisCoinsertionSuccSuccAbovePredAbove`. -/
@[simp, grind =]
lemma galoisCoinsertionSuccSuccAbovePredAbove_choice {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 2))
    (h : y ≤ i.succ.succAbove (i.predAbove y)) :
    (galoisCoinsertionSuccSuccAbovePredAbove i).choice y h = i.predAbove y :=
  rfl

/-- For every `i : Fin (n + 1)`, `i.succ.succAbove` is left adjoint to `i.predAbove`:
`i.succ.succAbove x ≤ y ↔ x ≤ i.predAbove y`. -/
lemma galoisConnection_succ_succAbove_predAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisConnection i.succ.succAbove i.predAbove :=
  (galoisCoinsertionSuccSuccAbovePredAbove i).gc

/-- Constructive Galois insertion between `i.predAbove` and `i.castSucc.succAbove` for
`i : Fin (n + 1)`. -/
@[expose]
def galoisInsertionPredAboveCastSuccSuccAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisInsertion i.predAbove i.castSucc.succAbove :=
  GaloisInsertion.monotoneIntro
    (strictMono_succAbove i.castSucc).monotone i.predAbove_right_monotone
    (fun y ↦ if hy : y = i.castSucc then by
      subst hy
      rw [predAbove_castSucc_self, succAbove_castSucc_self]
      exact castSucc_le_succ i
    else (succAbove_predAbove hy).ge)
    (predAbove_succAbove i)

/-- Choice function of `Fin.galoisInsertionPredAboveCastSuccSuccAbove`. -/
@[simp, grind =]
lemma galoisInsertionPredAboveCastSuccSuccAbove_choice {n : ℕ} (i : Fin (n + 1)) (y : Fin (n + 2))
    (h : i.castSucc.succAbove (i.predAbove y) ≤ y) :
    (galoisInsertionPredAboveCastSuccSuccAbove i).choice y h = i.predAbove y :=
  rfl

/-- For every `i : Fin (n + 1)`, `i.predAbove` is left adjoint to `i.castSucc.succAbove`:
`i.predAbove y ≤ x ↔ y ≤ i.castSucc.succAbove x`. -/
lemma galoisConnection_predAbove_castSucc_succAbove {n : ℕ} (i : Fin (n + 1)) :
    GaloisConnection i.predAbove i.castSucc.succAbove :=
  (galoisInsertionPredAboveCastSuccSuccAbove i).gc

/-- Constructive Galois insertion between `Fin.predSkippingOrderHom 0` and `Fin.succAbove 0`. -/
@[expose]
def galoisInsertionPredSkippingOrderHomZero {n : ℕ} :
    GaloisInsertion (predSkippingOrderHom (0 : Fin (n + 2))) (Fin.succAbove 0) :=
  GaloisInsertion.monotoneIntro (strictMono_succAbove 0).monotone (predSkippingOrderHom 0).monotone
    (fun y ↦ if hy : y = 0 then by subst hy; exact Fin.zero_le _
      else (succAbove_predSkippingOrderHom hy).ge)
    (predSkippingOrderHom_succAbove 0)

/-- Choice function of `Fin.galoisInsertionPredSkippingOrderHomZero`. -/
@[simp, grind =]
lemma galoisInsertionPredSkippingOrderHomZero_choice {n : ℕ} (y : Fin (n + 2))
    (h : Fin.succAbove 0 (predSkippingOrderHom (0 : Fin (n + 2)) y) ≤ y) :
    galoisInsertionPredSkippingOrderHomZero.choice y h =
      predSkippingOrderHom (0 : Fin (n + 2)) y :=
  rfl

/-- At `j = 0`, `Fin.predSkippingOrderHom 0` is left adjoint to `Fin.succAbove 0`. -/
lemma galoisConnection_predSkippingOrderHom_zero {n : ℕ} :
    GaloisConnection (predSkippingOrderHom (0 : Fin (n + 2))) (Fin.succAbove 0) :=
  galoisInsertionPredSkippingOrderHomZero.gc

/-- Constructive Galois coinsertion between `Fin.succAbove j` and `Fin.predSkippingOrderHom j`
whenever `j ≠ 0`. -/
@[expose]
def galoisCoinsertionSuccAbovePredSkippingOrderHom {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0) :
    GaloisCoinsertion (Fin.succAbove j) (predSkippingOrderHom j) :=
  GaloisCoinsertion.monotoneIntro
    (predSkippingOrderHom j).monotone (strictMono_succAbove j).monotone
    (fun y ↦ if hy : y = j then by
      subst hy
      have hypos : 0 < y.1 := Fin.pos_iff_ne_zero.mpr hj
      have hcast : (predSkippingOrderHom y y).castSucc < y := by
        rw [Fin.lt_def, Fin.val_castSucc, val_predSkippingOrderHom_of_ne_zero hj]
        simp only [lt_self_iff_false, ↓reduceIte]
        omega
      rw [Fin.succAbove_of_castSucc_lt y _ hcast]
      exact hcast.le
    else (succAbove_predSkippingOrderHom hy).le)
    (predSkippingOrderHom_succAbove j)

/-- Choice function of `Fin.galoisCoinsertionSuccAbovePredSkippingOrderHom`. -/
@[simp, grind =]
lemma galoisCoinsertionSuccAbovePredSkippingOrderHom_choice {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0)
    (y : Fin (n + 2)) (h : y ≤ Fin.succAbove j (predSkippingOrderHom j y)) :
    (galoisCoinsertionSuccAbovePredSkippingOrderHom hj).choice y h = predSkippingOrderHom j y :=
  rfl

/-- For every nonzero `j : Fin (n + 2)`, `Fin.succAbove j` is left adjoint to
`Fin.predSkippingOrderHom j`. -/
lemma galoisConnection_succAbove_predSkippingOrderHom {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0) :
    GaloisConnection (Fin.succAbove j) (predSkippingOrderHom j) :=
  (galoisCoinsertionSuccAbovePredSkippingOrderHom hj).gc

end Fin

namespace Convexity.StdSimplex

section Semiring

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

/-- If a point `t` of the standard `(n + 1)`-simplex over `R` has vanishing `j`-th barycentric
weight (`t.weights j = 0`), then pushing `t` forward along `Fin.predSkippingOrderHom j` and back
along `(Fin.succAboveOrderEmb j).toOrderHom` recovers `t`. -/
lemma map_succAbove_map_predSkippingOrderHom {n : ℕ} (j : Fin (n + 2))
    {t : StdSimplex R (Fin (n + 2))} (ht : t.weights j = 0) :
    (t.map (Fin.predSkippingOrderHom j)).map (Fin.succAboveOrderEmb j).toOrderHom = t := by
  rw [StdSimplex.map_map]
  ext i
  rw [StdSimplex.weights_map]
  have hcongr :
      Finsupp.mapDomain
        (fun x ↦ (Fin.succAboveOrderEmb j).toOrderHom (Fin.predSkippingOrderHom j x))
        t.weights = Finsupp.mapDomain id t.weights :=
    Finsupp.mapDomain_congr fun x hx ↦
      Fin.succAbove_predSkippingOrderHom fun hxj ↦ Finsupp.mem_support_iff.mp hx (hxj ▸ ht)
  rw [hcongr, Finsupp.mapDomain_id]

end Semiring

end Convexity.StdSimplex

namespace SimplexCategory

/-- The predecessor-skipping morphism `⦋n + 1⦌ ⟶ ⦋n⦌` in `SimplexCategory` retracting the `j`-th
coface morphism `SimplexCategory.δ j`. -/
@[expose]
def predSkippingHom {n : ℕ} (j : Fin (n + 2)) : ⦋n + 1⦌ ⟶ ⦋n⦌ :=
  mkHom (Fin.predSkippingOrderHom j)

/-- Defining expression of `SimplexCategory.predSkippingHom` via `SimplexCategory.mkHom`. -/
lemma predSkippingHom_def {n : ℕ} (j : Fin (n + 2)) :
    predSkippingHom j = mkHom (Fin.predSkippingOrderHom j) :=
  rfl

/-- The underlying order homomorphism of `SimplexCategory.predSkippingHom j` is
`Fin.predSkippingOrderHom j`. -/
@[simp, grind =]
lemma predSkippingHom_toOrderHom {n : ℕ} (j : Fin (n + 2)) :
    (predSkippingHom j).toOrderHom = Fin.predSkippingOrderHom j :=
  rfl

/-- At every `j : Fin (n + 2)`, `SimplexCategory.predSkippingHom j` equals the codegeneracy
morphism `SimplexCategory.σ (Fin.predAbove 0 j)`. -/
lemma predSkippingHom_eq_σ {n : ℕ} (j : Fin (n + 2)) :
    predSkippingHom j = σ (Fin.predAbove 0 j) :=
  Hom.ext _ _ (Fin.predSkippingOrderHom_eq_predAboveOrderHom j)

/-- `SimplexCategory.predSkippingHom j` is a right inverse (retraction) to `SimplexCategory.δ j`. -/
@[reassoc (attr := simp), grind =]
lemma δ_comp_predSkippingHom {n : ℕ} (j : Fin (n + 2)) :
    δ j ≫ predSkippingHom j = 𝟙 ⦋n⦌ := by
  ext x : 3
  exact Fin.predSkippingOrderHom_succAbove j x

/-- Canonical `CategoryTheory.SplitMono` datum for the coface morphism `SimplexCategory.δ j` with
retraction `SimplexCategory.predSkippingHom j`. -/
@[expose]
def splitMonoδ {n : ℕ} (j : Fin (n + 2)) : SplitMono (δ j) where
  retraction := predSkippingHom j
  id := δ_comp_predSkippingHom j

/-- Defining structure expression for `SimplexCategory.splitMonoδ`. -/
lemma splitMonoδ_def {n : ℕ} (j : Fin (n + 2)) :
    splitMonoδ j = ⟨predSkippingHom j, δ_comp_predSkippingHom j⟩ :=
  rfl

/-- The retraction of `SimplexCategory.splitMonoδ j` is `SimplexCategory.predSkippingHom j`. -/
@[simp, grind =]
lemma splitMonoδ_retraction {n : ℕ} (j : Fin (n + 2)) :
    (splitMonoδ j).retraction = predSkippingHom j :=
  rfl

/-- Every coface morphism `SimplexCategory.δ j` in `SimplexCategory` is a split monomorphism. -/
instance isSplitMono_δ {n : ℕ} (j : Fin (n + 2)) : IsSplitMono (δ j) :=
  IsSplitMono.mk' (splitMonoδ j)

/-- Postcomposing `θ : ⦋m⦌ ⟶ ⦋n + 1⦌` with `SimplexCategory.predSkippingHom j` agrees with
`SimplexCategory.factor_δ θ j`. -/
lemma comp_predSkippingHom_eq_factor_δ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (j : Fin (n + 2)) :
    θ ≫ predSkippingHom j = factor_δ θ j := by
  rw [predSkippingHom_eq_σ, factor_δ]

/-- Any morphism `θ : ⦋m⦌ ⟶ ⦋n + 1⦌` in `SimplexCategory` whose image omits `j : Fin (n + 2)`
factors through `SimplexCategory.δ j` via `θ ≫ SimplexCategory.predSkippingHom j`. -/
lemma comp_predSkippingHom_comp_δ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (j : Fin (n + 2))
    (hj : ∀ k : Fin (m + 1), θ.toOrderHom k ≠ j) :
    (θ ≫ predSkippingHom j) ≫ δ j = θ := by
  rw [comp_predSkippingHom_eq_factor_δ]
  exact factor_δ_spec θ j hj

/-- If a point `t` of the topological `(n + 1)`-simplex `SimplexCategory.toTop.obj ⦋n + 1⦌` lies on
the `j`-th boundary face (`t.down.weights j = 0`), then `t` is the pushforward along
`SimplexCategory.δ j` of its image under `SimplexCategory.predSkippingHom j`. -/
lemma toTop_map_δ_predSkippingHom {n : ℕ} (j : Fin (n + 2))
    {t : toTop.{u}.obj ⦋n + 1⦌} (ht : t.down.weights j = 0) :
    toTop.{u}.map (δ j) (toTop.{u}.map (predSkippingHom j) t) = t :=
  ULift.ext (StdSimplex.map_succAbove_map_predSkippingOrderHom j ht)

/-- Every morphism `θ : ⦋k⦌ ⟶ ⦋n + 1⦌` in `SimplexCategory` with `k ≤ n` omits at least one vertex
`j : Fin (n + 2)` and factors explicitly as `(θ ≫ predSkippingHom j) ≫ δ j`. -/
lemma exists_predSkippingHom_factor_δ_of_le {k n : ℕ} (hk : k ≤ n) (θ : ⦋k⦌ ⟶ ⦋n + 1⦌) :
    ∃ j : Fin (n + 2), θ = (θ ≫ predSkippingHom j) ≫ δ j := by
  have hnsurj : ¬ Function.Surjective θ.toOrderHom := fun hsurj ↦ by
    have hcard := Fintype.card_le_of_surjective θ.toOrderHom hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), ∀ x : Fin (k + 1), θ.toOrderHom x ≠ j := by
    by_contra! h
    exact hnsurj h
  exact ⟨j, (comp_predSkippingHom_comp_δ θ j hj).symm⟩

/-- Every morphism `θ : ⦋k⦌ ⟶ ⦋n + 1⦌` in `SimplexCategory` with `k ≤ n` factors through some
coface morphism `SimplexCategory.δ j`. -/
lemma factor_δ_of_le {k n : ℕ} (hk : k ≤ n) (θ : ⦋k⦌ ⟶ ⦋n + 1⦌) :
    ∃ (j : Fin (n + 2)) (θ' : ⦋k⦌ ⟶ ⦋n⦌), θ = θ' ≫ δ j := by
  obtain ⟨j, hj⟩ := exists_predSkippingHom_factor_δ_of_le hk θ
  exact ⟨j, θ ≫ predSkippingHom j, hj⟩

/-- Every morphism `θ : ⦋n + 1⦌ ⟶ Δ'` in `SimplexCategory` whose underlying order homomorphism is
not strictly monotone factors through some codegeneracy morphism `SimplexCategory.σ i`. -/
lemma factor_σ_of_not_strictMono {n : ℕ} {Δ' : SimplexCategory} (θ : ⦋n + 1⦌ ⟶ Δ')
    (hθ : ¬ StrictMono θ.toOrderHom) :
    ∃ (i : Fin (n + 1)) (θ' : ⦋n⦌ ⟶ Δ'), θ = σ i ≫ θ' :=
  eq_σ_comp_of_not_injective θ fun hinj ↦ hθ (θ.toOrderHom.monotone.strictMono_of_injective hinj)

/-- Every morphism `θ : ⦋n + 1⦌ ⟶ ⦋m⦌` in `SimplexCategory` with `m ≤ n` factors through some
codegeneracy morphism `SimplexCategory.σ i`. -/
lemma factor_σ_of_le {n m : ℕ} (hm : m ≤ n) (θ : ⦋n + 1⦌ ⟶ ⦋m⦌) :
    ∃ (i : Fin (n + 1)) (θ' : ⦋n⦌ ⟶ ⦋m⦌), θ = σ i ≫ θ' :=
  factor_σ_of_not_strictMono θ fun hsm ↦ by
    have hcard := Fintype.card_le_of_injective θ.toOrderHom hsm.injective
    simp only [Fintype.card_fin] at hcard
    omega

/-- Every endomorphism `θ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌` in `SimplexCategory` is either the identity or
factors through some codegeneracy morphism `SimplexCategory.σ i`. -/
lemma eq_id_or_factor_σ_self {n : ℕ} (θ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    θ = 𝟙 ⦋n + 1⦌ ∨ ∃ (i : Fin (n + 1)) (θ' : ⦋n⦌ ⟶ ⦋n + 1⦌), θ = σ i ≫ θ' := by
  by_cases hsm : StrictMono θ.toOrderHom
  · have : Mono θ := mono_iff_injective.mpr hsm.injective
    exact Or.inl (eq_id_of_mono θ)
  · exact Or.inr (factor_σ_of_not_strictMono θ hsm)

/-- Every endomorphism `θ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌` in `SimplexCategory` is either the identity or
factors through some coface morphism `SimplexCategory.δ j`. -/
lemma eq_id_or_factor_δ_self {n : ℕ} (θ : ⦋n + 1⦌ ⟶ ⦋n + 1⦌) :
    θ = 𝟙 ⦋n + 1⦌ ∨ ∃ (j : Fin (n + 2)) (θ' : ⦋n + 1⦌ ⟶ ⦋n⦌), θ = θ' ≫ δ j := by
  by_cases hsurj : Function.Surjective θ.toOrderHom
  · have : Epi θ := epi_iff_surjective.mpr hsurj
    exact Or.inl (eq_id_of_epi θ)
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), ∀ k : Fin (n + 2), θ.toOrderHom k ≠ j := by
      by_contra! h
      exact hsurj h
    exact Or.inr ⟨j, θ ≫ predSkippingHom j, (comp_predSkippingHom_comp_δ θ j hj).symm⟩

end SimplexCategory
