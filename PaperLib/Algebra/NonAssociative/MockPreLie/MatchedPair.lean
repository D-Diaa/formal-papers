module

public import PaperLib.Algebra.NonAssociative.MockPreLie.Representation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Matched Pairs of Mock-Lie and Mock-Pre-Lie Algebras

Matched pairs of mock-Lie algebras and mock-pre-Lie algebras over an arbitrary commutative ring `R`,
bicrossed mock-Lie and mock-pre-Lie products on `U × V` together with subalgebra-extraction
converses, passage from matched pairs of mock-pre-Lie algebras to matched pairs of their
sub-adjacent mock-Lie algebras, and characteristic-free separation witnesses.

## Main declarations

- `LinearMap.IsMockLieHalfMatchedPair`, `LinearMap.IsMockLieMatchedPair`,
  `LinearMap.matchedMockLieBracket`, `LinearMap.isMockLieHom_inl_matched`,
  `LinearMap.isMockLieHom_inr_matched`, `LinearMap.isMockLieBracket_matchedMockLieBracket_iff`,
  `LinearMap.exists_isMockLieMatchedPair_of_isMockLieBracket_prod`: matched pairs of mock-Lie
  algebras, bicrossed bracket on `U × V`, and direct-sum subalgebra decomposition
  characterization.
- `LinearMap.IsMockPreLieHalfMatchedPair`, `LinearMap.IsMockPreLieMatchedPair`,
  `LinearMap.matchedMockPreLieMul`, `LinearMap.subAdjacentBracket_matchedMockPreLieMul`,
  `LinearMap.isMulHom_inl_matched`, `LinearMap.isMulHom_inr_matched`,
  `LinearMap.isMockPreLie_matchedMockPreLieMul_iff`,
  `LinearMap.exists_isMockPreLieMatchedPair_of_isMockPreLie_prod`: matched pairs of mock-pre-Lie
  algebras, bicrossed multiplication on `U × V`, and direct-sum subalgebra decomposition
  characterization.
- `LinearMap.IsMockPreLieMatchedPair.isMockLieMatchedPair_subAdjacent`: passage from a matched
  pair of mock-pre-Lie algebras `(U, V; (ρ₁, μ₁), (ρ₂, μ₂))` to a matched pair of their
  sub-adjacent mock-Lie algebras with actions `ρ₁ + μ₁` and `ρ₂ + μ₂`.
- `LinearMap.revQuadNilpMul`, `LinearMap.isMockPreLie_revQuadNilpMul`,
  `LinearMap.twoNilpAsymMul`, `LinearMap.isMockPreLie_twoNilpAsymMul`,
  `LinearMap.isMockPreLieMatchedPair_quadNilp_regular_zero`,
  `LinearMap.exists_not_isMockPreLieMatchedPair_of_reps`: characteristic-free separation
  witnesses.
-/

public section

namespace LinearMap

section ProdExtractHelpers
variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]

private def prodAct₂ (m : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)) :
    U →ₗ[R] Module.End R V :=
  (LinearMap.llcomp R V (U × V) V (LinearMap.snd R U V)).comp
    ((m.compl₂ (LinearMap.inr R U V)).comp (LinearMap.inl R U V))

private lemma prodAct₂_apply (m : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)) (x : U) (v : V) :
    prodAct₂ m x v = (m (x, 0) (0, v)).2 := rfl

private def prodAct₁ (m : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)) :
    V →ₗ[R] Module.End R U :=
  (LinearMap.llcomp R U (U × V) U (LinearMap.fst R U V)).comp
    ((m.flip.compl₂ (LinearMap.inl R U V)).comp (LinearMap.inr R U V))

private lemma prodAct₁_apply (m : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)) (v : V) (x : U) :
    prodAct₁ m v x = (m (x, 0) (0, v)).1 := rfl

end ProdExtractHelpers

/-! ### 1. Matched Pairs of Mock-Lie Algebras -/

section MockLieMatchedPair
variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]

/-- Directed compatibility half-identity for a mock-Lie matched pair valued in `U`. -/
def IsMockLieHalfMatchedPair (bracket₁ : U →ₗ[R] U →ₗ[R] U)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) : Prop :=
  ∀ (x y : U) (u : V),
    μ u (bracket₁ x y) + bracket₁ (μ u x) y + bracket₁ x (μ u y) +
      μ (ρ x u) y + μ (ρ y u) x = 0

/-- Definitional unfolding of `LinearMap.IsMockLieHalfMatchedPair`. -/
theorem isMockLieHalfMatchedPair_def (bracket₁ : U →ₗ[R] U →ₗ[R] U)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    IsMockLieHalfMatchedPair bracket₁ ρ μ =
      (∀ (x y : U) (u : V),
        μ u (bracket₁ x y) + bracket₁ (μ u x) y + bracket₁ x (μ u y) +
          μ (ρ x u) y + μ (ρ y u) x = 0) := by rfl

theorem isMockLieHalfMatchedPair_iff {bracket₁ : U →ₗ[R] U →ₗ[R] U}
    {ρ : U →ₗ[R] Module.End R V} {μ : V →ₗ[R] Module.End R U} :
    IsMockLieHalfMatchedPair bracket₁ ρ μ ↔
      ∀ (x y : U) (u : V),
        μ u (bracket₁ x y) + bracket₁ (μ u x) y + bracket₁ x (μ u y) +
          μ (ρ x u) y + μ (ρ y u) x = 0 := by rfl

/-- Two mock-Lie algebras `(U, bracket₁)` and `(V, bracket₂)` equipped with representations
`ρ : U →ₗ[R] Module.End R V` and `μ : V →ₗ[R] Module.End R U` form a *matched pair of mock-Lie
algebras* if both half-identities hold. -/
def IsMockLieMatchedPair (bracket₁ : U →ₗ[R] U →ₗ[R] U) (bracket₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) : Prop :=
  PaperLib.LinearMap.IsMockLieRep bracket₁ ρ ∧ PaperLib.LinearMap.IsMockLieRep bracket₂ μ ∧
    IsMockLieHalfMatchedPair bracket₂ μ ρ ∧ IsMockLieHalfMatchedPair bracket₁ ρ μ

/-- Definitional unfolding of `LinearMap.IsMockLieMatchedPair`. -/
theorem isMockLieMatchedPair_def (bracket₁ : U →ₗ[R] U →ₗ[R] U) (bracket₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    IsMockLieMatchedPair bracket₁ bracket₂ ρ μ =
      (PaperLib.LinearMap.IsMockLieRep bracket₁ ρ ∧ PaperLib.LinearMap.IsMockLieRep bracket₂ μ ∧
        IsMockLieHalfMatchedPair bracket₂ μ ρ ∧ IsMockLieHalfMatchedPair bracket₁ ρ μ) := by rfl

/-- Equational characterization of `LinearMap.IsMockLieMatchedPair`. -/
theorem isMockLieMatchedPair_iff
    {bracket₁ : U →ₗ[R] U →ₗ[R] U} {bracket₂ : V →ₗ[R] V →ₗ[R] V}
    {ρ : U →ₗ[R] Module.End R V} {μ : V →ₗ[R] Module.End R U} :
    IsMockLieMatchedPair bracket₁ bracket₂ ρ μ ↔
      PaperLib.LinearMap.IsMockLieRep bracket₁ ρ ∧ PaperLib.LinearMap.IsMockLieRep bracket₂ μ ∧
        (∀ (x : U) (u v : V),
          ρ x (bracket₂ u v) + bracket₂ (ρ x u) v + bracket₂ u (ρ x v) +
            ρ (μ u x) v + ρ (μ v x) u = 0) ∧
        (∀ (x y : U) (u : V),
          μ u (bracket₁ x y) + bracket₁ (μ u x) y + bracket₁ x (μ u y) +
            μ (ρ x u) y + μ (ρ y u) x = 0) := by
  rw [isMockLieMatchedPair_def, isMockLieHalfMatchedPair_iff, isMockLieHalfMatchedPair_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun x u v ↦ h3 u v x, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun u v x ↦ h3 x u v, h4⟩⟩

/-- Symmetry of a matched pair of mock-Lie algebras. -/
theorem IsMockLieMatchedPair.symm {bracket₁ : U →ₗ[R] U →ₗ[R] U}
    {bracket₂ : V →ₗ[R] V →ₗ[R] V} {ρ : U →ₗ[R] Module.End R V}
    {μ : V →ₗ[R] Module.End R U} (h : IsMockLieMatchedPair bracket₁ bracket₂ ρ μ) :
    IsMockLieMatchedPair bracket₂ bracket₁ μ ρ := by
  rw [isMockLieMatchedPair_def] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Zero actions form a mock-Lie matched pair. -/
theorem isMockLieMatchedPair_zero (bracket₁ : U →ₗ[R] U →ₗ[R] U)
    (bracket₂ : V →ₗ[R] V →ₗ[R] V) :
    IsMockLieMatchedPair bracket₁ bracket₂ (0 : U →ₗ[R] Module.End R V) 0 := by
  rw [isMockLieMatchedPair_iff]
  exact ⟨isMockLieRep_zero bracket₁, isMockLieRep_zero bracket₂,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Bicrossed mock-Lie bracket `{(x, u), (y, v)}_⋈ = ({x, y} + μ v x + μ u y, {u, v} + ρ y u +
ρ x v)` on `U × V`. -/
def matchedMockLieBracket (bracket₁ : U →ₗ[R] U →ₗ[R] U) (bracket₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V) :=
  LinearMap.mk₂ R
    (fun a b ↦ (bracket₁ a.1 b.1 + μ b.2 a.1 + μ a.2 b.1,
      bracket₂ a.2 b.2 + ρ b.1 a.2 + ρ a.1 b.2))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))

/-- Definitional unfolding of `LinearMap.matchedMockLieBracket`. -/
theorem matchedMockLieBracket_def (bracket₁ : U →ₗ[R] U →ₗ[R] U)
    (bracket₂ : V →ₗ[R] V →ₗ[R] V) (ρ : U →ₗ[R] Module.End R V)
    (μ : V →ₗ[R] Module.End R U) (a b : U × V) :
    matchedMockLieBracket bracket₁ bracket₂ ρ μ a b =
      (bracket₁ a.1 b.1 + μ b.2 a.1 + μ a.2 b.1,
       bracket₂ a.2 b.2 + ρ b.1 a.2 + ρ a.1 b.2) := by rfl

@[simp, grind =] theorem matchedMockLieBracket_apply (bracket₁ : U →ₗ[R] U →ₗ[R] U)
    (bracket₂ : V →ₗ[R] V →ₗ[R] V) (ρ : U →ₗ[R] Module.End R V)
    (μ : V →ₗ[R] Module.End R U) (x y : U) (u v : V) :
    matchedMockLieBracket bracket₁ bracket₂ ρ μ (x, u) (y, v) =
      (bracket₁ x y + μ v x + μ u y, bracket₂ u v + ρ y u + ρ x v) := by rfl

/-- `LinearMap.inl` is a mock-Lie homomorphism into `matchedMockLieBracket`. -/
theorem isMockLieHom_inl_matched (bracket₁ : U →ₗ[R] U →ₗ[R] U) (bracket₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    IsMockLieHom bracket₁ (matchedMockLieBracket bracket₁ bracket₂ ρ μ)
      (LinearMap.inl R U V) := by
  rw [isMockLieHom_iff]
  intro _ _
  simp

/-- `LinearMap.inr` is a mock-Lie homomorphism into `matchedMockLieBracket`. -/
theorem isMockLieHom_inr_matched (bracket₁ : U →ₗ[R] U →ₗ[R] U) (bracket₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    IsMockLieHom bracket₂ (matchedMockLieBracket bracket₁ bracket₂ ρ μ)
      (LinearMap.inr R U V) := by
  rw [isMockLieHom_iff]
  intro _ _
  simp

/-- **Bicrossed mock-Lie characterization**: for mock-Lie algebras `bracket₁` and `bracket₂`,
`matchedMockLieBracket bracket₁ bracket₂ ρ μ` is a mock-Lie bracket on `U × V` if and only if
`(U, V; ρ, μ)` is a matched pair of mock-Lie algebras. -/
theorem isMockLieBracket_matchedMockLieBracket_iff
    {bracket₁ : U →ₗ[R] U →ₗ[R] U} {bracket₂ : V →ₗ[R] V →ₗ[R] V}
    (h₁ : PaperLib.LinearMap.IsMockLieBracket bracket₁)
    (h₂ : PaperLib.LinearMap.IsMockLieBracket bracket₂)
    (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U) :
    PaperLib.LinearMap.IsMockLieBracket (matchedMockLieBracket bracket₁ bracket₂ ρ μ) ↔
      IsMockLieMatchedPair bracket₁ bracket₂ ρ μ := by
  rw [PaperLib.LinearMap.isMockLieBracket_iff, isMockLieMatchedPair_iff]
  refine ⟨fun ⟨_, hjac⟩ ↦ ⟨?_, ?_, fun x u v ↦ ?_, fun x y u ↦ ?_⟩,
      fun ⟨hρ, hμ, hm₁, hm₂⟩ ↦ ⟨fun a b ↦ ?_, fun a b c ↦ ?_⟩⟩
  · rw [isMockLieRep_iff_apply]
    intro x y v
    have h2 := congrArg Prod.snd (hjac (x, 0) (y, 0) (0, v))
    simp only [cyclicSum_apply, matchedMockLieBracket_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_zero] at h2
    exact eq_neg_of_add_eq_zero_left <| by rw [← h2]; abel
  · rw [isMockLieRep_iff_apply]
    intro u v x
    have h1 := congrArg Prod.fst (hjac (0, u) (0, v) (x, 0))
    simp only [cyclicSum_apply, matchedMockLieBracket_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.fst_add, Prod.fst_zero] at h1
    exact eq_neg_of_add_eq_zero_left <| by rw [← h1]; abel
  · have h2 := congrArg Prod.snd (hjac (x, 0) (0, u) (0, v))
    simp only [cyclicSum_apply, matchedMockLieBracket_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.snd_add, Prod.snd_zero] at h2
    rw [h₂.comm (ρ x v) u] at h2
    rw [← h2]; abel
  · have h1 := congrArg Prod.fst (hjac (x, 0) (y, 0) (0, u))
    simp only [cyclicSum_apply, matchedMockLieBracket_apply, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, Prod.fst_add, Prod.fst_zero] at h1
    rw [h₁.comm (μ u y) x] at h1
    rw [← h1]; abel
  · refine Prod.ext ?_ ?_
    · simp only [matchedMockLieBracket_def, h₁.comm a.1 b.1]; abel
    · simp only [matchedMockLieBracket_def, h₂.comm a.2 b.2]; abel
  · have hρ' := isMockLieRep_iff_apply.mp hρ
    have hμ' := isMockLieRep_iff_apply.mp hμ
    refine Prod.ext ?_ ?_
    · have hj1 := h₁.jacobi a.1 b.1 c.1
      have hμbc := eq_neg_iff_add_eq_zero.mp (hμ' b.2 c.2 a.1)
      have hμca := eq_neg_iff_add_eq_zero.mp (hμ' c.2 a.2 b.1)
      have hμab := eq_neg_iff_add_eq_zero.mp (hμ' a.2 b.2 c.1)
      have m1 := hm₂ a.1 b.1 c.2
      have m2 := hm₂ b.1 c.1 a.2
      have m3 := hm₂ c.1 a.1 b.2
      rw [h₁.comm a.1 (μ c.2 b.1)] at m1
      rw [h₁.comm b.1 (μ a.2 c.1)] at m2
      rw [h₁.comm c.1 (μ b.2 a.1)] at m3
      have hsum := congrArg₂ (· + ·) hj1 <| congrArg₂ (· + ·) hμbc <| congrArg₂ (· + ·) hμca <|
        congrArg₂ (· + ·) hμab <| congrArg₂ (· + ·) m1 <| congrArg₂ (· + ·) m2 m3
      simp only [add_zero] at hsum
      simp only [cyclicSum_apply, matchedMockLieBracket_def, map_add, LinearMap.add_apply,
        Prod.fst_add, Prod.fst_zero]
      rw [← hsum]; abel
    · have hj2 := h₂.jacobi a.2 b.2 c.2
      have hρbc := eq_neg_iff_add_eq_zero.mp (hρ' b.1 c.1 a.2)
      have hρca := eq_neg_iff_add_eq_zero.mp (hρ' c.1 a.1 b.2)
      have hρab := eq_neg_iff_add_eq_zero.mp (hρ' a.1 b.1 c.2)
      have m1 := hm₁ a.1 b.2 c.2
      have m2 := hm₁ b.1 c.2 a.2
      have m3 := hm₁ c.1 a.2 b.2
      rw [h₂.comm b.2 (ρ a.1 c.2)] at m1
      rw [h₂.comm c.2 (ρ b.1 a.2)] at m2
      rw [h₂.comm a.2 (ρ c.1 b.2)] at m3
      have hsum := congrArg₂ (· + ·) hj2 <| congrArg₂ (· + ·) hρbc <| congrArg₂ (· + ·) hρca <|
        congrArg₂ (· + ·) hρab <| congrArg₂ (· + ·) m1 <| congrArg₂ (· + ·) m2 m3
      simp only [add_zero] at hsum
      simp only [cyclicSum_apply, matchedMockLieBracket_def, map_add, LinearMap.add_apply,
        Prod.snd_add, Prod.snd_zero]
      rw [← hsum]; abel

/-- Converse of bicrossed mock-Lie bracket: any mock-Lie algebra structure `db` on `U × V`
containing `(U, bracket₁)` and `(V, bracket₂)` as subalgebras via `inl` and `inr` is a bicrossed
product of a mock-Lie matched pair `(ρ, μ)`. -/
theorem exists_isMockLieMatchedPair_of_isMockLieBracket_prod
    {bracket₁ : U →ₗ[R] U →ₗ[R] U} {bracket₂ : V →ₗ[R] V →ₗ[R] V}
    {db : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)}
    (h₁ : PaperLib.LinearMap.IsMockLieBracket bracket₁)
    (h₂ : PaperLib.LinearMap.IsMockLieBracket bracket₂)
    (hdb : PaperLib.LinearMap.IsMockLieBracket db)
    (hinl : IsMockLieHom bracket₁ db (LinearMap.inl R U V))
    (hinr : IsMockLieHom bracket₂ db (LinearMap.inr R U V)) :
    ∃ (ρ : U →ₗ[R] Module.End R V) (μ : V →ₗ[R] Module.End R U),
      IsMockLieMatchedPair bracket₁ bracket₂ ρ μ ∧
        db = matchedMockLieBracket bracket₁ bracket₂ ρ μ := by
  let ρ := prodAct₂ db
  let μ := prodAct₁ db
  have heq : db = matchedMockLieBracket bracket₁ bracket₂ ρ μ := by
    refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    rcases a with ⟨x, u⟩; rcases b with ⟨y, v⟩
    have ha : (x, u) = (x, (0 : V)) + ((0 : U), u) := Prod.ext (add_zero x).symm (zero_add u).symm
    have hb : (y, v) = (y, (0 : V)) + ((0 : U), v) := Prod.ext (add_zero y).symm (zero_add v).symm
    have hxx : db (x, 0) (y, 0) = (bracket₁ x y, 0) := by
      simpa [LinearMap.inl_apply] using (isMockLieHom_iff.mp hinl x y).symm
    have huu : db (0, u) (0, v) = (0, bracket₂ u v) := by
      simpa [LinearMap.inr_apply] using (isMockLieHom_iff.mp hinr u v).symm
    have hux : db (0, u) (y, 0) = (μ u y, ρ y u) := by
      rw [hdb.comm]
      exact Prod.ext (prodAct₁_apply db u y).symm (prodAct₂_apply db y u).symm
    have hxv : db (x, 0) (0, v) = (μ v x, ρ x v) :=
      Prod.ext (prodAct₁_apply db v x).symm (prodAct₂_apply db x v).symm
    conv_lhs =>
      rw [ha, hb, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hxx, hxv, hux, huu]
    refine Prod.ext (by simp [matchedMockLieBracket_apply]; abel)
      (by simp [matchedMockLieBracket_apply]; abel)
  refine ⟨ρ, μ, (isMockLieBracket_matchedMockLieBracket_iff h₁ h₂ ρ μ).mp ?_, heq⟩
  rwa [← heq]

end MockLieMatchedPair

/-! ### 2. Matched Pairs of Mock-Pre-Lie Algebras -/

section MockPreLieMatchedPair
variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]

/-- Directed compatibility half-system valued in `U` for a matched pair of mock-pre-Lie algebras.
-/
def IsMockPreLieHalfMatchedPair (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) : Prop :=
  (∀ (x y : U) (u : V),
    μ₂ u (subAdjacentBracket mul₁ x y) + μ₂ (ρ₁ y u) x + μ₂ (ρ₁ x u) y +
      mul₁ x (μ₂ u y) + mul₁ y (μ₂ u x) = 0) ∧
  (∀ (x y : U) (u : V),
    -ρ₂ u (mul₁ x y) =
      ρ₂ (ρ₁ x u + μ₁ x u) y + mul₁ (ρ₂ u x + μ₂ u x) y + μ₂ (μ₁ y u) x + mul₁ x (ρ₂ u y))

/-- Definitional unfolding of `LinearMap.IsMockPreLieHalfMatchedPair`. -/
theorem isMockPreLieHalfMatchedPair_def (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    IsMockPreLieHalfMatchedPair mul₁ ρ₁ μ₁ ρ₂ μ₂ =
      ((∀ (x y : U) (u : V),
        μ₂ u (subAdjacentBracket mul₁ x y) + μ₂ (ρ₁ y u) x + μ₂ (ρ₁ x u) y +
          mul₁ x (μ₂ u y) + mul₁ y (μ₂ u x) = 0) ∧
      (∀ (x y : U) (u : V),
        -ρ₂ u (mul₁ x y) =
          ρ₂ (ρ₁ x u + μ₁ x u) y + mul₁ (ρ₂ u x + μ₂ u x) y +
            μ₂ (μ₁ y u) x + mul₁ x (ρ₂ u y))) := by rfl

theorem isMockPreLieHalfMatchedPair_iff {mul₁ : U →ₗ[R] U →ₗ[R] U}
    {ρ₁ μ₁ : U →ₗ[R] Module.End R V} {ρ₂ μ₂ : V →ₗ[R] Module.End R U} :
    IsMockPreLieHalfMatchedPair mul₁ ρ₁ μ₁ ρ₂ μ₂ ↔
      (∀ (x y : U) (u : V),
        μ₂ u (subAdjacentBracket mul₁ x y) + μ₂ (ρ₁ y u) x + μ₂ (ρ₁ x u) y +
          mul₁ x (μ₂ u y) + mul₁ y (μ₂ u x) = 0) ∧
      (∀ (x y : U) (u : V),
        -ρ₂ u (mul₁ x y) =
          ρ₂ (ρ₁ x u + μ₁ x u) y + mul₁ (ρ₂ u x + μ₂ u x) y +
            μ₂ (μ₁ y u) x + mul₁ x (ρ₂ u y)) := by rfl

/-- Two mock-pre-Lie algebras `(U, mul₁)` and `(V, mul₂)` with representations `(ρ₁, μ₁)` of `U`
on `V` and `(ρ₂, μ₂)` of `V` on `U` form a *matched pair of mock-pre-Lie algebras* if all four
mixed compatibility families hold. -/
def IsMockPreLieMatchedPair (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) : Prop :=
  IsMockPreLieRep mul₁ ρ₁ μ₁ ∧ IsMockPreLieRep mul₂ ρ₂ μ₂ ∧
    IsMockPreLieHalfMatchedPair mul₁ ρ₁ μ₁ ρ₂ μ₂ ∧
    IsMockPreLieHalfMatchedPair mul₂ ρ₂ μ₂ ρ₁ μ₁

/-- Definitional unfolding of `LinearMap.IsMockPreLieMatchedPair`. -/
theorem isMockPreLieMatchedPair_def (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ =
      (IsMockPreLieRep mul₁ ρ₁ μ₁ ∧ IsMockPreLieRep mul₂ ρ₂ μ₂ ∧
        IsMockPreLieHalfMatchedPair mul₁ ρ₁ μ₁ ρ₂ μ₂ ∧
        IsMockPreLieHalfMatchedPair mul₂ ρ₂ μ₂ ρ₁ μ₁) := by rfl

/-- Explicit equational characterization of `LinearMap.IsMockPreLieMatchedPair`. -/
theorem isMockPreLieMatchedPair_iff
    {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {ρ₁ μ₁ : U →ₗ[R] Module.End R V} {ρ₂ μ₂ : V →ₗ[R] Module.End R U} :
    IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ ↔
      IsMockPreLieRep mul₁ ρ₁ μ₁ ∧ IsMockPreLieRep mul₂ ρ₂ μ₂ ∧
        (∀ (x y : U) (u : V),
          μ₂ u (subAdjacentBracket mul₁ x y) + μ₂ (ρ₁ y u) x + μ₂ (ρ₁ x u) y +
            mul₁ x (μ₂ u y) + mul₁ y (μ₂ u x) = 0) ∧
        (∀ (x : U) (u v : V),
          μ₁ x (subAdjacentBracket mul₂ u v) + μ₁ (ρ₂ v x) u + μ₁ (ρ₂ u x) v +
            mul₂ u (μ₁ x v) + mul₂ v (μ₁ x u) = 0) ∧
        (∀ (x y : U) (u : V),
          -ρ₂ u (mul₁ x y) =
            ρ₂ (ρ₁ x u + μ₁ x u) y + mul₁ (ρ₂ u x + μ₂ u x) y +
              μ₂ (μ₁ y u) x + mul₁ x (ρ₂ u y)) ∧
        (∀ (x : U) (u v : V),
          -ρ₁ x (mul₂ u v) =
            ρ₁ (ρ₂ u x + μ₂ u x) v + mul₂ (ρ₁ x u + μ₁ x u) v +
              μ₁ (μ₂ v x) u + mul₂ u (ρ₁ x v)) := by
  rw [isMockPreLieMatchedPair_def, isMockPreLieHalfMatchedPair_iff, isMockPreLieHalfMatchedPair_iff]
  exact ⟨fun ⟨h1, h2, ⟨e1, e3⟩, ⟨e2, e4⟩⟩ ↦
      ⟨h1, h2, e1, fun x u v ↦ e2 u v x, e3, fun x u v ↦ e4 u v x⟩,
    fun ⟨h1, h2, e1, e2, e3, e4⟩ ↦
      ⟨h1, h2, ⟨e1, e3⟩, ⟨fun u v x ↦ e2 x u v, fun u v x ↦ e4 x u v⟩⟩⟩

/-- Symmetry of a matched pair of mock-pre-Lie algebras. -/
theorem IsMockPreLieMatchedPair.symm
    {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {ρ₁ μ₁ : U →ₗ[R] Module.End R V} {ρ₂ μ₂ : V →ₗ[R] Module.End R U}
    (h : IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) :
    IsMockPreLieMatchedPair mul₂ mul₁ ρ₂ μ₂ ρ₁ μ₁ := by
  rw [isMockPreLieMatchedPair_def] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Zero actions form a mock-pre-Lie matched pair. -/
theorem isMockPreLieMatchedPair_zero (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) :
    IsMockPreLieMatchedPair mul₁ mul₂ (0 : U →ₗ[R] Module.End R V) 0 0 0 := by
  rw [isMockPreLieMatchedPair_iff]
  exact ⟨isMockPreLieRep_zero mul₁, isMockPreLieRep_zero mul₂,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Bicrossed mock-pre-Lie multiplication `(x, u) ·_⋈ (y, v) = (x · y + ρ₂ u y + μ₂ v x,
u · v + ρ₁ x v + μ₁ y u)` on `U × V`. -/
def matchedMockPreLieMul (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V) :=
  LinearMap.mk₂ R
    (fun a b ↦ (mul₁ a.1 b.1 + ρ₂ a.2 b.1 + μ₂ b.2 a.1,
      mul₂ a.2 b.2 + ρ₁ a.1 b.2 + μ₁ b.1 a.2))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_add]) (by simp [smul_add]))

/-- Definitional unfolding of `LinearMap.matchedMockPreLieMul`. -/
theorem matchedMockPreLieMul_def (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) (a b : U × V) :
    matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ a b =
      (mul₁ a.1 b.1 + ρ₂ a.2 b.1 + μ₂ b.2 a.1,
       mul₂ a.2 b.2 + ρ₁ a.1 b.2 + μ₁ b.1 a.2) := by rfl

@[simp, grind =] theorem matchedMockPreLieMul_apply (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) (ρ₁ μ₁ : U →ₗ[R] Module.End R V)
    (ρ₂ μ₂ : V →ₗ[R] Module.End R U) (x y : U) (u v : V) :
    matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ (x, u) (y, v) =
      (mul₁ x y + ρ₂ u y + μ₂ v x, mul₂ u v + ρ₁ x v + μ₁ y u) := by rfl

/-- The sub-adjacent mock-Lie bracket of `matchedMockPreLieMul` equals `matchedMockLieBracket`
with actions `ρ₁ + μ₁` and `ρ₂ + μ₂`. -/
theorem subAdjacentBracket_matchedMockPreLieMul (mul₁ : U →ₗ[R] U →ₗ[R] U)
    (mul₂ : V →ₗ[R] V →ₗ[R] V) (ρ₁ μ₁ : U →ₗ[R] Module.End R V)
    (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    subAdjacentBracket (matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) =
      matchedMockLieBracket (subAdjacentBracket mul₁) (subAdjacentBracket mul₂)
        (ρ₁ + μ₁) (ρ₂ + μ₂) := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ Prod.ext ?_ ?_
  · simp only [subAdjacentBracket_apply, matchedMockPreLieMul_def, matchedMockLieBracket_def,
      Prod.fst_add, LinearMap.add_apply]
    abel
  · simp only [subAdjacentBracket_apply, matchedMockPreLieMul_def, matchedMockLieBracket_def,
      Prod.snd_add, LinearMap.add_apply]
    abel

/-- `LinearMap.inl` embeds `U` into `matchedMockPreLieMul`. -/
theorem isMulHom_inl_matched (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    IsMulHom mul₁ (matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) (LinearMap.inl R U V) := by
  rw [isMulHom_iff]
  intro _ _
  simp

/-- `LinearMap.inr` embeds `V` into `matchedMockPreLieMul`. -/
theorem isMulHom_inr_matched (mul₁ : U →ₗ[R] U →ₗ[R] U) (mul₂ : V →ₗ[R] V →ₗ[R] V)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    IsMulHom mul₂ (matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) (LinearMap.inr R U V) := by
  rw [isMulHom_iff]
  intro _ _
  simp

/-- **Bicrossed mock-pre-Lie characterization**: for mock-pre-Lie algebras `mul₁` and `mul₂`,
`matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂` is a mock-pre-Lie multiplication on `U × V` if and
only if `(U, V; (ρ₁, μ₁), (ρ₂, μ₂))` is a matched pair of mock-pre-Lie algebras. -/
theorem isMockPreLie_matchedMockPreLieMul_iff
    {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    (h₁ : IsMockPreLie mul₁) (h₂ : IsMockPreLie mul₂)
    (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U) :
    IsMockPreLie (matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) ↔
      IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ := by
  rw [isMockPreLie_iff_add_eq_zero, isMockPreLieMatchedPair_iff]
  refine ⟨fun hm ↦ ⟨?_, ?_, fun x y u ↦ ?_, fun x u v ↦ ?_, fun x y u ↦ ?_,
      fun x u v ↦ ?_⟩, fun ⟨hr₁, hr₂, e1, e2, e3, e4⟩ a b c ↦ ?_⟩
  · rw [isMockPreLieRep_iff]
    refine ⟨isMockLieRep_iff_apply.mpr fun x y v ↦ ?_, fun x y v ↦ ?_⟩
    · have h2' := congrArg Prod.snd (hm (x, 0) (y, 0) (0, v))
      simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Prod.snd_add, Prod.snd_zero, subAdjacentBracket_apply, map_add,
        LinearMap.add_apply] at h2' ⊢
      exact eq_neg_of_add_eq_zero_left <| by rw [← h2']; abel
    · have h2' := congrArg Prod.snd (hm (x, 0) (0, v) (y, 0))
      simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Prod.snd_add, Prod.snd_zero] at h2'
      exact eq_neg_of_add_eq_zero_left <| by rw [← h2']; abel
  · rw [isMockPreLieRep_iff]
    refine ⟨isMockLieRep_iff_apply.mpr fun u v x ↦ ?_, fun u v x ↦ ?_⟩
    · have h1' := congrArg Prod.fst (hm (0, u) (0, v) (x, 0))
      simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Prod.fst_add, Prod.fst_zero, subAdjacentBracket_apply, map_add,
        LinearMap.add_apply] at h1' ⊢
      exact eq_neg_of_add_eq_zero_left <| by rw [← h1']; abel
    · have h1' := congrArg Prod.fst (hm (0, u) (x, 0) (0, v))
      simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
        Prod.fst_add, Prod.fst_zero] at h1'
      exact eq_neg_of_add_eq_zero_left <| by rw [← h1']; abel
  · have h1' := congrArg Prod.fst (hm (x, 0) (y, 0) (0, u))
    simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero, subAdjacentBracket_apply, map_add] at h1' ⊢
    rw [← h1']; abel
  · have h2' := congrArg Prod.snd (hm (0, u) (0, v) (x, 0))
    simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero, subAdjacentBracket_apply, map_add] at h2' ⊢
    rw [← h2']; abel
  · have h1' := congrArg Prod.fst (hm (x, 0) (0, u) (y, 0))
    simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.fst_add, Prod.fst_zero] at h1'
    rw [neg_eq_iff_add_eq_zero]
    simp only [map_add, LinearMap.add_apply]
    rw [← h1']; abel
  · have h2' := congrArg Prod.snd (hm (0, u) (x, 0) (0, v))
    simp only [matchedMockPreLieMul_apply, map_zero, LinearMap.zero_apply, add_zero, zero_add,
      Prod.snd_add, Prod.snd_zero] at h2'
    rw [neg_eq_iff_add_eq_zero]
    simp only [map_add, LinearMap.add_apply]
    rw [← h2']; abel
  · have h1' := isMockPreLie_iff_add_eq_zero.mp h₁ a.1 b.1 c.1
    have h2' := isMockPreLie_iff_add_eq_zero.mp h₂ a.2 b.2 c.2
    have hρ1 :=
      eq_neg_iff_add_eq_zero.mp (IsMockLieRep.map_bracket_apply hr₁.isMockLieRep a.1 b.1 c.2)
    have hρ2 :=
      eq_neg_iff_add_eq_zero.mp (IsMockLieRep.map_bracket_apply hr₂.isMockLieRep a.2 b.2 c.1)
    have hm1a := eq_neg_iff_add_eq_zero.mp (hr₁.map_mul_apply a.1 c.1 b.2)
    have hm1b := eq_neg_iff_add_eq_zero.mp (hr₁.map_mul_apply b.1 c.1 a.2)
    have hm2a := eq_neg_iff_add_eq_zero.mp (hr₂.map_mul_apply a.2 c.2 b.1)
    have hm2b := eq_neg_iff_add_eq_zero.mp (hr₂.map_mul_apply b.2 c.2 a.1)
    have he1 := e1 a.1 b.1 c.2
    have he2 := e2 c.1 a.2 b.2
    have he3a := neg_eq_iff_add_eq_zero.mp (e3 b.1 c.1 a.2)
    have he3b := neg_eq_iff_add_eq_zero.mp (e3 a.1 c.1 b.2)
    have he4a := neg_eq_iff_add_eq_zero.mp (e4 a.1 b.2 c.2)
    have he4b := neg_eq_iff_add_eq_zero.mp (e4 b.1 a.2 c.2)
    refine Prod.ext ?_ ?_
    · have hsum := congrArg₂ (· + ·) h1' <| congrArg₂ (· + ·) hρ2 <| congrArg₂ (· + ·) hm2a <|
        congrArg₂ (· + ·) hm2b <| congrArg₂ (· + ·) he1 <| congrArg₂ (· + ·) he3a he3b
      simp only [add_zero, subAdjacentBracket_apply, map_add, LinearMap.add_apply] at hsum
      simp only [matchedMockPreLieMul_def, map_add, LinearMap.add_apply, Prod.fst_add,
        Prod.fst_zero]
      rw [← hsum]; abel
    · have hsum := congrArg₂ (· + ·) h2' <| congrArg₂ (· + ·) hρ1 <| congrArg₂ (· + ·) hm1a <|
        congrArg₂ (· + ·) hm1b <| congrArg₂ (· + ·) he2 <| congrArg₂ (· + ·) he4a he4b
      simp only [add_zero, subAdjacentBracket_apply, map_add, LinearMap.add_apply] at hsum
      simp only [matchedMockPreLieMul_def, map_add, LinearMap.add_apply, Prod.snd_add,
        Prod.snd_zero]
      rw [← hsum]; abel

/-- Converse of bicrossed mock-pre-Lie multiplication: any mock-pre-Lie algebra structure `mulD`
on `U × V` containing `(U, mul₁)` and `(V, mul₂)` as subalgebras via `inl` and `inr` is a bicrossed
product of a mock-pre-Lie matched pair. -/
theorem exists_isMockPreLieMatchedPair_of_isMockPreLie_prod
    {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {mulD : (U × V) →ₗ[R] (U × V) →ₗ[R] (U × V)}
    (h₁ : IsMockPreLie mul₁) (h₂ : IsMockPreLie mul₂) (hmulD : IsMockPreLie mulD)
    (hinl : IsMulHom mul₁ mulD (LinearMap.inl R U V))
    (hinr : IsMulHom mul₂ mulD (LinearMap.inr R U V)) :
    ∃ (ρ₁ μ₁ : U →ₗ[R] Module.End R V) (ρ₂ μ₂ : V →ₗ[R] Module.End R U),
      IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ ∧
        mulD = matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ := by
  let ρ₁ := prodAct₂ mulD
  let μ₁ := prodAct₂ mulD.flip
  let ρ₂ := prodAct₁ mulD.flip
  let μ₂ := prodAct₁ mulD
  have heq : mulD = matchedMockPreLieMul mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ := by
    refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
    rcases a with ⟨x, u⟩; rcases b with ⟨y, v⟩
    have ha : (x, u) = (x, (0 : V)) + ((0 : U), u) := Prod.ext (add_zero x).symm (zero_add u).symm
    have hb : (y, v) = (y, (0 : V)) + ((0 : U), v) := Prod.ext (add_zero y).symm (zero_add v).symm
    have hxx : mulD (x, 0) (y, 0) = (mul₁ x y, 0) := by
      simpa [LinearMap.inl_apply] using (isMulHom_iff.mp hinl x y).symm
    have huu : mulD (0, u) (0, v) = (0, mul₂ u v) := by
      simpa [LinearMap.inr_apply] using (isMulHom_iff.mp hinr u v).symm
    have hxv : mulD (x, 0) (0, v) = (μ₂ v x, ρ₁ x v) :=
      Prod.ext (prodAct₁_apply mulD v x).symm (prodAct₂_apply mulD x v).symm
    have hux : mulD (0, u) (y, 0) = (ρ₂ u y, μ₁ y u) :=
      Prod.ext (prodAct₁_apply mulD.flip u y).symm (prodAct₂_apply mulD.flip y u).symm
    conv_lhs =>
      rw [ha, hb, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hxx, hxv, hux, huu]
    refine Prod.ext
      (by simp only [matchedMockPreLieMul_apply, Prod.fst_add, add_zero])
      (by simp only [matchedMockPreLieMul_apply, Prod.snd_add, zero_add]; abel)
  refine ⟨ρ₁, μ₁, ρ₂, μ₂, (isMockPreLie_matchedMockPreLieMul_iff h₁ h₂ ρ₁ μ₁ ρ₂ μ₂).mp ?_, heq⟩
  rwa [← heq]

private lemma isMockLieRep_sum_of_isMockPreLieRep {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {m : A →ₗ[R] A →ₗ[R] A}
    {ρ μ : A →ₗ[R] Module.End R B} (hr : IsMockPreLieRep m ρ μ) :
    PaperLib.LinearMap.IsMockLieRep (subAdjacentBracket m) (ρ + μ) := by
  rw [isMockLieRep_iff_apply]
  intro x y b
  have h1 := eq_neg_iff_add_eq_zero.mp (IsMockLieRep.map_bracket_apply hr.isMockLieRep x y b)
  have h2 := eq_neg_iff_add_eq_zero.mp (hr.map_mul_apply x y b)
  have h3 := eq_neg_iff_add_eq_zero.mp (hr.map_mul_apply y x b)
  have hsum := congrArg₂ (· + ·) h1 (congrArg₂ (· + ·) h2 h3)
  simp only [add_zero, subAdjacentBracket_apply, map_add, LinearMap.add_apply] at hsum
  simp only [subAdjacentBracket_apply, map_add, LinearMap.add_apply]
  exact eq_neg_of_add_eq_zero_left <| by rw [← hsum]; abel

private lemma isMockLieHalfMatchedPair_sum {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {m₁ : A →ₗ[R] A →ₗ[R] A}
    {r₁ k₁ : A →ₗ[R] Module.End R B} {r₂ k₂ : B →ₗ[R] Module.End R A}
    (hm : IsMockPreLieHalfMatchedPair m₁ r₁ k₁ r₂ k₂) :
    IsMockLieHalfMatchedPair (subAdjacentBracket m₁) (r₁ + k₁) (r₂ + k₂) := by
  rw [isMockLieHalfMatchedPair_iff]
  rw [isMockPreLieHalfMatchedPair_iff] at hm
  intro x y u
  have e1 := hm.1 x y u
  have e3a := neg_eq_iff_add_eq_zero.mp (hm.2 x y u)
  have e3b := neg_eq_iff_add_eq_zero.mp (hm.2 y x u)
  have hsum := congrArg₂ (· + ·) e1 (congrArg₂ (· + ·) e3a e3b)
  simp only [add_zero, subAdjacentBracket_apply, map_add, LinearMap.add_apply] at hsum
  simp only [subAdjacentBracket_apply, map_add, LinearMap.add_apply]
  rw [← hsum]; abel

/-- **Passage from mock-pre-Lie matched pairs to mock-Lie matched pairs**: if
`(U, V; (ρ₁, μ₁), (ρ₂, μ₂))` is a matched pair of mock-pre-Lie algebras, then
`(U_c, V_c; ρ₁ + μ₁, ρ₂ + μ₂)` is a matched pair of the sub-adjacent mock-Lie algebras. -/
theorem IsMockPreLieMatchedPair.isMockLieMatchedPair_subAdjacent
    {mul₁ : U →ₗ[R] U →ₗ[R] U} {mul₂ : V →ₗ[R] V →ₗ[R] V}
    {ρ₁ μ₁ : U →ₗ[R] Module.End R V} {ρ₂ μ₂ : V →ₗ[R] Module.End R U}
    (h : IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂) :
    IsMockLieMatchedPair (subAdjacentBracket mul₁) (subAdjacentBracket mul₂)
      (ρ₁ + μ₁) (ρ₂ + μ₂) := by
  rw [isMockPreLieMatchedPair_def] at h
  rw [isMockLieMatchedPair_def]
  exact ⟨isMockLieRep_sum_of_isMockPreLieRep h.1,
    isMockLieRep_sum_of_isMockPreLieRep h.2.1,
    isMockLieHalfMatchedPair_sum h.2.2.2,
    isMockLieHalfMatchedPair_sum h.2.2.1⟩

end MockPreLieMatchedPair

/-! ### 3. Characteristic-Free Separation Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R]

/-- Reversed 2D quadratic-nilpotent multiplication `(x₀, x₁) · (y₀, y₁) = (x₁ * y₁, 0)` on
`Fin 2 → R`, forming a commutative associative mock-pre-Lie algebra over every commutative ring
`R`. -/
def revQuadNilpMul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun x :=
    { toFun := fun y i ↦ if i = 0 then x 1 * y 1 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' _ _ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' _ _ := by ext y i; fin_cases i <;> simp [mul_assoc]

/-- Definitional unfolding of `LinearMap.revQuadNilpMul`. -/
theorem revQuadNilpMul_def (x y : Fin 2 → R) :
    revQuadNilpMul R x y = fun i ↦ if i = 0 then x 1 * y 1 else 0 := by rfl

@[simp, grind =] theorem revQuadNilpMul_apply (x y : Fin 2 → R) (i : Fin 2) :
    revQuadNilpMul R x y i = if i = 0 then x 1 * y 1 else 0 := by rfl

/-- `revQuadNilpMul R` is mock-pre-Lie over every commutative ring `R`. -/
theorem isMockPreLie_revQuadNilpMul : IsMockPreLie (revQuadNilpMul R) := by
  rw [isMockPreLie_iff]
  intro x y z
  ext i; fin_cases i <;> simp

/-- Three-dimensional 2-nilpotent asymmetric product `(x, y) ↦ (0, 0, x₀ * y₁)` on `Fin 3 → R`,
mock-pre-Lie over every commutative ring `R` with `{e₀, e₁}_c = e₂`. -/
def twoNilpAsymMul : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun x :=
    { toFun := fun y i ↦ if i = 2 then x 0 * y 1 else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_add' _ _ := by ext y i; fin_cases i <;> simp [add_mul]
  map_smul' _ _ := by ext y i; fin_cases i <;> simp [mul_assoc]

/-- Definitional unfolding of `LinearMap.twoNilpAsymMul`. -/
theorem twoNilpAsymMul_def (x y : Fin 3 → R) :
    twoNilpAsymMul R x y = fun i ↦ if i = 2 then x 0 * y 1 else 0 := by rfl

@[simp, grind =] theorem twoNilpAsymMul_apply (x y : Fin 3 → R) (i : Fin 3) :
    twoNilpAsymMul R x y i = if i = 2 then x 0 * y 1 else 0 := by rfl

/-- `twoNilpAsymMul R` is mock-pre-Lie over every commutative ring `R`. -/
theorem isMockPreLie_twoNilpAsymMul : IsMockPreLie (twoNilpAsymMul R) := by
  rw [isMockPreLie_iff]
  intro x y z
  ext i; fin_cases i <;> simp

/-- Nontrivial mock-pre-Lie matched pair over every commutative ring `R` using `quadNilpMul R`
with regular left action `(quadNilpMul R, (quadNilpMul R).flip)` and zero right actions. -/
theorem isMockPreLieMatchedPair_quadNilp_regular_zero :
    IsMockPreLieMatchedPair (quadNilpMul R) (quadNilpMul R)
      (quadNilpMul R) (quadNilpMul R).flip 0 0 := by
  rw [isMockPreLieMatchedPair_iff]
  refine ⟨(isMockPreLie_quadNilpMul R).isMockPreLieRep_regular, isMockPreLieRep_zero _,
    fun x u v ↦ by ext i; fin_cases i <;> simp [subAdjacentBracket_apply],
    fun x y u ↦ by ext i; fin_cases i <;> simp [subAdjacentBracket_apply],
    fun x y u ↦ by ext i; fin_cases i <;> simp,
    fun x u v ↦ by ext i; fin_cases i <;> simp⟩

/-- Over every nontrivial commutative ring `R`, genuine mock-pre-Lie representations of
mock-pre-Lie algebras need not satisfy the matched-pair compatibility identities. -/
theorem exists_not_isMockPreLieMatchedPair_of_reps [Nontrivial R] :
    ∃ (mul₁ mul₂ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
      (ρ₁ μ₁ ρ₂ μ₂ : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)),
      IsMockPreLie mul₁ ∧ IsMockPreLie mul₂ ∧
        IsMockPreLieRep mul₁ ρ₁ μ₁ ∧ IsMockPreLieRep mul₂ ρ₂ μ₂ ∧
        ¬ IsMockPreLieMatchedPair mul₁ mul₂ ρ₁ μ₁ ρ₂ μ₂ := by
  refine ⟨quadNilpMul R, revQuadNilpMul R, quadNilpMul R, 0, 0, 0,
    isMockPreLie_quadNilpMul R, isMockPreLie_revQuadNilpMul R,
    isMockPreLieRep_iff.mpr ⟨(isMockPreLie_quadNilpMul R).isMockLieRep_left, fun _ _ _ ↦ by simp⟩,
    isMockPreLieRep_zero _, fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  have h4 := congrFun ((isMockPreLieMatchedPair_iff.mp h).2.2.2.2.2 e₀ e₀ e₁) 0
  simp [e₀, e₁] at h4

end Witnesses
end LinearMap
