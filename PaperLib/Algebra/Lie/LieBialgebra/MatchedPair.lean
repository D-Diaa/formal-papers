module

public import PaperLib.Algebra.Lie.LieBialgebra.Basic

/-!
# Matched Pairs of Lie Algebras, Bicrossed Products, and Manin Triples

This module develops matched pairs of Lie algebras over commutative rings
(`PaperLib.LieAlgebra.IsMatchedPair`), bicrossed-product brackets on `L × H`
(`PaperLib.LieAlgebra.bicrossedBracket`) and the bundled carrier `PaperLib.LieAlgebra.LieBicrossed`,
coadjoint actions (`PaperLib.LieAlgebra.coadjointHom`, `PaperLib.LieAlgebra.dualCoadjointMap`,
`PaperLib.LieAlgebra.dualCoadjointHom`, `PaperLib.LieAlgebra.coadjointEquivHom`,
`PaperLib.LieAlgebra.dualAdjointStarEquiv`, `PaperLib.LieAlgebra.dualAdjointStar`), hyperbolic
pairings (`PaperLib.LieAlgebra.maninFormEquiv`, `PaperLib.LieAlgebra.maninForm`), the diamond-free
carrier `PaperLib.LieAlgebra.WithLieBracket`, Manin-triple uniqueness and equivalence theorems, the
three-way Drinfeld–Majid `List.TFAE` theorem, and witnesses on `TauCeti.LieAlgebra.AffineLine`
(via `PaperLib.LieBialgebra.affineLineLieBialgebra`).

## Main declarations

* `PaperLib.LieAlgebra.IsMatchedPair`, `PaperLib.LieAlgebra.IsMatchedPair.symm`,
  `PaperLib.LieAlgebra.isMatchedPair_zero`,
  `PaperLib.LieAlgebra.isMatchedPair_of_isLieAbelian_zero`.
* `PaperLib.LieAlgebra.bicrossedBracket`,
  `PaperLib.LieAlgebra.leibniz_bicrossedBracket_iff_isMatchedPair`,
  `PaperLib.LieAlgebra.jacobi_bicrossedBracket_iff_isMatchedPair`,
  `PaperLib.LieAlgebra.LieBicrossed`, `PaperLib.LieAlgebra.lieBicrossedLieRing`,
  `PaperLib.LieAlgebra.lieBicrossedLieAlgebra`, `PaperLib.LieAlgebra.LieBicrossed.inlLieHom`,
  `PaperLib.LieAlgebra.LieBicrossed.inrLieHom`, `PaperLib.LieAlgebra.exactFactorizationActLeft`,
  `PaperLib.LieAlgebra.exactFactorizationActRight`,
  `PaperLib.LieAlgebra.isMatchedPair_exactFactorization`,
  `PaperLib.LieAlgebra.exactFactorizationEquiv`.
* `PaperLib.LieAlgebra.coadjointHom`, `PaperLib.LieAlgebra.dualCoadjointMap`,
  `PaperLib.LieAlgebra.dualCoadjointHom`, `PaperLib.LieBialgebra.isMatchedPair_coadjoint`,
  `PaperLib.LieAlgebra.lieBialgebra_iff_isMatchedPair_coadjoint`,
  `PaperLib.LieBialgebra.ofIsMatchedPairCoadjoint`.
* `PaperLib.LieAlgebra.maninFormEquiv`, `PaperLib.LieAlgebra.coadjointEquivHom`,
  `PaperLib.LieAlgebra.dualAdjointStarEquiv`, `PaperLib.LieAlgebra.IsManinTripleBracketEquiv`,
  `PaperLib.LieAlgebra.eq_bicrossedBracket_dualAdjointStarEquiv`,
  `PaperLib.LieAlgebra.exists_isManinTripleBracketEquiv_iff_isMatchedPair`,
  `PaperLib.LieAlgebra.WithLieBracket`, `PaperLib.LieAlgebra.maninForm`,
  `PaperLib.LieAlgebra.isSymm_maninForm`, `PaperLib.LieAlgebra.nondegenerate_maninForm`,
  `PaperLib.LieAlgebra.dualAdjointStar`, `PaperLib.LieAlgebra.dualAdjointStar_eq_dualCoadjointHom`,
  `PaperLib.LieAlgebra.evalEquiv_dualCoadjointHom`, `PaperLib.LieAlgebra.IsManinTripleBracket`,
  `PaperLib.LieAlgebra.eq_bicrossedBracket_dualAdjointStar`,
  `PaperLib.LieAlgebra.exists_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar`,
  `PaperLib.LieAlgebra.tfae_lieBialgebra_matchedPair_maninTriple`.
* `PaperLib.LieAlgebra.isMatchedPair_affineLine_coadjoint`,
  `PaperLib.LieAlgebra.existsUnique_isManinTripleBracket_affineLine`,
  `PaperLib.LieAlgebra.not_isMatchedPair_ad_affineLine`,
  `PaperLib.LieAlgebra.not_leibniz_bicrossedBracket_ad_affineLine`.
-/

public section

namespace PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

namespace LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Matched Pairs of Lie Algebras -/

section MatchedPair

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]

/-- Two Lie representations `ρL : L →ₗ⁅R⁆ Module.End R H` and `ρH : H →ₗ⁅R⁆ Module.End R L` form a
*matched pair of Lie algebras* over `R` if their actions satisfy the coupled derivation-cocycle
identities on `⁅x, y⁆` and `⁅a, b⁆` for all `x, y : L` and `a, b : H`. -/
def IsMatchedPair (ρL : L →ₗ⁅R⁆ Module.End R H) (ρH : H →ₗ⁅R⁆ Module.End R L) : Prop :=
  (∀ (a : H) (x y : L),
    ρH a ⁅x, y⁆ - ⁅ρH a x, y⁆ - ⁅x, ρH a y⁆ = ρH (ρL y a) x - ρH (ρL x a) y) ∧
  (∀ (x : L) (a b : H),
    ρL x ⁅a, b⁆ - ⁅ρL x a, b⁆ - ⁅a, ρL x b⁆ = ρL (ρH b x) a - ρL (ρH a x) b)

/-- Definitional unfolding of `LieAlgebra.IsMatchedPair`. -/
theorem isMatchedPair_def (ρL : L →ₗ⁅R⁆ Module.End R H) (ρH : H →ₗ⁅R⁆ Module.End R L) :
    IsMatchedPair ρL ρH =
      ((∀ (a : H) (x y : L),
        ρH a ⁅x, y⁆ - ⁅ρH a x, y⁆ - ⁅x, ρH a y⁆ = ρH (ρL y a) x - ρH (ρL x a) y) ∧
       (∀ (x : L) (a b : H),
        ρL x ⁅a, b⁆ - ⁅ρL x a, b⁆ - ⁅a, ρL x b⁆ = ρL (ρH b x) a - ρL (ρH a x) b)) := by rfl

@[grind =] theorem isMatchedPair_iff {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L} :
    IsMatchedPair ρL ρH ↔
      (∀ (a : H) (x y : L),
        ρH a ⁅x, y⁆ - ⁅ρH a x, y⁆ - ⁅x, ρH a y⁆ = ρH (ρL y a) x - ρH (ρL x a) y) ∧
      (∀ (x : L) (a b : H),
        ρL x ⁅a, b⁆ - ⁅ρL x a, b⁆ - ⁅a, ρL x b⁆ = ρL (ρH b x) a - ρL (ρH a x) b) := by rfl

/-- First compatibility identity of a matched pair `(ρL, ρH)`. -/
theorem IsMatchedPair.act_lie_left {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    (h : IsMatchedPair ρL ρH) (a : H) (x y : L) :
    ρH a ⁅x, y⁆ - ⁅ρH a x, y⁆ - ⁅x, ρH a y⁆ = ρH (ρL y a) x - ρH (ρL x a) y := h.1 a x y

/-- Second compatibility identity of a matched pair `(ρL, ρH)`. -/
theorem IsMatchedPair.act_lie_right {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    (h : IsMatchedPair ρL ρH) (x : L) (a b : H) :
    ρL x ⁅a, b⁆ - ⁅ρL x a, b⁆ - ⁅a, ρL x b⁆ = ρL (ρH b x) a - ρL (ρH a x) b := h.2 x a b

/-- Symmetry of `IsMatchedPair` under exchanging `(L, ρL)` and `(H, ρH)`. -/
theorem IsMatchedPair.symm {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    (h : IsMatchedPair ρL ρH) : IsMatchedPair ρH ρL := ⟨h.2, h.1⟩

/-- `IsMatchedPair` is symmetric between `(ρL, ρH)` and `(ρH, ρL)`. -/
theorem isMatchedPair_comm (ρL : L →ₗ⁅R⁆ Module.End R H) (ρH : H →ₗ⁅R⁆ Module.End R L) :
    IsMatchedPair ρL ρH ↔ IsMatchedPair ρH ρL := ⟨IsMatchedPair.symm, IsMatchedPair.symm⟩

/-- Trivial zero actions always form a matched pair of Lie algebras, corresponding to `L × H`. -/
theorem isMatchedPair_zero :
    IsMatchedPair (0 : L →ₗ⁅R⁆ Module.End R H) (0 : H →ₗ⁅R⁆ Module.End R L) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Semidirect specialization: when `H` is an abelian Lie algebra and `ρH = 0`, any Lie
representation `ρL : L →ₗ⁅R⁆ Module.End R H` forms a matched pair `(ρL, 0)`. -/
theorem isMatchedPair_of_isLieAbelian_zero [IsLieAbelian H] (ρL : L →ₗ⁅R⁆ Module.End R H) :
    IsMatchedPair ρL (0 : H →ₗ⁅R⁆ Module.End R L) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp [trivial_lie_zero H H]⟩

end MatchedPair

/-! ### 2. Bicrossed-Product Bracket, Jacobi Equivalence, and `LieBicrossed` -/

section BicrossedBracket

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]

/-- The *bicrossed-product bracket* on `L × H` attached to `R`-linear maps
`ρL : L →ₗ[R] Module.End R H` and `ρH : H →ₗ[R] Module.End R L`, sending `(x, a)` and `(y, b)` to
`(⁅x, y⁆ + ρH a y - ρH b x, ⁅a, b⁆ + ρL x b - ρL y a)`. -/
def bicrossedBracket (ρL : L →ₗ[R] Module.End R H) (ρH : H →ₗ[R] Module.End R L) :
    (L × H) →ₗ[R] (L × H) →ₗ[R] (L × H) :=
  LinearMap.mk₂ R
    (fun u v ↦ (⁅u.1, v.1⁆ + ρH u.2 v.1 - ρH v.2 u.1, ⁅u.2, v.2⁆ + ρL u.1 v.2 - ρL v.1 u.2))
    (fun _ _ _ ↦ by ext <;> simp [add_lie] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp [smul_lie, smul_add, smul_sub])
    (fun _ _ _ ↦ by ext <;> simp [lie_add] <;> abel)
    (fun _ _ _ ↦ by ext <;> simp [lie_smul, smul_add, smul_sub])

@[simp, grind =] theorem bicrossedBracket_apply (ρL : L →ₗ[R] Module.End R H)
    (ρH : H →ₗ[R] Module.End R L) (u v : L × H) :
    bicrossedBracket ρL ρH u v =
      (⁅u.1, v.1⁆ + ρH u.2 v.1 - ρH v.2 u.1, ⁅u.2, v.2⁆ + ρL u.1 v.2 - ρL v.1 u.2) := by rfl

/-- `bicrossedBracket` is unconditionally alternating (`[(x, a), (x, a)] = 0`). -/
@[grind =] theorem bicrossedBracket_self (ρL : L →ₗ[R] Module.End R H)
    (ρH : H →ₗ[R] Module.End R L) (u : L × H) : bicrossedBracket ρL ρH u u = 0 := by ext <;> simp

/-- `bicrossedBracket` is unconditionally skew-symmetric. -/
theorem bicrossedBracket_swap (ρL : L →ₗ[R] Module.End R H) (ρH : H →ₗ[R] Module.End R L)
    (u v : L × H) : bicrossedBracket ρL ρH v u = -bicrossedBracket ρL ρH u v := by
  ext
  · simp only [bicrossedBracket_apply, Prod.fst_neg]; rw [← lie_skew u.1 v.1]; abel
  · simp only [bicrossedBracket_apply, Prod.snd_neg]; rw [← lie_skew u.2 v.2]; abel

private def bicrossedJacobiator (ρL : L →ₗ[R] Module.End R H) (ρH : H →ₗ[R] Module.End R L)
    (u v w : L × H) : L × H :=
  bicrossedBracket ρL ρH (bicrossedBracket ρL ρH u v) w +
    bicrossedBracket ρL ρH (bicrossedBracket ρL ρH v w) u +
    bicrossedBracket ρL ρH (bicrossedBracket ρL ρH w u) v

private lemma bicrossedJacobiator_cyclic (ρL : L →ₗ[R] Module.End R H)
    (ρH : H →ₗ[R] Module.End R L) (u v w : L × H) :
    bicrossedJacobiator ρL ρH v w u = bicrossedJacobiator ρL ρH u v w := by
  simp only [bicrossedJacobiator]; abel

private lemma leibniz_bicrossedBracket_iff_jacobiator (ρL : L →ₗ[R] Module.End R H)
    (ρH : H →ₗ[R] Module.End R L) (u v w : L × H) :
    (bicrossedBracket ρL ρH u (bicrossedBracket ρL ρH v w) =
      bicrossedBracket ρL ρH (bicrossedBracket ρL ρH u v) w +
        bicrossedBracket ρL ρH v (bicrossedBracket ρL ρH u w)) ↔
      bicrossedJacobiator ρL ρH u v w = 0 := by
  have h1 := bicrossedBracket_swap ρL ρH (bicrossedBracket ρL ρH v w) u
  have h2 : bicrossedBracket ρL ρH v (bicrossedBracket ρL ρH u w) =
      bicrossedBracket ρL ρH (bicrossedBracket ρL ρH w u) v := by
    rw [bicrossedBracket_swap ρL ρH _ v, bicrossedBracket_swap ρL ρH u w, map_neg,
      LinearMap.neg_apply]
  rw [h1, h2, bicrossedJacobiator, ← sub_eq_zero]
  exact ⟨fun h ↦ neg_eq_zero.mp (by convert h using 1; abel),
    fun h ↦ by convert neg_eq_zero.mpr h using 1; abel⟩

private lemma bicrossedJacobiator_inr_inl_inl (ρL : L →ₗ⁅R⁆ Module.End R H)
    (ρH : H →ₗ⁅R⁆ Module.End R L) (a : H) (x y : L) :
    bicrossedJacobiator ρL.toLinearMap ρH.toLinearMap (0, a) (x, 0) (y, 0) =
      (⁅ρH a x, y⁆ + ⁅x, ρH a y⁆ - ρH a ⁅x, y⁆ + ρH (ρL y a) x - ρH (ρL x a) y, 0) := by
  ext
  · simp only [bicrossedJacobiator, bicrossedBracket_apply, LieHom.coe_toLinearMap, map_zero,
      LinearMap.zero_apply, lie_zero, zero_lie, add_zero, zero_add, sub_zero, zero_sub, map_neg,
      LinearMap.neg_apply, neg_lie, Prod.fst_add]
    rw [← lie_skew x (ρH a y)]; abel
  · simp [bicrossedJacobiator]

private lemma bicrossedJacobiator_inl_inr_inr (ρL : L →ₗ⁅R⁆ Module.End R H)
    (ρH : H →ₗ⁅R⁆ Module.End R L) (x : L) (a b : H) :
    bicrossedJacobiator ρL.toLinearMap ρH.toLinearMap (x, 0) (0, a) (0, b) =
      (0, ⁅ρL x a, b⁆ + ⁅a, ρL x b⁆ - ρL x ⁅a, b⁆ + ρL (ρH b x) a - ρL (ρH a x) b) := by
  ext
  · simp [bicrossedJacobiator]
  · simp only [bicrossedJacobiator, bicrossedBracket_apply, LieHom.coe_toLinearMap, map_zero,
      LinearMap.zero_apply, lie_zero, zero_lie, add_zero, zero_add, sub_zero, zero_sub, map_neg,
      LinearMap.neg_apply, neg_lie, Prod.snd_add]
    rw [← lie_skew a (ρL x b)]; abel

/-- **Bicrossed-Product Cyclic Jacobi Criterion**: for Lie representations
`ρL : L →ₗ⁅R⁆ Module.End R H` and `ρH : H →ₗ⁅R⁆ Module.End R L`, `bicrossedBracket` satisfies the
cyclic Jacobi identity on `L × H` if and only if `(ρL, ρH)` is a matched pair of Lie algebras. -/
theorem jacobi_bicrossedBracket_iff_isMatchedPair
    (ρL : L →ₗ⁅R⁆ Module.End R H) (ρH : H →ₗ⁅R⁆ Module.End R L) :
    (∀ u v w : L × H,
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap u v) w +
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap v w) u +
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap w u) v = 0) ↔
      IsMatchedPair ρL ρH := by
  let J := bicrossedJacobiator ρL.toLinearMap ρH.toLinearMap
  change (∀ u v w : L × H, J u v w = 0) ↔ IsMatchedPair ρL ρH
  refine ⟨fun hJ ↦ ⟨fun a x y ↦ ?_, fun x a b ↦ ?_⟩, fun hMP u v w ↦ ?_⟩
  · have h1 := congrArg Prod.fst (hJ (0, a) (x, 0) (y, 0))
    dsimp only [J] at h1; rw [bicrossedJacobiator_inr_inl_inl] at h1
    dsimp only [Prod.fst_zero] at h1
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.mpr h1 using 1; abel)
  · have h2 := congrArg Prod.snd (hJ (x, 0) (0, a) (0, b))
    dsimp only [J] at h2; rw [bicrossedJacobiator_inl_inr_inr] at h2
    dsimp only [Prod.snd_zero] at h2
    exact eq_of_sub_eq_zero (by convert neg_eq_zero.mpr h2 using 1; abel)
  · have hcyc (p q r : L × H) : J q r p = J p q r := bicrossedJacobiator_cyclic _ _ p q r
    have hLLL (x y z : L) : J (x, 0) (y, 0) (z, 0) = 0 := by
      ext
      · simp only [J, bicrossedJacobiator, bicrossedBracket_apply, lie_self, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, Prod.fst_add, Prod.fst_zero]
        rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]
        convert neg_eq_zero.mpr (lie_jacobi x y z) using 1; abel
      · simp [J, bicrossedJacobiator]
    have hHHH (a b c : H) : J (0, a) (0, b) (0, c) = 0 := by
      ext
      · simp [J, bicrossedJacobiator]
      · simp only [J, bicrossedJacobiator, bicrossedBracket_apply, lie_self, map_zero,
          LinearMap.zero_apply, add_zero, sub_zero, Prod.snd_add, Prod.snd_zero]
        rw [← lie_skew ⁅a, b⁆ c, ← lie_skew ⁅b, c⁆ a, ← lie_skew ⁅c, a⁆ b]
        convert neg_eq_zero.mpr (lie_jacobi a b c) using 1; abel
    have hHLL (a : H) (x y : L) : J (0, a) (x, 0) (y, 0) = 0 := by
      dsimp only [J]; rw [bicrossedJacobiator_inr_inl_inl]
      ext
      · exact neg_eq_zero.mp (by convert sub_eq_zero.mpr (hMP.1 a x y) using 1; dsimp; abel)
      · rfl
    have hLHH (x : L) (a b : H) : J (x, 0) (0, a) (0, b) = 0 := by
      dsimp only [J]; rw [bicrossedJacobiator_inl_inr_inr]
      ext
      · rfl
      · exact neg_eq_zero.mp (by convert sub_eq_zero.mpr (hMP.2 x a b) using 1; dsimp; abel)
    have hadd₁ (u₁ u₂ p q : L × H) : J (u₁ + u₂) p q = J u₁ p q + J u₂ p q := by
      simp only [J, bicrossedJacobiator, map_add, LinearMap.add_apply]; abel
    have hadd₂ (p q₁ q₂ r : L × H) : J p (q₁ + q₂) r = J p q₁ r + J p q₂ r := by
      simp only [J, bicrossedJacobiator, map_add, LinearMap.add_apply]; abel
    have hadd₃ (p q r₁ r₂ : L × H) : J p q (r₁ + r₂) = J p q r₁ + J p q r₂ := by
      simp only [J, bicrossedJacobiator, map_add, LinearMap.add_apply]; abel
    rw [show u = (u.1, 0) + (0, u.2) by ext <;> simp,
      show v = (v.1, 0) + (0, v.2) by ext <;> simp,
      show w = (w.1, 0) + (0, w.2) by ext <;> simp,
      hadd₁, hadd₂, hadd₂, hadd₃, hadd₃, hadd₃, hadd₃, hLLL, hHHH,
      (hcyc (0, w.2) (u.1, 0) (v.1, 0)).trans (hHLL w.2 u.1 v.1),
      (hcyc (w.1, 0) (u.1, 0) (0, v.2)).trans ((hcyc (0, v.2) (w.1, 0) (u.1, 0)).trans
        (hHLL v.2 w.1 u.1)),
      hLHH u.1 v.2 w.2, hHLL u.2 v.1 w.1,
      (hcyc (0, u.2) (v.1, 0) (0, w.2)).symm.trans (hLHH v.1 w.2 u.2),
      (hcyc (w.1, 0) (0, u.2) (0, v.2)).trans (hLHH w.1 u.2 v.2)]
    simp

/-- **Bicrossed-Product Leibniz Criterion**: for Lie representations `ρL : L →ₗ⁅R⁆ Module.End R H`
and `ρH : H →ₗ⁅R⁆ Module.End R L`, `bicrossedBracket` satisfies the left-Leibniz identity on
`L × H` if and only if `(ρL, ρH)` is a matched pair of Lie algebras. -/
theorem leibniz_bicrossedBracket_iff_isMatchedPair
    (ρL : L →ₗ⁅R⁆ Module.End R H) (ρH : H →ₗ⁅R⁆ Module.End R L) :
    (∀ u v w : L × H,
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap u
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap v w) =
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap u v) w +
      bicrossedBracket ρL.toLinearMap ρH.toLinearMap v
        (bicrossedBracket ρL.toLinearMap ρH.toLinearMap u w)) ↔
      IsMatchedPair ρL ρH := by
  simp_rw [leibniz_bicrossedBracket_iff_jacobiator]
  exact jacobi_bicrossedBracket_iff_isMatchedPair ρL ρH

end BicrossedBracket

/-- External bicrossed-product carrier `L ⋈ H` of two `R`-Lie algebras `L` and `H` equipped with
a matched pair `h : IsMatchedPair ρL ρH`. -/
@[ext]
structure LieBicrossed {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing H] [LieAlgebra R H] {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    (_h : IsMatchedPair ρL ρH) where
  /-- First component in `L`. -/
  fst : L
  /-- Second component in `H`. -/
  snd : H

namespace LieBicrossed

section AlgebraicInstances

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
  {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L} {h : IsMatchedPair ρL ρH}

/-- Zero element `⟨0, 0⟩` of `LieBicrossed h`. -/
instance : Zero (LieBicrossed h) := ⟨⟨0, 0⟩⟩
/-- Default `0` inhabitant of `LieBicrossed h`. -/
instance : Inhabited (LieBicrossed h) := ⟨0⟩
/-- Componentwise addition on `LieBicrossed h`. -/
instance : Add (LieBicrossed h) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
/-- Componentwise negation on `LieBicrossed h`. -/
instance : Neg (LieBicrossed h) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩
/-- Componentwise subtraction on `LieBicrossed h`. -/
instance : Sub (LieBicrossed h) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩
/-- Componentwise `ℕ`-action on `LieBicrossed h`. -/
instance : SMul ℕ (LieBicrossed h) := ⟨fun n u ↦ ⟨n • u.fst, n • u.snd⟩⟩
/-- Componentwise `ℤ`-action on `LieBicrossed h`. -/
instance : SMul ℤ (LieBicrossed h) := ⟨fun z u ↦ ⟨z • u.fst, z • u.snd⟩⟩
/-- Componentwise scalar multiplication on `LieBicrossed h`. -/
instance : SMul R (LieBicrossed h) := ⟨fun c u ↦ ⟨c • u.fst, c • u.snd⟩⟩

@[simp, grind =] theorem fst_zero : (0 : LieBicrossed h).fst = 0 := by rfl
@[simp, grind =] theorem snd_zero : (0 : LieBicrossed h).snd = 0 := by rfl
@[simp, grind =] theorem fst_add (u v : LieBicrossed h) : (u + v).fst = u.fst + v.fst := by rfl
@[simp, grind =] theorem snd_add (u v : LieBicrossed h) : (u + v).snd = u.snd + v.snd := by rfl
@[simp, grind =] theorem fst_neg (u : LieBicrossed h) : (-u).fst = -u.fst := by rfl
@[simp, grind =] theorem snd_neg (u : LieBicrossed h) : (-u).snd = -u.snd := by rfl
@[simp, grind =] theorem fst_sub (u v : LieBicrossed h) : (u - v).fst = u.fst - v.fst := by rfl
@[simp, grind =] theorem snd_sub (u v : LieBicrossed h) : (u - v).snd = u.snd - v.snd := by rfl
@[simp, grind =] theorem fst_smul (c : R) (u : LieBicrossed h) : (c • u).fst = c • u.fst := by rfl
@[simp, grind =] theorem snd_smul (c : R) (u : LieBicrossed h) : (c • u).snd = c • u.snd := by rfl

/-- Componentwise `AddCommGroup` structure on `LieBicrossed h`. -/
instance : AddCommGroup (LieBicrossed h) :=
  Function.Injective.addCommGroup (fun u : LieBicrossed h ↦ (u.fst, u.snd))
    (fun _ _ eq ↦ LieBicrossed.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `LieBicrossed h`. -/
instance : Module R (LieBicrossed h) :=
  Function.Injective.module R ⟨⟨fun u : LieBicrossed h ↦ (u.fst, u.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ eq ↦ LieBicrossed.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)) fun _ _ ↦ rfl

/-- `LieBicrossed h` is nontrivial whenever `L` is nontrivial. -/
instance [Nontrivial L] : Nontrivial (LieBicrossed h) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  exact ⟨⟨x, 0⟩, ⟨y, 0⟩, fun eq ↦ hxy (congrArg LieBicrossed.fst eq)⟩

end AlgebraicInstances

section LinearMaps

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
  {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L} (h : IsMatchedPair ρL ρH)

/-- Canonical `R`-linear equivalence `LieBicrossed h ≃ₗ[R] L × H`. -/
def equivProd : LieBicrossed h ≃ₗ[R] L × H :=
  { toFun := fun u ↦ (u.fst, u.snd), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem equivProd_apply (u : LieBicrossed h) :
    equivProd h u = (u.fst, u.snd) := by rfl
@[simp, grind =] theorem equivProd_symm_apply (p : L × H) :
    (equivProd h).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Canonical `R`-linear left inclusion `x ↦ ⟨x, 0⟩` into `LieBicrossed h`. -/
def inl : L →ₗ[R] LieBicrossed h :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Canonical `R`-linear right inclusion `a ↦ ⟨0, a⟩` into `LieBicrossed h`. -/
def inr : H →ₗ[R] LieBicrossed h :=
  { toFun := fun a ↦ ⟨0, a⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Definitional unfolding of `LieBicrossed.inl`. -/
theorem inl_def (x : L) : inl h x = ⟨x, 0⟩ := by rfl
/-- Definitional unfolding of `LieBicrossed.inr`. -/
theorem inr_def (a : H) : inr h a = ⟨0, a⟩ := by rfl

@[simp, grind =] theorem fst_inl (x : L) : (inl h x).fst = x := by rfl
@[simp, grind =] theorem snd_inl (x : L) : (inl h x).snd = 0 := by rfl
@[simp, grind =] theorem fst_inr (a : H) : (inr h a).fst = 0 := by rfl
@[simp, grind =] theorem snd_inr (a : H) : (inr h a).snd = a := by rfl

/-- Direct-sum decomposition `u = inl h u.fst + inr h u.snd` in `LieBicrossed h`. -/
theorem eq_inl_add_inr (u : LieBicrossed h) : u = inl h u.fst + inr h u.snd := by ext <;> simp

/-- `LinearMap.range (inl h)` and `LinearMap.range (inr h)` are complementary submodules. -/
theorem isCompl_range_inl_inr : IsCompl (LinearMap.range (inl h)) (LinearMap.range (inr h)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext u; simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨⟨x, hx⟩, ⟨a, ha⟩⟩ ↦ by
      subst hx; have : x = 0 := (congrArg fst ha).symm; simp [this],
      fun hu ↦ ⟨⟨0, by simp [hu]⟩, ⟨0, by simp [hu]⟩⟩⟩
  · ext u; simp only [Submodule.mem_top, iff_true]
    rw [eq_inl_add_inr h u]; exact Submodule.add_mem_sup ⟨u.fst, rfl⟩ ⟨u.snd, rfl⟩

end LinearMaps

/-- `LieBicrossed h` is finite over `R` when `L` and `H` are. -/
instance {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
    {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L} {h : IsMatchedPair ρL ρH}
    [Module.Finite R L] [Module.Finite R H] : Module.Finite R (LieBicrossed h) :=
  Module.Finite.equiv (equivProd h).symm

/-- `LieBicrossed h` is free over `R` when `L` and `H` are. -/
instance {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]
    {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L} {h : IsMatchedPair ρL ρH}
    [Module.Free R L] [Module.Free R H] : Module.Free R (LieBicrossed h) :=
  Module.Free.of_equiv (equivProd h).symm

end LieBicrossed

section BicrossedLieAlgebra

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]

/-- Canonical bicrossed-product `LieRing` instance on `LieBicrossed h` determined by a matched pair
`h : IsMatchedPair ρL ρH`. -/
@[instance_reducible]
instance lieBicrossedLieRing {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    {h : IsMatchedPair ρL ρH} : LieRing (LieBicrossed h) where
  bracket u v :=
    ⟨⁅u.fst, v.fst⁆ + ρH u.snd v.fst - ρH v.snd u.fst,
     ⁅u.snd, v.snd⁆ + ρL u.fst v.snd - ρL v.fst u.snd⟩
  add_lie u₁ u₂ v := LieBicrossed.ext (by simp [add_lie]; abel) (by simp [add_lie]; abel)
  lie_add u v₁ v₂ := LieBicrossed.ext (by simp [lie_add]; abel) (by simp [lie_add]; abel)
  lie_self u := LieBicrossed.ext (by simp) (by simp)
  leibniz_lie u v w := by
    have hleib := (leibniz_bicrossedBracket_iff_isMatchedPair ρL ρH).mpr h
      (u.fst, u.snd) (v.fst, v.snd) (w.fst, w.snd)
    exact LieBicrossed.ext (congrArg Prod.fst hleib) (congrArg Prod.snd hleib)

/-- Canonical bicrossed-product `LieAlgebra R` instance on `LieBicrossed h` determined by a
matched pair `h : IsMatchedPair ρL ρH`. -/
@[instance_reducible]
instance lieBicrossedLieAlgebra {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}
    {h : IsMatchedPair ρL ρH} : LieAlgebra R (LieBicrossed h) where
  lie_smul c u v := LieBicrossed.ext
    (by dsimp [Bracket.bracket]; simp [lie_smul, smul_add, smul_sub])
    (by dsimp [Bracket.bracket]; simp [lie_smul, smul_add, smul_sub])

namespace LieBicrossed

section Embeddings

variable {ρL : L →ₗ⁅R⁆ Module.End R H} {ρH : H →ₗ⁅R⁆ Module.End R L}

@[simp, grind =] theorem fst_lie {h : IsMatchedPair ρL ρH} (u v : LieBicrossed h) :
    ⁅u, v⁆.fst = ⁅u.fst, v.fst⁆ + ρH u.snd v.fst - ρH v.snd u.fst := by rfl

@[simp, grind =] theorem snd_lie {h : IsMatchedPair ρL ρH} (u v : LieBicrossed h) :
    ⁅u, v⁆.snd = ⁅u.snd, v.snd⁆ + ρL u.fst v.snd - ρL v.fst u.snd := by rfl

/-- Canonical Lie algebra embedding `x ↦ ⟨x, 0⟩` of `L` into `LieBicrossed h`. -/
def inlLieHom (h : IsMatchedPair ρL ρH) : L →ₗ⁅R⁆ LieBicrossed h where
  __ := inl h
  map_lie' {_ _} := by ext <;> simp

/-- Canonical Lie algebra embedding `a ↦ ⟨0, a⟩` of `H` into `LieBicrossed h`. -/
def inrLieHom (h : IsMatchedPair ρL ρH) : H →ₗ⁅R⁆ LieBicrossed h where
  __ := inr h
  map_lie' {_ _} := by ext <;> simp

@[simp, grind =] theorem inlLieHom_apply (h : IsMatchedPair ρL ρH) (x : L) :
    inlLieHom h x = ⟨x, 0⟩ := by rfl

@[simp, grind =] theorem inrLieHom_apply (h : IsMatchedPair ρL ρH) (a : H) :
    inrLieHom h a = ⟨0, a⟩ := by rfl

/-- Cross-bracket identity `[inr a, inl x] = ⟨ρH a x, -ρL x a⟩` in `LieBicrossed h`. -/
theorem lie_inr_inl (h : IsMatchedPair ρL ρH) (a : H) (x : L) :
    ⁅inr h a, inl h x⁆ = ⟨ρH a x, -ρL x a⟩ := by ext <;> simp

/-- The Lie subalgebra images of `inlLieHom h` and `inrLieHom h` are complementary submodules. -/
theorem isCompl_range_inlLieHom_inrLieHom (h : IsMatchedPair ρL ρH) :
    IsCompl (inlLieHom h).range.toSubmodule (inrLieHom h).range.toSubmodule :=
  isCompl_range_inl_inr h

end Embeddings

end LieBicrossed

end BicrossedLieAlgebra

section ExactFactorization

variable {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
  (L H : LieSubalgebra R G) (hcompl : IsCompl L.toSubmodule H.toSubmodule)

private noncomputable def exactFactorizationSumEquiv : (L × H) ≃ₗ[R] G :=
  LinearEquiv.ofBijective
    ((L.toSubmodule.subtype.comp (LinearMap.fst R L H)) +
      (H.toSubmodule.subtype.comp (LinearMap.snd R L H)))
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨x, a⟩ hxa ↦ by
      have hsub : (x : G) = -(a : G) := eq_neg_of_add_eq_zero_left hxa
      have hx0 : (x : G) = 0 := Submodule.disjoint_def.mp hcompl.disjoint
        (x : G) x.2 (hsub ▸ H.neg_mem a.2)
      exact Prod.ext (Subtype.ext hx0) (Subtype.ext (by simpa [hx0] using hxa)),
    fun g ↦ by
      have hg : g ∈ L.toSubmodule ⊔ H.toSubmodule := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨x, hx, a, ha, rfl⟩ := Submodule.mem_sup.mp hg
      exact ⟨(⟨x, hx⟩, ⟨a, ha⟩), rfl⟩⟩

private lemma exactFactorizationSumEquiv_apply (p : L × H) :
    exactFactorizationSumEquiv L H hcompl p = (p.1 : G) + (p.2 : G) := rfl

private noncomputable def exactFactorizationProjL : G →ₗ[R] L :=
  (LinearMap.fst R L H).comp (exactFactorizationSumEquiv L H hcompl).symm.toLinearMap

private noncomputable def exactFactorizationProjH : G →ₗ[R] H :=
  (LinearMap.snd R L H).comp (exactFactorizationSumEquiv L H hcompl).symm.toLinearMap

private lemma exactFactorizationProjH_of_mem_left {g : G} (hg : g ∈ L) :
    exactFactorizationProjH L H hcompl g = 0 :=
  congrArg Prod.snd <| (exactFactorizationSumEquiv L H hcompl).symm_apply_eq.mpr
    (show g = exactFactorizationSumEquiv L H hcompl (⟨g, hg⟩, 0) by
      simp [exactFactorizationSumEquiv_apply])

private lemma exactFactorizationProjL_of_mem_right {g : G} (hg : g ∈ H) :
    exactFactorizationProjL L H hcompl g = 0 :=
  congrArg Prod.fst <| (exactFactorizationSumEquiv L H hcompl).symm_apply_eq.mpr
    (show g = exactFactorizationSumEquiv L H hcompl (0, ⟨g, hg⟩) by
      simp [exactFactorizationSumEquiv_apply])

private lemma eq_exactFactorizationProjL_add_projH (g : G) :
    (exactFactorizationProjL L H hcompl g : G) + (exactFactorizationProjH L H hcompl g : G) = g :=
  (exactFactorizationSumEquiv L H hcompl).apply_symm_apply g

private lemma exactFactorizationProjH_lie_left (u : L) (g : G) :
    exactFactorizationProjH L H hcompl ⁅(u : G), g⁆ =
      exactFactorizationProjH L H hcompl ⁅(u : G), (exactFactorizationProjH L H hcompl g : G)⁆ := by
  have h0 := exactFactorizationProjH_of_mem_left L H hcompl
    (L.lie_mem u.2 (exactFactorizationProjL L H hcompl g).2)
  conv_lhs =>
    rw [← eq_exactFactorizationProjL_add_projH L H hcompl g, lie_add, map_add, h0, zero_add]

private lemma exactFactorizationProjL_lie_right (c : H) (g : G) :
    exactFactorizationProjL L H hcompl ⁅(c : G), g⁆ =
      exactFactorizationProjL L H hcompl ⁅(c : G), (exactFactorizationProjL L H hcompl g : G)⁆ := by
  have h0 := exactFactorizationProjL_of_mem_right L H hcompl
    (H.lie_mem c.2 (exactFactorizationProjH L H hcompl g).2)
  conv_lhs =>
    rw [← eq_exactFactorizationProjL_add_projH L H hcompl g, lie_add, map_add, h0, add_zero]

/-- Left matched-pair action `L →ₗ⁅R⁆ Module.End R H` induced by a direct-sum decomposition
`G = L ⊕ H` of Lie subalgebras, mapping `(x, a)` to the `H`-component of `⁅x, a⁆`. -/
noncomputable def exactFactorizationActLeft : L →ₗ⁅R⁆ Module.End R H where
  toFun x :=
    { toFun := fun a ↦ exactFactorizationProjH L H hcompl ⁅(x : G), (a : G)⁆
      map_add' := fun _ _ ↦ by simp [lie_add]
      map_smul' := fun _ _ ↦ by simp [lie_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_lie]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_lie]
  map_lie' {x y} := LinearMap.ext fun a ↦ by
    have hleib : ⁅(↑⁅x, y⁆ : G), (a : G)⁆ =
        ⁅(x : G), ⁅(y : G), (a : G)⁆⁆ - ⁅(y : G), ⁅(x : G), (a : G)⁆⁆ := by
      rw [L.coe_bracket, leibniz_lie]; abel
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← exactFactorizationProjH_lie_left, ← exactFactorizationProjH_lie_left, ← map_sub, ← hleib]

/-- Right matched-pair action `H →ₗ⁅R⁆ Module.End R L` induced by a direct-sum decomposition
`G = L ⊕ H` of Lie subalgebras, mapping `(a, x)` to the `L`-component of `⁅a, x⁆`. -/
noncomputable def exactFactorizationActRight : H →ₗ⁅R⁆ Module.End R L where
  toFun a :=
    { toFun := fun x ↦ exactFactorizationProjL L H hcompl ⁅(a : G), (x : G)⁆
      map_add' := fun _ _ ↦ by simp [lie_add]
      map_smul' := fun _ _ ↦ by simp [lie_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_lie]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_lie]
  map_lie' {a b} := LinearMap.ext fun x ↦ by
    have hleib : ⁅(↑⁅a, b⁆ : G), (x : G)⁆ =
        ⁅(a : G), ⁅(b : G), (x : G)⁆⁆ - ⁅(b : G), ⁅(a : G), (x : G)⁆⁆ := by
      rw [H.coe_bracket, leibniz_lie]; abel
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← exactFactorizationProjL_lie_right, ← exactFactorizationProjL_lie_right,
      ← map_sub, ← hleib]

/-- Mixed-bracket decomposition `[a, x]_G = ρ_H(a)x - ρ_L(x)a` for complementary Lie subalgebras
`L, H ≤ G`. -/
theorem exactFactorizationAct_spec (x : L) (a : H) :
    ⁅(a : G), (x : G)⁆ =
      (exactFactorizationActRight L H hcompl a x : G) -
        (exactFactorizationActLeft L H hcompl x a : G) := by
  have hdec := (eq_exactFactorizationProjL_add_projH L H hcompl ⁅(a : G), (x : G)⁆).symm
  have hH : exactFactorizationProjH L H hcompl ⁅(a : G), (x : G)⁆ =
      -exactFactorizationProjH L H hcompl ⁅(x : G), (a : G)⁆ := by
    rw [(lie_skew (a : G) (x : G)).symm, map_neg]
  rw [hH, H.coe_neg, ← sub_eq_add_neg] at hdec; exact hdec

private lemma exactFactorizationSumEquiv_bracket (u v : L × H) :
    ⁅exactFactorizationSumEquiv L H hcompl u, exactFactorizationSumEquiv L H hcompl v⁆ =
      exactFactorizationSumEquiv L H hcompl
        (bicrossedBracket (exactFactorizationActLeft L H hcompl).toLinearMap
          (exactFactorizationActRight L H hcompl).toLinearMap u v) := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩
  rw [exactFactorizationSumEquiv_apply, exactFactorizationSumEquiv_apply,
    exactFactorizationSumEquiv_apply]
  have h1 : ⁅(x : G) + (a : G), (y : G) + (b : G)⁆ =
      ⁅(x : G), (y : G)⁆ + ⁅(a : G), (y : G)⁆ - ⁅(b : G), (x : G)⁆ + ⁅(a : G), (b : G)⁆ := by
    rw [add_lie, lie_add, lie_add, ← lie_skew (b : G) (x : G)]; abel
  rw [h1, exactFactorizationAct_spec L H hcompl y a, exactFactorizationAct_spec L H hcompl x b]
  simp only [bicrossedBracket_apply, LieHom.coe_toLinearMap, L.coe_bracket, H.coe_bracket,
    L.coe_add, L.coe_sub, H.coe_add, H.coe_sub]; abel

/-- Converse exact-factorization theorem: complementary Lie subalgebras `L, H` of `G` induce a
matched pair `(exactFactorizationActLeft L H hcompl, exactFactorizationActRight L H hcompl)`. -/
theorem isMatchedPair_exactFactorization :
    IsMatchedPair (exactFactorizationActLeft L H hcompl)
      (exactFactorizationActRight L H hcompl) := by
  refine (leibniz_bicrossedBracket_iff_isMatchedPair _ _).mp fun u v w ↦ ?_
  apply (exactFactorizationSumEquiv L H hcompl).injective
  rw [map_add]; simp only [← exactFactorizationSumEquiv_bracket]; exact leibniz_lie _ _ _

/-- Canonical `R`-Lie algebra isomorphism
`LieBicrossed (isMatchedPair_exactFactorization L H hcompl) ≃ₗ⁅R⁆ G` sending `⟨x, a⟩` to
`(x : G) + (a : G)`. -/
noncomputable def exactFactorizationEquiv :
    LieBicrossed (isMatchedPair_exactFactorization L H hcompl) ≃ₗ⁅R⁆ G :=
  { (LieBicrossed.equivProd (isMatchedPair_exactFactorization L H hcompl)).trans
      (exactFactorizationSumEquiv L H hcompl) with
    map_lie' {u v} := by
      simpa [LinearEquiv.trans_apply, exactFactorizationSumEquiv_apply] using
        (exactFactorizationSumEquiv_bracket L H hcompl (u.fst, u.snd) (v.fst, v.snd)).symm }

@[simp, grind =] theorem exactFactorizationEquiv_apply
    (u : LieBicrossed (isMatchedPair_exactFactorization L H hcompl)) :
    exactFactorizationEquiv L H hcompl u = (u.fst : G) + (u.snd : G) := by
  exact exactFactorizationSumEquiv_apply L H hcompl (u.fst, u.snd)

/-- `exactFactorizationEquiv` restricts on `L` to the canonical inclusion `L.incl`. -/
theorem exactFactorizationEquiv_inl (x : L) :
    exactFactorizationEquiv L H hcompl
      (LieBicrossed.inlLieHom (isMatchedPair_exactFactorization L H hcompl) x) = x := by simp

/-- `exactFactorizationEquiv` restricts on `H` to the canonical inclusion `H.incl`. -/
theorem exactFactorizationEquiv_inr (a : H) :
    exactFactorizationEquiv L H hcompl
      (LieBicrossed.inrLieHom (isMatchedPair_exactFactorization L H hcompl) a) = a := by simp

end ExactFactorization

/-! ### 3. Coadjoint Dual Actions and Dimension-Free Matched-Pair Criterion -/

section CoadjointActions

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The coadjoint representation `ad_L^* : L →ₗ⁅R⁆ Module.End R (Module.Dual R L)` sending `x : L`
and `α : Module.Dual R L` to `⁅x, α⁆ = -α ∘ₗ ad x`. -/
def coadjointHom : L →ₗ⁅R⁆ Module.End R (Module.Dual R L) := LieModule.toEnd R L (Module.Dual R L)

variable (R L) in
/-- Definitional unfolding of `LieAlgebra.coadjointHom`. -/
theorem coadjointHom_def : coadjointHom R L = LieModule.toEnd R L (Module.Dual R L) := by rfl

@[simp, grind =] theorem coadjointHom_apply (x y : L) (α : Module.Dual R L) :
    coadjointHom R L x α y = -α ⁅x, y⁆ := by rfl

/-- `coadjointHom R L x` equals `-Module.Dual.transpose (_root_.LieAlgebra.ad R L x)`. -/
theorem coadjointHom_eq_neg_transpose_ad (x : L) :
    coadjointHom R L x = -Module.Dual.transpose (_root_.LieAlgebra.ad R L x) := by ext; rfl

end CoadjointActions

section DualCoadjoint

private def contractRightTwo {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (α β : Module.Dual R L) : (L ⊗[R] (L ⊗[R] L)) →ₗ[R] L :=
  (TensorProduct.rid R L).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (pairDualEval α β)

private lemma contractRightTwo_tmul {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (α β : Module.Dual R L) (a b c : L) :
    contractRightTwo α β (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = (α b * β c) • a := by simp [contractRightTwo]

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] [LieCoalgebra R L]

variable (R L) in
/-- Coalgebraic coadjoint action `ad_{L^*}^* : Module.Dual R L →ₗ[R] Module.End R L` of a Lie
coalgebra `L` over `R`, sending `α` and `x` to `(id ⊗ α)(cobracket x) = α(x_{(2)}) • x_{(1)}`. -/
def dualCoadjointMap : Module.Dual R L →ₗ[R] Module.End R L where
  toFun α :=
    (TensorProduct.rid R L).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id α ∘ₗ LieCoalgebra.cobracket
  map_add' _ _ := by ext x; simp [TensorProduct.map_add_right]
  map_smul' _ _ := by ext x; simp [TensorProduct.map_smul_right]

/-- Definitional unfolding of `LieAlgebra.dualCoadjointMap`. -/
theorem dualCoadjointMap_def (α : Module.Dual R L) (x : L) :
    dualCoadjointMap R L α x =
      TensorProduct.rid R L (TensorProduct.map LinearMap.id α (LieCoalgebra.cobracket x)) := by rfl

/-- Pairing `dualCoadjointMap R L α x` with `β` yields `LieCoalgebra.dualBracket R L β α x`. -/
theorem apply_dualCoadjointMap_swap (α β : Module.Dual R L) (x : L) :
    β (dualCoadjointMap R L α x) = LieCoalgebra.dualBracket R L β α x := by
  rw [dualCoadjointMap_def, LieCoalgebra.dualBracket_apply]
  have h : β ∘ₗ (TensorProduct.rid R L).toLinearMap ∘ₗ TensorProduct.map LinearMap.id α =
      LinearMap.mul' R R ∘ₗ TensorProduct.map β α :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  exact congr($h (LieCoalgebra.cobracket x))

@[simp, grind =] theorem apply_dualCoadjointMap (α β : Module.Dual R L) (x : L) :
    β (dualCoadjointMap R L α x) = -LieCoalgebra.dualBracket R L α β x := by
  rw [apply_dualCoadjointMap_swap, LieCoalgebra.dualBracket_swap, LinearMap.neg_apply]

/-- Coskewness identifies `rMatrixSharp (cobracket x) α` with `-dualCoadjointMap R L α x`. -/
theorem rMatrixSharp_cobracket_eq_neg_dualCoadjointMap (α : Module.Dual R L) (x : L) :
    rMatrixSharp (LieCoalgebra.cobracket x) α = -dualCoadjointMap R L α x := by
  have h : (TensorProduct.lid R L).toLinearMap ∘ₗ TensorProduct.map α LinearMap.id =
      (TensorProduct.rid R L).toLinearMap ∘ₗ TensorProduct.map LinearMap.id α ∘ₗ
        (TensorProduct.comm R L L).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
  rw [rMatrixSharp_def, dualCoadjointMap_def]
  exact (congr($h (LieCoalgebra.cobracket x))).trans (by simp)

/-- Over an arbitrary commutative ring `R`, coskewness and the co-Jacobi identity imply that
`dualCoadjointMap R L` intertwines `LieCoalgebra.dualBracket` with the commutator on
`Module.End R L`. -/
theorem dualCoadjointMap_dualBracket (α β : Module.Dual R L) (x : L) :
    dualCoadjointMap R L (LieCoalgebra.dualBracket R L α β) x =
      dualCoadjointMap R L α (dualCoadjointMap R L β x) -
        dualCoadjointMap R L β (dualCoadjointMap R L α x) := by
  let δ : L →ₗ[R] L ⊗[R] L := LieCoalgebra.cobracket
  let sharpL (ξ : Module.Dual R L) : L ⊗[R] L →ₗ[R] L :=
    (TensorProduct.lid R L).toLinearMap ∘ₗ TensorProduct.map ξ LinearMap.id
  have hsharp (ξ : Module.Dual R L) (z : L) : sharpL ξ (δ z) = -dualCoadjointMap R L ξ z :=
    (rMatrixSharp_def (δ z) ξ).symm.trans (rMatrixSharp_cobracket_eq_neg_dualCoadjointMap ξ z)
  have hpair : pairDualEval α β ∘ₗ δ = LieCoalgebra.dualBracket R L α β := by
    ext z; rw [LinearMap.comp_apply, LieCoalgebra.dualBracket_apply]
    induction δ z using TensorProduct.inductionOn <;> simp_all [map_add]
  have h1 : contractRightTwo α β ∘ₗ δ.lTensor L = (TensorProduct.rid R L).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (LieCoalgebra.dualBracket R L α β) := by
    rw [← hpair]; exact TensorProduct.ext' fun _ _ ↦ by simp [contractRightTwo]
  have h2 : contractRightTwo α β ∘ₗ (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ δ.lTensor L =
      -(dualCoadjointMap R L β ∘ₗ sharpL α) := TensorProduct.ext' fun u v ↦ by
    have hs : contractRightTwo α β ∘ₗ (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ
        TensorProduct.mk R L (L ⊗[R] L) u = α u • sharpL β :=
      TensorProduct.ext' fun _ _ ↦ by simp [contractRightTwo_tmul, sharpL, smul_smul]
    simpa [sharpL, hsharp β v, smul_neg] using congr($hs (δ v))
  have h3 : contractRightTwo α β ∘ₗ (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ
        (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ δ.lTensor L =
      dualCoadjointMap R L α ∘ₗ sharpL β := TensorProduct.ext' fun u v ↦ by
    have hs : contractRightTwo α β ∘ₗ (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ
        (TensorProduct.cyclicPermRight R L).toLinearMap ∘ₗ TensorProduct.mk R L (L ⊗[R] L) u =
          β u • ((TensorProduct.rid R L).toLinearMap ∘ₗ TensorProduct.map LinearMap.id α) :=
      TensorProduct.ext' fun _ _ ↦ by simp [contractRightTwo_tmul, mul_comm, smul_smul]
    simpa [sharpL, δ, ← dualCoadjointMap_def] using congr($hs (δ v))
  have hcoj := congrArg (contractRightTwo α β) (LieCoalgebra.cojacobi_right (R := R) x)
  rw [map_zero, TensorProduct.cyclicSumRight_apply, map_add, map_add] at hcoj
  have e1 := congr($h1 (δ x)); have e2 := congr($h2 (δ x)); have e3 := congr($h3 (δ x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply, δ,
    ← dualCoadjointMap_def, hsharp, map_neg, neg_neg] at e1 e2 e3
  rw [e1, e2, e3] at hcoj; exact eq_of_sub_eq_zero (by convert hcoj using 1; abel)

variable (R L) in
/-- Bundled Lie algebra homomorphism `dualCoadjointHom : Module.Dual R L →ₗ⁅R⁆ Module.End R L`
associated to an alternating Lie coalgebra `L` over any commutative ring `R`. -/
def dualCoadjointHom [LieCoalgebra.IsAlternating R L] : Module.Dual R L →ₗ⁅R⁆ Module.End R L where
  __ := dualCoadjointMap R L
  map_lie' {α β} := by
    ext x; simpa [Module.Dual.lie_def, LieRing.of_associative_ring_bracket, mul_apply_eq_comp] using
      dualCoadjointMap_dualBracket α β x

/-- Definitional unfolding of `LieAlgebra.dualCoadjointHom` on elements. -/
theorem dualCoadjointHom_def [LieCoalgebra.IsAlternating R L] (α : Module.Dual R L) (x : L) :
    dualCoadjointHom R L α x = dualCoadjointMap R L α x := by rfl

@[simp] theorem dualCoadjointHom_toLinearMap [LieCoalgebra.IsAlternating R L] :
    (dualCoadjointHom R L).toLinearMap = dualCoadjointMap R L := by rfl

@[simp, grind =] theorem apply_dualCoadjointHom [LieCoalgebra.IsAlternating R L]
    (α β : Module.Dual R L) (x : L) :
    β (dualCoadjointHom R L α x) = -⁅α, β⁆ x := apply_dualCoadjointMap α β x

/-- Swapped dual pairing `β (dualCoadjointHom R L α x) = ⁅β, α⁆ x`. -/
theorem apply_dualCoadjointHom_swap [LieCoalgebra.IsAlternating R L] (α β : Module.Dual R L)
    (x : L) : β (dualCoadjointHom R L α x) = ⁅β, α⁆ x := apply_dualCoadjointMap_swap α β x

end DualCoadjoint

section TheoremA

private lemma eq_zero_of_forall_dual_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (h : ∀ β : Module.Dual K V, β v = 0) : v = 0 :=
  let b := Module.Free.chooseBasis K V
  b.repr.injective (by rw [map_zero]; ext i; exact h (b.coord i))

private lemma eq_zero_of_forall_pairDualEval {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {t : V ⊗[K] V} (h : ∀ α β : Module.Dual K V, pairDualEval α β t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis K V; let b₂ := b.tensorProduct b
  apply b₂.repr.injective; rw [map_zero]; ext ⟨i, j⟩
  have hcoord : b₂.coord (i, j) = pairDualEval (b.coord i) (b.coord j) :=
    TensorProduct.ext' fun _ _ ↦ by simp [b₂, mul_comm]
  exact (DFunLike.congr_fun hcoord t).trans (h (b.coord i) (b.coord j))

private lemma pairDualEval_lie_tensor {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α β : Module.Dual R L) (x : L) (t : L ⊗[R] L) :
    pairDualEval α β ⁅x, t⁆ =
      pairDualEval (α ∘ₗ _root_.LieAlgebra.ad R L x) β t +
        pairDualEval α (β ∘ₗ _root_.LieAlgebra.ad R L x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ ht₁ ht₂ => simp only [lie_add, map_add, ht₁, ht₂]; abel

private lemma dualBracket_eq_pairDualEval_cobracket {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [LieCoalgebraStruct R L]
    (α β : Module.Dual R L) (x : L) :
    LieCoalgebra.dualBracket R L α β x = pairDualEval α β (LieCoalgebra.cobracket x) := by
  rw [LieCoalgebra.dualBracket_apply]
  induction LieCoalgebra.cobracket (R := R) x using TensorProduct.inductionOn <;> simp_all [map_add]

private lemma coadjoint_matchedPair_defect_right {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]
    (x y : L) (α β : Module.Dual R L) :
    (coadjointHom R L x ⁅α, β⁆ - ⁅coadjointHom R L x α, β⁆ - ⁅α, coadjointHom R L x β⁆ -
        (coadjointHom R L (dualCoadjointHom R L β x) α -
          coadjointHom R L (dualCoadjointHom R L α x) β)) y =
      -pairDualEval α β (LieCoalgebra.cobracket (R := R) ⁅x, y⁆ -
        (⁅x, LieCoalgebra.cobracket (R := R) y⁆ - ⁅y, LieCoalgebra.cobracket (R := R) x⁆)) := by
  have hcoad (z : L) (ξ : Module.Dual R L) :
      coadjointHom R L z ξ = -(ξ ∘ₗ _root_.LieAlgebra.ad R L z) := by ext _; rfl
  have ht4 : α ⁅dualCoadjointHom R L β x, y⁆ =
      -pairDualEval (α ∘ₗ _root_.LieAlgebra.ad R L y) β (LieCoalgebra.cobracket x) := by
    rw [← lie_skew (dualCoadjointHom R L β x) y, map_neg]
    exact (apply_dualCoadjointHom_swap β (α ∘ₗ _root_.LieAlgebra.ad R L y) x).symm ▸
      congrArg (Neg.neg) (dualBracket_eq_pairDualEval_cobracket _ β x)
  have ht5 : β ⁅dualCoadjointHom R L α x, y⁆ =
      pairDualEval α (β ∘ₗ _root_.LieAlgebra.ad R L y) (LieCoalgebra.cobracket x) := by
    rw [← lie_skew (dualCoadjointHom R L α x) y, map_neg]
    change -(β ∘ₗ _root_.LieAlgebra.ad R L y) (dualCoadjointHom R L α x) = _
    rw [apply_dualCoadjointHom, Module.Dual.lie_def, dualBracket_eq_pairDualEval_cobracket, neg_neg]
  simp only [LinearMap.sub_apply, coadjointHom_apply, hcoad x α, hcoad x β, Module.Dual.lie_def,
    dualBracket_eq_pairDualEval_cobracket, map_neg, LinearMap.neg_apply]
  rw [ht4, ht5, map_sub, map_sub, pairDualEval_lie_tensor, pairDualEval_lie_tensor]; abel

end TheoremA

end LieAlgebra

namespace LieBialgebra

open PaperLib.LieAlgebra

/-- Over any commutative ring `R`, every alternating `LieBialgebra R L` induces a matched pair
`IsMatchedPair (coadjointHom R L) (dualCoadjointHom R L)` between `L` and `Module.Dual R L`. -/
theorem isMatchedPair_coadjoint (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieCoalgebra R L] [_root_.LieBialgebra R L] [LieCoalgebra.IsAlternating R L] :
    IsMatchedPair (coadjointHom R L) (dualCoadjointHom R L) := by
  refine ⟨fun α x y ↦ ?_, fun x α β ↦ LinearMap.ext fun y ↦ ?_⟩
  · have hlie (z : L) (t : L ⊗[R] L) :
        TensorProduct.rid R L (TensorProduct.map LinearMap.id α ⁅z, t⁆) =
          ⁅z, TensorProduct.rid R L (TensorProduct.map LinearMap.id α t)⁆ -
            TensorProduct.rid R L (TensorProduct.map LinearMap.id (coadjointHom R L z α) t) := by
      induction t using TensorProduct.inductionOn <;>
        [simp [TensorProduct.LieModule.lie_tmul_right, lie_smul, sub_neg_eq_add];
          (simp only [lie_add, map_add, *]; abel)]
    have hc := congrArg (fun t ↦ TensorProduct.rid R L (TensorProduct.map LinearMap.id α t))
      (_root_.LieBialgebra.cobracket_lie (R := R) x y)
    rw [map_sub, map_sub, hlie x, hlie y] at hc
    simp only [← dualCoadjointMap_def, ← dualCoadjointHom_def] at hc
    rw [← lie_skew (dualCoadjointHom R L α x) y]; exact eq_of_sub_eq_zero (by rw [hc]; abel)
  · have hd := coadjoint_matchedPair_defect_right x y α β
    rw [cobracket_lie_apply R L, sub_self, map_zero, neg_zero] at hd; exact sub_eq_zero.mp hd

end LieBialgebra

namespace LieAlgebra

/-- **Theorem A (Dimension-Free Lie Bialgebra–Matched Pair Equivalence)**: over any field `K`
(with no finite-dimensionality assumption), an alternating Lie coalgebra structure on a Lie algebra
`L` satisfies the `1`-cocycle Lie bialgebra law if and only if `(coadjointHom K L,
dualCoadjointHom K L)` is a matched pair of Lie algebras. -/
theorem lieBialgebra_iff_isMatchedPair_coadjoint {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [LieCoalgebra K L] [LieCoalgebra.IsAlternating K L] :
    (∀ x y : L, LieCoalgebra.cobracket (R := K) ⁅x, y⁆ =
        ⁅x, LieCoalgebra.cobracket (R := K) y⁆ - ⁅y, LieCoalgebra.cobracket (R := K) x⁆) ↔
      IsMatchedPair (coadjointHom K L) (dualCoadjointHom K L) := by
  refine ⟨fun hcocycle ↦ ?_, fun hMP x y ↦ ?_⟩
  · let _ : _root_.LieBialgebra K L := { cobracket_lie := hcocycle }
    exact LieBialgebra.isMatchedPair_coadjoint K L
  · refine eq_of_sub_eq_zero (eq_zero_of_forall_pairDualEval fun α β ↦ ?_)
    have hd := coadjoint_matchedPair_defect_right x y α β
    rw [sub_eq_zero.mpr (hMP.2 x α β), LinearMap.zero_apply, eq_comm, neg_eq_zero] at hd; exact hd

end LieAlgebra

namespace LieBialgebra

open PaperLib.LieAlgebra

/-- Construct a `LieBialgebra K L` over a field `K` from the matched-pair condition
`IsMatchedPair (coadjointHom K L) (dualCoadjointHom K L)`. -/
theorem ofIsMatchedPairCoadjoint {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieCoalgebra K L] [LieCoalgebra.IsAlternating K L]
    (h : IsMatchedPair (coadjointHom K L) (dualCoadjointHom K L)) : _root_.LieBialgebra K L where
  cobracket_lie := lieBialgebra_iff_isMatchedPair_coadjoint.mpr h

end LieBialgebra

namespace LieAlgebra

/-! ### 4. Paired Hyperbolic Form, `WithLieBracket`, and Manin Triples -/

section PairedManinFormRing

variable {R L H : Type*} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup H] [Module R H]

/-- Hyperbolic symmetric `R`-bilinear form on `L × H` induced by `e : H ≃ₗ[R] Module.Dual R L`,
sending `(x, a)` and `(y, b)` to `e a y + e b x`. -/
def maninFormEquiv (e : H ≃ₗ[R] Module.Dual R L) : LinearMap.BilinForm R (L × H) :=
  LinearMap.mk₂ R (fun u v ↦ e u.2 v.1 + e v.2 u.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

@[simp, grind =] theorem maninFormEquiv_apply (e : H ≃ₗ[R] Module.Dual R L) (u v : L × H) :
    maninFormEquiv e u v = e u.2 v.1 + e v.2 u.1 := by rfl

/-- `maninFormEquiv e` is symmetric over every commutative ring `R`. -/
theorem isSymm_maninFormEquiv (e : H ≃ₗ[R] Module.Dual R L) : (maninFormEquiv e).IsSymm :=
  ⟨fun _ _ ↦ by simp [add_comm]⟩

end PairedManinFormRing

section ManinFormRing

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

variable (R L) in
/-- The canonical hyperbolic symmetric `R`-bilinear form on `L × Module.Dual R L` sending
`(x, α)` and `(y, β)` to `α y + β x`. -/
def maninForm : LinearMap.BilinForm R (L × Module.Dual R L) :=
  maninFormEquiv (LinearEquiv.refl R (Module.Dual R L))

@[simp, grind =] theorem maninForm_apply (u v : L × Module.Dual R L) :
    maninForm R L u v = u.2 v.1 + v.2 u.1 := by rfl

variable (R L) in
/-- `maninForm R L` is symmetric over every commutative ring `R`. -/
theorem isSymm_maninForm : (maninForm R L).IsSymm :=
  isSymm_maninFormEquiv (LinearEquiv.refl R (Module.Dual R L))

/-- `L × {0}` is totally isotropic with respect to `maninForm R L`. -/
theorem maninForm_inl_isotropic (x y : L) : maninForm R L (x, 0) (y, 0) = 0 := by simp

/-- `{0} × Module.Dual R L` is totally isotropic with respect to `maninForm R L`. -/
theorem maninForm_inr_isotropic (α β : Module.Dual R L) : maninForm R L (0, α) (0, β) = 0 := by
  simp

end ManinFormRing

section ManinFormField

variable {K L H : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup H] [Module K H]

/-- Over any field `K`, `maninFormEquiv e` is left-separating. -/
theorem separatingLeft_maninFormEquiv (e : H ≃ₗ[K] Module.Dual K L) :
    (maninFormEquiv e).SeparatingLeft := by
  rintro ⟨x, a⟩ h
  have hx : x = 0 := eq_zero_of_forall_dual_eq_zero fun β ↦ by simpa using h (0, e.symm β)
  have ha : a = 0 := e.map_eq_zero_iff.mp <| LinearMap.ext fun y ↦ by simpa using h (y, 0)
  exact Prod.ext hx ha

/-- Over any field `K`, `maninFormEquiv e` is nondegenerate. -/
theorem nondegenerate_maninFormEquiv (e : H ≃ₗ[K] Module.Dual K L) :
    (maninFormEquiv e).Nondegenerate :=
  ⟨separatingLeft_maninFormEquiv e, fun v h ↦
    separatingLeft_maninFormEquiv e v fun u ↦ (isSymm_maninFormEquiv e).eq v u ▸ h u⟩

end ManinFormField

/-- Over any field `K`, `maninForm K L` is left-separating. -/
theorem separatingLeft_maninForm (K L : Type*) [Field K] [AddCommGroup L] [Module K L] :
    (maninForm K L).SeparatingLeft :=
  separatingLeft_maninFormEquiv (LinearEquiv.refl K (Module.Dual K L))

/-- Over any field `K`, `maninForm K L` is nondegenerate. -/
theorem nondegenerate_maninForm (K L : Type*) [Field K] [AddCommGroup L] [Module K L] :
    (maninForm K L).Nondegenerate :=
  nondegenerate_maninFormEquiv (LinearEquiv.refl K (Module.Dual K L))

section CoadjointEquiv

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup H] [Module R H]

/-- Coadjoint representation of `L` transported to `H` along `e : H ≃ₗ[R] Module.Dual R L`. -/
def coadjointEquivHom (e : H ≃ₗ[R] Module.Dual R L) : L →ₗ⁅R⁆ Module.End R H :=
  e.symm.lieConj.toLieHom.comp (coadjointHom R L)

/-- Definitional unfolding of `LieAlgebra.coadjointEquivHom`. -/
theorem coadjointEquivHom_def (e : H ≃ₗ[R] Module.Dual R L) :
    coadjointEquivHom e = e.symm.lieConj.toLieHom.comp (coadjointHom R L) := by rfl

@[simp, grind =] theorem apply_coadjointEquivHom (e : H ≃ₗ[R] Module.Dual R L) (x y : L) (a : H) :
    e (coadjointEquivHom e x a) y = -e a ⁅x, y⁆ := by
  simp [coadjointEquivHom_def, LinearEquiv.conj_apply]

end CoadjointEquiv

@[simp] theorem coadjointEquivHom_refl {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    coadjointEquivHom (LinearEquiv.refl R (Module.Dual R L)) = coadjointHom R L := by ext; rfl

section DualAdjointStarEquiv

variable {K L H : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [LieRing H] [LieAlgebra K H]

/-- For finite-dimensional `L` over `K` and any `K`-Lie algebra `H` with `e : H ≃ₗ[K]
Module.Dual K L`, `dualAdjointStarEquiv e` transports `coadjointHom K H` to `L` along
`(Module.evalEquiv K L).trans e.dualMap`. -/
noncomputable def dualAdjointStarEquiv (e : H ≃ₗ[K] Module.Dual K L) : H →ₗ⁅K⁆ Module.End K L :=
  ((Module.evalEquiv K L).trans e.dualMap).symm.lieConj.toLieHom.comp (coadjointHom K H)

/-- Definitional unfolding of `LieAlgebra.dualAdjointStarEquiv`. -/
theorem dualAdjointStarEquiv_def (e : H ≃ₗ[K] Module.Dual K L) :
    dualAdjointStarEquiv e =
      ((Module.evalEquiv K L).trans e.dualMap).symm.lieConj.toLieHom.comp (coadjointHom K H) := by
  rfl

@[simp, grind =] theorem apply_dualAdjointStarEquiv (e : H ≃ₗ[K] Module.Dual K L) (a b : H)
    (x : L) : e b (dualAdjointStarEquiv e a x) = -e ⁅a, b⁆ x := by
  let E : L ≃ₗ[K] Module.Dual K H := (Module.evalEquiv K L).trans e.dualMap
  exact (congrArg (fun f : Module.Dual K H ↦ f b)
    (E.apply_symm_apply (coadjointHom K H a (E x)))).trans (coadjointHom_apply a b (E x))

/-- Swapped pairing `e b (dualAdjointStarEquiv e a x) = e ⁅b, a⁆ x`. -/
theorem apply_dualAdjointStarEquiv_swap (e : H ≃ₗ[K] Module.Dual K L) (a b : H) (x : L) :
    e b (dualAdjointStarEquiv e a x) = e ⁅b, a⁆ x := by
  rw [apply_dualAdjointStarEquiv, ← lie_skew b a, map_neg, LinearMap.neg_apply]

end DualAdjointStarEquiv

section PairedManinTripleRing

variable {R L H : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing H] [LieAlgebra R H]

/-- General paired *Manin triple bracket* predicate on `L × H` relative to `e : H ≃ₗ[R]
Module.Dual R L`. -/
def IsManinTripleBracketEquiv (e : H ≃ₗ[R] Module.Dual R L)
    (Bkt : (L × H) →ₗ[R] (L × H) →ₗ[R] (L × H)) : Prop :=
  (∀ u : L × H, Bkt u u = 0) ∧
  (∀ u v w : L × H, Bkt u (Bkt v w) = Bkt (Bkt u v) w + Bkt v (Bkt u w)) ∧
  (∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0)) ∧
  (∀ a b : H, Bkt (0, a) (0, b) = (0, ⁅a, b⁆)) ∧
  (∀ u v w : L × H, maninFormEquiv e (Bkt u v) w = maninFormEquiv e u (Bkt v w))

/-- Definitional unfolding of `LieAlgebra.IsManinTripleBracketEquiv`. -/
theorem isManinTripleBracketEquiv_def (e : H ≃ₗ[R] Module.Dual R L)
    (Bkt : (L × H) →ₗ[R] (L × H) →ₗ[R] (L × H)) :
    IsManinTripleBracketEquiv e Bkt =
      ((∀ u : L × H, Bkt u u = 0) ∧
       (∀ u v w : L × H, Bkt u (Bkt v w) = Bkt (Bkt u v) w + Bkt v (Bkt u w)) ∧
       (∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0)) ∧
       (∀ a b : H, Bkt (0, a) (0, b) = (0, ⁅a, b⁆)) ∧
       (∀ u v w : L × H, maninFormEquiv e (Bkt u v) w = maninFormEquiv e u (Bkt v w))) := by rfl

@[grind =] theorem isManinTripleBracketEquiv_iff {e : H ≃ₗ[R] Module.Dual R L}
    {Bkt : (L × H) →ₗ[R] (L × H) →ₗ[R] (L × H)} :
    IsManinTripleBracketEquiv e Bkt ↔
      (∀ u : L × H, Bkt u u = 0) ∧
      (∀ u v w : L × H, Bkt u (Bkt v w) = Bkt (Bkt u v) w + Bkt v (Bkt u w)) ∧
      (∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0)) ∧
      (∀ a b : H, Bkt (0, a) (0, b) = (0, ⁅a, b⁆)) ∧
      (∀ u v w : L × H, maninFormEquiv e (Bkt u v) w = maninFormEquiv e u (Bkt v w)) := by rfl

end PairedManinTripleRing

section PairedManinTripleField

variable {K L H : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieRing H] [LieAlgebra K H]

/-- `maninFormEquiv e` is unconditionally invariant under `bicrossedBracket` for
`(coadjointEquivHom e, dualAdjointStarEquiv e)`. -/
theorem maninFormEquiv_bicrossedBracket (e : H ≃ₗ[K] Module.Dual K L) (u v w : L × H) :
    maninFormEquiv e
        (bicrossedBracket (coadjointEquivHom e).toLinearMap
          (dualAdjointStarEquiv e).toLinearMap u v) w =
      maninFormEquiv e u
        (bicrossedBracket (coadjointEquivHom e).toLinearMap
          (dualAdjointStarEquiv e).toLinearMap v w) := by
  rcases u with ⟨x, a⟩; rcases v with ⟨y, b⟩; rcases w with ⟨z, c⟩
  simp only [maninFormEquiv_apply, bicrossedBracket_apply, LieHom.coe_toLinearMap, map_sub,
    map_add, LinearMap.sub_apply, LinearMap.add_apply, apply_coadjointEquivHom,
    apply_dualAdjointStarEquiv]
  rw [← lie_skew a b, ← lie_skew a c, ← lie_skew x y, ← lie_skew x z]
  simp only [map_neg, LinearMap.neg_apply]; abel

/-- **Paired Manin-Triple Bracket Uniqueness**: any alternating bilinear bracket `Bkt` on `L × H`
extending the Lie brackets on `L` and `H` and leaving `maninFormEquiv e` invariant equals
`bicrossedBracket (coadjointEquivHom e).toLinearMap (dualAdjointStarEquiv e).toLinearMap`. -/
theorem eq_bicrossedBracket_dualAdjointStarEquiv (e : H ≃ₗ[K] Module.Dual K L)
    {Bkt : (L × H) →ₗ[K] (L × H) →ₗ[K] (L × H)} (halt : ∀ u : L × H, Bkt u u = 0)
    (hL : ∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0))
    (hH : ∀ a b : H, Bkt (0, a) (0, b) = (0, ⁅a, b⁆))
    (hinv : ∀ u v w : L × H, maninFormEquiv e (Bkt u v) w = maninFormEquiv e u (Bkt v w)) :
    Bkt = bicrossedBracket (coadjointEquivHom e).toLinearMap
      (dualAdjointStarEquiv e).toLinearMap := by
  have hskew (u v : L × H) : Bkt v u = -Bkt u v := eq_neg_of_add_eq_zero_right <| by
    simpa [halt u, halt v] using halt (u + v)
  have hmixed (x : L) (b : H) :
      Bkt (x, 0) (0, b) = (-dualAdjointStarEquiv e b x, coadjointEquivHom e x b) := by
    ext
    · refine eq_of_sub_eq_zero (eq_zero_of_forall_dual_eq_zero (K := K) fun γ ↦ ?_)
      obtain ⟨c, rfl⟩ := e.surjective γ
      have h1 : e c (Bkt (x, 0) (0, b)).1 = maninFormEquiv e (Bkt (x, 0) (0, b)) (0, c) := by simp
      rw [map_sub, h1, hinv, hH]; simp
    · apply e.injective; ext z
      have h2 : e (Bkt (x, 0) (0, b)).2 z = maninFormEquiv e (Bkt (x, 0) (0, b)) (z, 0) := by simp
      rw [h2, hskew (0, b) (x, 0), map_neg, LinearMap.neg_apply, hinv, hL]; simp
  apply LinearMap.ext_iff₂.mpr; rintro ⟨x, a⟩ ⟨y, b⟩
  have hmixed' : Bkt (0, a) (y, 0) = (dualAdjointStarEquiv e a y, -coadjointEquivHom e y a) := by
    rw [hskew (y, 0) (0, a), hmixed y a]; ext <;> simp
  rw [show (x, a) = (x, 0) + (0, a) by ext <;> simp, show (y, b) = (y, 0) + (0, b) by ext <;> simp]
  simp only [map_add, LinearMap.add_apply, hL x y, hmixed x b, hmixed', hH a b]; ext <;> simp

/-- Uniqueness projection for `IsManinTripleBracketEquiv`. -/
theorem IsManinTripleBracketEquiv.eq_bicrossedBracket {e : H ≃ₗ[K] Module.Dual K L}
    {Bkt : (L × H) →ₗ[K] (L × H) →ₗ[K] (L × H)} (h : IsManinTripleBracketEquiv e Bkt) :
    Bkt = bicrossedBracket (coadjointEquivHom e).toLinearMap
      (dualAdjointStarEquiv e).toLinearMap :=
  eq_bicrossedBracket_dualAdjointStarEquiv e h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- `bicrossedBracket` for `(coadjointEquivHom e, dualAdjointStarEquiv e)` satisfies
`IsManinTripleBracketEquiv e` if and only if `(coadjointEquivHom e, dualAdjointStarEquiv e)` is a
matched pair. -/
theorem isManinTripleBracketEquiv_bicrossedBracket_iff_isMatchedPair
    (e : H ≃ₗ[K] Module.Dual K L) :
    IsManinTripleBracketEquiv e
        (bicrossedBracket (coadjointEquivHom e).toLinearMap (dualAdjointStarEquiv e).toLinearMap) ↔
      IsMatchedPair (coadjointEquivHom e) (dualAdjointStarEquiv e) := by
  rw [isManinTripleBracketEquiv_iff, ← leibniz_bicrossedBracket_iff_isMatchedPair]
  exact ⟨fun h ↦ h.2.1, fun hleib ↦ ⟨bicrossedBracket_self _ _, hleib,
    fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp, maninFormEquiv_bicrossedBracket e⟩⟩

/-- **Paired Manin Triple–Matched Pair Equivalence**: there exists `Bkt` satisfying
`IsManinTripleBracketEquiv e Bkt` if and only if `(coadjointEquivHom e, dualAdjointStarEquiv e)`
is a matched pair of Lie algebras. -/
theorem exists_isManinTripleBracketEquiv_iff_isMatchedPair (e : H ≃ₗ[K] Module.Dual K L) :
    (∃ Bkt : (L × H) →ₗ[K] (L × H) →ₗ[K] (L × H), IsManinTripleBracketEquiv e Bkt) ↔
      IsMatchedPair (coadjointEquivHom e) (dualAdjointStarEquiv e) :=
  ⟨fun ⟨_, hBkt⟩ ↦ (isManinTripleBracketEquiv_bicrossedBracket_iff_isMatchedPair e).mp <|
      hBkt.eq_bicrossedBracket ▸ hBkt,
    fun hMP ↦ ⟨_, (isManinTripleBracketEquiv_bicrossedBracket_iff_isMatchedPair e).mpr hMP⟩⟩

/-- Unique-existence form of `exists_isManinTripleBracketEquiv_iff_isMatchedPair`. -/
theorem existsUnique_isManinTripleBracketEquiv_iff_isMatchedPair (e : H ≃ₗ[K] Module.Dual K L) :
    (∃! Bkt : (L × H) →ₗ[K] (L × H) →ₗ[K] (L × H), IsManinTripleBracketEquiv e Bkt) ↔
      IsMatchedPair (coadjointEquivHom e) (dualAdjointStarEquiv e) :=
  ⟨fun ⟨Bkt, hBkt, _⟩ ↦ (exists_isManinTripleBracketEquiv_iff_isMatchedPair e).mp ⟨Bkt, hBkt⟩,
    fun hMP ↦ ⟨_, (isManinTripleBracketEquiv_bicrossedBracket_iff_isMatchedPair e).mpr hMP,
      fun _ hB ↦ hB.eq_bicrossedBracket⟩⟩

end PairedManinTripleField

/-! ### 4b. Lightweight `WithLieBracket` Carrier for Arbitrary Bilinear Lie Brackets -/

/-- Type copy of an `R`-module `M` carrying the Lie algebra bracket determined by an arbitrary
bilinear map `bkt : M →ₗ[R] M →ₗ[R] M` (avoiding `AddCommGroup`/`Module` diamonds on `Module.Dual`
when deforming Lie brackets). -/
@[ext]
structure WithLieBracket {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (_bkt : M →ₗ[R] M →ₗ[R] M) where
  /-- Underlying vector in `M`. -/
  val : M

namespace WithLieBracket

section ModuleAndLie

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (bkt : M →ₗ[R] M →ₗ[R] M)

/-- Zero element `⟨0⟩` of `WithLieBracket bkt`. -/
instance : Zero (WithLieBracket bkt) := ⟨⟨0⟩⟩
/-- Default `0` inhabitant of `WithLieBracket bkt`. -/
instance : Inhabited (WithLieBracket bkt) := ⟨0⟩
/-- Addition on `WithLieBracket bkt` inherited from `M`. -/
instance : Add (WithLieBracket bkt) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `WithLieBracket bkt` inherited from `M`. -/
instance : Neg (WithLieBracket bkt) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `WithLieBracket bkt` inherited from `M`. -/
instance : Sub (WithLieBracket bkt) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- `ℕ`-action on `WithLieBracket bkt` inherited from `M`. -/
instance : SMul ℕ (WithLieBracket bkt) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
/-- `ℤ`-action on `WithLieBracket bkt` inherited from `M`. -/
instance : SMul ℤ (WithLieBracket bkt) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
/-- `R`-scalar multiplication on `WithLieBracket bkt` inherited from `M`. -/
instance : SMul R (WithLieBracket bkt) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : WithLieBracket bkt).val = 0 := by rfl
@[simp, grind =] theorem val_add (x y : WithLieBracket bkt) : (x + y).val = x.val + y.val := by rfl
@[simp, grind =] theorem val_neg (x : WithLieBracket bkt) : (-x).val = -x.val := by rfl
@[simp, grind =] theorem val_sub (x y : WithLieBracket bkt) : (x - y).val = x.val - y.val := by rfl
@[simp, grind =] theorem val_smul (r : R) (x : WithLieBracket bkt) : (r • x).val = r • x.val := rfl

/-- `AddCommGroup` structure on `WithLieBracket bkt` inherited from `M`. -/
instance : AddCommGroup (WithLieBracket bkt) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ WithLieBracket.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module R` structure on `WithLieBracket bkt` inherited from `M`. -/
instance : Module R (WithLieBracket bkt) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ WithLieBracket.ext)
    fun _ _ ↦ rfl

/-- Canonical `R`-linear equivalence `WithLieBracket bkt ≃ₗ[R] M`. -/
def equiv : WithLieBracket bkt ≃ₗ[R] M :=
  { toFun := val, invFun := fun m ↦ ⟨m⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem equiv_apply (x : WithLieBracket bkt) : equiv bkt x = x.val := by rfl
@[simp, grind =] theorem equiv_symm_apply (m : M) : (equiv bkt).symm m = ⟨m⟩ := by rfl

/-- `WithLieBracket bkt` is finite over `R` when `M` is. -/
instance [Module.Finite R M] : Module.Finite R (WithLieBracket bkt) :=
  Module.Finite.equiv (equiv bkt).symm
/-- `WithLieBracket bkt` is free over `R` when `M` is. -/
instance [Module.Free R M] : Module.Free R (WithLieBracket bkt) :=
  Module.Free.of_equiv (equiv bkt).symm

/-- `Bracket` on `WithLieBracket bkt` evaluating `bkt`. -/
instance : Bracket (WithLieBracket bkt) (WithLieBracket bkt) := ⟨fun x y ↦ ⟨bkt x.val y.val⟩⟩
@[simp, grind =] theorem val_lie (x y : WithLieBracket bkt) : ⁅x, y⁆.val = bkt x.val y.val := rfl

/-- `LieRing` structure on `WithLieBracket bkt` from `hbkt : LinearMap.IsLieBracket bkt`. -/
@[expose, instance_reducible]
def lieRing (hbkt : LinearMap.IsLieBracket bkt) : LieRing (WithLieBracket bkt) where
  add_lie _ _ _ := WithLieBracket.ext (by simp)
  lie_add _ _ _ := WithLieBracket.ext (by simp)
  lie_self x := WithLieBracket.ext (hbkt.1 x.val)
  leibniz_lie x y z := WithLieBracket.ext <| by
    have hj := (LinearMap.isLieBracket_iff.mp hbkt).2 x.val y.val z.val
    rw [hbkt.skew x.val z.val, map_neg, hbkt.skew (bkt x.val y.val) z.val] at hj
    exact eq_of_sub_eq_zero (by convert hj using 1; simp only [val_add, val_lie]; abel)

/-- `LieAlgebra R` structure on `WithLieBracket bkt` from `hbkt : LinearMap.IsLieBracket bkt`. -/
@[expose, instance_reducible]
def lieAlgebra (hbkt : LinearMap.IsLieBracket bkt) :
    @LieAlgebra R (WithLieBracket bkt) _ (lieRing bkt hbkt) := by
  let _ : LieRing (WithLieBracket bkt) := lieRing bkt hbkt
  exact { lie_smul := fun r x y ↦ WithLieBracket.ext (map_smul (bkt x.val) r y.val) }

/-- Automatic `LieRing` instance on `WithLieBracket bkt` under `[Fact (IsLieBracket bkt)]`. -/
instance [h : Fact (LinearMap.IsLieBracket bkt)] : LieRing (WithLieBracket bkt) := lieRing bkt h.out
/-- Automatic `LieAlgebra R` instance on `WithLieBracket bkt` under `[Fact (IsLieBracket bkt)]`. -/
instance [h : Fact (LinearMap.IsLieBracket bkt)] : LieAlgebra R (WithLieBracket bkt) :=
  lieAlgebra bkt h.out

end ModuleAndLie

end WithLieBracket

/-- Diamond-free Manin-triple equivalence on `L × WithLieBracket bkt` for any bilinear Lie bracket
`bkt` on `Module.Dual K L`. -/
theorem exists_isManinTripleBracket_withLieBracket_iff_isMatchedPair {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (bkt : Module.Dual K L →ₗ[K] Module.Dual K L →ₗ[K] Module.Dual K L)
    [Fact (LinearMap.IsLieBracket bkt)] :
    (∃ Bkt : (L × WithLieBracket bkt) →ₗ[K] (L × WithLieBracket bkt) →ₗ[K]
          (L × WithLieBracket bkt),
        IsManinTripleBracketEquiv (WithLieBracket.equiv bkt) Bkt) ↔
      IsMatchedPair (coadjointEquivHom (WithLieBracket.equiv bkt))
        (dualAdjointStarEquiv (WithLieBracket.equiv bkt)) :=
  exists_isManinTripleBracketEquiv_iff_isMatchedPair (WithLieBracket.equiv bkt)

/-! ### 4c. Specialization to `Module.Dual K L` and Theorem C (`List.TFAE`) -/

section DualAdjointStar

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [LieCoalgebra K L] [LieCoalgebra.IsAlternating K L]

variable (K L) in
/-- For a finite-dimensional alternating Lie coalgebra `L` over a field `K`, `dualAdjointStar K L`
is the bidual-conjugated coadjoint action of `(Module.Dual K L, dualBracket)` on `L`. -/
noncomputable def dualAdjointStar : Module.Dual K L →ₗ⁅K⁆ Module.End K L :=
  dualAdjointStarEquiv (LinearEquiv.refl K (Module.Dual K L))

variable (K L) in
/-- Definitional unfolding of `LieAlgebra.dualAdjointStar`. -/
theorem dualAdjointStar_def :
    dualAdjointStar K L = dualAdjointStarEquiv (LinearEquiv.refl K (Module.Dual K L)) := by rfl

@[simp, grind =] theorem apply_dualAdjointStar (α β : Module.Dual K L) (x : L) :
    β (dualAdjointStar K L α x) = -⁅α, β⁆ x :=
  apply_dualAdjointStarEquiv (LinearEquiv.refl K (Module.Dual K L)) α β x

variable (K L) in
/-- `dualAdjointStar K L` agrees identically with `dualCoadjointHom K L`. -/
theorem dualAdjointStar_eq_dualCoadjointHom : dualAdjointStar K L = dualCoadjointHom K L := by
  ext α x; refine eq_of_sub_eq_zero (eq_zero_of_forall_dual_eq_zero (K := K) fun β ↦ ?_)
  rw [map_sub, apply_dualAdjointStar, apply_dualCoadjointHom, sub_self]

/-- Under `Module.evalEquiv K L`, `dualCoadjointHom K L α` corresponds to the contragredient
`-Module.Dual.transpose (LieAlgebra.ad K (Module.Dual K L) α)` on `L^{**}`. -/
theorem evalEquiv_dualCoadjointHom (α : Module.Dual K L) (x : L) :
    Module.evalEquiv K L (dualCoadjointHom K L α x) =
      -Module.Dual.transpose (_root_.LieAlgebra.ad K (Module.Dual K L) α)
        (Module.evalEquiv K L x) := by ext β; exact apply_dualCoadjointHom α β x

end DualAdjointStar

section CoalgebraManinTripleRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieCoalgebra R L] [LieCoalgebra.IsAlternating R L]

/-- A bilinear map `Bkt` on `L × Module.Dual R L` is a *Manin triple bracket* for `L` and
`(Module.Dual R L, dualBracket)` if `Bkt` is alternating, satisfies Leibniz/Jacobi, restricts to
the Lie brackets of `L` and `Module.Dual R L`, and leaves `maninForm R L` invariant. -/
def IsManinTripleBracket
    (Bkt : (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L)) :
    Prop := IsManinTripleBracketEquiv (LinearEquiv.refl R (Module.Dual R L)) Bkt

/-- Definitional unfolding of `LieAlgebra.IsManinTripleBracket`. -/
theorem isManinTripleBracket_def
    (Bkt : (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L)) :
    IsManinTripleBracket Bkt =
      ((∀ u : L × Module.Dual R L, Bkt u u = 0) ∧
       (∀ u v w : L × Module.Dual R L, Bkt u (Bkt v w) = Bkt (Bkt u v) w + Bkt v (Bkt u w)) ∧
       (∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0)) ∧
       (∀ α β : Module.Dual R L, Bkt (0, α) (0, β) = (0, ⁅α, β⁆)) ∧
       (∀ u v w : L × Module.Dual R L,
        maninForm R L (Bkt u v) w = maninForm R L u (Bkt v w))) := by rfl

@[grind =] theorem isManinTripleBracket_iff
    {Bkt : (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L) →ₗ[R] (L × Module.Dual R L)} :
    IsManinTripleBracket Bkt ↔
      (∀ u : L × Module.Dual R L, Bkt u u = 0) ∧
      (∀ u v w : L × Module.Dual R L, Bkt u (Bkt v w) = Bkt (Bkt u v) w + Bkt v (Bkt u w)) ∧
      (∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0)) ∧
      (∀ α β : Module.Dual R L, Bkt (0, α) (0, β) = (0, ⁅α, β⁆)) ∧
      (∀ u v w : L × Module.Dual R L,
        maninForm R L (Bkt u v) w = maninForm R L u (Bkt v w)) := by rfl

end CoalgebraManinTripleRing

section CoalgebraManinTripleField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieCoalgebra K L] [LieCoalgebra.IsAlternating K L]

/-- Uniqueness of a Manin triple bracket on `L × Module.Dual K L`. -/
theorem eq_bicrossedBracket_dualAdjointStar
    {Bkt : (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L)}
    (halt : ∀ u : L × Module.Dual K L, Bkt u u = 0)
    (hL : ∀ x y : L, Bkt (x, 0) (y, 0) = (⁅x, y⁆, 0))
    (hDual : ∀ α β : Module.Dual K L, Bkt (0, α) (0, β) = (0, ⁅α, β⁆))
    (hinv : ∀ u v w : L × Module.Dual K L, maninForm K L (Bkt u v) w = maninForm K L u (Bkt v w)) :
    Bkt = bicrossedBracket (coadjointHom K L).toLinearMap (dualAdjointStar K L).toLinearMap := by
  simpa [coadjointEquivHom_refl, dualAdjointStar_def] using
    eq_bicrossedBracket_dualAdjointStarEquiv (LinearEquiv.refl K (Module.Dual K L))
      halt hL hDual hinv

/-- **Theorem B (`Module.Dual` Specialization)**: on `L × Module.Dual K L`, there exists a Manin
triple bracket if and only if `(coadjointHom K L, dualAdjointStar K L)` is a matched pair. -/
theorem exists_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar :
    (∃ Bkt : (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L),
        IsManinTripleBracket Bkt) ↔
      IsMatchedPair (coadjointHom K L) (dualAdjointStar K L) := by
  simpa [IsManinTripleBracket, coadjointEquivHom_refl, dualAdjointStar_def] using
    exists_isManinTripleBracketEquiv_iff_isMatchedPair (LinearEquiv.refl K (Module.Dual K L))

/-- Unique-existence form of `exists_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar`. -/
theorem existsUnique_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar :
    (∃! Bkt : (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L),
        IsManinTripleBracket Bkt) ↔
      IsMatchedPair (coadjointHom K L) (dualAdjointStar K L) := by
  simpa [IsManinTripleBracket, coadjointEquivHom_refl, dualAdjointStar_def] using
    existsUnique_isManinTripleBracketEquiv_iff_isMatchedPair (LinearEquiv.refl K (Module.Dual K L))

/-- **Theorem C (Drinfeld–Majid Three-Way Equivalence)**: for a finite-dimensional Lie algebra `L`
over a field `K` equipped with an alternating `LieCoalgebra K L` structure, the Lie bialgebra
`1`-cocycle law, the coadjoint matched-pair condition, and the existence of a Manin triple bracket
on `L × Module.Dual K L` are all equivalent. -/
theorem tfae_lieBialgebra_matchedPair_maninTriple :
    [∀ x y : L, LieCoalgebra.cobracket (R := K) ⁅x, y⁆ =
          ⁅x, LieCoalgebra.cobracket (R := K) y⁆ - ⁅y, LieCoalgebra.cobracket (R := K) x⁆,
      IsMatchedPair (coadjointHom K L) (dualCoadjointHom K L),
      ∃ Bkt : (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L) →ₗ[K] (L × Module.Dual K L),
        IsManinTripleBracket Bkt].TFAE := by
  tfae_have 1 ↔ 2 := lieBialgebra_iff_isMatchedPair_coadjoint
  tfae_have 3 ↔ 2 := by
    rw [exists_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar,
      dualAdjointStar_eq_dualCoadjointHom]
  tfae_finish

end CoalgebraManinTripleField

/-! ### 5. Non-Vacuity and Sharpness Benchmark Witnesses -/

section Witnesses

open TauCeti.LieAlgebra

attribute [local instance 2000] AffineLine.instAddCommGroup AffineLine.instModule
  LieBialgebra.affineLineLieBialgebra

/-- Underlying `LieCoalgebraStruct` of `LieBialgebra.affineLineLieCoalgebra R`. -/
@[expose, instance_reducible]
def affineLineWitnessLieCoalgebraStruct (R : Type*) [CommRing R] :
    LieCoalgebraStruct R (AffineLine R) :=
  (LieBialgebra.affineLineLieCoalgebra R).toLieCoalgebraStruct

/-- Underlying `LieCoalgebra` of `LieBialgebra.affineLineLieCoalgebra R`. -/
@[expose, instance_reducible]
def affineLineWitnessLieCoalgebra (R : Type*) [CommRing R] : LieCoalgebra R (AffineLine R) :=
  LieBialgebra.affineLineLieCoalgebra R

attribute [local instance 2000] affineLineWitnessLieCoalgebraStruct affineLineWitnessLieCoalgebra

/-- Over any `2`-torsion-free commutative ring `R`, `LieBialgebra.affineLineLieCoalgebra R`
satisfies `LieCoalgebra.IsAlternating`. -/
theorem affineLineLieBialgebra_isAlternating (R : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] :
    LieCoalgebra.IsAlternating R (AffineLine R) :=
  LieCoalgebra.isAlternating_of_noZeroSMulDivisors

attribute [local instance 2000] affineLineLieBialgebra_isAlternating

/-- Positive non-abelian witness over any characteristic-zero field `K` (such as `ℚ`):
`AffineLine K` and its dual `Module.Dual K (AffineLine K)` are both non-abelian `2`-dimensional Lie
algebras forming a matched pair under `(coadjointHom K (AffineLine K),
dualCoadjointHom K (AffineLine K))`. -/
theorem isMatchedPair_affineLine_coadjoint (K : Type*) [Field K] [CharZero K] :
    (∃ x y : AffineLine K, ⁅x, y⁆ ≠ 0) ∧
    (∃ α β : Module.Dual K (AffineLine K), ⁅α, β⁆ ≠ 0) ∧
    IsMatchedPair (coadjointHom K (AffineLine K)) (dualCoadjointHom K (AffineLine K)) := by
  obtain ⟨x, y, hxy, hcx⟩ := LieBialgebra.exists_nontrivial_quasitriangular_affineLine K
  refine ⟨⟨x, y, hxy⟩, ?_, LieBialgebra.isMatchedPair_coadjoint K (AffineLine K)⟩
  by_contra! hall; refine hcx (eq_zero_of_forall_pairDualEval fun α β ↦ ?_)
  rw [← dualBracket_eq_pairDualEval_cobracket, ← Module.Dual.lie_def, hall α β]; rfl

/-- Positive Manin-triple witness on `AffineLine K` over any characteristic-zero field `K` (such
as `ℚ`), realizing the unique `4`-dimensional Drinfeld-double Manin triple bracket on
`AffineLine K × Module.Dual K (AffineLine K)`. -/
theorem existsUnique_isManinTripleBracket_affineLine (K : Type*) [Field K] [CharZero K] :
    ∃! Bkt : (AffineLine K × Module.Dual K (AffineLine K)) →ₗ[K]
        (AffineLine K × Module.Dual K (AffineLine K)) →ₗ[K]
          (AffineLine K × Module.Dual K (AffineLine K)),
      IsManinTripleBracket Bkt := by
  rw [existsUnique_isManinTripleBracket_iff_isMatchedPair_dualAdjointStar,
    dualAdjointStar_eq_dualCoadjointHom]
  exact LieBialgebra.isMatchedPair_coadjoint K (AffineLine K)

/-- Sharpness witness over any nontrivial commutative ring `R`: two copies of the adjoint
representation `_root_.LieAlgebra.ad R (AffineLine R)` are genuine nonzero Lie algebra homomorphisms
yet fail `IsMatchedPair`. -/
theorem not_isMatchedPair_ad_affineLine (R : Type*) [CommRing R] [Nontrivial R] :
    _root_.LieAlgebra.ad R (AffineLine R) ≠ 0 ∧
      ¬ IsMatchedPair (_root_.LieAlgebra.ad R (AffineLine R))
          (_root_.LieAlgebra.ad R (AffineLine R)) := by
  refine ⟨fun h0 ↦ AffineLine.ad_translation_ne_zero R (by rw [h0]; rfl), fun hMP ↦ ?_⟩
  let e₁ : AffineLine R := AffineLine.dilation R; let e₂ : AffineLine R := AffineLine.translation R
  have h1 := hMP.1 e₁ e₁ e₂; have h12 : ⁅e₁, e₂⁆ = e₂ := AffineLine.lie_dilation_translation
  have h21 : ⁅e₂, e₁⁆ = -e₂ := by rw [← lie_skew, h12]
  simp only [_root_.LieAlgebra.ad_apply, h12, h21, lie_self, zero_lie, neg_lie, sub_zero,
    sub_self, neg_neg] at h1
  exact AffineLine.translation_ne_zero R h1.symm

/-- Sharpness witness for `leibniz_bicrossedBracket_iff_isMatchedPair` over any nontrivial
commutative ring `R`: `bicrossedBracket` for `(ad, ad)` on `AffineLine R` fails the Leibniz/Jacobi
identity. -/
theorem not_leibniz_bicrossedBracket_ad_affineLine (R : Type*) [CommRing R] [Nontrivial R] :
    let adMap := (_root_.LieAlgebra.ad R (AffineLine R)).toLinearMap
    ¬ ∀ u v w : AffineLine R × AffineLine R,
      bicrossedBracket adMap adMap u (bicrossedBracket adMap adMap v w) =
        bicrossedBracket adMap adMap (bicrossedBracket adMap adMap u v) w +
          bicrossedBracket adMap adMap v (bicrossedBracket adMap adMap u w) := by
  intro adMap; rw [leibniz_bicrossedBracket_iff_isMatchedPair]
  exact (not_isMatchedPair_ad_affineLine R).2

end Witnesses

end LieAlgebra

end PaperLib

end
