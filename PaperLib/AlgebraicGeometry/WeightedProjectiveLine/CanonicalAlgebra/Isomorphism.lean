module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CanonicalAlgebra.Endomorphism
public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CanonicalAlgebra.Quiver

import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows

/-!
# Geigle–Lenzing Canonical Algebra Isomorphism, Explicit Bases, and Free Rank

For a commutative ring `k`, positive weights `p : Fin (n + 2) → ℕ`, and parameters
`lam : Fin n → k`, we construct the explicit finite free $k$-basis `canonicalEndBasis` of
`WeightedCoordAlg.CanonicalEndAlg p lam` indexed by `CanonicalBasisIdx p`, lift the arrow
assignment `arrowCanonicalEndElem` to the canonical $k$-algebra isomorphism
`canonicalAlgEquiv : RingelCanonicalAlg k p lam ≃ₐ[k] WeightedCoordAlg.CanonicalEndAlg p lam`,
transfer the basis to `RingelCanonicalAlg.basis`, establish the closed-form free rank formula
`canonicalRank p = 4 + ∑ i, (p i - 1) * (p i + 4) / 2` together with the Cartan sum identity
`sum_canonicalCartanMatrix`, and provide concrete `[Nontrivial]`, rank, and non-commutativity
examples over `ℚ`.

## Main declarations

* `AlgebraicGeometry.CanonicalBasisIdx`,
  `AlgebraicGeometry.WeightedCoordAlg.canonicalEndBasis`,
  `AlgebraicGeometry.WeightedCoordAlg.free_canonicalEndAlg`,
  `AlgebraicGeometry.WeightedCoordAlg.finite_canonicalEndAlg`,
  `AlgebraicGeometry.WeightedCoordAlg.nontrivial_canonicalEndAlg`
* `AlgebraicGeometry.arrow_gen_mem_piece`, `AlgebraicGeometry.arrowCanonicalEndElem`,
  `AlgebraicGeometry.pathCanonicalAlgHom`, `AlgebraicGeometry.canonicalAlgHom`,
  `AlgebraicGeometry.RingelCanonicalAlg.basisVec`, `AlgebraicGeometry.RingelCanonicalAlg.basis`,
  `AlgebraicGeometry.canonicalAlgHom_bijective`, `AlgebraicGeometry.canonicalAlgEquiv`
* `AlgebraicGeometry.canonicalRank`, `AlgebraicGeometry.card_canonicalBasisIdx`,
  `AlgebraicGeometry.sum_canonicalCartanMatrix`,
  `AlgebraicGeometry.RingelCanonicalAlg.finrank_eq`,
  `AlgebraicGeometry.RingelCanonicalAlg.nontrivial_of_pos`,
  `AlgebraicGeometry.WeightedCoordAlg.finrank_canonicalEndAlg`
* `AlgebraicGeometry.instNontrivialRingelOneOneRat`,
  `AlgebraicGeometry.instNontrivialRingelTwoTwoThreeRat`,
  `AlgebraicGeometry.finrank_ringelCanonicalAlg_one_one_rat`,
  `AlgebraicGeometry.finrank_ringelCanonicalAlg_two_two_three_rat`,
  `AlgebraicGeometry.exists_mul_ne_mul_ringelCanonicalAlg_one_one_rat`
-/

public section

namespace AlgebraicGeometry

open StringGroup

universe u

/-- Index type $\Sigma_{v, u} \mathrm{Fin}((H_p)_{u, v})$ for the canonical free $k$-bases. -/
abbrev CanonicalBasisIdx {t : ℕ} (p : Fin t → ℕ) : Type :=
  Σ v : CanonicalIndex p, Σ u : CanonicalIndex p, Fin (WeightedCoordAlg.cartanEntryNat p u v)

section CanonicalEndBasis

variable {k : Type u} [CommRing k] {n : ℕ}

namespace WeightedCoordAlg

/-- Explicit finite free $k$-basis of `CanonicalEndAlg p lam` for positive weights `0 < p i`. -/
noncomputable def canonicalEndBasis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Basis (CanonicalBasisIdx p) k (CanonicalEndAlg p lam) :=
  ((Pi.basis fun x : CanonicalIndex p × CanonicalIndex p ↦ pieceSubBasis hp lam x.2 x.1).reindex
    ⟨fun ⟨⟨v, u⟩, r⟩ ↦ ⟨v, u, r⟩, fun ⟨v, u, r⟩ ↦ ⟨⟨v, u⟩, r⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩).map (canonicalEndMatrixEquiv p lam).symm

/-- Evaluation of `canonicalEndBasis hp lam` at `idx` as an elementary matrix endomorphism. -/
@[simp, grind =] theorem canonicalEndBasis_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (idx : CanonicalBasisIdx p) : canonicalEndBasis hp lam idx =
      canonicalEndElem idx.1 idx.2.1 (pieceSubBasis hp lam idx.2.1 idx.1 idx.2.2) := by
  classical
  rcases idx with ⟨v, u, r⟩
  simp only [canonicalEndBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.coe_fn_symm_mk, Pi.basis_apply, canonicalEndMatrixEquiv_symm_apply]
  rw [Fintype.sum_eq_single (v, u)]
  · dsimp; rw [Pi.single_eq_same]
  · intro ⟨v', u'⟩ hne; dsimp; rw [Pi.single_eq_of_ne hne, canonicalEndElem_zero]

/-- `CanonicalEndAlg p lam` is a free $k$-module for positive weights `0 < p i`. -/
theorem free_canonicalEndAlg {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Free k (CanonicalEndAlg p lam) := Module.Free.of_basis (canonicalEndBasis hp lam)

/-- `CanonicalEndAlg p lam` is a finitely generated $k$-module for positive weights `0 < p i`. -/
theorem finite_canonicalEndAlg {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Finite k (CanonicalEndAlg p lam) := Module.Finite.of_basis (canonicalEndBasis hp lam)

/-- Over any `[Nontrivial k]` with `0 < p i`, `CanonicalEndAlg p lam` is nontrivial. -/
theorem nontrivial_canonicalEndAlg {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Nontrivial (CanonicalEndAlg p lam) :=
  ⟨⟨canonicalEndBasis hp lam ⟨.zero, .zero, 0⟩, 0,
    (canonicalEndBasis hp lam).ne_zero ⟨.zero, .zero, 0⟩⟩⟩

end WeightedCoordAlg

end CanonicalEndBasis

section CanonicalIsomorphism

variable (k : Type u) [CommRing k] {n : ℕ}

/-- Each arrow `a : u ⟶ v` in `OctopusQuiver p` has generator degree `v - u`. -/
theorem arrow_gen_mem_piece {p : Fin (n + 2) → ℕ} (lam : Fin n → k) {u v : OctopusQuiver p}
    (a : u ⟶ v) : WeightedCoordAlg.gen p lam a.armIdx ∈
      WeightedCoordAlg.piece p lam (v.toCanonicalIndex.toStringGroup -
        u.toCanonicalIndex.toStringGroup) := by
  have h := OctopusQuiver.vertexToStringGroup_armVertex_succ_sub a.step.isLt
  rw [a.source_eq, a.target_eq, OctopusQuiver.vertexToStringGroup_def,
    OctopusQuiver.vertexToStringGroup_def] at h
  exact h ▸ WeightedCoordAlg.gen_mem_piece p lam a.armIdx

/-- Evaluates `a : u ⟶ v` to $E_{\beta_p(v), \beta_p(u)}(x_{a.\mathrm{armIdx}})$. -/
noncomputable def arrowCanonicalEndElem {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) : WeightedCoordAlg.CanonicalEndAlg p lam :=
  WeightedCoordAlg.canonicalEndElem v.toCanonicalIndex u.toCanonicalIndex
    ⟨WeightedCoordAlg.gen p lam a.armIdx, arrow_gen_mem_piece k lam a⟩

/-- Definitional unfolding of `arrowCanonicalEndElem`. -/
theorem arrowCanonicalEndElem_def {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) : arrowCanonicalEndElem k lam a =
      WeightedCoordAlg.canonicalEndElem v.toCanonicalIndex u.toCanonicalIndex
        ⟨WeightedCoordAlg.gen p lam a.armIdx, arrow_gen_mem_piece k lam a⟩ := by rfl

private lemma idempotent_mul_arrowCanonicalEndElem {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) :
    (WeightedCoordAlg.canonicalEndIdempotent p lam ∘ OctopusQuiver.canonicalIndexEquiv p) v *
      arrowCanonicalEndElem k lam a = arrowCanonicalEndElem k lam a := by
  simp only [Function.comp_apply, OctopusQuiver.canonicalIndexEquiv_apply,
    arrowCanonicalEndElem_def]
  exact WeightedCoordAlg.canonicalEndIdempotent_mul_canonicalEndElem p lam _ _ _

private lemma arrowCanonicalEndElem_mul_idempotent {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) :
    arrowCanonicalEndElem k lam a *
      (WeightedCoordAlg.canonicalEndIdempotent p lam ∘ OctopusQuiver.canonicalIndexEquiv p) u =
        arrowCanonicalEndElem k lam a := by
  simp only [Function.comp_apply, OctopusQuiver.canonicalIndexEquiv_apply,
    arrowCanonicalEndElem_def]
  exact WeightedCoordAlg.canonicalEndElem_mul_canonicalEndIdempotent p lam _ _ _

/-- Universal path-algebra lift $\widetilde{\Psi}_{p, \lambda}$ into `CanonicalEndAlg p lam`. -/
noncomputable def pathCanonicalAlgHom (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TauCeti.pathAlgebra k (OctopusQuiver p) →ₐ[k] WeightedCoordAlg.CanonicalEndAlg p lam :=
  TauCeti.PathAlgebra.liftAlgHomOfArrows k
    (WeightedCoordAlg.canonicalEndIdempotent p lam ∘ OctopusQuiver.canonicalIndexEquiv p)
    ((CompleteOrthogonalIdempotents.equiv (OctopusQuiver.canonicalIndexEquiv p)).mpr
      (WeightedCoordAlg.completeOrthogonalIdempotents_canonicalEndIdempotent p lam))
    (fun a ↦ arrowCanonicalEndElem k lam a)
    (fun a ↦ idempotent_mul_arrowCanonicalEndElem k lam a)
    (fun a ↦ arrowCanonicalEndElem_mul_idempotent k lam a)

/-- `pathCanonicalAlgHom` sends each vertex idempotent to the corresponding diagonal idempotent. -/
@[simp, grind =] theorem pathCanonicalAlgHom_vertexIdempotent (p : Fin (n + 2) → ℕ)
    (lam : Fin n → k) (u : OctopusQuiver p) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.vertexIdempotent k u) =
      WeightedCoordAlg.canonicalEndIdempotent p lam u.toCanonicalIndex := by
  simp [pathCanonicalAlgHom]

/-- `pathCanonicalAlgHom` sends each trivial path to the corresponding diagonal idempotent. -/
@[simp, grind =] theorem pathCanonicalAlgHom_ofPath_nil (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (u : OctopusQuiver p) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofPath ⟨u, u, .nil⟩) =
      WeightedCoordAlg.canonicalEndIdempotent p lam u.toCanonicalIndex := by
  simp [pathCanonicalAlgHom]

/-- `pathCanonicalAlgHom` sends a length-one path `a.toPath` to `arrowCanonicalEndElem k lam a`. -/
@[simp, grind =] theorem pathCanonicalAlgHom_ofPath_toPath (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofPath ⟨u, v, a.toPath⟩) =
      arrowCanonicalEndElem k lam a := by simp [pathCanonicalAlgHom]

/-- `pathCanonicalAlgHom` sends `ofArrow a` to `arrowCanonicalEndElem k lam a`. -/
@[grind =] theorem pathCanonicalAlgHom_ofArrow (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {u v : OctopusQuiver p} (a : u ⟶ v) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofArrow a) =
      arrowCanonicalEndElem k lam a := by
  rw [TauCeti.PathAlgebra.ofArrow_eq_ofPath, pathCanonicalAlgHom_ofPath_toPath]

/-- Multiplicative recursion for `pathCanonicalAlgHom` on `q.cons a`. -/
theorem pathCanonicalAlgHom_ofPath_cons (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    {u v w : OctopusQuiver p} (q : Quiver.Path u v) (a : v ⟶ w) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofPath ⟨u, w, q.cons a⟩) =
      arrowCanonicalEndElem k lam a *
        pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofPath ⟨u, v, q⟩) := by
  simp [pathCanonicalAlgHom]

/-- Evaluates `pathCanonicalAlgHom` on `armSubpath p i a b`. -/
theorem pathCanonicalAlgHom_armSubpath (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (i : Fin (n + 2))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p i) :
    pathCanonicalAlgHom k p lam (TauCeti.PathAlgebra.ofPath
      ⟨OctopusQuiver.armVertex p i a, OctopusQuiver.armVertex p i b,
        OctopusQuiver.armSubpath p i a b hab hb⟩) =
      WeightedCoordAlg.canonicalEndElem
        (OctopusQuiver.armVertex p i b).toCanonicalIndex
        (OctopusQuiver.armVertex p i a).toCanonicalIndex
        ⟨WeightedCoordAlg.gen p lam i ^ (b - a), by
          have hsub : (OctopusQuiver.armVertex p i b).toCanonicalIndex.toStringGroup -
              (OctopusQuiver.armVertex p i a).toCanonicalIndex.toStringGroup =
              (b - a) • StringGroup.gen p i := by
            rw [← OctopusQuiver.vertexToStringGroup_def, ← OctopusQuiver.vertexToStringGroup_def,
              OctopusQuiver.vertexToStringGroup_armVertex hb,
              OctopusQuiver.vertexToStringGroup_armVertex (hab.trans hb)]
            exact (eq_sub_of_add_eq
              (by rw [← add_nsmul (StringGroup.gen p i), Nat.sub_add_cancel hab])).symm
          rw [hsub]; exact WeightedCoordAlg.gen_pow_mem_piece p lam i (b - a)⟩ := by
  induction b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hab
    rw [OctopusQuiver.armSubpath_self, pathCanonicalAlgHom_ofPath_nil,
      WeightedCoordAlg.canonicalEndIdempotent_def]; congr 1; exact Subtype.ext (pow_zero _).symm
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rw [OctopusQuiver.armSubpath_self, pathCanonicalAlgHom_ofPath_nil,
        WeightedCoordAlg.canonicalEndIdempotent_def]; congr 1; exact Subtype.ext (by simp)
    · have hab₁ : a ≤ b := by omega
      rw [OctopusQuiver.armSubpath_succ p i hab₁ hb, pathCanonicalAlgHom_ofPath_cons,
        ih hab₁ (Nat.le_of_succ_le hb), arrowCanonicalEndElem_def,
        WeightedCoordAlg.canonicalEndElem_mul_same]
      congr 1; refine Subtype.ext ?_; simp only [OctopusQuiver.armArrow_armIdx]
      rw [← pow_succ', show b + 1 - a = b - a + 1 by omega]

private lemma cast_canonicalEndElem {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    {v v' u u' : CanonicalIndex p} (hv : v = v') (hu : u = u')
    (s : WeightedCoordAlg.piece p lam (v.toStringGroup - u.toStringGroup))
    (s' : WeightedCoordAlg.piece p lam (v'.toStringGroup - u'.toStringGroup))
    (hs : (s : WeightedCoordAlg p lam) = s') :
    WeightedCoordAlg.canonicalEndElem v u s = WeightedCoordAlg.canonicalEndElem v' u' s' := by
  subst hv hu; congr 1; exact Subtype.ext hs

/-- Evaluates $\widetilde{\Psi}_{p, \lambda}(\gamma_i) = E_{\vec{c}, 0}(x_i^{p_i})$ (`0 < p i`). -/
theorem pathCanonicalAlgHom_ringelArmElem {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    {i : Fin (n + 2)} (hpos : 0 < p i) :
    pathCanonicalAlgHom k p lam (ringelArmElem k p i) =
      WeightedCoordAlg.canonicalEndElem .top .zero
        ⟨WeightedCoordAlg.gen p lam i ^ p i, by
          rw [CanonicalIndex.toStringGroup_top, CanonicalIndex.toStringGroup_zero, sub_zero]
          exact WeightedCoordAlg.gen_pow_weight_mem_piece_canonical p lam i⟩ := by
  rw [ringelArmElem_of_pos k hpos, OctopusQuiver.totalPath_fullArmPath_eq p i hpos,
    pathCanonicalAlgHom_armSubpath]
  exact cast_canonicalEndElem k
    ((congrArg OctopusQuiver.toCanonicalIndex (OctopusQuiver.armVertex_weight i hpos)).trans
      OctopusQuiver.toCanonicalIndex_top)
    (by simp) _ _ (by simp)

/-- For `0 < p i`, `pathCanonicalAlgHom` annihilates every `ringelRelator k p lam j`. -/
theorem pathCanonicalAlgHom_ringelRelator {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (j : Fin n) :
    pathCanonicalAlgHom k p lam (ringelRelator k p lam j) = 0 := by
  rw [ringelRelator_def, map_add, map_sub, map_smul,
    pathCanonicalAlgHom_ringelArmElem k lam (hp j.succ.succ),
    pathCanonicalAlgHom_ringelArmElem k lam (hp 1),
    pathCanonicalAlgHom_ringelArmElem k lam (hp 0),
    ← WeightedCoordAlg.canonicalEndElem_smul, sub_eq_add_neg,
    ← WeightedCoordAlg.canonicalEndElem_neg, ← WeightedCoordAlg.canonicalEndElem_add,
    ← WeightedCoordAlg.canonicalEndElem_add,
    ← WeightedCoordAlg.canonicalEndElem_zero (p := p) (lam := lam) .top .zero]
  congr 1; refine Subtype.ext ?_
  change WeightedCoordAlg.gen p lam j.succ.succ ^ p j.succ.succ +
      -(WeightedCoordAlg.gen p lam 1 ^ p 1) + lam j • WeightedCoordAlg.gen p lam 0 ^ p 0 = 0
  rw [← sub_eq_add_neg]
  have hrel := WeightedCoordAlg.gen_rel_eq_zero p lam j
  rwa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hrel

/-- Descended $k$-algebra homomorphism $\Psi_{\mathbf{p}, \boldsymbol{\lambda}}$ for `0 < p i`. -/
noncomputable def canonicalAlgHom {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    RingelCanonicalAlg k p lam →ₐ[k] WeightedCoordAlg.CanonicalEndAlg p lam :=
  RingelCanonicalAlg.lift k (pathCanonicalAlgHom k p lam)
    (pathCanonicalAlgHom_ringelRelator k hp lam)

/-- Evaluation of `canonicalAlgHom` on a quotient class `RingelCanonicalAlg.mk k p lam x`. -/
@[simp, grind =] theorem canonicalAlgHom_mk {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (x : TauCeti.pathAlgebra k (OctopusQuiver p)) :
    canonicalAlgHom k hp lam (RingelCanonicalAlg.mk k p lam x) = pathCanonicalAlgHom k p lam x :=
  RingelCanonicalAlg.lift_mk k _ _ x

namespace RingelCanonicalAlg

/-- Canonical $k$-basis family of `RingelCanonicalAlg k p lam` on `CanonicalBasisIdx p`. -/
noncomputable def basisVec (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    CanonicalBasisIdx p → RingelCanonicalAlg k p lam
  | ⟨.zero, .zero, _⟩ => mk k p lam (TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.zero)
  | ⟨.top, .top, _⟩ => mk k p lam (TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.top)
  | ⟨.top, .zero, 0⟩ => mk k p lam (ringelArmElem k p 1)
  | ⟨.top, .zero, 1⟩ => mk k p lam (ringelArmElem k p 0)
  | ⟨.arm i s, .zero, _⟩ => mk k p lam (TauCeti.PathAlgebra.ofPath
      ⟨OctopusQuiver.armVertex p i 0, OctopusQuiver.armVertex p i (s.1 + 1),
        OctopusQuiver.armSubpath p i 0 (s.1 + 1) (Nat.zero_le _) (by have := s.isLt; omega)⟩)
  | ⟨.top, .arm i s, _⟩ => mk k p lam (TauCeti.PathAlgebra.ofPath
      ⟨OctopusQuiver.armVertex p i (s.1 + 1), OctopusQuiver.armVertex p i (p i),
        OctopusQuiver.armSubpath p i (s.1 + 1) (p i) (by have := s.isLt; omega) le_rfl⟩)
  | ⟨.arm j s₂, .arm i s₁, r⟩ =>
      if h : i = j ∧ s₁.1 ≤ s₂.1 then mk k p lam (TauCeti.PathAlgebra.ofPath
        ⟨OctopusQuiver.armVertex p i (s₁.1 + 1), OctopusQuiver.armVertex p i (s₂.1 + 1),
          OctopusQuiver.armSubpath p i (s₁.1 + 1) (s₂.1 + 1) (by omega)
            (by have hji := congrArg p h.1.symm; have := s₂.isLt; omega)⟩)
      else absurd
        (Nat.lt_of_lt_of_eq r.isLt (by rw [WeightedCoordAlg.cartanEntryNat_arm_arm]; simp [h]))
        (Nat.not_lt_zero _)
  | ⟨.zero, .arm _ _, r⟩ | ⟨.zero, .top, r⟩ | ⟨.arm _ _, .top, r⟩ => Fin.elim0 r

end RingelCanonicalAlg

/-- `canonicalAlgHom` sends `basisVec` to `WeightedCoordAlg.canonicalEndBasis`. -/
theorem canonicalAlgHom_basisVec {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (idx : CanonicalBasisIdx p) :
    canonicalAlgHom k hp lam (RingelCanonicalAlg.basisVec k p lam idx) =
      WeightedCoordAlg.canonicalEndBasis hp lam idx := by
  rw [WeightedCoordAlg.canonicalEndBasis_apply]; rcases idx with ⟨v, u, r⟩
  match v, u, r with
  | .zero, .zero, ⟨0, _⟩ =>
    simp only [RingelCanonicalAlg.basisVec, canonicalAlgHom_mk,
      pathCanonicalAlgHom_vertexIdempotent, OctopusQuiver.toCanonicalIndex_zero,
      WeightedCoordAlg.canonicalEndIdempotent_def]
    congr 1; exact Subtype.ext (WeightedCoordAlg.coe_pieceSubBasis_zero_zero hp lam _).symm
  | .top, .top, ⟨0, _⟩ =>
    simp only [RingelCanonicalAlg.basisVec, canonicalAlgHom_mk,
      pathCanonicalAlgHom_vertexIdempotent, OctopusQuiver.toCanonicalIndex_top,
      WeightedCoordAlg.canonicalEndIdempotent_def]
    congr 1; exact Subtype.ext (WeightedCoordAlg.coe_pieceSubBasis_top_top hp lam _).symm
  | .top, .zero, ⟨0, _⟩ | .top, .zero, ⟨1, _⟩ =>
    simp only [RingelCanonicalAlg.basisVec, canonicalAlgHom_mk,
      pathCanonicalAlgHom_ringelArmElem k lam (hp 1),
      pathCanonicalAlgHom_ringelArmElem k lam (hp 0)]
    congr 1; exact Subtype.ext (by
      rw [WeightedCoordAlg.coe_pieceSubBasis_zero_top hp lam]; rfl)
  | .arm i s, .zero, ⟨0, _⟩ =>
    simp only [RingelCanonicalAlg.basisVec, canonicalAlgHom_mk, pathCanonicalAlgHom_armSubpath]
    exact cast_canonicalEndElem k
      (by rw [OctopusQuiver.armVertex_succ_of_lt p i s.isLt, OctopusQuiver.toCanonicalIndex_arm])
      (by simp) _ _ (by
        rw [WeightedCoordAlg.coe_pieceSubBasis_zero_arm hp lam]; simp)
  | .top, .arm i s, ⟨0, _⟩ =>
    simp only [RingelCanonicalAlg.basisVec, canonicalAlgHom_mk, pathCanonicalAlgHom_armSubpath]
    exact cast_canonicalEndElem k
      (by rw [OctopusQuiver.armVertex_weight i (hp i), OctopusQuiver.toCanonicalIndex_top])
      (by rw [OctopusQuiver.armVertex_succ_of_lt p i s.isLt, OctopusQuiver.toCanonicalIndex_arm])
      _ _ (by
        rw [WeightedCoordAlg.coe_pieceSubBasis_arm_top hp lam])
  | .arm j s₂, .arm i s₁, r =>
    by_cases h : i = j ∧ s₁.1 ≤ s₂.1
    · rcases h with ⟨rfl, hle⟩
      have h0 : 0 < WeightedCoordAlg.cartanEntryNat p (.arm i s₁) (.arm i s₂) := by
        rw [WeightedCoordAlg.cartanEntryNat_arm_arm]; simp [hle]
      obtain rfl : r = ⟨0, h0⟩ := Fin.ext (by
        have hlt : r.1 < 1 := Nat.lt_of_lt_of_eq r.isLt
          (by rw [WeightedCoordAlg.cartanEntryNat_arm_arm, ite_eq_left ⟨rfl, hle⟩])
        exact Nat.lt_one_iff.mp hlt)
      have hbvec : RingelCanonicalAlg.basisVec k p lam ⟨.arm i s₂, .arm i s₁, ⟨0, h0⟩⟩ =
          RingelCanonicalAlg.mk k p lam (TauCeti.PathAlgebra.ofPath
            ⟨OctopusQuiver.armVertex p i (s₁.1 + 1), OctopusQuiver.armVertex p i (s₂.1 + 1),
              OctopusQuiver.armSubpath p i (s₁.1 + 1) (s₂.1 + 1) (by omega)
                (by have := s₂.isLt; omega)⟩) := by simp [RingelCanonicalAlg.basisVec, hle]
      rw [hbvec, canonicalAlgHom_mk, pathCanonicalAlgHom_armSubpath]
      exact cast_canonicalEndElem k
        (by rw [OctopusQuiver.armVertex_succ_of_lt p i s₂.isLt, OctopusQuiver.toCanonicalIndex_arm])
        (by rw [OctopusQuiver.armVertex_succ_of_lt p i s₁.isLt, OctopusQuiver.toCanonicalIndex_arm])
        _ _ (by
          rw [WeightedCoordAlg.coe_pieceSubBasis_arm_arm hp lam i hle]
          simp [Nat.succ_sub_succ_eq_sub])
    · exact absurd
        (Nat.lt_of_lt_of_eq r.isLt (by rw [WeightedCoordAlg.cartanEntryNat_arm_arm]; simp [h]))
        (Nat.not_lt_zero _)
  | .zero, .arm _ _, r | .zero, .top, r | .arm _ _, .top, r => exact Fin.elim0 r

private lemma mk_ringelArmElem_mem_span {p : Fin (n + 2) → ℕ} (lam : Fin n → k)
    (i : Fin (n + 2)) :
    RingelCanonicalAlg.mk k p lam (ringelArmElem k p i) ∈
      Submodule.span k (Set.range (RingelCanonicalAlg.basisVec k p lam)) := by
  refine Fin.cases ?_ (fun i₁ ↦ Fin.cases ?_ (fun j ↦ ?_) i₁) i
  · exact Submodule.subset_span ⟨⟨.top, .zero, 1⟩, rfl⟩
  · exact Submodule.subset_span ⟨⟨.top, .zero, 0⟩, rfl⟩
  · have hrel := RingelCanonicalAlg.mk_ringelRelator k p lam j
    rw [ringelRelator_def, map_add, map_sub, map_smul] at hrel
    have h1 := eq_neg_of_add_eq_zero_left hrel; rw [sub_eq_iff_eq_add] at h1; rw [h1]
    exact add_mem
      (neg_mem (Submodule.smul_mem _ (lam j) (Submodule.subset_span ⟨⟨.top, .zero, 1⟩, rfl⟩)))
      (Submodule.subset_span ⟨⟨.top, .zero, 0⟩, rfl⟩)

private lemma armSubpath_totalPath_congr_right {t : ℕ} {p : Fin t → ℕ} {i : Fin t}
    {a b b' : ℕ} (hab : a ≤ b) (hb : b ≤ p i) (hab' : a ≤ b') (hb' : b' ≤ p i) (hbb' : b = b') :
    (⟨OctopusQuiver.armVertex p i a, OctopusQuiver.armVertex p i b,
      OctopusQuiver.armSubpath p i a b hab hb⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) =
      ⟨OctopusQuiver.armVertex p i a, OctopusQuiver.armVertex p i b',
        OctopusQuiver.armSubpath p i a b' hab' hb'⟩ := by subst hbb'; rfl

private lemma span_ringelBasisVec_eq_top {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) :
    Submodule.span k (Set.range (RingelCanonicalAlg.basisVec k p lam)) = ⊤ := by
  rw [eq_top_iff]; rintro y -; obtain ⟨x, rfl⟩ := RingelCanonicalAlg.mk_surjective k p lam y
  induction x using TauCeti.PathAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | single z c =>
    rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, map_smul]; refine Submodule.smul_mem _ c ?_
    obtain ⟨u, w, q⟩ := z
    rcases OctopusQuiver.totalPath_eq_nil_or_armSubpath q with hnil | ⟨i, a, b, hab, hb, hsub⟩
    · rw [hnil, ← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]; obtain ⟨uc⟩ := u
      cases uc with
      | zero =>
        exact Submodule.subset_span ⟨⟨.zero, .zero, 0⟩, by rw [← OctopusQuiver.zero_def]; rfl⟩
      | top =>
        exact Submodule.subset_span ⟨⟨.top, .top, 0⟩, by rw [← OctopusQuiver.top_def]; rfl⟩
      | arm i s =>
        have h0 : 0 < WeightedCoordAlg.cartanEntryNat p (.arm i s) (.arm i s) := by
          rw [WeightedCoordAlg.cartanEntryNat_arm_arm]; simp
        refine Submodule.subset_span ⟨⟨.arm i s, .arm i s, ⟨0, h0⟩⟩, ?_⟩
        change (if h : i = i ∧ s.1 ≤ s.1 then _ else _) = _
        rw [dite_eq_left ⟨rfl, le_rfl⟩, OctopusQuiver.armSubpath_self,
          TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath,
          OctopusQuiver.armVertex_succ_of_lt p i s.isLt, OctopusQuiver.arm_def]
    · rw [hsub]
      rcases a with _ | a₁
      · rcases b with _ | b₁
        · omega
        · by_cases hb₁ : b₁ < p i - 1
          · exact Submodule.subset_span ⟨⟨.arm i ⟨b₁, hb₁⟩, .zero, 0⟩, rfl⟩
          · rw [armSubpath_totalPath_congr_right hab.le hb (Nat.zero_le _) le_rfl
                (by have := hp i; omega),
              ← OctopusQuiver.totalPath_fullArmPath_eq p i (hp i),
              ← ringelArmElem_of_pos k (hp i)]
            exact mk_ringelArmElem_mem_span k lam i
      · have ha₁ : a₁ < p i - 1 := by omega
        rcases b with _ | b₁
        · omega
        · by_cases hb₁ : b₁ < p i - 1
          · have hle : a₁ ≤ b₁ := by omega
            have h0 : 0 < WeightedCoordAlg.cartanEntryNat p (.arm i ⟨a₁, ha₁⟩)
                (.arm i ⟨b₁, hb₁⟩) := by
              rw [WeightedCoordAlg.cartanEntryNat_arm_arm]; simp [hle]
            refine Submodule.subset_span
              ⟨⟨.arm i ⟨b₁, hb₁⟩, .arm i ⟨a₁, ha₁⟩, ⟨0, h0⟩⟩, ?_⟩
            simp [RingelCanonicalAlg.basisVec, hle]
          · rw [armSubpath_totalPath_congr_right hab.le hb (by omega) le_rfl
                (by have := hp i; omega)]
            exact Submodule.subset_span ⟨⟨.top, .arm i ⟨a₁, ha₁⟩, 0⟩, rfl⟩

namespace RingelCanonicalAlg

/-- Explicit finite free $k$-basis of `RingelCanonicalAlg k p lam` for `0 < p i`. -/
noncomputable def basis {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Basis (CanonicalBasisIdx p) k (RingelCanonicalAlg k p lam) :=
  Module.Basis.mk
    (LinearIndependent.of_comp (canonicalAlgHom k hp lam).toLinearMap
      (by
        have hcomp : (canonicalAlgHom k hp lam).toLinearMap ∘ basisVec k p lam =
            WeightedCoordAlg.canonicalEndBasis hp lam := funext (canonicalAlgHom_basisVec k hp lam)
        rw [hcomp]; exact (WeightedCoordAlg.canonicalEndBasis hp lam).linearIndependent))
    (ge_of_eq (span_ringelBasisVec_eq_top k hp lam))

/-- Evaluation of `RingelCanonicalAlg.basis` recovers `RingelCanonicalAlg.basisVec`. -/
@[simp, grind =] theorem basis_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k)
    (idx : CanonicalBasisIdx p) : basis k hp lam idx = basisVec k p lam idx :=
  Module.Basis.mk_apply _ _ idx

/-- `RingelCanonicalAlg k p lam` is a free $k$-module for positive weights `0 < p i`. -/
theorem free_of_pos {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Free k (RingelCanonicalAlg k p lam) := Module.Free.of_basis (basis k hp lam)

/-- `RingelCanonicalAlg k p lam` is finitely generated over `k` for positive weights `0 < p i`. -/
theorem finite_of_pos {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.Finite k (RingelCanonicalAlg k p lam) := Module.Finite.of_basis (basis k hp lam)

end RingelCanonicalAlg

/-- For `0 < p i`, the canonical $k$-algebra homomorphism `canonicalAlgHom` is bijective. -/
theorem canonicalAlgHom_bijective {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Function.Bijective (canonicalAlgHom k hp lam) := by
  let e := (RingelCanonicalAlg.basis k hp lam).equiv (WeightedCoordAlg.canonicalEndBasis hp lam)
    (Equiv.refl _)
  have heq : (canonicalAlgHom k hp lam).toLinearMap = e.toLinearMap :=
    (RingelCanonicalAlg.basis k hp lam).ext fun idx ↦ by
      change canonicalAlgHom k hp lam _ = e (RingelCanonicalAlg.basis k hp lam idx)
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, RingelCanonicalAlg.basis_apply,
        canonicalAlgHom_basisVec k hp lam idx]
  change Function.Bijective (canonicalAlgHom k hp lam).toLinearMap; rw [heq]; exact e.bijective

/-- **Geigle–Lenzing canonical algebra isomorphism** onto `CanonicalEndAlg p lam`. -/
noncomputable def canonicalAlgEquiv {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    RingelCanonicalAlg k p lam ≃ₐ[k] WeightedCoordAlg.CanonicalEndAlg p lam :=
  AlgEquiv.ofBijective (canonicalAlgHom k hp lam) (canonicalAlgHom_bijective k hp lam)

/-- Forward evaluation of `canonicalAlgEquiv` agrees with `canonicalAlgHom`. -/
@[simp, grind =] theorem canonicalAlgEquiv_apply {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) (x : RingelCanonicalAlg k p lam) :
    canonicalAlgEquiv k hp lam x = canonicalAlgHom k hp lam x := by rfl

/-- `canonicalAlgEquiv` sends each quotient vertex idempotent to its diagonal idempotent. -/
@[grind =] theorem canonicalAlgEquiv_mk_vertexIdempotent {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) (u : OctopusQuiver p) :
    canonicalAlgEquiv k hp lam
        (RingelCanonicalAlg.mk k p lam (TauCeti.PathAlgebra.vertexIdempotent k u)) =
      WeightedCoordAlg.canonicalEndIdempotent p lam u.toCanonicalIndex := by simp

/-- `canonicalAlgEquiv` sends each quotient length-one path to `arrowCanonicalEndElem k lam a`. -/
@[grind =] theorem canonicalAlgEquiv_mk_ofPath_toPath {p : Fin (n + 2) → ℕ}
    (hp : ∀ i, 0 < p i) (lam : Fin n → k) {u v : OctopusQuiver p} (a : u ⟶ v) :
    canonicalAlgEquiv k hp lam
        (RingelCanonicalAlg.mk k p lam (TauCeti.PathAlgebra.ofPath ⟨u, v, a.toPath⟩)) =
      arrowCanonicalEndElem k lam a := by simp

/-- `canonicalAlgEquiv` sends each quotient arrow generator to `arrowCanonicalEndElem k lam a`. -/
@[grind =] theorem canonicalAlgEquiv_mk_ofArrow {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    (lam : Fin n → k) {u v : OctopusQuiver p} (a : u ⟶ v) :
    canonicalAlgEquiv k hp lam (RingelCanonicalAlg.mk k p lam (TauCeti.PathAlgebra.ofArrow a)) =
      arrowCanonicalEndElem k lam a := by simp [TauCeti.PathAlgebra.ofArrow_eq_ofPath]

/-- Closed-form canonical free rank $4 + \sum_{i=0}^{t-1} \frac{(p_i - 1)(p_i + 4)}{2}$. -/
def canonicalRank {t : ℕ} (p : Fin t → ℕ) : ℕ := 4 + ∑ i : Fin t, (p i - 1) * (p i + 4) / 2

/-- Definitional unfolding of `canonicalRank`. -/
theorem canonicalRank_def {t : ℕ} (p : Fin t → ℕ) :
    canonicalRank p = 4 + ∑ i : Fin t, (p i - 1) * (p i + 4) / 2 := by rfl

private lemma sum_le_fin (m : ℕ) :
    (∑ a : Fin m, ∑ b : Fin m, if a.1 ≤ b.1 then (1 : ℕ) else 0) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp_rw [show ∀ a : Fin m, (∑ b : Fin (m + 1), if a.castSucc.1 ≤ b.1 then (1 : ℕ) else 0) =
      (∑ b : Fin m, if a.1 ≤ b.1 then 1 else 0) + 1 from fun a ↦ by
        rw [Fin.sum_univ_castSucc]; simp [Nat.le_of_lt a.isLt]]
    rw [Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_eq_zero fun b _ ↦ ite_eq_right (Nat.not_le.mpr b.isLt),
      zero_add, Fin.val_last, ite_eq_left le_rfl]
    rcases m.even_mul_succ_self with ⟨q, hq⟩
    rw [hq, show (m + 1) * (m + 1 + 1) = 2 * (q + m + 1) by linarith]; omega

/-- Cardinality of `CanonicalBasisIdx p` equals `canonicalRank p` for all weight sequences `p`. -/
@[grind =] theorem card_canonicalBasisIdx {t : ℕ} (p : Fin t → ℕ) :
    Fintype.card (CanonicalBasisIdx p) = canonicalRank p := by
  simp only [CanonicalBasisIdx, Fintype.card_sigma, Fintype.card_fin]
  rw [CanonicalIndex.sum_univ]
  simp only [CanonicalIndex.sum_univ]
  simp_rw [show ∀ (i : Fin t) (s₂ : Fin (p i - 1)),
      (∑ j, ∑ s₁ : Fin (p j - 1), if j = i ∧ s₁.1 ≤ s₂.1 then (1 : ℕ) else 0) =
        ∑ s₁ : Fin (p i - 1), if s₁.1 ≤ s₂.1 then 1 else 0 from fun i s₂ ↦ by
    rw [Fintype.sum_eq_single i (fun j hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hji])]; simp]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, mul_zero, add_zero]
  simp_rw [show ∀ i : Fin t,
      (∑ s₂ : Fin (p i - 1), ∑ s₁ : Fin (p i - 1), if s₁.1 ≤ s₂.1 then (1 : ℕ) else 0) =
        (p i - 1) * (p i - 1 + 1) / 2 from fun i ↦ Finset.sum_comm.trans (sum_le_fin (p i - 1))]
  rw [show 1 + ((∑ i, (p i - 1)) + ∑ i, (p i - 1) * (p i - 1 + 1) / 2) + (2 + (∑ i, (p i - 1)) + 1)
      = 4 + ∑ i, ((p i - 1) + (p i - 1) + (p i - 1) * (p i - 1 + 1) / 2) by
    simp only [Finset.sum_add_distrib]; omega, canonicalRank_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases p i with _ | m'
  · simp
  · simp only [Nat.add_sub_cancel]; rcases m'.even_mul_succ_self with ⟨q, hq⟩
    rw [hq, show m' * (m' + 1 + 4) = 2 * (q + 2 * m') by linarith]; omega

/-- Sum of all entries of `canonicalCartanMatrix p` equals `(canonicalRank p : ℤ)`. -/
theorem sum_canonicalCartanMatrix {t : ℕ} (p : Fin t → ℕ) :
    (∑ u : CanonicalIndex p, ∑ v : CanonicalIndex p, canonicalCartanMatrix p u v) =
      canonicalRank p := by
  rw [← card_canonicalBasisIdx]
  simp only [CanonicalBasisIdx, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [WeightedCoordAlg.cartanEntryNat_eq_toNat]
  exact (Int.toNat_of_nonneg (by rw [canonicalCartanMatrix_apply]; split_ifs <;> omega)).symm

namespace RingelCanonicalAlg

/-- **Free rank of `RingelCanonicalAlg`** over any `[Nontrivial k]` for `0 < p i`. -/
theorem finrank_eq {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) [Nontrivial k]
    (lam : Fin n → k) : Module.finrank k (RingelCanonicalAlg k p lam) = canonicalRank p := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (basis k hp lam), card_canonicalBasisIdx]

/-- Over any `[Nontrivial k]` with `0 < p i`, `RingelCanonicalAlg k p lam` is nontrivial. -/
theorem nontrivial_of_pos {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i)
    [Nontrivial k] (lam : Fin n → k) : Nontrivial (RingelCanonicalAlg k p lam) :=
  let _ := WeightedCoordAlg.nontrivial_canonicalEndAlg hp lam
  (canonicalAlgEquiv k hp lam).toEquiv.nontrivial

end RingelCanonicalAlg

end CanonicalIsomorphism

namespace WeightedCoordAlg

/-- **Free rank of `WeightedCoordAlg.CanonicalEndAlg`** over any `[Nontrivial k]` for
`0 < p i`. -/
theorem finrank_canonicalEndAlg {k : Type u} [CommRing k] [Nontrivial k]
    {n : ℕ} {p : Fin (n + 2) → ℕ} (hp : ∀ i, 0 < p i) (lam : Fin n → k) :
    Module.finrank k (CanonicalEndAlg p lam) = canonicalRank p := by
  let _ := commRing_strongRankCondition k
  rw [Module.finrank_eq_card_basis (canonicalEndBasis hp lam), card_canonicalBasisIdx]

end WeightedCoordAlg

section Examples

private lemma pos_weights_one_one : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := by decide

/-- Nontriviality of the Kronecker algebra $\Lambda((1, 1), \emptyset)$ over `ℚ`. -/
noncomputable scoped instance instNontrivialRingelOneOneRat :
    Nontrivial (RingelCanonicalAlg ℚ ![1, 1] (![] : Fin 0 → ℚ)) :=
  RingelCanonicalAlg.nontrivial_of_pos ℚ pos_weights_one_one (![] : Fin 0 → ℚ)

/-- Nontriviality of $\Lambda((2, 2, 3), (1))$ over `ℚ`. -/
noncomputable scoped instance instNontrivialRingelTwoTwoThreeRat :
    Nontrivial (RingelCanonicalAlg ℚ ![2, 2, 3] (![1] : Fin 1 → ℚ)) :=
  RingelCanonicalAlg.nontrivial_of_pos ℚ (by decide) _

/-- The Kronecker algebra $\Lambda((1, 1), \emptyset)$ over `ℚ` has dimension `4`. -/
theorem finrank_ringelCanonicalAlg_one_one_rat :
    Module.finrank ℚ (RingelCanonicalAlg ℚ ![1, 1] (![] : Fin 0 → ℚ)) = 4 := by
  rw [RingelCanonicalAlg.finrank_eq ℚ pos_weights_one_one]; decide

/-- The canonical algebra $\Lambda((2, 2, 3), (1))$ over `ℚ` has dimension `17`. -/
theorem finrank_ringelCanonicalAlg_two_two_three_rat :
    Module.finrank ℚ (RingelCanonicalAlg ℚ ![2, 2, 3] (![1] : Fin 1 → ℚ)) = 17 := by
  rw [RingelCanonicalAlg.finrank_eq ℚ (by decide)]; decide

/-- The Kronecker algebra `RingelCanonicalAlg ℚ ![1, 1] ![]` is non-commutative. -/
theorem exists_mul_ne_mul_ringelCanonicalAlg_one_one_rat :
    ∃ x y : RingelCanonicalAlg ℚ ![1, 1] (![] : Fin 0 → ℚ), x * y ≠ y * x := by
  let p : Fin 2 → ℕ := ![1, 1]; let lam : Fin 0 → ℚ := ![]
  let e0 := RingelCanonicalAlg.mk ℚ p lam
    (TauCeti.PathAlgebra.vertexIdempotent ℚ OctopusQuiver.zero)
  let g0 := RingelCanonicalAlg.mk ℚ p lam (ringelArmElem ℚ p 0)
  refine ⟨e0, g0, fun hcomm ↦ (WeightedCoordAlg.canonicalEndBasis pos_weights_one_one lam).ne_zero
    ⟨.top, .zero, 1⟩ ?_⟩
  rw [← canonicalAlgHom_basisVec ℚ pos_weights_one_one lam ⟨.top, .zero, 1⟩]
  change canonicalAlgHom ℚ pos_weights_one_one lam g0 = 0
  have hg0 : g0 * e0 = g0 := by
    dsimp [g0, e0]; rw [← map_mul, ringelArmElem_mul_vertexIdempotent_zero]
  rw [← hg0, ← hcomm, map_mul, canonicalAlgHom_mk, canonicalAlgHom_mk,
    pathCanonicalAlgHom_vertexIdempotent,
    pathCanonicalAlgHom_ringelArmElem ℚ lam (pos_weights_one_one 0),
    WeightedCoordAlg.canonicalEndIdempotent_def]
  exact WeightedCoordAlg.canonicalEndElem_mul_of_ne (by simp) _ _

end Examples

end AlgebraicGeometry
