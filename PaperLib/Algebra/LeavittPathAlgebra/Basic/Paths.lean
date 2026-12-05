module

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Universal
public import PaperLib.Combinatorics.Quiver.Subpath

/-!
# Real and Ghost Paths, CK1 Contraction, and Ghost-Monomial Spanning

This module develops positive and reversed path elements in both the doubled path algebra
`TauCeti.pathAlgebra R (Quiver.Symmetrify E)` (`doubledRealPath`, `doubledGhostPath`) and the
Leavitt path algebra `TauCeti.leavittPathAlgebra R E` (`LeavittPathAlgebra.realPath`,
`LeavittPathAlgebra.ghostPath`), establishes the three-case CK1 path contraction and incomparable
annihilation identities, and proves that `leavittPathAlgebra R E` is linearly spanned over `R` by
ghost monomials `ȳ_μ x̄_ν` sharing a common target vertex.

## Main declarations

* `TauCeti.doubledRealPath`, `TauCeti.doubledGhostPath`: positive and reversed path basis elements
  in `pathAlgebra R (Symmetrify E)`.
* `TauCeti.LeavittPathAlgebra.realPath`, `TauCeti.LeavittPathAlgebra.ghostPath`: positive and
  reversed path elements in `leavittPathAlgebra R E`.
* `TauCeti.LeavittPathAlgebra.realPath_mul_ghostPath_self`,
  `TauCeti.LeavittPathAlgebra.realPath_mul_ghostPath_comp_left`,
  `TauCeti.LeavittPathAlgebra.realPath_mul_ghostPath_comp_right`,
  `TauCeti.LeavittPathAlgebra.realPath_mul_ghostPath_eq_zero_of_incomparable`: three-case CK1 path
  contraction and incomparable path annihilation.
* `TauCeti.LeavittPathAlgebra.ghostMonomialSet`,
  `TauCeti.LeavittPathAlgebra.span_ghostMonomialSet`: ghost-monomial generating set and linear
  spanning theorem for `leavittPathAlgebra R E`.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w z

/-! ### 1. Positive and reversed paths in `pathAlgebra R (Symmetrify E)` -/

section DoubledPaths

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Basis element in `pathAlgebra R (Symmetrify E)` attached to a positive path `p : Path u v`. -/
noncomputable def doubledRealPath {u v : E} (p : Path u v) : pathAlgebra R (Symmetrify E) :=
  ofPath ⟨Symmetrify.of.obj u, Symmetrify.of.obj v, Symmetrify.of.mapPath p⟩

/-- Explicit unfolding formula for `doubledRealPath`. -/
theorem doubledRealPath_def {u v : E} (p : Path u v) :
    doubledRealPath R p =
      ofPath ⟨Symmetrify.of.obj u, Symmetrify.of.obj v, Symmetrify.of.mapPath p⟩ := by
  rw [doubledRealPath]

/-- Basis element in `pathAlgebra R (Symmetrify E)` attached to the reversed ghost path `p*`. -/
noncomputable def doubledGhostPath {u v : E} (p : Path u v) : pathAlgebra R (Symmetrify E) :=
  ofPath ⟨Symmetrify.of.obj v, Symmetrify.of.obj u, (Symmetrify.of.mapPath p).reverse⟩

/-- Explicit unfolding formula for `doubledGhostPath`. -/
theorem doubledGhostPath_def {u v : E} (p : Path u v) :
    doubledGhostPath R p =
      ofPath ⟨Symmetrify.of.obj v, Symmetrify.of.obj u, (Symmetrify.of.mapPath p).reverse⟩ := by
  rw [doubledGhostPath]

@[simp, grind =] theorem doubledRealPath_nil (v : E) :
    doubledRealPath R (Path.nil : Path v v) = doubledVertexIdempotent R v := by
  rw [doubledRealPath_def, Prefunctor.mapPath_nil, doubledVertexIdempotent_def,
    vertexIdempotent_eq_ofPath]

@[simp, grind =] theorem doubledGhostPath_nil (v : E) :
    doubledGhostPath R (Path.nil : Path v v) = doubledVertexIdempotent R v := by
  rw [doubledGhostPath_def, doubledVertexIdempotent_def, vertexIdempotent_eq_ofPath]; simp

@[simp, grind =] theorem doubledRealPath_toPath {u v : E} (e : u ⟶ v) :
    doubledRealPath R e.toPath = doubledRealArrow R e := by
  rw [doubledRealPath_def, Prefunctor.mapPath_toPath, doubledRealArrow_def, ofArrow_eq_ofPath]

@[simp, grind =] theorem doubledGhostPath_toPath {u v : E} (e : u ⟶ v) :
    doubledGhostPath R e.toPath = doubledGhostArrow R e := by
  rw [doubledGhostPath_def, Prefunctor.mapPath_toPath, Path.reverse_toPath,
    doubledGhostArrow_def, ofArrow_eq_ofPath]

@[simp, grind =] theorem doubledRealPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    doubledRealPath R (p.comp q) = doubledRealPath R q * doubledRealPath R p := by
  rw [doubledRealPath_def, doubledRealPath_def, doubledRealPath_def, Prefunctor.mapPath_comp,
    ofPath_mul_ofPath_of_comp]

@[simp, grind =] theorem doubledGhostPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    doubledGhostPath R (p.comp q) = doubledGhostPath R p * doubledGhostPath R q := by
  rw [doubledGhostPath_def, doubledGhostPath_def, doubledGhostPath_def, Prefunctor.mapPath_comp,
    Path.reverse_comp, ofPath_mul_ofPath_of_comp]

@[simp, grind =] theorem doubledRealPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    doubledRealPath R (p.cons e) = doubledRealArrow R e * doubledRealPath R p := by
  rw [← Path.comp_toPath_eq_cons, doubledRealPath_comp, doubledRealPath_toPath]

@[simp, grind =] theorem doubledGhostPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    doubledGhostPath R (p.cons e) = doubledGhostPath R p * doubledGhostArrow R e := by
  rw [← Path.comp_toPath_eq_cons, doubledGhostPath_comp, doubledGhostPath_toPath]

end DoubledPaths

/-! ### 2. Real and ghost paths, CK1 path contraction, and ghost-monomial spanning -/

namespace LeavittPathAlgebra

section PrefixCombinatorics

variable {E : Type u} [Quiver.{v} E]

private theorem isPrefix_iff_exists_comp {u v u' v' : E} {p : Path u v} {q : Path u' v'} :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨u, v, p⟩ ⟨u', v', q⟩ ↔
      ∃ (h : u = u') (r : Path v v'), q = (h ▸ p).comp r := by
  rw [TauCeti.Quiver.TotalPath.isPrefix_iff]
  constructor
  · rintro ⟨⟨a, b, r⟩, hr⟩
    by_cases hv : v = a
    · subst hv
      rw [TauCeti.Quiver.TotalPath.mul?_mk, Option.some.injEq] at hr
      obtain ⟨rfl, hr'⟩ := Sigma.mk.inj hr; obtain ⟨rfl, hpq⟩ := Sigma.mk.inj (eq_of_heq hr')
      exact ⟨rfl, r, (eq_of_heq hpq).symm⟩
    · rw [TauCeti.Quiver.TotalPath.mul?_eq_none hv] at hr; cases hr
  · rintro ⟨rfl, r, rfl⟩; exact ⟨⟨v, v', r⟩, TauCeti.Quiver.TotalPath.mul?_mk r p⟩

private theorem isPrefix_nil_mk {u v : E} (q : Path u v) :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨u, u, Path.nil⟩ ⟨u, v, q⟩ :=
  isPrefix_iff_exists_comp.mpr ⟨rfl, q, (Path.nil_comp q).symm⟩

private theorem isPrefix_toPath_comp_iff {u w₁ v w₂ v' : E}
    (e : u ⟶ w₁) (p : Path w₁ v) (f : u ⟶ w₂) (q : Path w₂ v') :
    TauCeti.Quiver.TotalPath.IsPrefix ⟨u, v, e.toPath.comp p⟩ ⟨u, v', f.toPath.comp q⟩ ↔
      w₁ = w₂ ∧ HEq e f ∧ TauCeti.Quiver.TotalPath.IsPrefix ⟨w₁, v, p⟩ ⟨w₂, v', q⟩ := by
  constructor
  · intro h
    obtain ⟨_, r, hr⟩ := isPrefix_iff_exists_comp.mp h
    dsimp only at hr; rw [Path.comp_assoc] at hr
    have htot : (⟨u, v', f.toPath.comp q⟩ : TauCeti.Quiver.TotalPath E) =
        ⟨u, v', e.toPath.comp (p.comp r)⟩ := by rw [hr]
    obtain ⟨hrem, hstar⟩ :=
      (TauCeti.Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff).mp htot
    obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he.symm
    obtain ⟨-, hrem'⟩ := Sigma.mk.inj hrem; obtain ⟨-, hq⟩ := Sigma.mk.inj (eq_of_heq hrem')
    exact ⟨rfl, HEq.rfl, isPrefix_iff_exists_comp.mpr ⟨rfl, r, eq_of_heq hq⟩⟩
  · rintro ⟨rfl, he, hpq⟩
    obtain rfl := eq_of_heq he; obtain ⟨_, r, rfl⟩ := isPrefix_iff_exists_comp.mp hpq
    exact isPrefix_iff_exists_comp.mpr ⟨rfl, r, (Path.comp_assoc _ _ _).symm⟩

end PrefixCombinatorics

section PathsAndGhostMonomials

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E] [Finite E]

/-- Image `x̄_p` in `leavittPathAlgebra R E` of a positive path `p : Path u v` of `E`. -/
noncomputable def realPath {u v : E} (p : Path u v) : leavittPathAlgebra R E :=
  mk R E (doubledRealPath R p)

/-- Explicit unfolding formula for `realPath`. -/
theorem realPath_def {u v : E} (p : Path u v) :
    realPath R p =
      mk R E (ofPath ⟨Symmetrify.of.obj u, Symmetrify.of.obj v, Symmetrify.of.mapPath p⟩) := by
  rw [realPath, doubledRealPath_def]

/-- Image `ȳ_p` in `leavittPathAlgebra R E` of the reversed ghost path `p* : Path v u`. -/
noncomputable def ghostPath {u v : E} (p : Path u v) : leavittPathAlgebra R E :=
  mk R E (doubledGhostPath R p)

/-- Explicit unfolding formula for `ghostPath`. -/
theorem ghostPath_def {u v : E} (p : Path u v) :
    ghostPath R p =
      mk R E (ofPath ⟨Symmetrify.of.obj v, Symmetrify.of.obj u,
        (Symmetrify.of.mapPath p).reverse⟩) := by
  rw [ghostPath, doubledGhostPath_def]

@[simp, grind =] theorem mk_doubledRealPath {u v : E} (p : Path u v) :
    mk R E (doubledRealPath R p) = realPath R p := by rw [realPath]

@[simp, grind =] theorem mk_doubledGhostPath {u v : E} (p : Path u v) :
    mk R E (doubledGhostPath R p) = ghostPath R p := by rw [ghostPath]

@[simp, grind =] theorem realPath_nil (v : E) :
    realPath R (Path.nil : Path v v) = vertex R v := by
  rw [← mk_doubledRealPath, doubledRealPath_nil, mk_doubledVertexIdempotent]

@[simp, grind =] theorem ghostPath_nil (v : E) :
    ghostPath R (Path.nil : Path v v) = vertex R v := by
  rw [← mk_doubledGhostPath, doubledGhostPath_nil, mk_doubledVertexIdempotent]

@[simp, grind =] theorem realPath_toPath {u v : E} (e : u ⟶ v) :
    realPath R e.toPath = realArrow R e := by
  rw [← mk_doubledRealPath, doubledRealPath_toPath, mk_doubledRealArrow]

@[simp, grind =] theorem ghostPath_toPath {u v : E} (e : u ⟶ v) :
    ghostPath R e.toPath = ghostArrow R e := by
  rw [← mk_doubledGhostPath, doubledGhostPath_toPath, mk_doubledGhostArrow]

/-- Later-factor-first multiplicativity of positive paths: `x̄_{p ∘ q} = x̄_q x̄_p`. -/
@[simp, grind =] theorem realPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    realPath R (p.comp q) = realPath R q * realPath R p := by
  rw [← mk_doubledRealPath, doubledRealPath_comp, map_mul, mk_doubledRealPath, mk_doubledRealPath]

/-- Reversed-order multiplicativity of ghost paths: `ȳ_{p ∘ q} = ȳ_p ȳ_q`. -/
@[simp, grind =] theorem ghostPath_comp {u v w : E} (p : Path u v) (q : Path v w) :
    ghostPath R (p.comp q) = ghostPath R p * ghostPath R q := by
  rw [← mk_doubledGhostPath, doubledGhostPath_comp, map_mul, mk_doubledGhostPath,
    mk_doubledGhostPath]

@[simp, grind =] theorem realPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    realPath R (p.cons e) = realArrow R e * realPath R p := by
  rw [← Path.comp_toPath_eq_cons, realPath_comp, realPath_toPath]

@[simp, grind =] theorem ghostPath_cons {u v w : E} (p : Path u v) (e : v ⟶ w) :
    ghostPath R (p.cons e) = ghostPath R p * ghostArrow R e := by
  rw [← Path.comp_toPath_eq_cons, ghostPath_comp, ghostPath_toPath]

@[simp, grind =] theorem lift_realPath {A : Type z} [Semiring A] [Algebra R A]
    (C : CuntzKriegerFamily E A) {u v : E} (p : Path u v) :
    lift R C (realPath R p) = C.realPath p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem lift_ghostPath {A : Type z} [Semiring A] [Algebra R A]
    (C : CuntzKriegerFamily E A) {u v : E} (p : Path u v) :
    lift R C (ghostPath R p) = C.ghostPath p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem vertex_mul_realPath {u v : E} (p : Path u v) :
    vertex R v * realPath R p = realPath R p := by
  rw [← realPath_nil, ← realPath_comp, Path.comp_nil]

@[simp, grind =] theorem realPath_mul_vertex {u v : E} (p : Path u v) :
    realPath R p * vertex R u = realPath R p := by
  rw [← realPath_nil, ← realPath_comp, Path.nil_comp]

@[simp, grind =] theorem vertex_mul_ghostPath {u v : E} (p : Path u v) :
    vertex R u * ghostPath R p = ghostPath R p := by
  rw [← ghostPath_nil, ← ghostPath_comp, Path.nil_comp]

@[simp, grind =] theorem ghostPath_mul_vertex {u v : E} (p : Path u v) :
    ghostPath R p * vertex R v = ghostPath R p := by
  rw [← ghostPath_nil, ← ghostPath_comp, Path.comp_nil]

@[simp, grind =] theorem vertex_mul_realPath_of_ne {u v w : E} (p : Path u v) (h : w ≠ v) :
    vertex R w * realPath R p = 0 := by
  rw [← vertex_mul_realPath R p, ← mul_assoc, vertex_mul_vertex_of_ne R h, zero_mul]

@[simp, grind =] theorem realPath_mul_vertex_of_ne {u v w : E} (p : Path u v) (h : u ≠ w) :
    realPath R p * vertex R w = 0 := by
  rw [← realPath_mul_vertex R p, mul_assoc, vertex_mul_vertex_of_ne R h, mul_zero]

@[simp, grind =] theorem vertex_mul_ghostPath_of_ne {u v w : E} (p : Path u v) (h : w ≠ u) :
    vertex R w * ghostPath R p = 0 := by
  rw [← vertex_mul_ghostPath R p, ← mul_assoc, vertex_mul_vertex_of_ne R h, zero_mul]

@[simp, grind =] theorem ghostPath_mul_vertex_of_ne {u v w : E} (p : Path u v) (h : v ≠ w) :
    ghostPath R p * vertex R w = 0 := by
  rw [← ghostPath_mul_vertex R p, mul_assoc, vertex_mul_vertex_of_ne R h, mul_zero]

@[simp, grind =] theorem realArrow_mul_vertex_of_ne {u v w : E} (e : u ⟶ v) (h : u ≠ w) :
    realArrow R e * vertex R w = 0 := by
  simpa only [canonicalCKFamily_realArrow, canonicalCKFamily_vertex] using
    (canonicalCKFamily R E).realArrow_mul_vertex_of_ne e h

@[simp, grind =] theorem ghostArrow_mul_vertex_of_ne {u v w : E} (e : u ⟶ v) (h : v ≠ w) :
    ghostArrow R e * vertex R w = 0 := by
  simpa only [canonicalCKFamily_ghostArrow, canonicalCKFamily_vertex] using
    (canonicalCKFamily R E).ghostArrow_mul_vertex_of_ne e h

/-- Arrows with distinct source vertices satisfy `x̄_e ȳ_f = 0` in `leavittPathAlgebra R E`. -/
theorem realArrow_mul_ghostArrow_of_source_ne {u v u' v' : E}
    (e : u ⟶ v) (f : u' ⟶ v') (h : u ≠ u') : realArrow R e * ghostArrow R f = 0 := by
  simpa only [canonicalCKFamily_realArrow, canonicalCKFamily_ghostArrow] using
    (canonicalCKFamily R E).realArrow_mul_ghostArrow_of_source_ne e f h

/-- **CK1 diagonal path contraction**: `x̄_p ȳ_p = p̄_v` for every path `p : Path u v`. -/
@[simp, grind =] theorem realPath_mul_ghostPath_self {u v : E} (p : Path u v) :
    realPath R p * ghostPath R p = vertex R v := by
  induction p with
  | nil => rw [realPath_nil, ghostPath_nil, vertex_mul_self]
  | cons p e ih =>
    rw [realPath_cons, ghostPath_cons, mul_assoc (realArrow R e),
      ← mul_assoc (realPath R p), ih, vertex_mul_ghostArrow, realArrow_mul_ghostArrow_self]

@[simp] theorem realPath_mul_realPath_mul_ghostPath_self {u v w : E}
    (p : Path u v) (r : Path v w) :
    realPath R r * realPath R p * ghostPath R p = realPath R r := by
  rw [mul_assoc, realPath_mul_ghostPath_self, realPath_mul_vertex]

@[simp] theorem realPath_mul_ghostPath_mul_ghostPath_self {u v w : E}
    (p : Path u v) (q : Path v w) :
    realPath R p * (ghostPath R p * ghostPath R q) = ghostPath R q := by
  rw [← mul_assoc, realPath_mul_ghostPath_self, vertex_mul_ghostPath]

/-- **CK1 left-prefix path contraction**: `x̄_{p ∘ r} ȳ_p = x̄_r`. -/
theorem realPath_mul_ghostPath_comp_left {u v w : E} (p : Path u v) (r : Path v w) :
    realPath R (p.comp r) * ghostPath R p = realPath R r := by
  rw [realPath_comp, realPath_mul_realPath_mul_ghostPath_self]

/-- **CK1 right-prefix path contraction**: `x̄_p ȳ_{p ∘ q} = ȳ_q`. -/
theorem realPath_mul_ghostPath_comp_right {u v w : E} (p : Path u v) (q : Path v w) :
    realPath R p * ghostPath R (p.comp q) = ghostPath R q := by
  rw [ghostPath_comp, realPath_mul_ghostPath_mul_ghostPath_self]

private theorem realPath_mul_ghostPath_incomparable_aux :
    ∀ (n : ℕ) {u v u' v' : E} (p : Path u v) (q : Path u' v'), p.length = n →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, v, p⟩ ⟨u', v', q⟩ →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u', v', q⟩ ⟨u, v, p⟩ →
      realPath R p * ghostPath R q = 0
  | 0, u, _, u', _, p, q, hlen, hpq, _ => by
    obtain rfl := p.eq_of_length_zero hlen; obtain rfl := p.eq_nil_of_length_zero hlen
    by_cases hu : u = u'
    · subst hu; exact absurd (isPrefix_nil_mk q) hpq
    · rw [realPath_nil, vertex_mul_ghostPath_of_ne R q hu]
  | n + 1, u, v, u', v', p, q, hlen, hpq, hqp => by
    obtain ⟨hp_split, rfl⟩ : ∃ s, p = (pathFirstArrowEquiv u v).symm s :=
      ⟨pathFirstArrowEquiv u v p, (Equiv.symm_apply_apply _ _).symm⟩
    rcases hp_split with ⟨⟨rfl⟩⟩ | ⟨w₁, e, p'⟩
    · simp at hlen
    · rw [pathFirstArrowEquiv_symm_inr] at hlen hpq hqp ⊢
      simp only [Path.length_comp, Path.length_toPath] at hlen
      obtain ⟨hq_split, rfl⟩ : ∃ s, q = (pathFirstArrowEquiv u' v').symm s :=
        ⟨pathFirstArrowEquiv u' v' q, (Equiv.symm_apply_apply _ _).symm⟩
      rcases hq_split with ⟨⟨rfl⟩⟩ | ⟨w₂, f, q'⟩
      · rw [pathFirstArrowEquiv_symm_inl] at hqp ⊢
        by_cases hu : u = u'
        · subst hu; exact absurd (isPrefix_nil_mk (e.toPath.comp p')) hqp
        · rw [ghostPath_nil, realPath_mul_vertex_of_ne R _ hu]
      · rw [pathFirstArrowEquiv_symm_inr] at hpq hqp ⊢
        rw [realPath_comp, realPath_toPath, ghostPath_comp, ghostPath_toPath]
        by_cases hu : u = u'
        · subst hu
          by_cases hstar : (⟨w₁, e⟩ : Quiver.Star u) = ⟨w₂, f⟩
          · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq he
            have hpq' : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨w₁, v, p'⟩ ⟨w₁, v', q'⟩ :=
              fun h ↦ hpq ((isPrefix_toPath_comp_iff e p' e q').mpr ⟨rfl, HEq.rfl, h⟩)
            have hqp' : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨w₁, v', q'⟩ ⟨w₁, v, p'⟩ :=
              fun h ↦ hqp ((isPrefix_toPath_comp_iff e q' e p').mpr ⟨rfl, HEq.rfl, h⟩)
            calc (realPath R p' * realArrow R e) * (ghostArrow R e * ghostPath R q')
                = realPath R p' * (realArrow R e * ghostArrow R e) * ghostPath R q' := by
                    simp only [mul_assoc]
              _ = realPath R p' * ghostPath R q' := by
                    rw [realArrow_mul_ghostArrow_self, realPath_mul_vertex]
              _ = 0 := realPath_mul_ghostPath_incomparable_aux n p' q' (by omega) hpq' hqp'
          · calc (realPath R p' * realArrow R e) * (ghostArrow R f * ghostPath R q')
                = realPath R p' * (realArrow R e * ghostArrow R f) * ghostPath R q' := by
                    simp only [mul_assoc]
              _ = 0 := by rw [realArrow_mul_ghostArrow_of_ne R e f hstar, mul_zero, zero_mul]
        · calc (realPath R p' * realArrow R e) * (ghostArrow R f * ghostPath R q')
              = realPath R p' * (realArrow R e * ghostArrow R f) * ghostPath R q' := by
                  simp only [mul_assoc]
            _ = 0 := by rw [realArrow_mul_ghostArrow_of_source_ne R e f hu, mul_zero, zero_mul]

/-- **CK1 incomparable path annihilation**: if neither `p` nor `q` is a prefix of the other in `E`,
then `x̄_p ȳ_q = 0` in `leavittPathAlgebra R E`. -/
theorem realPath_mul_ghostPath_eq_zero_of_incomparable {u v u' v' : E}
    (p : Path u v) (q : Path u' v')
    (hpq : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, v, p⟩ ⟨u', v', q⟩)
    (hqp : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u', v', q⟩ ⟨u, v, p⟩) :
    realPath R p * ghostPath R q = 0 :=
  realPath_mul_ghostPath_incomparable_aux R p.length p q rfl hpq hqp

variable (E)

/-- The set of all *ghost monomials* `ȳ_μ x̄_ν` in `leavittPathAlgebra R E` indexed by pairs of
paths `μ : Path u w` and `ν : Path v w` in `E` sharing a common target vertex `w : E`. -/
def ghostMonomialSet : Set (leavittPathAlgebra R E) :=
  {z | ∃ (u v w : E) (μ : Path u w) (ν : Path v w), z = ghostPath R μ * realPath R ν}

/-- Explicit set-comprehension unfolding of `ghostMonomialSet`. -/
theorem ghostMonomialSet_def :
    ghostMonomialSet R E =
      {z | ∃ (u v w : E) (μ : Path u w) (ν : Path v w), z = ghostPath R μ * realPath R ν} := by
  rw [ghostMonomialSet]

@[simp, grind =] theorem mem_ghostMonomialSet_iff {z : leavittPathAlgebra R E} :
    z ∈ ghostMonomialSet R E ↔
      ∃ (u v w : E) (μ : Path u w) (ν : Path v w), z = ghostPath R μ * realPath R ν := by
  rw [ghostMonomialSet_def]; rfl

variable {E}

/-- Every ghost monomial `ȳ_μ x̄_ν` with common target vertex lies in `ghostMonomialSet R E`. -/
theorem ghostPath_mul_realPath_mem_ghostMonomialSet {u v w : E} (μ : Path u w) (ν : Path v w) :
    ghostPath R μ * realPath R ν ∈ ghostMonomialSet R E :=
  (mem_ghostMonomialSet_iff R E).mpr ⟨u, v, w, μ, ν, rfl⟩

/-- Every canonical vertex idempotent `vertex R v` belongs to `ghostMonomialSet R E`. -/
theorem vertex_mem_ghostMonomialSet (v : E) : vertex R v ∈ ghostMonomialSet R E :=
  (mem_ghostMonomialSet_iff R E).mpr
    ⟨v, v, v, Path.nil, Path.nil, by rw [ghostPath_nil, realPath_nil, vertex_mul_self]⟩

private theorem ghostArrow_mul_mem_span_ghostMonomialSet {a b : E} (e : a ⟶ b)
    {z : leavittPathAlgebra R E} (hz : z ∈ Submodule.span R (ghostMonomialSet R E)) :
    ghostArrow R e * z ∈ Submodule.span R (ghostMonomialSet R E) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨u, v, w, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff R E).mp hx
    by_cases hbu : b = u
    · subst hbu
      have heq : ghostArrow R e * (ghostPath R μ * realPath R ν) =
          ghostPath R (e.toPath.comp μ) * realPath R ν := by
        rw [ghostPath_comp, ghostPath_toPath, mul_assoc]
      rw [heq]; exact Submodule.subset_span (ghostPath_mul_realPath_mem_ghostMonomialSet R _ _)
    · have hzero : ghostArrow R e * (ghostPath R μ * realPath R ν) = 0 := by
        rw [← mul_assoc, ← vertex_mul_ghostPath R μ, ← mul_assoc (ghostArrow R e),
          ghostArrow_mul_vertex_of_ne R e hbu, zero_mul, zero_mul]
      rw [hzero]; exact Submodule.zero_mem _
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

private theorem realArrow_mul_mem_span_ghostMonomialSet {a b : E} (e : a ⟶ b)
    {z : leavittPathAlgebra R E} (hz : z ∈ Submodule.span R (ghostMonomialSet R E)) :
    realArrow R e * z ∈ Submodule.span R (ghostMonomialSet R E) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨u, v, w, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff R E).mp hx
    obtain ⟨hsplit, rfl⟩ : ∃ s, μ = (pathFirstArrowEquiv u w).symm s :=
      ⟨pathFirstArrowEquiv u w μ, (Equiv.symm_apply_apply _ _).symm⟩
    rcases hsplit with ⟨⟨rfl⟩⟩ | ⟨u₁, f, μ'⟩
    · rw [pathFirstArrowEquiv_symm_inl, ghostPath_nil]
      by_cases hau : a = u
      · subst hau
        have heq : realArrow R e * (vertex R a * realPath R ν) =
            ghostPath R (Path.nil : Path b b) * realPath R (ν.cons e) := by
          rw [vertex_mul_realPath, ghostPath_nil, realPath_cons, ← mul_assoc, vertex_mul_realArrow]
        rw [heq]; exact Submodule.subset_span (ghostPath_mul_realPath_mem_ghostMonomialSet R _ _)
      · rw [← mul_assoc, realArrow_mul_vertex_of_ne R e hau, zero_mul]; exact Submodule.zero_mem _
    · rw [pathFirstArrowEquiv_symm_inr, ghostPath_comp, ghostPath_toPath]
      by_cases hau : a = u
      · subst hau
        by_cases hstar : (⟨b, e⟩ : Quiver.Star a) = ⟨u₁, f⟩
        · obtain ⟨rfl, hef⟩ := Sigma.mk.inj hstar; obtain rfl := eq_of_heq hef
          have heq : realArrow R e * ((ghostArrow R e * ghostPath R μ') * realPath R ν) =
              ghostPath R μ' * realPath R ν := by
            rw [← mul_assoc, ← mul_assoc, realArrow_mul_ghostArrow_self, vertex_mul_ghostPath]
          rw [heq]; exact Submodule.subset_span (ghostPath_mul_realPath_mem_ghostMonomialSet R _ _)
        · have hzero : realArrow R e * ((ghostArrow R f * ghostPath R μ') * realPath R ν) = 0 := by
            rw [← mul_assoc, ← mul_assoc, realArrow_mul_ghostArrow_of_ne R e f hstar,
              zero_mul, zero_mul]
          rw [hzero]; exact Submodule.zero_mem _
      · have hzero : realArrow R e * ((ghostArrow R f * ghostPath R μ') * realPath R ν) = 0 := by
          rw [← mul_assoc, ← mul_assoc, realArrow_mul_ghostArrow_of_source_ne R e f hau,
            zero_mul, zero_mul]
        rw [hzero]; exact Submodule.zero_mem _
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

variable (E)

/-- **Ghost-monomial spanning theorem**: `leavittPathAlgebra R E` is spanned as an `R`-module by
ghost monomials `ȳ_μ x̄_ν` with shared target vertex `w : E`. -/
theorem span_ghostMonomialSet : Submodule.span R (ghostMonomialSet R E) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨f, rfl⟩ := mk_surjective R E z
  induction f using PathAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul]; refine Submodule.smul_mem _ c ?_
    obtain ⟨a, b, p⟩ := x
    induction p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath, mk_vertexIdempotent]
      exact Submodule.subset_span (vertex_mem_ghostMonomialSet R (show E from a))
    | @cons b' c' p' arr ih =>
      rw [← ofArrow_mul_ofPath, map_mul]
      rcases arr with e | e
      · have hR : mk R E (ofArrow (Sum.inl e : b' ⟶ c')) =
            realArrow R (e : (show E from b') ⟶ (show E from c')) :=
          (congrArg (mk R E)
            (doubledRealArrow_def R (e : (show E from b') ⟶ (show E from c'))).symm).trans
            (mk_doubledRealArrow R (e : (show E from b') ⟶ (show E from c')))
        rw [hR]
        exact realArrow_mul_mem_span_ghostMonomialSet R e ih
      · have hG : mk R E (ofArrow (Sum.inr e : b' ⟶ c')) =
            ghostArrow R (e : (show E from c') ⟶ (show E from b')) :=
          (congrArg (mk R E)
            (doubledGhostArrow_def R (e : (show E from c') ⟶ (show E from b'))).symm).trans
            (mk_doubledGhostArrow R (e : (show E from c') ⟶ (show E from b')))
        rw [hG]
        exact ghostArrow_mul_mem_span_ghostMonomialSet R e ih

end PathsAndGhostMonomials

end LeavittPathAlgebra

end TauCeti
