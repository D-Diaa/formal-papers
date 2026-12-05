module

public import PaperLib.AlgebraicGeometry.Noncommutative.PointModule
public import PaperLib.AlgebraicGeometry.Stack.QuotientStack
public import Mathlib.AlgebraicGeometry.Noetherian

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.Tactic.Ring

/-!
# Multilinearizations, Point Schemes, and Quotient Point Stacks

For a quiver `Q`, a two-sided ideal `I` of `kQ`, and a truncation width `d`, this module develops
the multilinearization gauge invariance and unwrapping equivalence (building directly on
`TauCeti.PathAlgebra.AuxArrowVar`, `multilinPath`, `multilinPoly`, and `topMultilinPoly` from
`PointModule.lean`), the quasi-affine weak and strong point schemes `U_d^w(A)` and `U_d(A)` with
their Noetherianity and functor-of-points equivalences, the vertex-torus gauge action and quotient
point prestacks `[U_d^w(A) / 𝔾_m^{|Q_0|(d+1)}]^pre` and `[U_d(A) / 𝔾_m^{|Q_0|(d+1)}]^pre`, and
their presentation inside the rank-one quiver representation stack `ℛ_{Q^{(d)}}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.multilinAuxPath`, `TauCeti.AlgebraicGeometry.multilinAuxElem`,
  `TauCeti.AlgebraicGeometry.multilinPoly_succ_eq_multilinAuxElem`,
  `TauCeti.AlgebraicGeometry.topMultilinPoly_eq_multilinAuxElem`,
  `TauCeti.AlgebraicGeometry.multilinIdeal`, `TauCeti.AlgebraicGeometry.torusScale`,
  `TauCeti.AlgebraicGeometry.torusGaugeAlgEquiv`,
  `TauCeti.AlgebraicGeometry.torusGaugeAlgEquiv_mem_multilinIdeal`,
  `TauCeti.AlgebraicGeometry.eval₂Hom_multilinIdeal_eq_zero_iff_unwrapIdeal`,
  `TauCeti.AlgebraicGeometry.eval₂Hom_multilinIdeal_eq_zero_of_span`.
* `TauCeti.AlgebraicGeometry.auxRepScheme`, `TauCeti.AlgebraicGeometry.auxRelScheme`,
  `TauCeti.AlgebraicGeometry.inStepOpen`, `TauCeti.AlgebraicGeometry.outStepOpen`,
  `TauCeti.AlgebraicGeometry.inOpenOpens`, `TauCeti.AlgebraicGeometry.outOpenOpens`,
  `TauCeti.AlgebraicGeometry.weakPointScheme`, `TauCeti.AlgebraicGeometry.strongPointScheme`,
  `TauCeti.AlgebraicGeometry.weakPointToSpec`, `TauCeti.AlgebraicGeometry.strongPointToSpec`,
  `TauCeti.AlgebraicGeometry.strongPointToWeak`,
  `TauCeti.AlgebraicGeometry.isNoetherian_weakPointScheme`,
  `TauCeti.AlgebraicGeometry.isNoetherian_strongPointScheme`,
  `TauCeti.AlgebraicGeometry.WeakPointLocus`, `TauCeti.AlgebraicGeometry.StrongPointLocus`,
  `TauCeti.AlgebraicGeometry.weakPointSchemeHomEquiv`,
  `TauCeti.AlgebraicGeometry.strongPointSchemeHomEquiv`.
* `TauCeti.AlgebraicGeometry.instPresheafActionWeakPointScheme`,
  `TauCeti.AlgebraicGeometry.instPresheafActionStrongPointScheme`,
  `TauCeti.AlgebraicGeometry.weakPointStack`, `TauCeti.AlgebraicGeometry.strongPointStack`.
-/

public section

open CategoryTheory Limits Opposite Bicategory MonoidalCategory
open _root_.AlgebraicGeometry
open TauCeti TauCeti.PathAlgebra

universe u v w

namespace TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry

/-! ### 1. Multilinearization Gauge Invariance and Unwrapping Equivalence -/

section Multilinearization

/-- Extract the `AuxArrowVar Q d` coordinate of an arrow `e : a ⟶ b` in `AuxiliaryQuiver Q d`. -/
@[expose] def auxArrowToVar {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : AuxArrowVar Q d :=
  ⟨⟨a.level.val, by have h := e.1.down; dsimp only at h; omega⟩, a.vertex, b.vertex, e.2⟩

theorem auxArrowToVar_def {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : auxArrowToVar e =
      ⟨⟨a.level.val, by have h := e.1.down; dsimp only at h; omega⟩, a.vertex, b.vertex, e.2⟩ := rfl

@[simp, grind =] theorem auxArrowToVar_step_val {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : (auxArrowToVar e).step.val = a.level.val := rfl

@[simp, grind =] theorem auxArrowToVar_src {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : (auxArrowToVar e).src = a.vertex := rfl

@[simp, grind =] theorem auxArrowToVar_tgt {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : (auxArrowToVar e).tgt = b.vertex := rfl

@[simp, grind =] theorem auxArrowToVar_arrow {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    {a b : AuxiliaryQuiver Q d} (e : a ⟶ b) : (auxArrowToVar e).arrow = e.2 := rfl

@[simp, grind =] theorem auxArrowToVar_auxArrow {Q : Type u} [Quiver.{v} Q] {d : ℕ}
    (m : Fin d) {s t : Q} (a : s ⟶ t) :
    auxArrowToVar (auxArrow (d := d) m a) = auxArrowVar m a := rfl

instance instFiniteAuxArrowVar (Q : Type u) [Quiver.{v} Q] [Finite Q] [∀ s t : Q, Finite (s ⟶ t)]
    (d : ℕ) : Finite (AuxArrowVar Q d) := by
  have : Finite (Σ u v : AuxiliaryQuiver Q d, u ⟶ v) :=
    Finite.of_equiv _ (AuxiliaryQuiver.arrowEquiv Q d).symm
  exact Finite.of_equiv _ (auxArrowVarEquiv Q d).symm

variable (k : Type w) [CommSemiring k] {Q : Type u} [Quiver.{v} Q] {d : ℕ}

/-- Product of coordinate variables along a directed path in `AuxiliaryQuiver Q d`. -/
@[expose] noncomputable def multilinAuxPath {a : AuxiliaryQuiver Q d} :
    ∀ {b : AuxiliaryQuiver Q d}, _root_.Quiver.Path a b → MvPolynomial (AuxArrowVar Q d) k
  | _, .nil => 1
  | _, .cons p e => MvPolynomial.X (auxArrowToVar e) * multilinAuxPath p

@[simp, grind =] theorem multilinAuxPath_nil (a : AuxiliaryQuiver Q d) :
    multilinAuxPath k (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = 1 := rfl

@[simp, grind =] theorem multilinAuxPath_cons {a b c : AuxiliaryQuiver Q d}
    (p : _root_.Quiver.Path a b) (e : b ⟶ c) :
    multilinAuxPath k (p.cons e) = MvPolynomial.X (auxArrowToVar e) * multilinAuxPath k p := rfl

@[simp, grind =] theorem multilinAuxPath_comp {a b c : AuxiliaryQuiver Q d}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    multilinAuxPath k (p.comp q) = multilinAuxPath k q * multilinAuxPath k p := by
  induction q with
  | nil => simp [_root_.Quiver.Path.comp]
  | cons q e ih => simp [_root_.Quiver.Path.comp_cons, ih, mul_assoc]

/-- `k`-linear evaluation of elements of `kQ^{(d)}` into `MvPolynomial (AuxArrowVar Q d) k`. -/
@[expose] noncomputable def multilinAuxElem :
    pathAlgebra k (AuxiliaryQuiver Q d) →ₗ[k] MvPolynomial (AuxArrowVar Q d) k :=
  liftLinear k fun x ↦ multilinAuxPath k x.2.2

theorem multilinAuxElem_def :
    multilinAuxElem (Q := Q) (d := d) k = liftLinear k fun x ↦ multilinAuxPath k x.2.2 := rfl

@[simp, grind =] theorem multilinAuxElem_ofPath
    (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) :
    multilinAuxElem k (ofPath x) = multilinAuxPath k x.2.2 := liftLinear_ofPath k _ x

private theorem shiftEndoPow_vertexIdempotent (d r : ℕ) {j : Fin (d + 1)} (hj : j.val + r ≤ d)
    (v : Q) :
    shiftEndoPow k Q d r (vertexIdempotent k (auxVertex j v)) =
      vertexIdempotent k (auxVertex ⟨j.val + r, by omega⟩ v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih (by omega),
      shiftEndo_vertexIdempotent_of_lt k Q d (by simp; omega)]
    exact congrArg (fun idx ↦ vertexIdempotent k (auxVertex idx v)) (Fin.ext (Nat.add_assoc ..))

private theorem shiftEndoPow_ofArrow (d r : ℕ) {j : Fin d} (hj : j.val + r < d) {s t : Q}
    (a : s ⟶ t) :
    shiftEndoPow k Q d r (ofArrow (auxArrow (d := d) j a)) =
      ofArrow (auxArrow (d := d) ⟨j.val + r, hj⟩ a) := by
  induction r with
  | zero =>
    rw [shiftEndoPow_zero]
    exact congrArg (fun idx ↦ ofArrow (auxArrow (d := d) idx a)) (Fin.ext (Nat.add_zero _).symm)
  | succ r ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih (by omega),
      shiftEndo_ofArrow_of_lt k Q d (by simp; omega)]
    exact congrArg (fun idx ↦ ofArrow (auxArrow (d := d) idx a)) (Fin.ext (Nat.add_assoc ..))

/-- Compatibility between `multilinAuxPath` on lifted paths and `PointModule.multilinPath`. -/
theorem multilinAuxPath_liftPath (d i : ℕ) {s t : Q} (p : _root_.Quiver.Path s t)
    (h : i + p.length ≤ d) :
    multilinAuxPath k (AuxiliaryQuiver.liftPath d i p h) = multilinPath k d i p := by
  have hltp_eq : ∀ (j₁ j₂ : ℕ) (hj : j₁ = j₂) {u v : Q} (r : _root_.Quiver.Path u v)
      (h₁ : j₁ + r.length ≤ d) (h₂ : j₂ + r.length ≤ d),
      AuxiliaryQuiver.liftTotalPath d j₁ ⟨u, v, r⟩ h₁ =
        AuxiliaryQuiver.liftTotalPath d j₂ ⟨u, v, r⟩ h₂ := by
    intro j₁ j₂ hj _ _ _ _ _; subst hj; rfl
  have hbridge : ∀ {u v : Q} (r : _root_.Quiver.Path u v) (hr : i + r.length ≤ d),
      multilinAuxPath k (AuxiliaryQuiver.liftPath d i r hr) =
        multilinAuxElem k (shiftEndoPow k Q d i (unwrapElement k Q d (ofPath ⟨u, v, r⟩))) := by
    intro u v r hr
    rw [unwrapElement_ofPath, unwrapPath_of_le k Q d (x := ⟨u, v, r⟩) (by dsimp; omega),
      shiftEndoPow_liftTotalPath k Q d 0 i ⟨u, v, r⟩ (by dsimp; omega),
      hltp_eq (0 + i) i (Nat.zero_add i) r _ hr,
      multilinAuxElem_ofPath, AuxiliaryQuiver.liftTotalPath_def]
  rw [hbridge p h]
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, unwrapElement_vertexIdempotent,
      shiftEndoPow_vertexIdempotent k d i (by dsimp at h ⊢; omega),
      vertexIdempotent_eq_ofPath, multilinAuxElem_ofPath, multilinAuxPath_nil,
      multilinPath_nil_of_le k (by simpa using h)]
  | @cons b c q a ih =>
    have hq : i + q.length ≤ d := by simp only [_root_.Quiver.Path.length_cons] at h; omega
    have hlt : i + q.length < d := by simp only [_root_.Quiver.Path.length_cons] at h; omega
    have hmul : (ofPath ⟨s, c, q.cons a⟩ : pathAlgebra k Q) = ofArrow a * ofPath ⟨s, b, q⟩ :=
      (ofArrow_mul_ofPath a q).symm
    have ha1 : (ofArrow a : pathAlgebra k Q) ∈ grade k Q 1 := by
      simpa [ofArrow_eq_ofPath] using ofPath_mem_grade (k := k) ⟨b, c, a.toPath⟩
    have hqm : (ofPath ⟨s, b, q⟩ : pathAlgebra k Q) ∈ grade k Q q.length :=
      ofPath_mem_grade ⟨s, b, q⟩
    rw [multilinPath_cons_of_le k q a h, ← ih hq,
      hmul, unwrapElement_mul_of_mem_grade k Q d ha1 hqm, map_mul,
      ← shiftEndoPow_add k Q d i q.length, unwrapElement_ofArrow k Q d (by omega) a,
      shiftEndoPow_ofArrow k d (i + q.length) (by simpa using hlt) a]
    let m : Fin d := ⟨i + q.length, hlt⟩
    let w := shiftEndoPow k Q d i (unwrapElement k Q d (ofPath ⟨s, b, q⟩))
    have hm_eq : (⟨(⟨0, by omega⟩ : Fin d).val + (i + q.length), by simpa using hlt⟩ : Fin d) =
        m := Fin.ext (Nat.zero_add _)
    rw [hm_eq]
    change multilinAuxElem k (ofArrow (auxArrow (d := d) m a) * w) =
      MvPolynomial.X (auxArrowVar m a) * multilinAuxElem k w
    have hw_eq : w = ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨s, b, q⟩ hq) := by
      dsimp only [w]
      rw [unwrapElement_ofPath, unwrapPath_of_le k Q d (x := ⟨s, b, q⟩) (by dsimp; omega),
        shiftEndoPow_liftTotalPath k Q d 0 i ⟨s, b, q⟩ (by dsimp; omega),
        hltp_eq (0 + i) i (Nat.zero_add i) q _ hq]
    have hvw : vertexIdempotent k (auxVertex m.castSucc b) * w = w := by
      rw [hw_eq, AuxiliaryQuiver.liftTotalPath_def]; dsimp only
      exact vertexIdempotent_mul_ofPath _
    have hcomp : ofArrow (auxArrow (d := d) m a) * w =
        ofPath ⟨auxVertex m.castSucc b, auxVertex m.succ c,
          _root_.Quiver.Path.nil.cons (auxArrow m a)⟩ *
        (vertexIdempotent k (auxVertex m.castSucc b) * w) := by
      rw [hvw, ofArrow_eq_ofPath]; rfl
    have hmult : ∀ (u₀ v₀ : AuxiliaryQuiver Q d) (p₀ : _root_.Quiver.Path u₀ v₀)
        (z : pathAlgebra k (AuxiliaryQuiver Q d)),
        multilinAuxElem k (ofPath ⟨u₀, v₀, p₀⟩ * (vertexIdempotent k u₀ * z)) =
          multilinAuxPath k p₀ * multilinAuxElem k (vertexIdempotent k u₀ * z) := by
      intro u₀ v₀ p₀ z
      induction z using induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
      | single x cs =>
        obtain ⟨s₀, t₀, q₀⟩ := x; rw [single_eq_smul_ofPath]
        by_cases hut : u₀ = t₀
        · subst hut
          simp only [mul_smul_comm, vertexIdempotent_mul_ofPath, ofPath_mul_ofPath_of_comp,
            map_smul, multilinAuxElem_ofPath, multilinAuxPath_comp]
        · simp [mul_smul_comm, vertexIdempotent_mul_ofPath_of_ne ⟨s₀, t₀, q₀⟩ hut]
    rw [hcomp, hmult, hvw, multilinAuxPath_cons, multilinAuxPath_nil, mul_one,
      auxArrowToVar_auxArrow]

/-- Concatenation formula for `TauCeti.PathAlgebra.multilinPath`. -/
theorem multilinPath_comp (d i : ℕ) {a b c : Q} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) (h : i + p.length + q.length ≤ d) :
    multilinPath k d i (p.comp q) = multilinPath k d (i + p.length) q * multilinPath k d i p := by
  induction q with
  | nil =>
    rw [_root_.Quiver.Path.comp_nil, multilinPath_nil_of_le k (by omega), one_mul]
  | cons q e ih =>
    have hqp : i + ((p.comp q).cons e).length ≤ d := by
      simp only [_root_.Quiver.Path.length_cons, _root_.Quiver.Path.length_comp] at h ⊢; omega
    rw [_root_.Quiver.Path.comp_cons, multilinPath_cons_of_le k (p.comp q) e hqp,
      multilinPath_cons_of_le k q e h,
      ih (by simp only [_root_.Quiver.Path.length_cons] at h; omega), mul_assoc]
    congr 2
    have hfin : (⟨i + (p.comp q).length,
          by simp only [_root_.Quiver.Path.length_cons] at hqp; omega⟩ : Fin d) =
        ⟨i + p.length + q.length,
          by simp only [_root_.Quiver.Path.length_cons] at h; omega⟩ :=
      Fin.ext (by simp [_root_.Quiver.Path.length_comp, Nat.add_assoc])
    exact congrArg (fun idx ↦ auxArrowVar idx e) hfin

variable (Q)

/-- Bridge between `TauCeti.PathAlgebra.multilinPoly` (1-indexed) and `shiftEndoPow` on
`unwrapElement` (0-indexed). -/
theorem multilinPoly_succ_eq_multilinAuxElem (d i : ℕ) (s : pathAlgebra k Q) :
    multilinPoly k Q d (i + 1) s =
      multilinAuxElem k (shiftEndoPow k Q d i (unwrapElement k Q d s)) := by
  induction s using induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [multilinPoly_ofPath, ite_eq_left (by omega), Nat.add_sub_cancel, unwrapElement_ofPath]
    by_cases h : i + x.2.2.length ≤ d
    · rw [unwrapPath_of_le k Q d (by omega), shiftEndoPow_liftTotalPath k Q d 0 i x (by omega),
        multilinAuxElem_ofPath]
      change _ = multilinAuxPath k (AuxiliaryQuiver.liftPath d (0 + i) x.2.2 (by omega))
      rw [multilinAuxPath_liftPath k d (0 + i) x.2.2 (by omega), Nat.zero_add]
    · rw [multilinPath_of_gt k x.2.2 (by omega)]
      by_cases hlen : x.2.2.length ≤ d
      · rw [unwrapPath_of_le k Q d hlen,
          shiftEndoPow_ofPath_eq_zero_of_lt k Q d
            (by rw [AuxiliaryQuiver.liftTotalPath_def]; simp; omega),
          map_zero]
      · rw [unwrapPath_of_gt k Q d (by omega), map_zero, map_zero]

/-- Bridge between `topMultilinPoly` and `multilinAuxElem` of `unwrapElement`. -/
theorem topMultilinPoly_eq_multilinAuxElem (d : ℕ) (s : pathAlgebra k Q) :
    topMultilinPoly k Q d s = multilinAuxElem k (unwrapElement k Q d s) := by
  rw [topMultilinPoly_def, show (1 : ℕ) = 0 + 1 from rfl, multilinPoly_succ_eq_multilinAuxElem,
    shiftEndoPow_zero]; rfl

@[grind =] theorem multilinPoly_succ_ofArrow (d i : ℕ) (hi : i < d) {s t : Q} (a : s ⟶ t) :
    multilinPoly k Q d (i + 1) (ofArrow a) = MvPolynomial.X (auxArrowVar ⟨i, hi⟩ a) := by
  rw [ofArrow_eq_ofPath, multilinPoly_ofPath, ite_eq_left (by omega), Nat.add_sub_cancel]
  change multilinPath k d i (_root_.Quiver.Path.nil.cons a) = _
  rw [multilinPath_cons_of_le k _ a (by simpa using Nat.succ_le_of_lt hi),
    multilinPath_nil_of_le k (by omega), mul_one]; rfl

theorem multilinPoly_succ_ofArrow_mul_vertex (d i r : ℕ) {a b : Q} (e : a ⟶ b) (hp : i + r < d)
    {w : pathAlgebra k Q} (hw : w ∈ grade k Q r) :
    multilinPoly k Q d (i + 1) (ofArrow e * (vertexIdempotent k a * w)) =
      MvPolynomial.X (auxArrowVar ⟨i + r, hp⟩ e) *
        multilinPoly k Q d (i + 1) (vertexIdempotent k a * w) := by
  rw [grade_eq_span_range] at hw; induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨s, t, q⟩, hlen⟩, rfl⟩ := hy; dsimp only at hlen; subst hlen
    by_cases hat : a = t
    · subst hat; rw [vertexIdempotent_mul_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
        multilinPoly_ofPath, multilinPoly_ofPath, ite_eq_left (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel, multilinPath_comp k d i q e.toPath (by simp; omega)]
      congr 1
      change multilinPath k d (i + q.length) (_root_.Quiver.Path.nil.cons e) = _
      rw [multilinPath_cons_of_le k _ e (by simp; omega), multilinPath_nil_of_le k (by omega),
        mul_one]; rfl
    · rw [vertexIdempotent_mul_ofPath_of_ne ⟨s, t, q⟩ hat]; simp
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
  | smul _ _ _ ih => simp only [mul_smul_comm, map_smul, ih]

theorem multilinPoly_succ_vertex_mul_ofArrow (d i r : ℕ) {a b : Q} (e : a ⟶ b)
    (hp : i + 1 + r ≤ d) {w : pathAlgebra k Q} (hw : w ∈ grade k Q r) :
    multilinPoly k Q d (i + 1) ((w * vertexIdempotent k b) * ofArrow e) =
      multilinPoly k Q d (i + 2) (w * vertexIdempotent k b) *
        MvPolynomial.X (auxArrowVar ⟨i, by omega⟩ e) := by
  rw [grade_eq_span_range] at hw; induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨s, t, q⟩, hlen⟩, rfl⟩ := hy; dsimp only at hlen; subst hlen
    by_cases hbs : b = s
    · subst hbs; rw [ofPath_mul_vertexIdempotent, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp,
        multilinPoly_ofPath, multilinPoly_ofPath, ite_eq_left (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel, show i + 2 - 1 = i + 1 by omega,
        multilinPath_comp k d i e.toPath q (by simp; omega)]
      congr 1
      change multilinPath k d i (_root_.Quiver.Path.nil.cons e) = _
      rw [multilinPath_cons_of_le k _ e (by simp; omega), multilinPath_nil_of_le k (by omega),
        mul_one]; rfl
    · rw [ofPath_mul_vertexIdempotent_of_ne ⟨s, t, q⟩ hbs]; simp
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | smul _ _ _ ih => simp only [smul_mul_assoc, map_smul, ih]

/-- Vertex-block decomposition of any `f : pathAlgebra k Q` over its finite support endpoints. -/
theorem sum_vertexIdempotent_mul_mul_vertexIdempotent [DecidableEq Q] (f : pathAlgebra k Q) :
    ∑ st ∈ ((pathAlgebraBasis k Q).repr f).support.image (fun p ↦ (p.1, p.2.1)),
      vertexIdempotent k st.2 * f * vertexIdempotent k st.1 = f := by
  have hf : f = ∑ p ∈ ((pathAlgebraBasis k Q).repr f).support,
      single p (((pathAlgebraBasis k Q).repr f) p) := by
    conv_lhs => rw [← (pathAlgebraBasis k Q).linearCombination_repr f]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [coe_pathAlgebraBasis, ← single_eq_smul_ofPath]
  have hterm : ∀ st : Q × Q, vertexIdempotent k st.2 * f * vertexIdempotent k st.1 =
      ∑ p ∈ ((pathAlgebraBasis k Q).repr f).support,
        vertexIdempotent k st.2 * single p (((pathAlgebraBasis k Q).repr f) p) *
          vertexIdempotent k st.1 := fun st ↦ by
    conv_lhs => rw [hf]
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun st _ ↦ hterm st), Finset.sum_comm]; conv_rhs => rw [hf]
  refine Finset.sum_congr rfl fun p hp ↦ (Finset.sum_eq_single (p.1, p.2.1) ?_
    (fun h ↦ absurd (Finset.mem_image_of_mem _ hp) h)).trans
    (by rw [vertexIdempotent_mul_single, single_mul_vertexIdempotent])
  intro st _ hne; by_cases h2 : st.2 = p.2.1
  · rw [h2, vertexIdempotent_mul_single, single_eq_smul_ofPath, smul_mul_assoc,
      ofPath_mul_vertexIdempotent_of_ne p (fun h1 ↦ hne (Prod.ext h1 h2)), smul_zero]
  · rw [single_eq_smul_ofPath, mul_smul_comm, vertexIdempotent_mul_ofPath_of_ne p h2]; simp

/-- Vertex torus gauge scaling `(g • u)(m, a) = g(m+1, t) * u(m, a) * g(m, s)⁻¹`. -/
@[expose] def torusScale {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommRing R]
    (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R) : AuxArrowVar Q d → R :=
  fun v ↦ (g (auxVertex v.step.succ v.tgt)).val * u v * (g (auxVertex v.step.castSucc v.src)).inv

theorem torusScale_def {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommRing R]
    (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R) : torusScale g u = fun v ↦
      (g (auxVertex v.step.succ v.tgt)).val * u v * (g (auxVertex v.step.castSucc v.src)).inv :=
  rfl

@[simp, grind =] theorem torusScale_val {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*}
    [CommRing R] (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R)
    (v : AuxArrowVar Q d) : torusScale g u v =
      (g (auxVertex v.step.succ v.tgt)).val * u v * (g (auxVertex v.step.castSucc v.src)).inv := rfl

@[simp, grind =] theorem torusScale_apply {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*}
    [CommRing R] (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R)
    (m : Fin d) {s t : Q} (a : s ⟶ t) : torusScale g u (auxArrowVar m a) =
      (g (auxVertex m.succ t)).val * u (auxArrowVar m a) * (g (auxVertex m.castSucc s)).inv := rfl

@[simp, grind =] theorem torusScale_one {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*}
    [CommRing R] (u : AuxArrowVar Q d → R) : torusScale (1 : AuxiliaryQuiver Q d → Rˣ) u = u := by
  funext v; simp [torusScale]

@[simp, grind =] theorem torusScale_mul {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*}
    [CommRing R] (g₁ g₂ : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R) :
    torusScale (g₁ * g₂) u = torusScale g₁ (torusScale g₂ u) := by
  funext v
  change (g₁ _).val * (g₂ _).val * u v * ((g₂ _).inv * (g₁ _).inv) =
    (g₁ _).val * ((g₂ _).val * u v * (g₂ _).inv) * (g₁ _).inv; ring

/-- Evaluation of `multilinAuxPath` under torus gauge scaling telescopes to endpoint units. -/
theorem eval₂_torusScale_multilinAuxPath {R : Type*} [CommRing R] (c : k →+* R)
    (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R)
    {a b : AuxiliaryQuiver Q d} (p : _root_.Quiver.Path a b) :
    MvPolynomial.eval₂Hom c (torusScale g u) (multilinAuxPath k p) =
      (g b).val * MvPolynomial.eval₂Hom c u (multilinAuxPath k p) * (g a).inv := by
  induction p with
  | nil => simp
  | @cons mid b' p e ih =>
    rw [multilinAuxPath_cons, map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      ih]
    let m : Fin d := (auxArrowToVar e).step
    have hmid : auxVertex m.castSucc (auxArrowToVar e).src = mid := by
      ext <;> simp [m, auxArrowToVar]
    have hb' : auxVertex m.succ (auxArrowToVar e).tgt = b' :=
      AuxiliaryQuiver.ext (Fin.ext e.1.down) rfl
    change ((g (auxVertex m.succ (auxArrowToVar e).tgt)).val * u (auxArrowToVar e) *
        (g (auxVertex m.castSucc (auxArrowToVar e).src)).inv) *
        ((g mid).val * MvPolynomial.eval₂Hom c u (multilinAuxPath k p) * (g a).inv) = _
    rw [hmid, hb']
    calc (g b').val * u (auxArrowToVar e) * (g mid).inv *
          ((g mid).val * MvPolynomial.eval₂Hom c u (multilinAuxPath k p) * (g a).inv)
        = (g b').val * u (auxArrowToVar e) * ((g mid).inv * (g mid).val) *
            MvPolynomial.eval₂Hom c u (multilinAuxPath k p) * (g a).inv := by ring
      _ = _ := by rw [Units.inv_val, mul_one, mul_assoc _ (u (auxArrowToVar e))]

theorem eval₂_torusScale_multilinPoly_succ_vertex {R : Type*} [CommRing R] (c : k →+* R)
    (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R)
    {r i : ℕ} (hri : r + i ≤ d) (s t : Q) {f : pathAlgebra k Q} (hf : f ∈ grade k Q r) :
    MvPolynomial.eval₂Hom c (torusScale g u)
        (multilinPoly k Q d (i + 1) (vertexIdempotent k t * f * vertexIdempotent k s)) =
      (g (auxVertex ⟨i + r, by omega⟩ t)).val * MvPolynomial.eval₂Hom c u
          (multilinPoly k Q d (i + 1) (vertexIdempotent k t * f * vertexIdempotent k s)) *
        (g (auxVertex ⟨i, by omega⟩ s)).inv := by
  rw [grade_eq_span_range] at hf; induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨a, b, p⟩, hlen⟩, rfl⟩ := hy; dsimp only at hlen; subst hlen
    by_cases htb : t = b
    · subst htb; by_cases hsa : s = a
      · subst hsa; rw [vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent,
          multilinPoly_ofPath, ite_eq_left (by omega), Nat.add_sub_cancel,
          ← multilinAuxPath_liftPath k d i p (by omega)]
        exact eval₂_torusScale_multilinAuxPath k Q c g u (AuxiliaryQuiver.liftPath d i p (by omega))
      · rw [vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent_of_ne ⟨a, t, p⟩ hsa]; simp
    · rw [vertexIdempotent_mul_ofPath_of_ne ⟨a, b, p⟩ htb]; simp
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, add_mul, map_add, ih₁, ih₂]
  | smul _ _ _ ih =>
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval₂Hom_C, ih]; ring

theorem mul_mem_grade_of_mem_grade {m n : ℕ} {x y : pathAlgebra k Q}
    (hx : x ∈ grade k Q m) (hy : y ∈ grade k Q n) : x * y ∈ grade k Q (m + n) := by
  rw [grade_eq_span_range] at hx hy; induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨p, hp⟩, rfl⟩ := ha; induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨q, hq⟩, rfl⟩ := hb
      simpa only [hp, hq] using ofPath_mul_ofPath_mem_grade (k := k) p q
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

theorem vertex_mul_mem_grade {r : ℕ} {f : pathAlgebra k Q} (hf : f ∈ grade k Q r)
    (s t : Q) : vertexIdempotent k t * f * vertexIdempotent k s ∈ grade k Q r := by
  have h1 : vertexIdempotent k t * f ∈ grade k Q r := by
    simpa only [zero_add] using
      mul_mem_grade_of_mem_grade k Q (vertexIdempotent_mem_grade_zero t) hf
  simpa only [add_zero] using mul_mem_grade_of_mem_grade k Q h1 (vertexIdempotent_mem_grade_zero s)

end Multilinearization

section MultilinIdeal

variable (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q] (d : ℕ)

/-- The `d`-th multilinearization ideal of a two-sided ideal `I` of `kQ`, generated by
`multilinPoly k Q d (i + 1) f` for `f ∈ I ∩ grade k Q r` with `r + i ≤ d`. -/
@[expose] noncomputable def multilinIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) :
    Ideal (MvPolynomial (AuxArrowVar Q d) k) :=
  Ideal.span {p | ∃ (r i : ℕ) (f : pathAlgebra k Q),
    f ∈ I ∧ f ∈ grade k Q r ∧ r + i ≤ d ∧ p = multilinPoly k Q d (i + 1) f}

theorem multilinIdeal_def (I : TwoSidedIdeal (pathAlgebra k Q)) :
    multilinIdeal k Q d I = Ideal.span {p | ∃ (r i : ℕ) (f : pathAlgebra k Q),
      f ∈ I ∧ f ∈ grade k Q r ∧ r + i ≤ d ∧ p = multilinPoly k Q d (i + 1) f} := rfl

theorem multilinPoly_succ_mem_multilinIdeal {I : TwoSidedIdeal (pathAlgebra k Q)} {r : ℕ} (i : ℕ)
    {f : pathAlgebra k Q} (hfI : f ∈ I) (hfr : f ∈ grade k Q r) :
    multilinPoly k Q d (i + 1) f ∈ multilinIdeal k Q d I := by
  by_cases hri : r + i ≤ d
  · exact Ideal.subset_span ⟨r, i, f, hfI, hfr, hri, rfl⟩
  · rw [multilinPoly_succ_eq_multilinAuxElem,
      shiftEndoPow_unwrapElement_eq_zero_of_lt k Q d (by omega) hfr, map_zero]
    exact Ideal.zero_mem _

/-- Every single-relation `TauCeti.PathAlgebra.multilinIdeal k Q d r s` (`s ∈ I ∩ grade k Q r`)
is contained in `multilinIdeal k Q d I`. -/
theorem pathAlgebra_multilinIdeal_le {I : TwoSidedIdeal (pathAlgebra k Q)} {r : ℕ}
    {s : pathAlgebra k Q} (hsI : s ∈ I) (hsr : s ∈ grade k Q r) :
    TauCeti.PathAlgebra.multilinIdeal k Q d r s ≤ multilinIdeal k Q d I := by
  rw [TauCeti.PathAlgebra.multilinIdeal_def, Ideal.span_le]
  rintro _ ⟨i, hi, _, rfl⟩
  rw [show i = (i - 1) + 1 by omega]
  exact multilinPoly_succ_mem_multilinIdeal k Q d (i - 1) hsI hsr

theorem eval₂Hom_multilinIdeal_eq_zero_iff {I : TwoSidedIdeal (pathAlgebra k Q)} {R : Type*}
    [CommRing R] (c : k →+* R) (u : AuxArrowVar Q d → R) :
    (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0) ↔
      ∀ (r i : ℕ) (f : pathAlgebra k Q), f ∈ I → f ∈ grade k Q r → r + i ≤ d →
        MvPolynomial.eval₂Hom c u (multilinPoly k Q d (i + 1) f) = 0 := by
  refine ⟨fun h r i f hfI hfr _ ↦ h _ (multilinPoly_succ_mem_multilinIdeal k Q d i hfI hfr),
    fun h p hp ↦ ?_⟩
  rw [multilinIdeal_def] at hp; induction hp using Submodule.span_induction with
  | mem q hq => obtain ⟨r, i, f, hfI, hfr, hri, rfl⟩ := hq; exact h r i f hfI hfr hri
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [smul_eq_mul, map_mul, ih, mul_zero]

/-- Annihilation of `multilinIdeal k Q d I` is invariant under vertex torus gauge scaling. -/
theorem eval₂Hom_torusScale_multilinIdeal_eq_zero {I : TwoSidedIdeal (pathAlgebra k Q)} {R : Type*}
    [CommRing R] (c : k →+* R) (g : AuxiliaryQuiver Q d → Rˣ) (u : AuxArrowVar Q d → R)
    (hu : ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0) :
    ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c (torusScale g u) p = 0 := by
  rw [eval₂Hom_multilinIdeal_eq_zero_iff] at hu ⊢; intro r i f hfI hfr hri; classical
  rw [← sum_vertexIdempotent_mul_mul_vertexIdempotent k Q f, map_sum, map_sum]
  exact Finset.sum_eq_zero fun st _ ↦ by
    rw [eval₂_torusScale_multilinPoly_succ_vertex k Q c g u hri st.1 st.2 hfr,
      hu r i _ (I.mul_mem_right _ _ (I.mul_mem_left _ _ hfI))
        (vertex_mul_mem_grade k Q hfr st.1 st.2) hri, mul_zero, zero_mul]

private theorem torusGaugeAlgHom_comp (g₁ g₂ : AuxiliaryQuiver Q d → kˣ) (h : g₁ * g₂ = 1) :
    (MvPolynomial.aeval (torusScale (fun v ↦ Units.map MvPolynomial.C.toMonoidHom (g₁ v))
        MvPolynomial.X)).comp (MvPolynomial.aeval (torusScale (fun v ↦
        Units.map MvPolynomial.C.toMonoidHom (g₂ v)) MvPolynomial.X)) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext; intro v
  simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
    torusScale_def, map_mul]
  change MvPolynomial.aeval _ (MvPolynomial.C (g₂ _).val) *
    (MvPolynomial.C (g₁ _).val * MvPolynomial.X v * MvPolynomial.C (g₁ _).inv) *
    MvPolynomial.aeval _ (MvPolynomial.C (g₂ _).inv) = MvPolynomial.X v
  simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have h1 : (g₂ (auxVertex v.step.succ v.tgt)).val *
      (g₁ (auxVertex v.step.succ v.tgt)).val = 1 := by
    rw [mul_comm]; exact congrArg (fun f : AuxiliaryQuiver Q d → kˣ ↦ (f _).val) h
  have h2 : (g₁ (auxVertex v.step.castSucc v.src)).inv *
      (g₂ (auxVertex v.step.castSucc v.src)).inv = 1 := by
    rw [mul_comm]; exact congrArg (fun f : AuxiliaryQuiver Q d → kˣ ↦ (f _).inv) h
  have hring : ∀ a₁ a₂ b₁ b₂ x : MvPolynomial (AuxArrowVar Q d) k,
      a₁ * a₂ = 1 → b₁ * b₂ = 1 → a₁ * (a₂ * x * b₁) * b₂ = x := fun a₁ a₂ b₁ b₂ x ha hb ↦ by
    calc a₁ * (a₂ * x * b₁) * b₂ = (a₁ * a₂) * x * (b₁ * b₂) := by ring
      _ = x := by rw [ha, hb, one_mul, mul_one]
  exact hring _ _ _ _ _ (by rw [← map_mul, h1, map_one]) (by rw [← map_mul, h2, map_one])

/-- The `k`-algebra gauge automorphism of `k[AuxArrowVar Q d]` induced by `g : Q^{(d)}_0 → kˣ`. -/
noncomputable def torusGaugeAlgEquiv (g : AuxiliaryQuiver Q d → kˣ) :
    MvPolynomial (AuxArrowVar Q d) k ≃ₐ[k] MvPolynomial (AuxArrowVar Q d) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (torusScale (fun v ↦ Units.map MvPolynomial.C.toMonoidHom (g v))
      MvPolynomial.X))
    (MvPolynomial.aeval (torusScale (fun v ↦ Units.map MvPolynomial.C.toMonoidHom (g⁻¹ v))
      MvPolynomial.X))
    (torusGaugeAlgHom_comp k Q d g g⁻¹ (mul_inv_cancel g))
    (torusGaugeAlgHom_comp k Q d g⁻¹ g (inv_mul_cancel g))

@[simp, grind =] theorem torusGaugeAlgEquiv_X (g : AuxiliaryQuiver Q d → kˣ)
    (m : Fin d) {s t : Q} (a : s ⟶ t) :
    torusGaugeAlgEquiv k Q d g (MvPolynomial.X (auxArrowVar m a)) =
      MvPolynomial.C (g (auxVertex m.succ t)).val * MvPolynomial.X (auxArrowVar m a) *
        MvPolynomial.C (g (auxVertex m.castSucc s)).inv := by simp [torusGaugeAlgEquiv, torusScale]

/-- `multilinIdeal k Q d I` is invariant under every vertex torus gauge automorphism. -/
theorem torusGaugeAlgEquiv_mem_multilinIdeal {I : TwoSidedIdeal (pathAlgebra k Q)}
    (g : AuxiliaryQuiver Q d → kˣ) {p : MvPolynomial (AuxArrowVar Q d) k}
    (hp : p ∈ multilinIdeal k Q d I) :
    torusGaugeAlgEquiv k Q d g p ∈ multilinIdeal k Q d I := by
  let qm := Ideal.Quotient.mk (multilinIdeal k Q d I); rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hcomp : qm.comp (torusGaugeAlgEquiv k Q d g).toAlgHom.toRingHom =
      MvPolynomial.eval₂Hom (qm.comp MvPolynomial.C)
        (torusScale (fun v ↦ Units.map (qm.comp MvPolynomial.C).toMonoidHom (g v))
          (qm ∘ MvPolynomial.X)) := by
    apply MvPolynomial.ringHom_ext' <;> [ext r; intro v] <;> simp [torusGaugeAlgEquiv, torusScale]
  have hid : MvPolynomial.eval₂Hom (qm.comp MvPolynomial.C) (qm ∘ MvPolynomial.X) = qm := by
    apply MvPolynomial.ringHom_ext' <;> simp
  exact (congrFun (congrArg DFunLike.coe hcomp) p).trans
    (eval₂Hom_torusScale_multilinIdeal_eq_zero k Q d _ _ _
      (fun r hr ↦ by rw [hid]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hr) p hp)

private theorem multilinAuxElem_ofPath_mul_vertex {a b : AuxiliaryQuiver Q d}
    (p : _root_.Quiver.Path a b) (w : pathAlgebra k (AuxiliaryQuiver Q d)) :
    multilinAuxElem k (ofPath ⟨a, b, p⟩ * (vertexIdempotent k a * w)) =
      multilinAuxPath k p * multilinAuxElem k (vertexIdempotent k a * w) := by
  induction w using induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
  | single x cs =>
    obtain ⟨s, t, q⟩ := x; rw [single_eq_smul_ofPath]
    by_cases hat : a = t
    · subst hat; simp only [mul_smul_comm, vertexIdempotent_mul_ofPath, ofPath_mul_ofPath_of_comp,
        map_smul, multilinAuxElem_ofPath, multilinAuxPath_comp]
    · simp [mul_smul_comm, vertexIdempotent_mul_ofPath_of_ne ⟨s, t, q⟩ hat]

private theorem multilinAuxElem_vertex_mul_ofPath {a b : AuxiliaryQuiver Q d}
    (p : _root_.Quiver.Path a b) (w : pathAlgebra k (AuxiliaryQuiver Q d)) :
    multilinAuxElem k ((w * vertexIdempotent k b) * ofPath ⟨a, b, p⟩) =
      multilinAuxElem k (w * vertexIdempotent k b) * multilinAuxPath k p := by
  induction w using induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | single x cs =>
    obtain ⟨s, t, q⟩ := x; rw [single_eq_smul_ofPath]
    by_cases hbs : b = s
    · subst hbs; simp only [smul_mul_assoc, ofPath_mul_vertexIdempotent, ofPath_mul_ofPath_of_comp,
        map_smul, multilinAuxElem_ofPath, multilinAuxPath_comp]
    · simp [smul_mul_assoc, ofPath_mul_vertexIdempotent_of_ne ⟨s, t, q⟩ hbs]

private theorem eval₂Hom_multilinAuxElem_vertex_of_mem_span
    {G : Set (pathAlgebra k (AuxiliaryQuiver Q d))} {R : Type*} [CommRing R] (c : k →+* R)
    (u : AuxArrowVar Q d → R)
    (hG : ∀ y ∈ G, ∀ a b : AuxiliaryQuiver Q d, MvPolynomial.eval₂Hom c u
      (multilinAuxElem k (vertexIdempotent k b * y * vertexIdempotent k a)) = 0) :
    ∀ y ∈ TwoSidedIdeal.span G, ∀ a b : AuxiliaryQuiver Q d, MvPolynomial.eval₂Hom c u
      (multilinAuxElem k (vertexIdempotent k b * y * vertexIdempotent k a)) = 0 := by
  intro y hy; induction hy using TwoSidedIdeal.span_induction with
  | mem y hy => exact hG y hy
  | zero => intro _ _; simp
  | add _ _ _ _ ih₁ ih₂ => intro a b; simp only [mul_add, add_mul, map_add, ih₁, ih₂, add_zero]
  | neg _ _ ih => intro a b; simp only [mul_neg, neg_mul, map_neg, ih, neg_zero]
  | left_absorb z w _ ih =>
    intro a b; induction z using induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [add_mul, mul_add, map_add, ih₁, ih₂, add_zero]
    | single p cs =>
      obtain ⟨v₁, v₂, q⟩ := p; by_cases hbv : b = v₂
      · subst hbv
        have h1 : vertexIdempotent k b * (single ⟨v₁, b, q⟩ cs * w) * vertexIdempotent k a =
            cs • (ofPath ⟨v₁, b, q⟩ * (vertexIdempotent k v₁ * (w * vertexIdempotent k a))) := by
          rw [← mul_assoc (vertexIdempotent k b), single_eq_smul_ofPath, mul_smul_comm,
            vertexIdempotent_mul_ofPath, smul_mul_assoc, smul_mul_assoc]; congr 1
          conv_lhs => rw [← ofPath_mul_vertexIdempotent q]
          simp only [mul_assoc]
        rw [h1, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
          multilinAuxElem_ofPath_mul_vertex k Q d q, map_mul, ← mul_assoc,
          ← mul_assoc (vertexIdempotent k v₁), ih a v₁, mul_zero]
      · simp [← mul_assoc, single_eq_smul_ofPath, mul_smul_comm,
          vertexIdempotent_mul_ofPath_of_ne ⟨v₁, v₂, q⟩ hbv]
  | right_absorb z w _ ih =>
    intro a b; induction z using induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [mul_add, add_mul, map_add, ih₁, ih₂, add_zero]
    | single p cs =>
      obtain ⟨v₁, v₂, q⟩ := p; by_cases hav : a = v₁
      · subst hav
        have h1 : vertexIdempotent k b * (w * single ⟨a, v₂, q⟩ cs) * vertexIdempotent k a =
            cs • (((vertexIdempotent k b * w) * vertexIdempotent k v₂) * ofPath ⟨a, v₂, q⟩) := by
          rw [mul_assoc, mul_assoc, single_mul_vertexIdempotent, single_eq_smul_ofPath,
            mul_smul_comm, mul_smul_comm]; congr 1
          conv_lhs => rw [← vertexIdempotent_mul_ofPath q]
          simp only [mul_assoc]
        rw [h1, map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
          multilinAuxElem_vertex_mul_ofPath k Q d q, map_mul, ih v₂ b, zero_mul, mul_zero]
      · simp [mul_assoc, single_eq_smul_ofPath, smul_mul_assoc,
          ofPath_mul_vertexIdempotent_of_ne ⟨v₁, v₂, q⟩ hav]

private theorem vertex_mul_shiftEndoPow_unwrapElement {r i : ℕ} (hri : r + i ≤ d)
    {f : pathAlgebra k Q} (hfr : f ∈ grade k Q r) (a b : AuxiliaryQuiver Q d) :
    vertexIdempotent k b * shiftEndoPow k Q d i (unwrapElement k Q d f) * vertexIdempotent k a =
      if a.level.val = i ∧ b.level.val = i + r then
        shiftEndoPow k Q d i (unwrapElement k Q d
          (vertexIdempotent k b.vertex * f * vertexIdempotent k a.vertex))
      else 0 := by
  rw [grade_eq_span_range] at hfr; induction hfr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨s, t, p⟩, hlen⟩, rfl⟩ := hy; dsimp only at hlen; subst hlen
    have hp : (⟨s, t, p⟩ : TauCeti.Quiver.TotalPath Q).2.2.length = p.length := rfl
    rw [unwrapElement_ofPath, unwrapPath_of_le k Q d (by rw [hp]; omega),
      shiftEndoPow_liftTotalPath k Q d 0 i ⟨s, t, p⟩ (by rw [hp]; omega)]
    let x := AuxiliaryQuiver.liftTotalPath d (0 + i) ⟨s, t, p⟩ (by rw [hp]; omega)
    have hx := AuxiliaryQuiver.liftTotalPath_def d (0 + i) ⟨s, t, p⟩ (by rw [hp]; omega)
    by_cases hbt : b = x.2.1
    · by_cases has : a = x.1
      · have hlev : a.level.val = i ∧ b.level.val = i + p.length := by
          rw [has, hbt]; dsimp only [x]; rw [hx]; exact ⟨by simp, by simp⟩
        have hbv : b.vertex = t := by rw [hbt]; rfl
        have hav : a.vertex = s := by rw [has]; rfl
        rw [ite_eq_left hlev, hbv, hav, hbt, has, vertexIdempotent_mul_ofPath,
          ofPath_mul_vertexIdempotent, vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent,
          unwrapElement_ofPath, unwrapPath_of_le k Q d (by rw [hp]; omega),
          shiftEndoPow_liftTotalPath k Q d 0 i ⟨s, t, p⟩ (by rw [hp]; omega)]
      · rw [hbt, vertexIdempotent_mul_ofPath, ofPath_mul_vertexIdempotent_of_ne x has]
        split_ifs with hlev
        · have hav : a.vertex ≠ s := fun hv ↦ has (AuxiliaryQuiver.ext (Fin.ext (by
            dsimp only [x]; rw [hx]; simp [hlev.1])) hv)
          rw [mul_assoc, ofPath_mul_vertexIdempotent_of_ne ⟨s, t, p⟩ hav]; simp
        · rfl
    · rw [vertexIdempotent_mul_ofPath_of_ne x hbt, zero_mul]
      split_ifs with hlev
      · have hbv : b.vertex ≠ t := fun hv ↦ hbt (AuxiliaryQuiver.ext (Fin.ext (by
          dsimp only [x]; rw [hx]; simp [hlev.2])) hv)
        rw [vertexIdempotent_mul_ofPath_of_ne ⟨s, t, p⟩ hbv]; simp
      · rfl
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, add_mul, map_add, ih₁, ih₂]; split_ifs <;> simp
  | smul _ _ _ ih => simp only [mul_smul_comm, smul_mul_assoc, map_smul, ih]; split_ifs <;> simp

/-- Annihilation of `multilinIdeal k Q d I` is equivalent to vertex-block annihilation of
`unwrapIdeal k Q d I` in `kQ^{(d)}`. -/
theorem eval₂Hom_multilinIdeal_eq_zero_iff_unwrapIdeal {I : TwoSidedIdeal (pathAlgebra k Q)}
    {R : Type*} [CommRing R] (c : k →+* R) (u : AuxArrowVar Q d → R) :
    (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0) ↔
      ∀ y ∈ unwrapIdeal k Q d I, ∀ a b : AuxiliaryQuiver Q d, MvPolynomial.eval₂Hom c u
        (multilinAuxElem k (vertexIdempotent k b * y * vertexIdempotent k a)) = 0 := by
  constructor
  · intro h; rw [unwrapIdeal_def]
    refine eval₂Hom_multilinAuxElem_vertex_of_mem_span k Q d c u ?_
    rintro _ ⟨r, i, f, hfI, hfr, hri, rfl⟩ a b
    rw [vertex_mul_shiftEndoPow_unwrapElement k Q d hri hfr a b]
    split_ifs
    · rw [← multilinPoly_succ_eq_multilinAuxElem]
      exact h _ (multilinPoly_succ_mem_multilinIdeal k Q d i
        (I.mul_mem_right _ _ (I.mul_mem_left _ _ hfI)) (vertex_mul_mem_grade k Q hfr _ _))
    · simp
  · intro h; rw [eval₂Hom_multilinIdeal_eq_zero_iff]; intro r i f hfI hfr _; classical
    rw [multilinPoly_succ_eq_multilinAuxElem,
      ← sum_vertexIdempotent_mul_mul_vertexIdempotent k (AuxiliaryQuiver Q d)
        (shiftEndoPow k Q d i (unwrapElement k Q d f)), map_sum, map_sum]
    exact Finset.sum_eq_zero fun st _ ↦ h _
      (shiftEndoPow_unwrapElement_mem_unwrapIdeal k Q d i hfI hfr) st.1 st.2

/-- Generating-set reduction for `multilinIdeal k Q d I` when `I = TwoSidedIdeal.span S` with
homogeneous `S`. -/
theorem eval₂Hom_multilinIdeal_eq_zero_of_span {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n, s ∈ grade k Q n) {R : Type*} [CommRing R] (c : k →+* R)
    (u : AuxArrowVar Q d → R)
    (hgen : ∀ s ∈ S, ∀ n, s ∈ grade k Q n → ∀ i, n + i ≤ d → ∀ a b : Q, MvPolynomial.eval₂Hom c u
      (multilinPoly k Q d (i + 1) (vertexIdempotent k b * s * vertexIdempotent k a)) = 0) :
    ∀ p ∈ multilinIdeal k Q d I, MvPolynomial.eval₂Hom c u p = 0 := by
  rw [eval₂Hom_multilinIdeal_eq_zero_iff_unwrapIdeal, unwrapIdeal_eq_span_of_eq_span k Q d hI hS]
  refine eval₂Hom_multilinAuxElem_vertex_of_mem_span k Q d c u ?_
  rintro _ ⟨n, i, s, hsS, hsn, hni, rfl⟩ a b
  rw [vertex_mul_shiftEndoPow_unwrapElement k Q d hni hsn a b]
  split_ifs
  · rw [← multilinPoly_succ_eq_multilinAuxElem]
    exact hgen s hsS n hsn i hni a.vertex b.vertex
  · simp

end MultilinIdeal

/-! ### 2. Quasi-Affine Point Schemes, Functor of Points, and Point Stacks -/

section PointSchemes

variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q]

/-- The affine representation scheme `R_{Q^{(d)}} = Spec k[AuxArrowVar Q d]`. -/
noncomputable abbrev auxRepScheme (d : ℕ) : Scheme.{u} :=
  Spec (.of (MvPolynomial (AuxArrowVar Q d) k))

/-- Structure morphism `R_{Q^{(d)}} ⟶ Spec k`. -/
noncomputable def auxRepToSpec (d : ℕ) : auxRepScheme k Q d ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- Closed subscheme `Spec (k[AuxArrowVar Q d] ⧸ J)` cut out by an ideal `J`. -/
noncomputable abbrev relQuotScheme {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k)) :
    Scheme.{u} := Spec (.of (MvPolynomial (AuxArrowVar Q d) k ⧸ J))

/-- Closed immersion `Spec (k[AuxArrowVar Q d] ⧸ J) ⟶ R_{Q^{(d)}}`. -/
noncomputable def relQuotToRep {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k)) :
    relQuotScheme k Q J ⟶ auxRepScheme k Q d := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))

/-- The closed relation subscheme `R_{Q^{(d)}, I^{(d)}}`. -/
noncomputable abbrev auxRelScheme (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) : Scheme.{u} :=
  relQuotScheme k Q (multilinIdeal k Q d I)

/-- Open subset of `R_{Q^{(d)}}` where incoming arrows at `(m, j)` do not all vanish. -/
noncomputable def inStepOpen (d : ℕ) (m : Fin d) (j : Q) : (auxRepScheme k Q d).Opens :=
  ⟨(PrimeSpectrum.zeroLocus {p | ∃ (s : Q) (a : s ⟶ j), p = MvPolynomial.X (auxArrowVar m a)})ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- Open subset of `R_{Q^{(d)}}` where outgoing arrows at `(m, j)` do not all vanish. -/
noncomputable def outStepOpen (d : ℕ) (m : Fin d) (j : Q) : (auxRepScheme k Q d).Opens :=
  ⟨(PrimeSpectrum.zeroLocus {p | ∃ (t : Q) (a : j ⟶ t), p = MvPolynomial.X (auxArrowVar m a)})ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The incoming non-vanishing open subset `(_Q 𝔸)^d ⊆ R_{Q^{(d)}}`. -/
noncomputable def inOpenOpens [Finite Q] (d : ℕ) : (auxRepScheme k Q d).Opens :=
  let _ := Fintype.ofFinite Q
  ⟨⋂ (m : Fin d) (j : Q), (inStepOpen k Q d m j : Set (auxRepScheme k Q d)),
    isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun j ↦ (inStepOpen k Q d m j).2⟩

/-- The outgoing non-vanishing open subset `(𝔸_Q)^d ⊆ R_{Q^{(d)}}`. -/
noncomputable def outOpenOpens [Finite Q] (d : ℕ) : (auxRepScheme k Q d).Opens :=
  let _ := Fintype.ofFinite Q
  ⟨⋂ (m : Fin d) (j : Q), (outStepOpen k Q d m j : Set (auxRepScheme k Q d)),
    isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun j ↦ (outStepOpen k Q d m j).2⟩

/-- Open subscheme `Z(J) ∩ U` of `Spec (k[AuxArrowVar Q d] ⧸ J)`. -/
noncomputable abbrev relOpenOpens {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : (relQuotScheme k Q J).Opens := (relQuotToRep k Q J) ⁻¹ᵁ U

/-- The quasi-affine scheme `Z(J) ∩ U : Scheme.{u}`. -/
noncomputable abbrev relOpenScheme {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : Scheme.{u} := (relOpenOpens k Q J U : Scheme.{u})

/-- Canonical immersion `Z(J) ∩ U ⟶ R_{Q^{(d)}}`. -/
noncomputable def relOpenToRep {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : relOpenScheme k Q J U ⟶ auxRepScheme k Q d :=
  (relOpenOpens k Q J U).ι ≫ relQuotToRep k Q J

/-- Structure morphism `Z(J) ∩ U ⟶ Spec k`. -/
noncomputable def relOpenToSpec {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : relOpenScheme k Q J U ⟶ Spec (.of k) :=
  relOpenToRep k Q J U ≫ auxRepToSpec k Q d

/-- The quasi-affine **weak point scheme** `U_d^w(A) : Scheme.{u}`. -/
noncomputable abbrev weakPointScheme [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    Scheme.{u} := relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d)

theorem weakPointScheme_def [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    weakPointScheme k Q I d = relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d) := rfl

/-- The quasi-affine **strong point scheme** `U_d(A) : Scheme.{u}`. -/
noncomputable abbrev strongPointScheme [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    Scheme.{u} := relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)

theorem strongPointScheme_def [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    strongPointScheme k Q I d =
      relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d) := rfl

/-- Structure morphism `U_d^w(A) ⟶ Spec k`. -/
@[expose] noncomputable def weakPointToSpec [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) : weakPointScheme k Q I d ⟶ Spec (.of k) :=
  relOpenToSpec k Q (multilinIdeal k Q d I) (inOpenOpens k Q d)

/-- Structure morphism `U_d(A) ⟶ Spec k`. -/
@[expose] noncomputable def strongPointToSpec [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) : strongPointScheme k Q I d ⟶ Spec (.of k) :=
  relOpenToSpec k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)

/-- Open immersion `U_d(A) ⟶ U_d^w(A)`. -/
noncomputable def strongPointToWeak [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    strongPointScheme k Q I d ⟶ weakPointScheme k Q I d :=
  (auxRelScheme k Q I d).homOfLE fun _ hx ↦ hx.1

instance {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : Mono (relOpenToRep k Q J U) := by
  have : IsClosedImmersion (relQuotToRep k Q J) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact mono_comp _ _

private theorem isNoetherian_relOpenScheme [IsNoetherianRing k] [Finite Q]
    [∀ s t : Q, Finite (s ⟶ t)] {d : ℕ} (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) : IsNoetherian (relOpenScheme k Q J U) := by
  have : IsNoetherianRing (MvPolynomial (AuxArrowVar Q d) k) := MvPolynomial.isNoetherianRing
  have : IsNoetherianRing (MvPolynomial (AuxArrowVar Q d) k ⧸ J) :=
    Ideal.Quotient.isNoetherianRing J
  have : IsNoetherian (relQuotScheme k Q J) := inferInstanceAs (IsNoetherian (Spec (.of _)))
  exact { toIsLocallyNoetherian := inferInstance
          toCompactSpace := ((relOpenOpens k Q J U).ι.isOpenEmbedding.isInducing.noetherianSpace
            ).compactSpace }

/-- `weakPointScheme k Q I d` is Noetherian when `k` is Noetherian and `Q` is finite. -/
theorem isNoetherian_weakPointScheme [IsNoetherianRing k] [Finite Q]
    [∀ s t : Q, Finite (s ⟶ t)] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    IsNoetherian (weakPointScheme k Q I d) :=
  isNoetherian_relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d)

/-- `strongPointScheme k Q I d` is Noetherian when `k` is Noetherian and `Q` is finite. -/
theorem isNoetherian_strongPointScheme [IsNoetherianRing k] [Finite Q]
    [∀ s t : Q, Finite (s ⟶ t)] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    IsNoetherian (strongPointScheme k Q I d) :=
  isNoetherian_relOpenScheme k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)

end PointSchemes

/-! ### 2b. Functor of Points, Torus Action, and Point Stacks -/

section FunctorOfPoints

/-- Incoming unit-ideal condition `(_Q 𝔸)^d(R)` for arrow weights `u : AuxArrowVar Q d → R`. -/
@[expose] def IsIncomingUnimodular {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommSemiring R]
    (u : AuxArrowVar Q d → R) : Prop :=
  ∀ (m : Fin d) (j : Q), Ideal.span {r : R | ∃ (s : Q) (a : s ⟶ j), r = u (auxArrowVar m a)} = ⊤

theorem isIncomingUnimodular_def {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommSemiring R]
    (u : AuxArrowVar Q d → R) : IsIncomingUnimodular u = ∀ (m : Fin d) (j : Q),
      Ideal.span {r : R | ∃ (s : Q) (a : s ⟶ j), r = u (auxArrowVar m a)} = ⊤ := rfl

/-- Outgoing unit-ideal condition `(𝔸_Q)^d(R)` for arrow weights `u : AuxArrowVar Q d → R`. -/
@[expose] def IsOutgoingUnimodular {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommSemiring R]
    (u : AuxArrowVar Q d → R) : Prop :=
  ∀ (m : Fin d) (j : Q), Ideal.span {r : R | ∃ (t : Q) (a : j ⟶ t), r = u (auxArrowVar m a)} = ⊤

theorem isOutgoingUnimodular_def {Q : Type u} [Quiver.{v} Q] {d : ℕ} {R : Type*} [CommSemiring R]
    (u : AuxArrowVar Q d → R) : IsOutgoingUnimodular u = ∀ (m : Fin d) (j : Q),
      Ideal.span {r : R | ∃ (t : Q) (a : j ⟶ t), r = u (auxArrowVar m a)} = ⊤ := rfl

/-- Weak point locus `U_d^w(A)(R)` over a commutative `k`-algebra `R`. -/
@[expose] def WeakPointLocus (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (R : Type*) [CommRing R] [Algebra k R] :
    Set (AuxArrowVar Q d → R) :=
  {u | (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.aeval u p = 0) ∧ IsIncomingUnimodular u}

theorem weakPointLocus_def (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (R : Type*) [CommRing R] [Algebra k R] :
    WeakPointLocus k Q I d R =
      {u | (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.aeval u p = 0) ∧ IsIncomingUnimodular u} :=
  rfl

@[simp, grind =] theorem mem_weakPointLocus_iff {k : Type w} [CommRing k] {Q : Type u}
    [Quiver.{v} Q] {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ} {R : Type*} [CommRing R]
    [Algebra k R] {u : AuxArrowVar Q d → R} :
    u ∈ WeakPointLocus k Q I d R ↔
      (∀ p ∈ multilinIdeal k Q d I, MvPolynomial.aeval u p = 0) ∧ IsIncomingUnimodular u := Iff.rfl

/-- Strong point locus `U_d(A)(R)` over a commutative `k`-algebra `R`. -/
@[expose] def StrongPointLocus (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (R : Type*) [CommRing R] [Algebra k R] :
    Set (AuxArrowVar Q d → R) := {u | u ∈ WeakPointLocus k Q I d R ∧ IsOutgoingUnimodular u}

theorem strongPointLocus_def (k : Type w) [CommRing k] (Q : Type u) [Quiver.{v} Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) (R : Type*) [CommRing R] [Algebra k R] :
    StrongPointLocus k Q I d R = {u | u ∈ WeakPointLocus k Q I d R ∧ IsOutgoingUnimodular u} := rfl

@[simp, grind =] theorem mem_strongPointLocus_iff {k : Type w} [CommRing k] {Q : Type u}
    [Quiver.{v} Q] {I : TwoSidedIdeal (pathAlgebra k Q)} {d : ℕ} {R : Type*} [CommRing R]
    [Algebra k R] {u : AuxArrowVar Q d → R} :
    u ∈ StrongPointLocus k Q I d R ↔
      u ∈ WeakPointLocus k Q I d R ∧ IsOutgoingUnimodular u := Iff.rfl

/-- Scheme-level incoming non-vanishing cover condition on `T`. -/
@[expose] def IsIncomingBasicOpenCover {Q : Type u} [Quiver.{v} Q] {d : ℕ} {T : Scheme.{u}}
    (u : AuxArrowVar Q d → Γ(T, ⊤)) : Prop :=
  ∀ (m : Fin d) (j : Q) (x : T), ∃ (s : Q) (a : s ⟶ j), x ∈ T.basicOpen (u (auxArrowVar m a))

/-- Scheme-level outgoing non-vanishing cover condition on `T`. -/
@[expose] def IsOutgoingBasicOpenCover {Q : Type u} [Quiver.{v} Q] {d : ℕ} {T : Scheme.{u}}
    (u : AuxArrowVar Q d → Γ(T, ⊤)) : Prop :=
  ∀ (m : Fin d) (j : Q) (x : T), ∃ (t : Q) (a : j ⟶ t), x ∈ T.basicOpen (u (auxArrowVar m a))

variable (k : Type u) [CommRing k] (Q : Type u) [Quiver.{u} Q]

/-- Ring homomorphism `k[AuxArrowVar Q d] →+* Γ(T, ⊤)` associated to `f : T ⟶ auxRepScheme`. -/
noncomputable def repHomToRingHom {d : ℕ} {T : Scheme.{u}} (f : T ⟶ auxRepScheme k Q d) :
    MvPolynomial (AuxArrowVar Q d) k →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of (MvPolynomial (AuxArrowVar Q d) k))).inv ≫ f.appTop).hom

/-- Scheme morphism `T ⟶ auxRepScheme` associated to `φ : k[AuxArrowVar Q d] →+* Γ(T, ⊤)`. -/
noncomputable def ringHomToRepHom {d : ℕ} {T : Scheme.{u}}
    (φ : MvPolynomial (AuxArrowVar Q d) k →+* Γ(T, ⊤)) : T ⟶ auxRepScheme k Q d :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

theorem repHomToRingHom_ringHomToRepHom {d : ℕ} {T : Scheme.{u}}
    (φ : MvPolynomial (AuxArrowVar Q d) k →+* Γ(T, ⊤)) :
    repHomToRingHom k Q (ringHomToRepHom k Q φ) = φ := by
  apply RingHom.ext; intro p
  change (((Scheme.ΓSpecIso _).inv ≫ (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop).hom) p = _
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]; simp

theorem ringHomToRepHom_repHomToRingHom {d : ℕ} {T : Scheme.{u}} (f : T ⟶ auxRepScheme k Q d) :
    ringHomToRepHom k Q (repHomToRingHom k Q f) = f := by
  change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem preimage_zeroLocus_compl_iff {R : Type u} [CommRing R] {T : Scheme.{u}}
    (φ : R →+* Γ(T, ⊤)) (S : Set R) :
    Set.range (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ⊆
        ((PrimeSpectrum.zeroLocus S : Set (PrimeSpectrum R))ᶜ : Set (Spec (.of R))) ↔
      ∀ x : T, ∃ r ∈ S, x ∈ T.basicOpen (φ r) := by
  have hpre : ∀ r : R, (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ
      (PrimeSpectrum.basicOpen r : (Spec (.of R)).Opens) = T.basicOpen (φ r) := fun r ↦ by
    let B : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen r
    change (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ B = T.basicOpen (φ r)
    rw [Scheme.Hom.comp_preimage]
    exact (congrArg (T.toSpecΓ ⁻¹ᵁ ·) (SpecMap_preimage_basicOpen (CommRingCat.ofHom φ) r)).trans
      (Scheme.toSpecΓ_preimage_basicOpen T (φ r))
  constructor
  · intro h x; let p : PrimeSpectrum R := (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) x
    have hp : p ∉ PrimeSpectrum.zeroLocus S := h ⟨x, rfl⟩
    rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hp
    obtain ⟨r, hrS, hr⟩ := hp; exact ⟨r, hrS, by rw [← hpre r]; exact hr⟩
  · intro h y hy; obtain ⟨x, rfl⟩ := hy; obtain ⟨r, hrS, hxr⟩ := h x
    let p : PrimeSpectrum R := (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) x
    change p ∉ PrimeSpectrum.zeroLocus S; rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset]
    exact ⟨r, hrS, by rwa [← hpre r] at hxr⟩

section RelOpenAPI
variable {d : ℕ} {J : Ideal (MvPolynomial (AuxArrowVar Q d) k)} {U : (auxRepScheme k Q d).Opens}

/-- Coordinate extraction `u : AuxArrowVar Q d → Γ(T, ⊤)` from `f : T ⟶ relOpenScheme k Q J U`. -/
noncomputable def relOpenCoords {T : Scheme.{u}} (f : T ⟶ relOpenScheme k Q J U) :
    AuxArrowVar Q d → Γ(T, ⊤) :=
  fun v ↦ repHomToRingHom k Q (f ≫ relOpenToRep k Q J U) (MvPolynomial.X v)

/-- Base ring map `k →+* Γ(T, ⊤)` from `f : T ⟶ relOpenScheme k Q J U`. -/
noncomputable def relOpenBase {T : Scheme.{u}} (f : T ⟶ relOpenScheme k Q J U) : k →+* Γ(T, ⊤) :=
  (repHomToRingHom k Q (f ≫ relOpenToRep k Q J U)).comp MvPolynomial.C

theorem repHomToRingHom_relOpenToRep {T : Scheme.{u}} (f : T ⟶ relOpenScheme k Q J U) :
    repHomToRingHom k Q (f ≫ relOpenToRep k Q J U) =
      MvPolynomial.eval₂Hom (relOpenBase k Q f) (relOpenCoords k Q f) := by
  apply MvPolynomial.ringHom_ext' <;> [ext r; intro v] <;> simp [relOpenBase, relOpenCoords]

theorem relOpenCoords_annihilates {T : Scheme.{u}} (f : T ⟶ relOpenScheme k Q J U) :
    ∀ p ∈ J, MvPolynomial.eval₂Hom (relOpenBase k Q f) (relOpenCoords k Q f) p = 0 := by
  intro p hp; rw [← repHomToRingHom_relOpenToRep k Q f]
  have hfac : f ≫ relOpenToRep k Q J U =
      (f ≫ (relOpenOpens k Q J U).ι) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) :=
    (Category.assoc _ _ _).symm
  rw [hfac]
  change (((Scheme.ΓSpecIso _).inv ≫ ((f ≫ (relOpenOpens k Q J U).ι) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop).hom) p = 0
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  simp only [Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero, map_zero]

/-- Construct `T ⟶ relOpenScheme k Q J U` from `(c, u)` vanishing on `J` and landing in `U`. -/
noncomputable def mkRelOpenHom (J : Ideal (MvPolynomial (AuxArrowVar Q d) k))
    (U : (auxRepScheme k Q d).Opens) {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) (hJ : ∀ p ∈ J, MvPolynomial.eval₂Hom c u p = 0)
    (hU : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U : Set _)) :
    T ⟶ relOpenScheme k Q J U :=
  let fRel : T ⟶ relQuotScheme k Q J :=
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J (MvPolynomial.eval₂Hom c u) hJ))
  IsOpenImmersion.lift (relOpenOpens k Q J U).ι fRel (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; change (fRel ≫ relQuotToRep k Q J) x ∈ (U : Set _)
    have hc : fRel ≫ relQuotToRep k Q J = ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u) := by
      simp only [fRel, relQuotToRep, ringHomToRepHom, Category.assoc, ← Spec.map_comp]; rfl
    rw [hc]; exact hU ⟨x, rfl⟩)

@[simp, grind =] theorem mkRelOpenHom_comp_relOpenToRep {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) (hJ : ∀ p ∈ J, MvPolynomial.eval₂Hom c u p = 0)
    (hU : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U : Set _)) :
    mkRelOpenHom k Q J U c u hJ hU ≫ relOpenToRep k Q J U =
      ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u) := by
  rw [relOpenToRep, ← Category.assoc, mkRelOpenHom, IsOpenImmersion.lift_fac]
  simp only [ringHomToRepHom, relQuotToRep, Category.assoc, ← Spec.map_comp]; rfl

@[simp, grind =] theorem relOpenBase_mkRelOpenHom {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) (hJ : ∀ p ∈ J, MvPolynomial.eval₂Hom c u p = 0)
    (hU : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U : Set _)) :
    relOpenBase k Q (mkRelOpenHom k Q J U c u hJ hU) = c := by
  ext r; rw [relOpenBase, RingHom.comp_apply, mkRelOpenHom_comp_relOpenToRep,
    repHomToRingHom_ringHomToRepHom, MvPolynomial.eval₂Hom_C]

@[simp, grind =] theorem relOpenCoords_mkRelOpenHom {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) (hJ : ∀ p ∈ J, MvPolynomial.eval₂Hom c u p = 0)
    (hU : Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U : Set _)) :
    relOpenCoords k Q (mkRelOpenHom k Q J U c u hJ hU) = u := by
  funext v; rw [relOpenCoords, mkRelOpenHom_comp_relOpenToRep,
    repHomToRingHom_ringHomToRepHom, MvPolynomial.eval₂Hom_X']

theorem relOpenHom_ext {T : Scheme.{u}} {f g : T ⟶ relOpenScheme k Q J U}
    (hc : relOpenBase k Q f = relOpenBase k Q g) (hu : relOpenCoords k Q f = relOpenCoords k Q g) :
    f = g := by
  rw [← cancel_mono (relOpenToRep k Q J U), ← ringHomToRepHom_repHomToRingHom k Q (f ≫ _),
    ← ringHomToRepHom_repHomToRingHom k Q (g ≫ _), repHomToRingHom_relOpenToRep,
    repHomToRingHom_relOpenToRep, hc, hu]

@[simp, grind =] theorem relOpenBase_comp {T' T : Scheme.{u}} (h : T' ⟶ T)
    (f : T ⟶ relOpenScheme k Q J U) :
    relOpenBase k Q (h ≫ f) = h.appTop.hom.comp (relOpenBase k Q f) := by
  ext r; simp only [relOpenBase, repHomToRingHom, RingHom.comp_apply, Category.assoc,
    Scheme.Hom.comp_appTop, CommRingCat.hom_comp]

@[simp, grind =] theorem relOpenCoords_comp {T' T : Scheme.{u}} (h : T' ⟶ T)
    (f : T ⟶ relOpenScheme k Q J U) :
    relOpenCoords k Q (h ≫ f) = h.appTop ∘ relOpenCoords k Q f := by
  funext v; simp only [relOpenCoords, repHomToRingHom, Function.comp_apply, Category.assoc,
    Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

theorem range_relOpen_subset {T : Scheme.{u}} (f : T ⟶ relOpenScheme k Q J U) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom (relOpenBase k Q f)
      (relOpenCoords k Q f))) ⊆ (U : Set (auxRepScheme k Q d)) := by
  rw [← repHomToRingHom_relOpenToRep k Q f, ringHomToRepHom_repHomToRingHom]; rintro _ ⟨x, rfl⟩
  have hmem : ((relOpenOpens k Q J U).ι (f x)) ∈ Set.range (relOpenOpens k Q J U).ι := ⟨f x, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  simpa [relOpenToRep, relOpenOpens, Scheme.Hom.comp_apply] using hmem

theorem relOpenBase_eq_baseRing_iff {T : Scheme.{u}} [T.Over (Spec (.of k))]
    (f : T ⟶ relOpenScheme k Q J U) :
    relOpenBase k Q f = Scheme.Modules.baseRingToGlobalSections k T ↔
      f ≫ relOpenToSpec k Q J U = T ↘ Spec (.of k) := by
  have hcomp : f ≫ relOpenToSpec k Q J U =
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (relOpenBase k Q f)) := by
    rw [relOpenToSpec, ← Category.assoc, ← ringHomToRepHom_repHomToRingHom k Q (f ≫ _),
      repHomToRingHom_relOpenToRep, ringHomToRepHom, auxRepToSpec, Category.assoc,
      ← Spec.map_comp]
    congr 2; ext r; simp [CommRingCat.hom_comp]
  constructor
  · intro hb; rw [hcomp, hb]
    have hmap : CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections k T) =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (T ↘ Spec (.of k)).appTop := by
      ext r; exact Scheme.Modules.baseRingToGlobalSections_apply k T r
    rw [hmap, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro hf; ext r
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    have h1 := congrArg (fun g : T ⟶ Spec (.of k) ↦
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom r) (hcomp.symm.trans hf)
    simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply] at h1
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(T, ⊤)).inv_hom_id
      (relOpenBase k Q f r)).symm.trans h1

end RelOpenAPI

theorem range_subset_inOpenOpens_iff [Finite Q] {d : ℕ} {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆
        (inOpenOpens k Q d : Set (auxRepScheme k Q d)) ↔ IsIncomingBasicOpenCover u := by
  constructor
  · intro h m j x
    obtain ⟨p, ⟨s, a, rfl⟩, hx⟩ := (preimage_zeroLocus_compl_iff (MvPolynomial.eval₂Hom c u) _).mp
      (fun _ hy ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (h hy) m) j) x
    exact ⟨s, a, by simpa using hx⟩
  · intro h y hy; obtain ⟨x, rfl⟩ := hy
    refine Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mpr fun j ↦
      (preimage_zeroLocus_compl_iff (MvPolynomial.eval₂Hom c u) _).mpr (fun z ↦ ?_) ⟨x, rfl⟩
    obtain ⟨s, a, hz⟩ := h m j z; exact ⟨MvPolynomial.X (auxArrowVar m a), ⟨s, a, rfl⟩, by simpa⟩

theorem range_subset_outOpenOpens_iff [Finite Q] {d : ℕ} {T : Scheme.{u}} (c : k →+* Γ(T, ⊤))
    (u : AuxArrowVar Q d → Γ(T, ⊤)) :
    Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆
        (outOpenOpens k Q d : Set (auxRepScheme k Q d)) ↔ IsOutgoingBasicOpenCover u := by
  constructor
  · intro h m j x
    obtain ⟨p, ⟨t, a, rfl⟩, hx⟩ := (preimage_zeroLocus_compl_iff (MvPolynomial.eval₂Hom c u) _).mp
      (fun _ hy ↦ Set.mem_iInter.mp (Set.mem_iInter.mp (h hy) m) j) x
    exact ⟨t, a, by simpa using hx⟩
  · intro h y hy; obtain ⟨x, rfl⟩ := hy
    refine Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mpr fun j ↦
      (preimage_zeroLocus_compl_iff (MvPolynomial.eval₂Hom c u) _).mpr (fun z ↦ ?_) ⟨x, rfl⟩
    obtain ⟨t, a, hz⟩ := h m j z; exact ⟨MvPolynomial.X (auxArrowVar m a), ⟨t, a, rfl⟩, by simpa⟩

theorem basicOpen_spec_eq_primeSpectrum {R : Type u} [CommRing R] (r : R) :
    (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r) = PrimeSpectrum.basicOpen r := by
  have h := Scheme.toSpecΓ_preimage_basicOpen (Spec (.of R)) ((Scheme.ΓSpecIso (.of R)).inv r)
  rw [← SpecMap_ΓSpecIso_hom, SpecMap_preimage_basicOpen] at h; simpa using h.symm

private theorem basicOpenCover_spec_iff {R : Type u} [CommRing R] (S : Set R) :
    (∀ p : Spec (.of R), ∃ r ∈ S, p ∈ (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv r)) ↔
      Ideal.span S = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h p ↦ ?_⟩
  · rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
      Set.eq_empty_iff_forall_notMem]
    intro p hp; obtain ⟨r, hrS, hpr⟩ := h p
    rw [basicOpen_spec_eq_primeSpectrum] at hpr; exact hpr (hp hrS)
  · let q : PrimeSpectrum R := p
    have hq : q ∉ PrimeSpectrum.zeroLocus S := by
      have hemp : PrimeSpectrum.zeroLocus S = ∅ := by
        rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.zeroLocus_empty_iff_eq_top]; exact h
      rw [hemp]; exact Set.notMem_empty q
    rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hq
    obtain ⟨r, hrS, hr⟩ := hq; exact ⟨r, hrS, by rw [basicOpen_spec_eq_primeSpectrum]; exact hr⟩

theorem isIncomingBasicOpenCover_spec_iff {R : Type u} [CommRing R] {d : ℕ}
    (u : AuxArrowVar Q d → R) :
    IsIncomingBasicOpenCover (T := Spec (.of R)) (fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u v)) ↔
      IsIncomingUnimodular u :=
  forall₂_congr fun m _ ↦ (basicOpenCover_spec_iff _).symm.trans
    ⟨fun h p ↦ let ⟨_, ⟨s, a, rfl⟩, hp⟩ := h p; ⟨s, a, hp⟩,
     fun h p ↦ let ⟨s, a, hp⟩ := h p; ⟨u (auxArrowVar m a), ⟨s, a, rfl⟩, hp⟩⟩ |>.symm

theorem isOutgoingBasicOpenCover_spec_iff {R : Type u} [CommRing R] {d : ℕ}
    (u : AuxArrowVar Q d → R) :
    IsOutgoingBasicOpenCover (T := Spec (.of R)) (fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u v)) ↔
      IsOutgoingUnimodular u :=
  forall₂_congr fun m _ ↦ (basicOpenCover_spec_iff _).symm.trans
    ⟨fun h p ↦ let ⟨_, ⟨t, a, rfl⟩, hp⟩ := h p; ⟨t, a, hp⟩,
     fun h p ↦ let ⟨t, a, hp⟩ := h p; ⟨u (auxArrowVar m a), ⟨t, a, rfl⟩, hp⟩⟩ |>.symm

private noncomputable def relOpenSchemeHomEquivSpec {d : ℕ}
    (J : Ideal (MvPolynomial (AuxArrowVar Q d) k)) (U : (auxRepScheme k Q d).Opens)
    (R : Type u) [CommRing R] [Algebra k R] (P : (AuxArrowVar Q d → R) → Prop)
    (hP : ∀ u : AuxArrowVar Q d → R, P u ↔
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap k R))
        (fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u v)))) ⊆ (U : Set _)) :
    {f : Spec (.of R) ⟶ relOpenScheme k Q J U //
        f ≫ relOpenToSpec k Q J U = Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃
      {u : AuxArrowVar Q d → R // (∀ p ∈ J, MvPolynomial.aeval u p = 0) ∧ P u} := by
  let _ : (Spec (.of R)).Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k R))⟩
  have hbase_eq : Scheme.Modules.baseRingToGlobalSections k (Spec (.of R)) =
      (Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap k R) := by
    ext r; rw [Scheme.Modules.baseRingToGlobalSections_apply]
    exact ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))).symm r
  let toF (f : {f : Spec (.of R) ⟶ relOpenScheme k Q J U //
      f ≫ relOpenToSpec k Q J U = Spec.map (CommRingCat.ofHom (algebraMap k R))}) :
      {u : AuxArrowVar Q d → R // (∀ p ∈ J, MvPolynomial.aeval u p = 0) ∧ P u} :=
    let e := (Scheme.ΓSpecIso (.of R)).hom.hom
    let u : AuxArrowVar Q d → R := fun v ↦ e (relOpenCoords k Q f.1 v)
    have hinv_b : (Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap k R) =
        relOpenBase k Q f.1 :=
      hbase_eq.symm.trans ((relOpenBase_eq_baseRing_iff k Q f.1).mpr f.2).symm
    have hinv_c : (fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u v)) = relOpenCoords k Q f.1 :=
      funext fun v ↦ ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id _
    have hbase : e.comp (relOpenBase k Q f.1) = algebraMap k R := by
      ext r; rw [RingHom.comp_apply, ← hinv_b]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id _
    ⟨u, ⟨fun p hp ↦ by
        have h0 := congrArg e (relOpenCoords_annihilates k Q f.1 p hp)
        rw [map_zero, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, hbase] at h0
        simpa [MvPolynomial.aeval_def, u, Function.comp_def] using h0,
      (hP u).mpr (by rw [hinv_b, hinv_c]; exact range_relOpen_subset k Q f.1)⟩⟩
  let invF (u : {u : AuxArrowVar Q d → R // (∀ p ∈ J, MvPolynomial.aeval u p = 0) ∧ P u}) :
      {f : Spec (.of R) ⟶ relOpenScheme k Q J U //
        f ≫ relOpenToSpec k Q J U = Spec.map (CommRingCat.ofHom (algebraMap k R))} :=
    let c := (Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap k R)
    let w : AuxArrowVar Q d → Γ(Spec (.of R), ⊤) :=
      fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u.1 v)
    have hJ : ∀ p ∈ J, MvPolynomial.eval₂Hom c w p = 0 := fun p hp ↦ by
      have h1 : MvPolynomial.eval₂Hom c w p =
          (Scheme.ΓSpecIso (.of R)).inv (MvPolynomial.aeval u.1 p) := by
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
      rw [h1, u.2.1 p hp, map_zero]
    ⟨mkRelOpenHom k Q J U c w hJ ((hP u.1).mp u.2.2),
      (relOpenBase_eq_baseRing_iff k Q _).mp
        ((relOpenBase_mkRelOpenHom k Q c w hJ ((hP u.1).mp u.2.2)).trans hbase_eq.symm)⟩
  have hinvF_base : ∀ u, relOpenBase k Q (invF u).1 =
      (Scheme.ΓSpecIso (.of R)).inv.hom.comp (algebraMap k R) :=
    fun u ↦ relOpenBase_mkRelOpenHom k Q _ _ _ ((hP u.1).mp u.2.2)
  have hinvF_coords : ∀ u, relOpenCoords k Q (invF u).1 =
      fun v ↦ (Scheme.ΓSpecIso (.of R)).inv (u.1 v) :=
    fun u ↦ relOpenCoords_mkRelOpenHom k Q _ _ _ ((hP u.1).mp u.2.2)
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun f ↦ Subtype.ext <| relOpenHom_ext k Q
        ((hinvF_base (toF f)).trans (hbase_eq.symm.trans
          ((relOpenBase_eq_baseRing_iff k Q f.1).mpr f.2).symm))
        ((hinvF_coords (toF f)).trans (funext fun v ↦
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id _))
      right_inv := fun u ↦ Subtype.ext <| funext fun v ↦ by
        dsimp only [toF]; rw [hinvF_coords u]
        exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id _ }

/-- Canonical bijection between `Spec R`-points of `weakPointScheme k Q I d` over `Spec k` and
`WeakPointLocus k Q I d R`. -/
noncomputable def weakPointSchemeHomEquiv [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (R : Type u) [CommRing R] [Algebra k R] :
    {f : Spec (.of R) ⟶ weakPointScheme k Q I d //
        f ≫ weakPointToSpec k Q I d = Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃
      WeakPointLocus k Q I d R :=
  relOpenSchemeHomEquivSpec k Q (multilinIdeal k Q d I) (inOpenOpens k Q d) R IsIncomingUnimodular
    fun u ↦ by rw [range_subset_inOpenOpens_iff, isIncomingBasicOpenCover_spec_iff]

/-- Canonical bijection between `Spec R`-points of `strongPointScheme k Q I d` over `Spec k` and
`StrongPointLocus k Q I d R`. -/
noncomputable def strongPointSchemeHomEquiv [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ)
    (R : Type u) [CommRing R] [Algebra k R] :
    {f : Spec (.of R) ⟶ strongPointScheme k Q I d //
        f ≫ strongPointToSpec k Q I d = Spec.map (CommRingCat.ofHom (algebraMap k R))} ≃
      StrongPointLocus k Q I d R :=
  (relOpenSchemeHomEquivSpec k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)
      R (fun u ↦ IsIncomingUnimodular u ∧ IsOutgoingUnimodular u) fun u ↦ by
        rw [TopologicalSpace.Opens.coe_inf, Set.subset_inter_iff, range_subset_inOpenOpens_iff,
          range_subset_outOpenOpens_iff, isIncomingBasicOpenCover_spec_iff,
          isOutgoingBasicOpenCover_spec_iff]).trans
    ⟨fun ⟨u, hI, hin, hout⟩ ↦ ⟨u, ⟨hI, hin⟩, hout⟩, fun ⟨u, ⟨hI, hin⟩, hout⟩ ↦ ⟨u, hI, hin, hout⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem basicOpen_torusScale {d : ℕ} {T : Scheme.{u}}
    (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ) (u : AuxArrowVar Q d → Γ(T, ⊤)) (v : AuxArrowVar Q d) :
    T.basicOpen (torusScale g u v) = T.basicOpen (u v) := by
  have hinv : IsUnit (g (auxVertex v.step.castSucc v.src)).inv :=
    ((g (auxVertex v.step.castSucc v.src))⁻¹).isUnit
  rw [torusScale, Scheme.basicOpen_mul, Scheme.basicOpen_mul,
    T.basicOpen_of_isUnit (g _).isUnit, T.basicOpen_of_isUnit hinv, top_inf_eq, inf_top_eq]

/-- Generic torus gauge `PresheafAction` on `yoneda.obj (relOpenScheme k Q J U)`. -/
@[instance_reducible] noncomputable def presheafActionRelOpen {d : ℕ}
    (J : Ideal (MvPolynomial (AuxArrowVar Q d) k)) (U : (auxRepScheme k Q d).Opens)
    (hJinv : ∀ (T : Scheme.{u}) (c : k →+* Γ(T, ⊤)) (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
      (u : AuxArrowVar Q d → Γ(T, ⊤)), (∀ p ∈ J, MvPolynomial.eval₂Hom c u p = 0) →
        ∀ p ∈ J, MvPolynomial.eval₂Hom c (torusScale g u) p = 0)
    (hUinv : ∀ (T : Scheme.{u}) (c : k →+* Γ(T, ⊤)) (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
      (u : AuxArrowVar Q d → Γ(T, ⊤)),
      Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c u)) ⊆ (U : Set _) →
        Set.range (ringHomToRepHom k Q (MvPolynomial.eval₂Hom c (torusScale g u))) ⊆ (U : Set _)) :
    PresheafAction (torusPresheaf (AuxiliaryQuiver Q d)) (yoneda.obj (relOpenScheme k Q J U)) :=
  let sm {T : Scheme.{u}ᵒᵖ} (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj T)
      (f : (yoneda.obj (relOpenScheme k Q J U)).obj T) :
      (yoneda.obj (relOpenScheme k Q J U)).obj T :=
    mkRelOpenHom k Q J U (relOpenBase k Q f) (torusScale g (relOpenCoords k Q f))
      (hJinv T.unop _ g _ (relOpenCoords_annihilates k Q f))
      (hUinv T.unop _ g _ (range_relOpen_subset k Q f))
  have hB : ∀ {T : Scheme.{u}ᵒᵖ} (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj T)
      (f : (yoneda.obj (relOpenScheme k Q J U)).obj T), relOpenBase k Q (sm g f) =
      relOpenBase k Q f := fun _ _ ↦ relOpenBase_mkRelOpenHom ..
  have hC : ∀ {T : Scheme.{u}ᵒᵖ} (g : (torusPresheaf (AuxiliaryQuiver Q d)).obj T)
      (f : (yoneda.obj (relOpenScheme k Q J U)).obj T), relOpenCoords k Q (sm g f) =
      torusScale g (relOpenCoords k Q f) := fun _ _ ↦ relOpenCoords_mkRelOpenHom ..
  { mulAction := fun T ↦
      { smul := sm (T := T)
        one_smul := fun f ↦ relOpenHom_ext k Q (hB 1 f) ((hC 1 f).trans (torusScale_one _))
        mul_smul := fun g₁ g₂ f ↦ relOpenHom_ext k Q
          ((hB (g₁ * g₂) f).trans ((hB g₂ f).symm.trans (hB g₁ _).symm))
          (by change relOpenCoords k Q (sm (g₁ * g₂) f) = relOpenCoords k Q (sm g₁ (sm g₂ f))
              rw [hC, hC, hC]; exact torusScale_mul g₁ g₂ _) }
    map_smul := fun {T₁ T₂} h g f ↦ relOpenHom_ext k Q
      (by change relOpenBase k Q (h.unop ≫ sm g f) = relOpenBase k Q (sm _ (h.unop ≫ f))
          rw [relOpenBase_comp, hB, hB, relOpenBase_comp])
      (by change relOpenCoords k Q (h.unop ≫ sm g f) = relOpenCoords k Q (sm _ (h.unop ≫ f))
          rw [relOpenCoords_comp, hC, hC, relOpenCoords_comp]; funext v
          change h.unop.appTop ((g _).val * relOpenCoords k Q f v * (g _).inv) =
            (Units.map h.unop.appTop.hom.toMonoidHom (g _)).val *
              h.unop.appTop (relOpenCoords k Q f v) *
              (Units.map h.unop.appTop.hom.toMonoidHom (g _)).inv
          rw [map_mul, map_mul]; rfl) }

/-- Gauge action of `torusPresheaf (AuxiliaryQuiver Q d)` on `yoneda.obj (weakPointScheme)`. -/
noncomputable instance instPresheafActionWeakPointScheme [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    PresheafAction (torusPresheaf (AuxiliaryQuiver Q d))
      (yoneda.obj (weakPointScheme k Q I d)) :=
  presheafActionRelOpen k Q (multilinIdeal k Q d I) (inOpenOpens k Q d)
    (fun _ c g u hu ↦ eval₂Hom_torusScale_multilinIdeal_eq_zero k Q d c g u hu)
    (fun _ c g u hu ↦ (range_subset_inOpenOpens_iff k Q c _).mpr fun m j x ↦
      let ⟨s, a, hx⟩ := (range_subset_inOpenOpens_iff k Q c u).mp hu m j x
      ⟨s, a, by rw [basicOpen_torusScale]; exact hx⟩)

/-- Gauge action of `torusPresheaf (AuxiliaryQuiver Q d)` on `yoneda.obj (strongPointScheme)`. -/
noncomputable instance instPresheafActionStrongPointScheme [Finite Q]
    (I : TwoSidedIdeal (pathAlgebra k Q)) (d : ℕ) :
    PresheafAction (torusPresheaf (AuxiliaryQuiver Q d))
      (yoneda.obj (strongPointScheme k Q I d)) :=
  presheafActionRelOpen k Q (multilinIdeal k Q d I) (inOpenOpens k Q d ⊓ outOpenOpens k Q d)
    (fun _ c g u hu ↦ eval₂Hom_torusScale_multilinIdeal_eq_zero k Q d c g u hu)
    (fun _ c g u hu ↦ Set.subset_inter
      ((range_subset_inOpenOpens_iff k Q c _).mpr fun m j x ↦
        let ⟨s, a, hx⟩ := (range_subset_inOpenOpens_iff k Q c u).mp (fun _ hy ↦ (hu hy).1) m j x
        ⟨s, a, by rw [basicOpen_torusScale]; exact hx⟩)
      ((range_subset_outOpenOpens_iff k Q c _).mpr fun m j x ↦
        let ⟨t, a, hx⟩ := (range_subset_outOpenOpens_iff k Q c u).mp (fun _ hy ↦ (hu hy).2) m j x
        ⟨t, a, by rw [basicOpen_torusScale]; exact hx⟩))

@[simp, grind =] theorem relOpenBase_smul_weak [Finite Q] {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ weakPointScheme k Q I d) :
    relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (weakPointScheme k Q I d)) (T := op T) g f) = relOpenBase k Q f := by
  rw [congrArg (relOpenBase k Q) (PresheafAction.smul_def
    (G := torusPresheaf (AuxiliaryQuiver Q d))
    (X := yoneda.obj (weakPointScheme k Q I d)) (T := op T) g f)]
  dsimp [instPresheafActionWeakPointScheme, presheafActionRelOpen]
  exact relOpenBase_mkRelOpenHom ..

@[simp, grind =] theorem relOpenCoords_smul_weak [Finite Q] {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ weakPointScheme k Q I d) :
    relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (weakPointScheme k Q I d)) (T := op T) g f) =
      torusScale g (relOpenCoords k Q f) := by
  rw [congrArg (relOpenCoords k Q) (PresheafAction.smul_def
    (G := torusPresheaf (AuxiliaryQuiver Q d))
    (X := yoneda.obj (weakPointScheme k Q I d)) (T := op T) g f)]
  dsimp [instPresheafActionWeakPointScheme, presheafActionRelOpen]
  exact relOpenCoords_mkRelOpenHom ..

@[simp, grind =] theorem relOpenBase_smul_strong [Finite Q] {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ strongPointScheme k Q I d) :
    relOpenBase k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (strongPointScheme k Q I d)) (T := op T) g f) = relOpenBase k Q f := by
  rw [congrArg (relOpenBase k Q) (PresheafAction.smul_def
    (G := torusPresheaf (AuxiliaryQuiver Q d))
    (X := yoneda.obj (strongPointScheme k Q I d)) (T := op T) g f)]
  dsimp [instPresheafActionStrongPointScheme, presheafActionRelOpen]
  exact relOpenBase_mkRelOpenHom ..

@[simp, grind =] theorem relOpenCoords_smul_strong [Finite Q] {I : TwoSidedIdeal (pathAlgebra k Q)}
    {d : ℕ} {T : Scheme.{u}} (g : AuxiliaryQuiver Q d → Γ(T, ⊤)ˣ)
    (f : T ⟶ strongPointScheme k Q I d) :
    relOpenCoords k Q (PresheafAction.smul (G := torusPresheaf (AuxiliaryQuiver Q d))
        (X := yoneda.obj (strongPointScheme k Q I d)) (T := op T) g f) =
      torusScale g (relOpenCoords k Q f) := by
  rw [congrArg (relOpenCoords k Q) (PresheafAction.smul_def
    (G := torusPresheaf (AuxiliaryQuiver Q d))
    (X := yoneda.obj (strongPointScheme k Q I d)) (T := op T) g f)]
  dsimp [instPresheafActionStrongPointScheme, presheafActionRelOpen]
  exact relOpenCoords_mkRelOpenHom ..

/-- The weak point stack `ℳ^w_{A, d} = [U_d^w(A) / 𝔾_m^{|Q_0|(d+1)}]^pre`. -/
@[expose] noncomputable def weakPointStack [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) : SchPseudofunctor.{u} :=
  actionPrestack (torusPresheaf (AuxiliaryQuiver Q d)) (yoneda.obj (weakPointScheme k Q I d))

/-- The strong point stack `ℳ_{A, d} = [U_d(A) / 𝔾_m^{|Q_0|(d+1)}]^pre`. -/
@[expose] noncomputable def strongPointStack [Finite Q] (I : TwoSidedIdeal (pathAlgebra k Q))
    (d : ℕ) : SchPseudofunctor.{u} :=
  actionPrestack (torusPresheaf (AuxiliaryQuiver Q d)) (yoneda.obj (strongPointScheme k Q I d))

end FunctorOfPoints

end TauCeti.AlgebraicGeometry
