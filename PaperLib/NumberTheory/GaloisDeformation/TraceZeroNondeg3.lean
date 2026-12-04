module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace-Zero `3 × 3` Matrices, Invariant Trace Duality, and Regular Frobenius Projectors

This module formalizes the linear-algebraic and representation-theoretic foundations of the
adjoint representation on `3 × 3` trace-zero matrices following J. Thorne (2012), *On the
automorphy of `ℓ`-adic Galois representations with small residual image*, J. Inst. Math. Jussieu
**11**, 855–920 (Section 2.1, Lemma 2.5, Proposition 2.21, and Appendix A by R. Guralnick,
F. Herzig, R. Taylor, and J. Thorne), and R. Guralnick (1999), *Small representations are
completely reducible*, J. Algebra **220**, 531–541 (Theorem A):

1. **Direct-sum decomposition `M_3(k) = k · I_3 ⊕ sl_3(k)` in characteristic `≠ 3`**:
   `sl3Subspace`, `scalarLine3`, `sl3CoordEquiv`, `finrank_matrix_fin3`, `finrank_sl3Subspace`,
   `finrank_scalarLine3`, `three_ne_zero_zmod`, `isUnit_three_zmod`, `two_ne_zero_zmod`, guarded
   projectors `scalarProj3` and `traceZeroProj3`, `isCompl_scalarLine3_sl3`, Lie-commutator
   closure `gl3LieBracket` and `sl3LieBracket`, and `GL_3(k)`-conjugation `adGL3` and `adSL3`.
2. **Strict non-degeneracy of the `GL_3(k)`-invariant trace pairing on `sl_3(k)`**:
   `gl3TraceBilin`, `sl3TracePairing`, symmetry, `GL_3(k)`-invariance, scalar orthogonality,
   `sl3TracePairing_injective` and `sl3TracePairing_bijective` under `IsUnit (3 : k)` producing
   `sl3SelfDualEquiv` intertwining `contragredientSL3`, and the orthogonal-complement law
   `finrank_add_finrank_sl3Orthogonal` on `sl3Orthogonal`.
3. **Regular semisimple elements, rank-`1` Frobenius idempotents, and Taylor–Wiles selection**:
   `regDiagGL3` with `IsRegularEigen3`, exact `2 + 6 = 8` decomposition of `oneSubAdSL3` into
   `cartanSL3` and `rootSubspaceSL3`, rank-`1` idempotents `projSingle3` and trace-zero Frobenius
   projections `traceZeroDiagProj`, Thorne's Lemma 2.5 `thorne_semisimple_separation` under
   `semisimpleSpan H = ⊤`, `semisimpleSpan_top_eq_top` when `(2 : k) ≠ 0`,
   `six_le_card_units_zmod` and `canonRegEigenZMod` (`7 ≤ l`), and Thorne's Proposition 2.21
   `thorne_taylorWiles_aux_selection`.
4. **Closed ground realizations and sharpness counterexamples**:
   Zero-binder realizations over `ZMod 7`, `ZMod 11`, and `ℚ` (including `isUnit_three_rat`),
   plus characteristic-`3` radical degeneration in `ZMod 3`, centralizer jump from `2` to `4` at
   `diag(1, 1, 2)` over `ZMod 7`, and regular-torus obstructions over `ZMod 2` and `ZMod 3`.
-/

@[expose] public section

namespace NumberTheory.GaloisDeformation.TraceZeroNondeg3

/-! ### 1. Trace-zero subspace, coordinate isomorphism, projectors, and adjoint action -/

/-- The `k`-submodule `sl_3(k)` of `3 × 3` matrices over `k` with vanishing trace. -/
def sl3Subspace (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) k k)

/-- The `1`-dimensional scalar-identity line `k · I_3` inside `M_3(k)`. -/
def scalarLine3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  Submodule.span k {(1 : Matrix (Fin 3) (Fin 3) k)}

/-- The identity matrix `I_3` belongs to `scalarLine3 k`. -/
@[scoped simp] theorem one_mem_scalarLine3 (k : Type*) [CommRing k] :
    (1 : Matrix (Fin 3) (Fin 3) k) ∈ scalarLine3 k :=
  Submodule.subset_span (Set.mem_singleton (1 : Matrix (Fin 3) (Fin 3) k))

private theorem trace_fin3_eq {k : Type*} [CommRing k] (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix.trace X = X 0 0 + X 1 1 + X 2 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]

/-- The trace of the `3 × 3` identity matrix is `3`. -/
@[scoped simp] theorem trace_one_fin3 (k : Type*) [CommRing k] :
    Matrix.trace (1 : Matrix (Fin 3) (Fin 3) k) = (3 : k) := by
  rw [trace_fin3_eq]
  simp only [Matrix.one_apply_eq]
  ring

/-- Forward coordinate map extracting `(X 0 0, X 1 1, X 0 1, X 0 2, X 1 0, X 1 2, X 2 0, X 2 1)`. -/
def sl3ToCoord (k : Type*) [CommRing k] : sl3Subspace k →ₗ[k] (Fin 8 → k) where
  toFun X := fun
    | 0 => X.1 0 0 | 1 => X.1 1 1 | 2 => X.1 0 1 | 3 => X.1 0 2
    | 4 => X.1 1 0 | 5 => X.1 1 2 | 6 => X.1 2 0 | 7 => X.1 2 1
  map_add' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  map_smul' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

/-- Inverse coordinate map reconstructing `X ∈ sl3Subspace k` with `X 2 2 = -(v 0 + v 1)`. -/
def sl3FromCoord (k : Type*) [CommRing k] : (Fin 8 → k) →ₗ[k] sl3Subspace k where
  toFun v :=
    ⟨Matrix.of fun
      | 0, 0 => v 0 | 0, 1 => v 2 | 0, 2 => v 3
      | 1, 0 => v 4 | 1, 1 => v 1 | 1, 2 => v 5
      | 2, 0 => v 6 | 2, 1 => v 7 | 2, 2 => -(v 0 + v 1),
     by
      rw [sl3Subspace, LinearMap.mem_ker, Matrix.traceLinearMap_apply, trace_fin3_eq]
      simp only [Matrix.of_apply]
      ring⟩
  map_add' _ _ := Subtype.ext <| Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 => rfl
    | 2, 2 => by
      simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
      ring
  map_smul' _ _ := Subtype.ext <| Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 => rfl
    | 2, 2 => by
      simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      ring

section CommRingDecomp

variable {k : Type*} [CommRing k]

private theorem inv_three_mul (h3 : IsUnit (3 : k)) : h3.unit.inv * (3 : k) = 1 :=
  (congr_arg (h3.unit.inv * ·) h3.unit_spec.symm).trans h3.unit.inv_val

private theorem three_mul_inv (h3 : IsUnit (3 : k)) : (3 : k) * h3.unit.inv = 1 :=
  (congr_arg (· * h3.unit.inv) h3.unit_spec.symm).trans h3.unit.val_inv

/-- Membership in `sl3Subspace k` is equivalent to vanishing of the matrix trace. -/
@[scoped simp] theorem mem_sl3Subspace_iff {X : Matrix (Fin 3) (Fin 3) k} :
    X ∈ sl3Subspace k ↔ Matrix.trace X = 0 := Iff.rfl

/-- In `sl3Subspace k`, the `(2, 2)` diagonal entry equals `-(X 0 0 + X 1 1)`. -/
theorem entry22_of_sl3 (X : sl3Subspace k) : X.1 2 2 = -(X.1 0 0 + X.1 1 1) :=
  eq_neg_of_add_eq_zero_right ((trace_fin3_eq X.1).symm.trans X.2)

/-- `sl3ToCoord k` is a left inverse to `sl3FromCoord k`. -/
@[scoped simp] theorem sl3ToCoord_sl3FromCoord (v : Fin 8 → k) :
    sl3ToCoord k (sl3FromCoord k v) = v := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

/-- `sl3FromCoord k` is a left inverse to `sl3ToCoord k`. -/
@[scoped simp] theorem sl3FromCoord_sl3ToCoord (X : sl3Subspace k) :
    sl3FromCoord k (sl3ToCoord k X) = X :=
  Subtype.ext <| Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 => rfl
    | 2, 2 => (entry22_of_sl3 X).symm

/-- Guarded `k`-linear scalar projector `X ↦ (3⁻¹ * tr(X)) • I_3` on `M_3(k)`. -/
noncomputable def scalarProj3 (h3 : IsUnit (3 : k)) :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := (h3.unit.inv * Matrix.trace X) • (1 : Matrix (Fin 3) (Fin 3) k)
  map_add' X Y := by rw [Matrix.trace_add, mul_add, add_smul]
  map_smul' c X := by
    rw [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]
    have hmul : h3.unit.inv * (c * Matrix.trace X) = c * (h3.unit.inv * Matrix.trace X) := by ring
    rw [hmul, mul_smul]

/-- Guarded `k`-linear trace-zero projector `X ↦ X - scalarProj3 h3 X` on `M_3(k)`. -/
noncomputable def traceZeroProj3 (h3 : IsUnit (3 : k)) :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k := LinearMap.id - scalarProj3 h3

/-- Additive decomposition `scalarProj3 h3 X + traceZeroProj3 h3 X = X` on `M_3(k)`. -/
theorem scalarProj3_add_traceZeroProj3 (h3 : IsUnit (3 : k)) (X : Matrix (Fin 3) (Fin 3) k) :
    scalarProj3 h3 X + traceZeroProj3 h3 X = X := by
  simp only [traceZeroProj3, LinearMap.sub_apply, LinearMap.id_apply, add_sub_cancel]

/-- Every value of `scalarProj3 h3` lies in `scalarLine3 k`. -/
@[scoped simp] theorem scalarProj3_mem_scalarLine3 (h3 : IsUnit (3 : k))
    (X : Matrix (Fin 3) (Fin 3) k) : scalarProj3 h3 X ∈ scalarLine3 k :=
  Submodule.smul_mem (scalarLine3 k) _ (one_mem_scalarLine3 k)

/-- `scalarProj3 h3` preserves the matrix trace. -/
@[scoped simp] theorem trace_scalarProj3 (h3 : IsUnit (3 : k)) (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix.trace (scalarProj3 h3 X) = Matrix.trace X := by
  change Matrix.trace ((h3.unit.inv * Matrix.trace X) • (1 : Matrix (Fin 3) (Fin 3) k)) = _
  rw [Matrix.trace_smul, trace_one_fin3, smul_eq_mul]
  calc h3.unit.inv * Matrix.trace X * (3 : k) = (h3.unit.inv * (3 : k)) * Matrix.trace X := by ring
    _ = Matrix.trace X := by rw [inv_three_mul h3, one_mul]

/-- `traceZeroProj3 h3 X` always has trace zero. -/
@[scoped simp] theorem trace_traceZeroProj3 (h3 : IsUnit (3 : k)) (X : Matrix (Fin 3) (Fin 3) k) :
    Matrix.trace (traceZeroProj3 h3 X) = 0 := by
  simp only [traceZeroProj3, LinearMap.sub_apply, LinearMap.id_apply, Matrix.trace_sub,
    trace_scalarProj3, sub_self]

/-- Every value of `traceZeroProj3 h3` lies in `sl3Subspace k`. -/
@[scoped simp] theorem traceZeroProj3_mem_sl3 (h3 : IsUnit (3 : k))
    (X : Matrix (Fin 3) (Fin 3) k) : traceZeroProj3 h3 X ∈ sl3Subspace k :=
  trace_traceZeroProj3 h3 X

private theorem scalarProj3_eq_self (h3 : IsUnit (3 : k)) {X : Matrix (Fin 3) (Fin 3) k}
    (hX : X ∈ scalarLine3 k) : scalarProj3 h3 X = X := by
  rcases Submodule.mem_span_singleton.mp hX with ⟨c, rfl⟩
  change (h3.unit.inv * Matrix.trace (c • (1 : Matrix (Fin 3) (Fin 3) k))) •
    (1 : Matrix (Fin 3) (Fin 3) k) = c • (1 : Matrix (Fin 3) (Fin 3) k)
  rw [Matrix.trace_smul, trace_one_fin3, smul_eq_mul]
  have hc : h3.unit.inv * (c * (3 : k)) = c := by
    calc h3.unit.inv * (c * (3 : k)) = c * (h3.unit.inv * (3 : k)) := by ring
      _ = c := by rw [inv_three_mul h3, mul_one]
  rw [hc]

private theorem scalarProj3_eq_zero (h3 : IsUnit (3 : k)) {X : Matrix (Fin 3) (Fin 3) k}
    (hX : X ∈ sl3Subspace k) : scalarProj3 h3 X = 0 := by
  change (h3.unit.inv * Matrix.trace X) • (1 : Matrix (Fin 3) (Fin 3) k) = 0
  rw [mem_sl3Subspace_iff.mp hX, mul_zero, zero_smul]

/-- Both `scalarProj3 h3` and `traceZeroProj3 h3` are idempotent on `M_3(k)`. -/
theorem projectors3_idempotent (h3 : IsUnit (3 : k)) :
    (scalarProj3 h3).comp (scalarProj3 h3) = scalarProj3 h3 ∧
      (traceZeroProj3 h3).comp (traceZeroProj3 h3) = traceZeroProj3 h3 :=
  ⟨LinearMap.ext fun X => scalarProj3_eq_self h3 (scalarProj3_mem_scalarLine3 h3 X),
   LinearMap.ext fun X => by
     change traceZeroProj3 h3 X - scalarProj3 h3 (traceZeroProj3 h3 X) = traceZeroProj3 h3 X
     rw [scalarProj3_eq_zero h3 (traceZeroProj3_mem_sl3 h3 X), sub_zero]⟩

/-- Mutual projector orthogonality `scalarProj3 ∘ traceZeroProj3 = 0` and reverse. -/
theorem scalarProj3_traceZeroProj3_ortho (h3 : IsUnit (3 : k)) :
    (scalarProj3 h3).comp (traceZeroProj3 h3) = 0 ∧
      (traceZeroProj3 h3).comp (scalarProj3 h3) = 0 :=
  ⟨LinearMap.ext fun X => scalarProj3_eq_zero h3 (traceZeroProj3_mem_sl3 h3 X),
   LinearMap.ext fun X => by
     change scalarProj3 h3 X - scalarProj3 h3 (scalarProj3 h3 X) = 0
     rw [scalarProj3_eq_self h3 (scalarProj3_mem_scalarLine3 h3 X), sub_self]⟩

/-- Disjointness and spanning of `scalarLine3 k` and `sl3Subspace k` under `IsUnit (3 : k)`. -/
theorem disjoint_and_sup_scalarLine3_sl3 (h3 : IsUnit (3 : k)) :
    Disjoint (scalarLine3 k) (sl3Subspace k) ∧ scalarLine3 k ⊔ sl3Subspace k = ⊤ :=
  ⟨Submodule.disjoint_def.mpr fun _ hs hsl =>
     (scalarProj3_eq_self h3 hs).symm.trans (scalarProj3_eq_zero h3 hsl),
   eq_top_iff.mpr fun X _ => scalarProj3_add_traceZeroProj3 h3 X ▸
     Submodule.add_mem_sup (scalarProj3_mem_scalarLine3 h3 X) (traceZeroProj3_mem_sl3 h3 X)⟩

/-- Direct-sum complementarity `M_3(k) = k · I_3 ⊕ sl_3(k)` whenever `IsUnit (3 : k)`. -/
theorem isCompl_scalarLine3_sl3 (h3 : IsUnit (3 : k)) :
    IsCompl (scalarLine3 k) (sl3Subspace k) :=
  IsCompl.of_eq (disjoint_and_sup_scalarLine3_sl3 h3).1.eq_bot
    (disjoint_and_sup_scalarLine3_sl3 h3).2

/-- Associative commutator Lie bracket `[X, Y] = X * Y - Y * X` on `M_3(k)`. -/
def gl3LieBracket (X Y : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k := X * Y - Y * X

/-- Commutator closure `[M_3(k), M_3(k)] ⊆ sl_3(k)`. -/
theorem gl3LieBracket_mem_sl3 (X Y : Matrix (Fin 3) (Fin 3) k) :
    gl3LieBracket X Y ∈ sl3Subspace k := by
  simp only [mem_sl3Subspace_iff, gl3LieBracket, Matrix.trace_sub, Matrix.trace_mul_comm X Y,
    sub_self]

/-- Restricted Lie bracket on `sl3Subspace k`. -/
def sl3LieBracket (X Y : sl3Subspace k) : sl3Subspace k :=
  ⟨gl3LieBracket X.1 Y.1, gl3LieBracket_mem_sl3 X.1 Y.1⟩

/-- Alternating identity `[X, X] = 0` and skew-symmetry `[X, Y] = -[Y, X]` on `sl3Subspace k`. -/
theorem sl3LieBracket_self_and_skew (X Y : sl3Subspace k) :
    sl3LieBracket X X = 0 ∧ sl3LieBracket X Y = -sl3LieBracket Y X :=
  ⟨Subtype.ext (sub_self (X.1 * X.1)), Subtype.ext (neg_sub (Y.1 * X.1) (X.1 * Y.1)).symm⟩

/-- Adjoint `GL_3(k)`-conjugation `X ↦ g * X * g⁻¹` on `M_3(k)` using `g.inv`. -/
def adGL3 (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun X := g.val * X * g.inv
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Conjugation by `1 ∈ GL_3(k)` is the identity on `M_3(k)`. -/
@[scoped simp] theorem adGL3_one (X : Matrix (Fin 3) (Fin 3) k) : adGL3 1 X = X := by
  change (1 : Matrix (Fin 3) (Fin 3) k) * X * 1 = X
  rw [Matrix.one_mul, Matrix.mul_one]

/-- Multiplicativity `adGL3 (g * h) X = adGL3 g (adGL3 h X)`. -/
theorem adGL3_mul (g h : Matrix.GeneralLinearGroup (Fin 3) k) (X : Matrix (Fin 3) (Fin 3) k) :
    adGL3 (g * h) X = adGL3 g (adGL3 h X) := by
  change (g.val * h.val) * X * (h.inv * g.inv) = g.val * (h.val * X * h.inv) * g.inv
  simp only [Matrix.mul_assoc]

/-- The matrix trace is invariant under `adGL3 g`. -/
@[scoped simp] theorem trace_adGL3 (g : Matrix.GeneralLinearGroup (Fin 3) k)
    (X : Matrix (Fin 3) (Fin 3) k) : Matrix.trace (adGL3 g X) = Matrix.trace X := by
  change Matrix.trace (g.val * X * g.inv) = Matrix.trace X
  rw [Matrix.trace_mul_comm (g.val * X) g.inv, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

/-- `adGL3 g` fixes every element of `scalarLine3 k` pointwise and preserves `scalarLine3 k`. -/
theorem adGL3_mem_scalarLine3 (g : Matrix.GeneralLinearGroup (Fin 3) k)
    {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ scalarLine3 k) :
    adGL3 g X = X ∧ adGL3 g X ∈ scalarLine3 k := by
  have heq : adGL3 g X = X := by
    rcases Submodule.mem_span_singleton.mp hX with ⟨c, rfl⟩
    change g.val * (c • 1) * g.inv = c • (1 : Matrix (Fin 3) (Fin 3) k)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, g.val_inv]
  exact ⟨heq, heq.symm ▸ hX⟩

/-- `adGL3 g` preserves `sl3Subspace k`. -/
theorem adGL3_mem_sl3 (g : Matrix.GeneralLinearGroup (Fin 3) k) {X : Matrix (Fin 3) (Fin 3) k}
    (hX : X ∈ sl3Subspace k) : adGL3 g X ∈ sl3Subspace k := by
  rw [mem_sl3Subspace_iff, trace_adGL3, mem_sl3Subspace_iff.mp hX]

/-- Restricted adjoint `GL_3(k)`-action on `sl3Subspace k`. -/
def adSL3 (g : Matrix.GeneralLinearGroup (Fin 3) k) : sl3Subspace k →ₗ[k] sl3Subspace k where
  toFun X := ⟨adGL3 g X.1, adGL3_mem_sl3 g X.2⟩
  map_add' X Y := Subtype.ext (map_add (adGL3 g) X.1 Y.1)
  map_smul' c X := Subtype.ext (map_smul (adGL3 g) c X.1)

/-- `adSL3 1` is the identity on `sl3Subspace k`. -/
@[scoped simp] theorem adSL3_one (X : sl3Subspace k) : adSL3 1 X = X := Subtype.ext (adGL3_one X.1)

/-- Multiplicativity `adSL3 (g * h) X = adSL3 g (adSL3 h X)` on `sl3Subspace k`. -/
theorem adSL3_mul (g h : Matrix.GeneralLinearGroup (Fin 3) k) (X : sl3Subspace k) :
    adSL3 (g * h) X = adSL3 g (adSL3 h X) := Subtype.ext (adGL3_mul g h X.1)

/-- `adGL3 g` commutes with both `scalarProj3 h3` and `traceZeroProj3 h3`. -/
theorem adGL3_comm_projectors3 (h3 : IsUnit (3 : k)) (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    (adGL3 g).comp (scalarProj3 h3) = (scalarProj3 h3).comp (adGL3 g) ∧
      (adGL3 g).comp (traceZeroProj3 h3) = (traceZeroProj3 h3).comp (adGL3 g) := by
  have hs : (adGL3 g).comp (scalarProj3 h3) = (scalarProj3 h3).comp (adGL3 g) :=
    LinearMap.ext fun X => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        (adGL3_mem_scalarLine3 g (scalarProj3_mem_scalarLine3 h3 X)).1]
      change (h3.unit.inv * Matrix.trace X) • 1 =
        (h3.unit.inv * Matrix.trace (adGL3 g X)) • (1 : Matrix (Fin 3) (Fin 3) k)
      rw [trace_adGL3]
  refine ⟨hs, LinearMap.ext fun X => ?_⟩
  simp only [LinearMap.comp_apply, traceZeroProj3, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  have hcomm := LinearMap.congr_fun hs X
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
  rw [hcomm]

private theorem trace_mul_single_one (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) :
    Matrix.trace (X * Matrix.single j i (1 : k)) = X i j := by
  rw [trace_fin3_eq]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [Matrix.mul_apply, Matrix.single]

/-- Off-diagonal elementary root generator `E_{i, j} ∈ sl3Subspace k` for `i ≠ j`. -/
def offDiagSL3 (i j : Fin 3) (hij : i ≠ j) : sl3Subspace k :=
  ⟨Matrix.single i j (1 : k), by
    rw [mem_sl3Subspace_iff]
    have h1 := trace_mul_single_one (1 : Matrix (Fin 3) (Fin 3) k) j i
    rw [Matrix.one_mul] at h1
    rw [h1, Matrix.one_apply_ne hij.symm]⟩

/-- Diagonal Cartan coroot generator `E_{i, i} - E_{j, j} ∈ sl3Subspace k`. -/
def cartanDiffSL3 (i j : Fin 3) : sl3Subspace k :=
  ⟨Matrix.single i i (1 : k) - Matrix.single j j (1 : k), by
    rw [mem_sl3Subspace_iff, Matrix.trace_sub]
    have hi := trace_mul_single_one (1 : Matrix (Fin 3) (Fin 3) k) i i
    have hj := trace_mul_single_one (1 : Matrix (Fin 3) (Fin 3) k) j j
    rw [Matrix.one_mul, Matrix.one_apply_eq] at hi hj
    rw [hi, hj, sub_self]⟩

end CommRingDecomp

/-- Explicit `8`-coordinate `k`-linear isomorphism `sl_3(k) ≃ₗ[k] (Fin 8 → k)` over any field. -/
def sl3CoordEquiv (k : Type*) [Field k] : sl3Subspace k ≃ₗ[k] (Fin 8 → k) :=
  LinearEquiv.ofLinearMap (sl3ToCoord k) (sl3FromCoord k)
    (LinearMap.ext sl3ToCoord_sl3FromCoord) (LinearMap.ext sl3FromCoord_sl3ToCoord)

/-- Over any field `k`, the ambient matrix space `M_3(k)` has `k`-dimension `9`. -/
theorem finrank_matrix_fin3 (k : Type*) [Field k] :
    Module.finrank k (Matrix (Fin 3) (Fin 3) k) = 9 := by
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]

/-- Over any field `k` (arbitrary characteristic), `sl3Subspace k` has `k`-dimension `8`. -/
theorem finrank_sl3Subspace (k : Type*) [Field k] : Module.finrank k (sl3Subspace k) = 8 := by
  rw [(sl3CoordEquiv k).finrank_eq, Module.finrank_fin_fun]

/-- Linear isomorphism `k ≃ₗ[k] scalarLine3 k` given by `c ↦ c • I_3` over any field `k`. -/
def scalarLineEquiv (k : Type*) [Field k] : k ≃ₗ[k] scalarLine3 k :=
  LinearEquiv.ofLinearMap
    { toFun := fun c => ⟨c • 1, Submodule.smul_mem (scalarLine3 k) c (one_mem_scalarLine3 k)⟩
      map_add' := fun a b => Subtype.ext (add_smul a b (1 : Matrix (Fin 3) (Fin 3) k))
      map_smul' := fun a b => Subtype.ext (mul_smul a b (1 : Matrix (Fin 3) (Fin 3) k)) }
    { toFun := fun X => X.1 0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun X => by
      rcases Submodule.mem_span_singleton.mp X.2 with ⟨c, hc⟩
      apply Subtype.ext
      have h00 : X.1 0 0 = c := by
        rw [← hc]
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      change X.1 0 0 • (1 : Matrix (Fin 3) (Fin 3) k) = X.1
      rw [h00, hc])
    (LinearMap.ext fun c => by
      change (c • (1 : Matrix (Fin 3) (Fin 3) k)) 0 0 = c
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one])

/-- `scalarLineEquiv k` sends `1 : k` to `I_3`. -/
@[scoped simp] theorem coe_scalarLineEquiv_one (k : Type*) [Field k] :
    (scalarLineEquiv k 1).1 = (1 : Matrix (Fin 3) (Fin 3) k) :=
  one_smul k (1 : Matrix (Fin 3) (Fin 3) k)

/-- Over any field `k`, the scalar line `scalarLine3 k` has `k`-dimension `1`. -/
theorem finrank_scalarLine3 (k : Type*) [Field k] : Module.finrank k (scalarLine3 k) = 1 := by
  rw [← (scalarLineEquiv k).finrank_eq, Module.finrank_self]

/-- Over any field `k`, `finrank k (sl3Subspace k) + finrank k (scalarLine3 k) = 9`. -/
theorem finrank_sl3_add_scalarLine3 (k : Type*) [Field k] :
    Module.finrank k (sl3Subspace k) + Module.finrank k (scalarLine3 k) =
      Module.finrank k (Matrix (Fin 3) (Fin 3) k) := by
  rw [finrank_sl3Subspace, finrank_scalarLine3, finrank_matrix_fin3]

/-- For every prime `l ≥ 7`, `(3 : ZMod l) ≠ 0`. -/
theorem three_ne_zero_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) : (3 : ZMod l) ≠ 0 := fun h0 => by
  have hle : l ≤ 3 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 l).mp h0)
  omega

/-- For every prime `l ≥ 7`, `(3 : ZMod l)` is a unit in `ZMod l`. -/
theorem isUnit_three_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) : IsUnit (3 : ZMod l) :=
  (three_ne_zero_zmod hl).isUnit

/-- For every prime `l ≥ 7`, `(2 : ZMod l) ≠ 0`. -/
theorem two_ne_zero_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) : (2 : ZMod l) ≠ 0 := fun h0 => by
  have hle : l ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 l).mp h0)
  omega

/-- Unconditional complementarity `M_3(ZMod l) = ZMod l · I_3 ⊕ sl_3(ZMod l)` for primes `l ≥ 7`. -/
theorem isCompl_scalarLine3_sl3_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    IsCompl (scalarLine3 (ZMod l)) (sl3Subspace (ZMod l)) :=
  isCompl_scalarLine3_sl3 (isUnit_three_zmod hl)

/-! ### 2. Strict non-degeneracy of the `GL_3(k)`-invariant trace pairing on `sl_3(k)` -/

/-- Ambient `k`-bilinear trace pairing `(X, Y) ↦ tr(X * Y)` on `M_3(k)`. -/
def gl3TraceBilin (k : Type*) [Field k] :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k →ₗ[k] k :=
  LinearMap.mk₂ k (fun X Y => Matrix.trace (X * Y))
    (fun X Y Z => by rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Z => by rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])

/-- Restricted trace pairing `sl_3(k) →ₗ[k] Dual_k(sl_3(k))` sending `X` to `Y ↦ tr(X.1 * Y.1)`. -/
def sl3TracePairing (k : Type*) [Field k] :
    sl3Subspace k →ₗ[k] Module.Dual k (sl3Subspace k) :=
  LinearMap.mk₂ k (fun X Y => Matrix.trace (X.1 * Y.1))
    (fun X Y Z => by rw [Submodule.coe_add, Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by rw [SetLike.val_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun X Y Z => by rw [Submodule.coe_add, Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by rw [SetLike.val_smul, Matrix.mul_smul, Matrix.trace_smul])

section TracePairingNondegeneracy

variable {k : Type*} [Field k]

/-- Evaluation formula for `gl3TraceBilin k`. -/
@[scoped simp] theorem gl3TraceBilin_apply (X Y : Matrix (Fin 3) (Fin 3) k) :
    gl3TraceBilin k X Y = Matrix.trace (X * Y) := rfl

/-- Symmetry `tr(X * Y) = tr(Y * X)` and `GL_3(k)`-invariance of `gl3TraceBilin k`. -/
theorem gl3TraceBilin_symm_and_adGL3 (g : Matrix.GeneralLinearGroup (Fin 3) k)
    (X Y : Matrix (Fin 3) (Fin 3) k) :
    gl3TraceBilin k X Y = gl3TraceBilin k Y X ∧
      gl3TraceBilin k (adGL3 g X) (adGL3 g Y) = gl3TraceBilin k X Y := by
  refine ⟨Matrix.trace_mul_comm X Y, ?_⟩
  have hmul : adGL3 g X * adGL3 g Y = adGL3 g (X * Y) := by
    change (g.val * X * g.inv) * (g.val * Y * g.inv) = g.val * (X * Y) * g.inv
    calc (g.val * X * g.inv) * (g.val * Y * g.inv)
        = g.val * X * (g.inv * g.val) * Y * g.inv := by simp only [Matrix.mul_assoc]
      _ = g.val * (X * Y) * g.inv := by rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val X Y]
  rw [gl3TraceBilin_apply, hmul, trace_adGL3, gl3TraceBilin_apply]

/-- `scalarLine3 k` and `sl3Subspace k` are mutually orthogonal under `gl3TraceBilin k`. -/
theorem gl3TraceBilin_scalar_sl3_eq_zero {S Y : Matrix (Fin 3) (Fin 3) k}
    (hS : S ∈ scalarLine3 k) (hY : Y ∈ sl3Subspace k) : gl3TraceBilin k S Y = 0 := by
  rcases Submodule.mem_span_singleton.mp hS with ⟨c, rfl⟩
  rw [gl3TraceBilin_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    mem_sl3Subspace_iff.mp hY, smul_zero]

/-- Evaluation formula for `sl3TracePairing k`. -/
@[scoped simp] theorem sl3TracePairing_apply (X Y : sl3Subspace k) :
    sl3TracePairing k X Y = Matrix.trace (X.1 * Y.1) := rfl

/-- Symmetry and `GL_3(k)`-invariance of `sl3TracePairing k` under `adSL3 g`. -/
theorem sl3TracePairing_symm_and_adSL3 (g : Matrix.GeneralLinearGroup (Fin 3) k)
    (X Y : sl3Subspace k) :
    sl3TracePairing k X Y = sl3TracePairing k Y X ∧
      sl3TracePairing k (adSL3 g X) (adSL3 g Y) = sl3TracePairing k X Y :=
  ⟨Matrix.trace_mul_comm X.1 Y.1, (gl3TraceBilin_symm_and_adGL3 g X.1 Y.1).2⟩

/-- Every off-diagonal root generator `offDiagSL3 i j hij` over a field `k` is nonzero. -/
theorem offDiagSL3_ne_zero (i j : Fin 3) (hij : i ≠ j) : offDiagSL3 (k := k) i j hij ≠ 0 := by
  intro h0
  have hent := congr_fun (congr_fun (congr_arg Subtype.val h0) i) j
  simp only [offDiagSL3, Matrix.single_apply_same, Submodule.coe_zero, Matrix.zero_apply] at hent
  exact one_ne_zero hent

/-- Pairing `X ∈ sl3Subspace k` with `offDiagSL3 j i hij` extracts `X.1 i j`. -/
@[scoped simp] theorem sl3TracePairing_offDiagSL3 (X : sl3Subspace k) (i j : Fin 3) (hij : j ≠ i) :
    sl3TracePairing k X (offDiagSL3 j i hij) = X.1 i j := trace_mul_single_one X.1 i j

/-- Pairing `X ∈ sl3Subspace k` with `cartanDiffSL3 i j` extracts `X.1 i i - X.1 j j`. -/
@[scoped simp] theorem sl3TracePairing_cartanDiffSL3 (X : sl3Subspace k) (i j : Fin 3) :
    sl3TracePairing k X (cartanDiffSL3 i j) = X.1 i i - X.1 j j := by
  change Matrix.trace (X.1 * (Matrix.single i i 1 - Matrix.single j j 1)) = X.1 i i - X.1 j j
  rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_single_one, trace_mul_single_one]

/-- **Thorne §2.1 / Lemma 2.5 non-degeneracy (injectivity)**: whenever `IsUnit (3 : k)`, the
restricted trace pairing `sl3TracePairing k` on `sl3Subspace k` is injective. -/
theorem sl3TracePairing_injective (h3 : IsUnit (3 : k)) :
    Function.Injective (sl3TracePairing k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro X hX
  rw [LinearMap.mem_ker] at hX
  have hoff : ∀ i j : Fin 3, i ≠ j → X.1 i j = 0 := fun i j hij => by
    simpa only [LinearMap.zero_apply, sl3TracePairing_offDiagSL3] using
      LinearMap.congr_fun hX (offDiagSL3 j i hij.symm)
  have hd02 : X.1 0 0 = X.1 2 2 := sub_eq_zero.mp (by
    simpa only [LinearMap.zero_apply, sl3TracePairing_cartanDiffSL3] using
      LinearMap.congr_fun hX (cartanDiffSL3 0 2))
  have hd12 : X.1 1 1 = X.1 2 2 := sub_eq_zero.mp (by
    simpa only [LinearMap.zero_apply, sl3TracePairing_cartanDiffSL3] using
      LinearMap.congr_fun hX (cartanDiffSL3 1 2))
  have h3x : (3 : k) * X.1 2 2 = 0 := by
    have htr := X.2
    rw [mem_sl3Subspace_iff, trace_fin3_eq, hd02, hd12] at htr
    linear_combination htr
  have hd22 : X.1 2 2 = 0 := by
    calc X.1 2 2 = (h3.unit.inv * (3 : k)) * X.1 2 2 := by rw [inv_three_mul h3, one_mul]
      _ = h3.unit.inv * ((3 : k) * X.1 2 2) := by ring
      _ = 0 := by rw [h3x, mul_zero]
  apply Subtype.ext
  ext i j
  simp only [Submodule.coe_zero, Matrix.zero_apply]
  exact if hij : i = j then by
    subst hij
    exact match i with | 0 => hd02.trans hd22 | 1 => hd12.trans hd22 | 2 => hd22
  else hoff i j hij

/-- **Strict trace self-duality of `sl_3(k)`**: `sl3TracePairing k` is bijective under
`IsUnit (3 : k)`. -/
theorem sl3TracePairing_bijective (h3 : IsUnit (3 : k)) :
    Function.Bijective (sl3TracePairing k) :=
  ⟨sl3TracePairing_injective h3,
   (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
     (sl3TracePairing_injective h3)⟩

/-- Canonical `k`-linear self-duality isomorphism `sl_3(k) ≃ₗ[k] Dual_k(sl_3(k))`. -/
noncomputable def sl3SelfDualEquiv (h3 : IsUnit (3 : k)) :
    sl3Subspace k ≃ₗ[k] Module.Dual k (sl3Subspace k) :=
  LinearEquiv.ofBijective (sl3TracePairing k) (sl3TracePairing_bijective h3)

/-- Contragredient `GL_3(k)`-action on `Module.Dual k (sl3Subspace k)`. -/
def contragredientSL3 (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    Module.Dual k (sl3Subspace k) →ₗ[k] Module.Dual k (sl3Subspace k) where
  toFun φ := φ.comp (adSL3 ⟨g.inv, g.val, g.inv_val, g.val_inv⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `contragredientSL3 1` acts as the identity on `Module.Dual k (sl3Subspace k)`. -/
@[scoped simp] theorem contragredientSL3_one (φ : Module.Dual k (sl3Subspace k)) :
    contragredientSL3 1 φ = φ :=
  LinearMap.ext fun Y => by
    change φ (adSL3 1 Y) = φ Y
    rw [adSL3_one]

/-- `sl3SelfDualEquiv h3` intertwines `adSL3 g` with `contragredientSL3 g` (`ad^0 ≅ (ad^0)*`). -/
theorem sl3SelfDualEquiv_intertwines (h3 : IsUnit (3 : k))
    (g : Matrix.GeneralLinearGroup (Fin 3) k) (X : sl3Subspace k) :
    sl3SelfDualEquiv h3 (adSL3 g X) = contragredientSL3 g (sl3SelfDualEquiv h3 X) :=
  LinearMap.ext fun Y => by
    let ginv : Matrix.GeneralLinearGroup (Fin 3) k := ⟨g.inv, g.val, g.inv_val, g.val_inv⟩
    change sl3TracePairing k (adSL3 g X) Y = sl3TracePairing k X (adSL3 ginv Y)
    have hprev := (sl3TracePairing_symm_and_adSL3 g X (adSL3 ginv Y)).2
    have hmul : g * ginv = 1 := Units.ext g.val_inv
    rw [← adSL3_mul, hmul, adSL3_one] at hprev
    exact hprev

/-- Trace-orthogonal complement `{X ∈ sl_3(k) | ∀ Y ∈ W, tr(X Y) = 0}` of `W ≤ sl3Subspace k`. -/
def sl3Orthogonal (W : Submodule k (sl3Subspace k)) : Submodule k (sl3Subspace k) :=
  LinearMap.ker ((Submodule.dualRestrict W).comp (sl3TracePairing k))

/-- Membership characterization for `sl3Orthogonal W`. -/
theorem mem_sl3Orthogonal_iff {W : Submodule k (sl3Subspace k)} {X : sl3Subspace k} :
    X ∈ sl3Orthogonal W ↔ ∀ Y ∈ W, Matrix.trace (X.1 * Y.1) = 0 :=
  ⟨fun hX Y hY => LinearMap.congr_fun (LinearMap.mem_ker.mp hX) ⟨Y, hY⟩,
   fun hall => LinearMap.mem_ker.mpr (LinearMap.ext fun Y => hall Y.1 Y.2)⟩

/-- Orthogonal complements of `⊥` and `⊤` inside `sl3Subspace k` under `IsUnit (3 : k)`. -/
theorem sl3Orthogonal_bot_and_top (h3 : IsUnit (3 : k)) :
    sl3Orthogonal (⊥ : Submodule k (sl3Subspace k)) = ⊤ ∧
      sl3Orthogonal (⊤ : Submodule k (sl3Subspace k)) = ⊥ :=
  ⟨eq_top_iff.mpr fun X _ => LinearMap.mem_ker.mpr <| LinearMap.ext fun Y => by
     change Matrix.trace (X.1 * Y.1.1) = 0
     rw [(Submodule.mem_bot (R := k)).mp Y.2, Submodule.coe_zero, Matrix.mul_zero,
       Matrix.trace_zero],
   (Submodule.eq_bot_iff _).mpr fun _ hX => sl3TracePairing_injective h3 <|
     (LinearMap.ext fun Y =>
       LinearMap.congr_fun (LinearMap.mem_ker.mp hX) ⟨Y, Submodule.mem_top⟩).trans
       (map_zero (sl3TracePairing k)).symm⟩

/-- **Exact trace-orthogonal dimension law on `sl_3(k)`**: under `IsUnit (3 : k)`,
`finrank k W + finrank k (sl3Orthogonal W) = 8` for every `W ≤ sl3Subspace k`. -/
theorem finrank_add_finrank_sl3Orthogonal (h3 : IsUnit (3 : k)) (W : Submodule k (sl3Subspace k)) :
    Module.finrank k W + Module.finrank k (sl3Orthogonal W) = 8 := by
  set f : sl3Subspace k →ₗ[k] Module.Dual k W :=
    (Submodule.dualRestrict W).comp (sl3TracePairing k)
  have hsurj : Function.Surjective f := fun ψ => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
    obtain ⟨X, rfl⟩ := (sl3TracePairing_bijective h3).2 φ
    exact ⟨X, hφ⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq (K := k) (V := W),
    finrank_sl3Subspace] at hrk
  exact hrk

end TracePairingNondegeneracy

/-- For every prime `l ≥ 7`, `sl3TracePairing (ZMod l)` is bijective. -/
theorem sl3TracePairing_bijective_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    Function.Bijective (sl3TracePairing (ZMod l)) :=
  sl3TracePairing_bijective (isUnit_three_zmod hl)

/-! ### 3. Regular semisimple elements, Frobenius projectors, and Taylor–Wiles selection -/

/-- Diagonal `GL_3(k)` element `diag(d_0, d_1, d_2)` attached to three units `d : Fin 3 → kˣ`. -/
def regDiagGL3 {k : Type*} [CommRing k] (d : Fin 3 → kˣ) :
    Matrix.GeneralLinearGroup (Fin 3) k :=
  ⟨Matrix.diagonal (fun i => (d i : k)), Matrix.diagonal (fun i => (d i).inv),
   (Matrix.diagonal_mul_diagonal _ _).trans <|
     (congr_arg Matrix.diagonal (funext fun i => (d i).val_inv)).trans Matrix.diagonal_one,
   (Matrix.diagonal_mul_diagonal _ _).trans <|
     (congr_arg Matrix.diagonal (funext fun i => (d i).inv_val)).trans Matrix.diagonal_one⟩

/-- `regDiagGL3` sends `1` to `1 ∈ GL_3(k)`. -/
@[scoped simp] theorem regDiagGL3_one (k : Type*) [CommRing k] :
    regDiagGL3 (1 : Fin 3 → kˣ) = 1 := by
  ext i j
  change Matrix.diagonal (fun _ => ((1 : kˣ) : k)) i j = (1 : Matrix (Fin 3) (Fin 3) k) i j
  rw [Units.val_one, Matrix.diagonal_one]

/-- Rank-`1` diagonal Frobenius idempotent `E_{i, i} = Matrix.single i i 1 ∈ M_3(k)`. -/
def projSingle3 {k : Type*} [CommRing k] (i : Fin 3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.single i i (1 : k)

/-- The three rank-`1` diagonal projections sum to `I_3`. -/
theorem sum_projSingle3_eq_one (k : Type*) [CommRing k] :
    projSingle3 (k := k) 0 + projSingle3 (k := k) 1 + projSingle3 (k := k) 2 = 1 :=
  Matrix.ext fun i j => match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      by simp [projSingle3, Matrix.single]

section CommRingRegular

variable {k : Type*} [CommRing k]

/-- `regDiagGL3` is multiplicative in `d`. -/
theorem regDiagGL3_mul (d e : Fin 3 → kˣ) : regDiagGL3 (d * e) = regDiagGL3 d * regDiagGL3 e := by
  ext i j
  change Matrix.diagonal (fun m => ((d m * e m : kˣ) : k)) i j =
    (Matrix.diagonal (fun m => (d m : k)) * Matrix.diagonal (fun m => (e m : k))) i j
  rw [Matrix.diagonal_mul_diagonal]
  rfl

/-- Entrywise formula `(adGL3 (regDiagGL3 d) X) i j = d_i * X_{i, j} * d_j⁻¹`. -/
theorem adGL3_regDiagGL3_apply (d : Fin 3 → kˣ) (X : Matrix (Fin 3) (Fin 3) k) (i j : Fin 3) :
    adGL3 (regDiagGL3 d) X i j = (d i : k) * X i j * (d j).inv := by
  change (Matrix.diagonal (fun m => (d m : k)) * X *
    Matrix.diagonal (fun m => (d m).inv)) i j = (d i : k) * X i j * (d j).inv
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Regularity predicate: the three diagonal eigenvalues `d_0, d_1, d_2 ∈ k` are distinct. -/
def IsRegularEigen3 (d : Fin 3 → kˣ) : Prop := Function.Injective (fun i => (d i : k))

/-- Adjoint coboundary operator `1 - Ad_{regDiagGL3 d}` on `sl3Subspace k`. -/
def oneSubAdSL3 (d : Fin 3 → kˣ) : sl3Subspace k →ₗ[k] sl3Subspace k :=
  LinearMap.id - adSL3 (regDiagGL3 d)

/-- Entrywise root-scaling formula `(oneSubAdSL3 d X).1 i j = (1 - d_i * d_j⁻¹) * X.1 i j`. -/
theorem oneSubAdSL3_apply_entry (d : Fin 3 → kˣ) (X : sl3Subspace k) (i j : Fin 3) :
    (oneSubAdSL3 d X).1 i j = (1 - (d i : k) * (d j).inv) * X.1 i j := by
  change X.1 i j - adGL3 (regDiagGL3 d) X.1 i j = (1 - (d i : k) * (d j).inv) * X.1 i j
  rw [adGL3_regDiagGL3_apply]
  ring

/-- Every diagonal entry of `oneSubAdSL3 d X` vanishes unconditionally. -/
@[scoped simp] theorem oneSubAdSL3_diag_eq_zero (d : Fin 3 → kˣ) (X : sl3Subspace k) (i : Fin 3) :
    (oneSubAdSL3 d X).1 i i = 0 := by
  rw [oneSubAdSL3_apply_entry, (d i).val_inv, sub_self, zero_mul]

/-- `projSingle3 i` is idempotent and distinct diagonal projections are orthogonal. -/
theorem projSingle3_idem_and_ortho (i : Fin 3) {j : Fin 3} (hij : i ≠ j) :
    projSingle3 (k := k) i * projSingle3 (k := k) i = projSingle3 (k := k) i ∧
      projSingle3 (k := k) i * projSingle3 (k := k) j = 0 :=
  ⟨by simp only [projSingle3, Matrix.single_mul_single_same, mul_one],
   Matrix.single_mul_single_of_ne (1 : k) i i j hij (1 : k)⟩

/-- Every rank-`1` diagonal projection `projSingle3 i` has trace `1`. -/
@[scoped simp] theorem trace_projSingle3 (i : Fin 3) :
    Matrix.trace (projSingle3 (k := k) i) = 1 := by
  have h1 := trace_mul_single_one (1 : Matrix (Fin 3) (Fin 3) k) i i
  rw [Matrix.one_mul, Matrix.one_apply_eq] at h1
  exact h1

/-- Spectral decomposition `(regDiagGL3 d).1 = ∑ i, d_i • projSingle3 i`. -/
theorem regDiagGL3_eq_sum_projSingle3 (d : Fin 3 → kˣ) :
    (regDiagGL3 d).1 =
      (d 0 : k) • projSingle3 0 + (d 1 : k) • projSingle3 1 + (d 2 : k) • projSingle3 2 :=
  Matrix.ext fun i j => by
    change Matrix.diagonal (fun m => (d m : k)) i j =
      (((d 0 : k) • projSingle3 (k := k) 0 + (d 1 : k) • projSingle3 (k := k) 1 +
        (d 2 : k) • projSingle3 (k := k) 2 : Matrix (Fin 3) (Fin 3) k)) i j
    exact match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        by simp [projSingle3, Matrix.single]

/-- Split semisimplicity predicate on `GL_3(k)`: conjugacy `g * c = c * regDiagGL3 d`. -/
def IsSplitSemisimple3 (g : Matrix.GeneralLinearGroup (Fin 3) k) : Prop :=
  ∃ c : Matrix.GeneralLinearGroup (Fin 3) k, ∃ d : Fin 3 → kˣ, g * c = c * regDiagGL3 d

/-- Every diagonal matrix `regDiagGL3 d` is split semisimple in `GL_3(k)`. -/
theorem isSplitSemisimple3_regDiagGL3 (d : Fin 3 → kˣ) : IsSplitSemisimple3 (regDiagGL3 d) :=
  ⟨1, d, by rw [mul_one, one_mul]⟩

/-- Split semisimplicity is invariant under `GL_3(k)`-conjugation. -/
theorem isSplitSemisimple3_conj (u : Matrix.GeneralLinearGroup (Fin 3) k)
    {g : Matrix.GeneralLinearGroup (Fin 3) k} (hg : IsSplitSemisimple3 g) :
    IsSplitSemisimple3 (u * g * ⟨u.inv, u.val, u.inv_val, u.val_inv⟩) := by
  rcases hg with ⟨c, d, hgc⟩
  have hu : (⟨u.inv, u.val, u.inv_val, u.val_inv⟩ : Matrix.GeneralLinearGroup (Fin 3) k) * u = 1 :=
    Units.ext u.inv_val
  refine ⟨u * c, d, ?_⟩
  calc u * g * ⟨u.inv, u.val, u.inv_val, u.val_inv⟩ * (u * c)
      = u * g * (⟨u.inv, u.val, u.inv_val, u.val_inv⟩ * u) * c := by simp only [mul_assoc]
    _ = u * (g * c) := by rw [hu, mul_one, mul_assoc]
    _ = u * c * regDiagGL3 d := by rw [hgc, mul_assoc]

end CommRingRegular

/-- Off-diagonal coordinate projection `sl3Subspace k →ₗ[k] (Fin 6 → k)`. -/
def sl3OffDiagProj (k : Type*) [Field k] : sl3Subspace k →ₗ[k] (Fin 6 → k) where
  toFun X := fun
    | 0 => X.1 0 1 | 1 => X.1 0 2 | 2 => X.1 1 0
    | 3 => X.1 1 2 | 4 => X.1 2 0 | 5 => X.1 2 1
  map_add' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  map_smul' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 => rfl

/-- Diagonal coordinate projection `sl3Subspace k →ₗ[k] (Fin 2 → k)` extracting `(X 0 0, X 1 1)`. -/
def sl3DiagProj (k : Type*) [Field k] : sl3Subspace k →ₗ[k] (Fin 2 → k) where
  toFun X := fun | 0 => X.1 0 0 | 1 => X.1 1 1
  map_add' _ _ := funext fun | 0 | 1 => rfl
  map_smul' _ _ := funext fun | 0 | 1 => rfl

/-- The `2`-dimensional trace-zero diagonal Cartan subalgebra `ker (sl3OffDiagProj k)`. -/
def cartanSL3 (k : Type*) [Field k] : Submodule k (sl3Subspace k) :=
  LinearMap.ker (sl3OffDiagProj k)

/-- The `6`-dimensional zero-diagonal root subspace `ker (sl3DiagProj k)`. -/
def rootSubspaceSL3 (k : Type*) [Field k] : Submodule k (sl3Subspace k) :=
  LinearMap.ker (sl3DiagProj k)

/-- Both `sl3OffDiagProj k` and `sl3DiagProj k` are surjective. -/
theorem surjective_offDiag_and_diag_proj (k : Type*) [Field k] :
    Function.Surjective (sl3OffDiagProj k) ∧ Function.Surjective (sl3DiagProj k) :=
  ⟨fun w => ⟨sl3FromCoord k fun
     | 0 | 1 => 0 | 2 => w 0 | 3 => w 1 | 4 => w 2 | 5 => w 3 | 6 => w 4 | 7 => w 5,
     funext fun | 0 | 1 | 2 | 3 | 4 | 5 => rfl⟩,
   fun w => ⟨sl3FromCoord k fun | 0 => w 0 | 1 => w 1 | 2 | 3 | 4 | 5 | 6 | 7 => 0,
     funext fun | 0 | 1 => rfl⟩⟩

/-- Dimensions `finrank k (cartanSL3 k) = 2` and `finrank k (rootSubspaceSL3 k) = 6`. -/
theorem finrank_cartan_and_root_sl3 (k : Type*) [Field k] :
    Module.finrank k (cartanSL3 k) = 2 ∧ Module.finrank k (rootSubspaceSL3 k) = 6 := by
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (sl3OffDiagProj k)
  rw [LinearMap.range_eq_top.mpr (surjective_offDiag_and_diag_proj k).1, finrank_top,
    Module.finrank_fin_fun, finrank_sl3Subspace] at hrk1
  change 6 + Module.finrank k (cartanSL3 k) = 8 at hrk1
  have hrk2 := LinearMap.finrank_range_add_finrank_ker (sl3DiagProj k)
  rw [LinearMap.range_eq_top.mpr (surjective_offDiag_and_diag_proj k).2, finrank_top,
    Module.finrank_fin_fun, finrank_sl3Subspace] at hrk2
  change 2 + Module.finrank k (rootSubspaceSL3 k) = 8 at hrk2
  exact ⟨by omega, by omega⟩

section FieldRegularAndTaylorWiles

variable {k : Type*} [Field k]

/-- When `IsRegularEigen3 d`, `ker (oneSubAdSL3 d) = cartanSL3 k`. -/
theorem ker_oneSubAdSL3_eq_cartan {d : Fin 3 → kˣ} (hd : IsRegularEigen3 d) :
    LinearMap.ker (oneSubAdSL3 d) = cartanSL3 k := by
  ext X
  rw [LinearMap.mem_ker, cartanSL3, LinearMap.mem_ker]
  have hfactor : ∀ i j : Fin 3, i ≠ j → (1 - (d i : k) * (d j).inv) ≠ 0 := fun i j hij hzero => by
    have hmul : (d i : k) * (d j).inv = 1 := (sub_eq_zero.mp hzero).symm
    have heq : (d i : k) = (d j : k) := by
      calc (d i : k) = (d i : k) * ((d j).inv * (d j : k)) := by rw [(d j).inv_val, mul_one]
        _ = ((d i : k) * (d j).inv) * (d j : k) := by ring
        _ = (d j : k) := by rw [hmul, one_mul]
    exact hij (hd heq)
  refine ⟨fun hX => ?_, fun hX => Subtype.ext <| Matrix.ext fun i j => ?_⟩
  · have hent : ∀ i j : Fin 3, i ≠ j → X.1 i j = 0 := fun i j hij => by
      have h0 : (oneSubAdSL3 d X).1 i j = 0 := by rw [hX, Submodule.coe_zero, Matrix.zero_apply]
      rw [oneSubAdSL3_apply_entry] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hfactor i j hij)
    exact funext fun
      | 0 => hent 0 1 (by decide) | 1 => hent 0 2 (by decide) | 2 => hent 1 0 (by decide)
      | 3 => hent 1 2 (by decide) | 4 => hent 2 0 (by decide) | 5 => hent 2 1 (by decide)
  · if hij : i = j then
      subst hij
      exact oneSubAdSL3_diag_eq_zero d X i
    else
      rw [oneSubAdSL3_apply_entry]
      have hxij : X.1 i j = 0 := match i, j with
        | 0, 0 | 1, 1 | 2, 2 => False.elim (hij rfl)
        | 0, 1 => congr_fun hX 0 | 0, 2 => congr_fun hX 1 | 1, 0 => congr_fun hX 2
        | 1, 2 => congr_fun hX 3 | 2, 0 => congr_fun hX 4 | 2, 1 => congr_fun hX 5
      rw [hxij, mul_zero]
      rfl

/-- Under `IsRegularEigen3 d`, `ker (oneSubAdSL3 d)` has rank `2` and `range` has rank `6`. -/
theorem finrank_ker_and_range_oneSubAdSL3 {d : Fin 3 → kˣ} (hd : IsRegularEigen3 d) :
    Module.finrank k (LinearMap.ker (oneSubAdSL3 d)) = 2 ∧
      Module.finrank k (LinearMap.range (oneSubAdSL3 d)) = 6 := by
  have hk : Module.finrank k (LinearMap.ker (oneSubAdSL3 d)) = 2 := by
    rw [ker_oneSubAdSL3_eq_cartan hd, (finrank_cartan_and_root_sl3 k).1]
  have hrk := LinearMap.finrank_range_add_finrank_ker (oneSubAdSL3 d)
  rw [hk, finrank_sl3Subspace] at hrk
  exact ⟨hk, by omega⟩

/-- When `IsRegularEigen3 d`, `range (oneSubAdSL3 d) = rootSubspaceSL3 k` and is complementary
to `ker (oneSubAdSL3 d)`. -/
theorem range_and_isCompl_oneSubAdSL3 {d : Fin 3 → kˣ} (hd : IsRegularEigen3 d) :
    LinearMap.range (oneSubAdSL3 d) = rootSubspaceSL3 k ∧
      IsCompl (LinearMap.ker (oneSubAdSL3 d)) (LinearMap.range (oneSubAdSL3 d)) := by
  have hrange : LinearMap.range (oneSubAdSL3 d) = rootSubspaceSL3 k := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro Y ⟨X, rfl⟩
      exact funext fun | 0 => oneSubAdSL3_diag_eq_zero d X 0 | 1 => oneSubAdSL3_diag_eq_zero d X 1
    · rw [(finrank_ker_and_range_oneSubAdSL3 hd).2, (finrank_cartan_and_root_sl3 k).2]
  refine ⟨hrange, ?_⟩
  rw [ker_oneSubAdSL3_eq_cartan hd, hrange]
  have hdisj : Disjoint (cartanSL3 k) (rootSubspaceSL3 k) :=
    Submodule.disjoint_def.mpr fun X hcart hroot => (sl3CoordEquiv k).injective <|
      (funext fun
        | 0 => congr_fun hroot 0 | 1 => congr_fun hroot 1
        | 2 => congr_fun hcart 0 | 3 => congr_fun hcart 1 | 4 => congr_fun hcart 2
        | 5 => congr_fun hcart 3 | 6 => congr_fun hcart 4 | 7 => congr_fun hcart 5).trans
        (map_zero (sl3CoordEquiv k)).symm
  have hsup : cartanSL3 k ⊔ rootSubspaceSL3 k = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (cartanSL3 k) (rootSubspaceSL3 k)
    rw [hdisj.eq_bot, finrank_bot, add_zero, (finrank_cartan_and_root_sl3 k).1,
      (finrank_cartan_and_root_sl3 k).2] at hsum
    exact (finrank_sl3Subspace k).symm ▸ hsum
  exact IsCompl.of_eq hdisj.eq_bot hsup

/-- Trace-zero Frobenius projection `π^0_i = E_{i, i} - 3⁻¹ • I_3 ∈ sl3Subspace k`. -/
noncomputable def traceZeroDiagProj (h3 : IsUnit (3 : k)) (i : Fin 3) : sl3Subspace k :=
  ⟨traceZeroProj3 h3 (projSingle3 i), traceZeroProj3_mem_sl3 h3 (projSingle3 i)⟩

/-- Explicit matrix formula `(traceZeroDiagProj h3 i).1 = E_{i, i} - 3⁻¹ • I_3`. -/
theorem coe_traceZeroDiagProj (h3 : IsUnit (3 : k)) (i : Fin 3) :
    (traceZeroDiagProj h3 i).1 = projSingle3 i - h3.unit.inv • (1 : Matrix (Fin 3) (Fin 3) k) := by
  change projSingle3 i - (h3.unit.inv * Matrix.trace (projSingle3 (k := k) i)) •
    (1 : Matrix (Fin 3) (Fin 3) k) = _
  rw [trace_projSingle3, mul_one]

/-- Pairing any `ψ ∈ sl3Subspace k` with `traceZeroDiagProj h3 i` extracts `ψ.1 i i`. -/
@[scoped simp] theorem sl3TracePairing_traceZeroDiagProj (h3 : IsUnit (3 : k))
    (ψ : sl3Subspace k) (i : Fin 3) :
    sl3TracePairing k ψ (traceZeroDiagProj h3 i) = ψ.1 i i := by
  have htr0 : Matrix.trace ψ.1 = 0 := ψ.2
  rw [sl3TracePairing_apply, coe_traceZeroDiagProj, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr0, smul_zero, sub_zero]
  exact trace_mul_single_one ψ.1 i i

/-- Non-vanishing `π^0_i ≠ 0` and self-pairing `tr(π^0_i · π^0_i) = 2 * 3⁻¹`. -/
theorem traceZeroDiagProj_ne_zero_and_self_pair (h3 : IsUnit (3 : k)) (i : Fin 3) :
    traceZeroDiagProj h3 i ≠ 0 ∧
      sl3TracePairing k (traceZeroDiagProj h3 i) (traceZeroDiagProj h3 i) =
        (2 : k) * h3.unit.inv := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have hij : (if i = 0 then (1 : Fin 3) else 0) ≠ i := match i with | 0 | 1 | 2 => by decide
    have hp := sl3TracePairing_traceZeroDiagProj h3
      (cartanDiffSL3 i (if i = 0 then 1 else 0)) i
    rw [h0, map_zero] at hp
    have hent : (cartanDiffSL3 (k := k) i (if i = 0 then 1 else 0)).1 i i = 1 := by
      change Matrix.single i i (1 : k) i i -
        Matrix.single (if i = 0 then 1 else 0) (if i = 0 then 1 else 0) (1 : k) i i = 1
      rw [Matrix.single_apply_same, Matrix.single_apply]
      simp only [hij, and_self, ↓reduceIte, sub_zero]
    exact one_ne_zero (hent ▸ hp).symm
  · rw [sl3TracePairing_traceZeroDiagProj, coe_traceZeroDiagProj]
    simp only [Matrix.sub_apply, projSingle3, Matrix.single_apply_same, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    calc 1 - h3.unit.inv = (3 : k) * h3.unit.inv - h3.unit.inv := by rw [three_mul_inv h3]
      _ = (2 : k) * h3.unit.inv := by ring

/-- When `(2 : k) ≠ 0` and `IsUnit (3 : k)`, `tr(π^0_i · π^0_i) ≠ 0`. -/
theorem trace_mul_traceZeroDiagProj_ne_zero (h2 : (2 : k) ≠ 0) (h3 : IsUnit (3 : k))
    (i : Fin 3) : sl3TracePairing k (traceZeroDiagProj h3 i) (traceZeroDiagProj h3 i) ≠ 0 := by
  rw [(traceZeroDiagProj_ne_zero_and_self_pair h3 i).2]
  exact mul_ne_zero h2 fun h0 =>
    one_ne_zero ((inv_three_mul h3).symm.trans (by rw [h0, zero_mul]))

/-- The `k`-submodule of `M_3(k)` spanned by all split semisimple elements of `H ≤ GL_3(k)`. -/
def semisimpleSpan (H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k)) :
    Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  Submodule.span k {M : Matrix (Fin 3) (Fin 3) k | ∃ h ∈ H, IsSplitSemisimple3 h ∧ h.1 = M}

/-- **Thorne's Lemma 2.5**: if `IsUnit (3 : k)` and `semisimpleSpan H = ⊤`, then every nonzero
`ψ ∈ sl3Subspace k` pairs nontrivially both with some split semisimple `h ∈ H` and with a
conjugated trace-zero Frobenius projection `adSL3 c (traceZeroDiagProj h3 i)`. -/
theorem thorne_semisimple_separation (h3 : IsUnit (3 : k))
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k)} (hspan : semisimpleSpan H = ⊤)
    {ψ : sl3Subspace k} (hψ : ψ ≠ 0) :
    (∃ h ∈ H, IsSplitSemisimple3 h ∧ Matrix.trace (ψ.1 * h.1) ≠ 0) ∧
      ∃ c : Matrix.GeneralLinearGroup (Fin 3) k, ∃ i : Fin 3,
        sl3TracePairing k ψ (adSL3 c (traceZeroDiagProj h3 i)) ≠ 0 := by
  have hex : ∃ h ∈ H, IsSplitSemisimple3 h ∧ Matrix.trace (ψ.1 * h.1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hψ0 : sl3TracePairing k ψ = 0 := LinearMap.ext fun Y => by
      have hle : semisimpleSpan H ≤ LinearMap.ker (gl3TraceBilin k ψ.1) := by
        rw [semisimpleSpan, Submodule.span_le]
        rintro _ ⟨h, hhH, hss, rfl⟩
        exact hall h hhH hss
      exact hle (hspan ▸ Submodule.mem_top : Y.1 ∈ semisimpleSpan H)
    exact hψ (sl3TracePairing_injective h3 (hψ0.trans (map_zero (sl3TracePairing k)).symm))
  refine ⟨hex, ?_⟩
  rcases hex with ⟨h, _, ⟨c, d, hhc⟩, htr⟩
  have hh_eq : h.1 = adGL3 c (regDiagGL3 d).1 := by
    have hm := congr_arg (fun u : Matrix.GeneralLinearGroup (Fin 3) k => u.val * c.inv) hhc
    simp only [Units.val_mul, Matrix.mul_assoc, c.val_inv, Matrix.mul_one] at hm
    exact hm.trans (Matrix.mul_assoc _ _ _).symm
  have hdecomp : h.1 = (d 0 : k) • adGL3 c (projSingle3 0) +
      (d 1 : k) • adGL3 c (projSingle3 1) + (d 2 : k) • adGL3 c (projSingle3 2) := by
    rw [hh_eq, regDiagGL3_eq_sum_projSingle3, map_add, map_add, map_smul, map_smul, map_smul]
  have htr0 : Matrix.trace ψ.1 = 0 := ψ.2
  have hpair : ∀ i : Fin 3, Matrix.trace (ψ.1 * adGL3 c (projSingle3 i)) =
      sl3TracePairing k ψ (adSL3 c (traceZeroDiagProj h3 i)) := fun i => by
    have hproj : (adSL3 c (traceZeroDiagProj h3 i)).1 =
        adGL3 c (projSingle3 i) - h3.unit.inv • (1 : Matrix (Fin 3) (Fin 3) k) := by
      change adGL3 c (traceZeroDiagProj h3 i).1 = _
      rw [coe_traceZeroDiagProj, map_sub, (adGL3_mem_scalarLine3 c
        (Submodule.smul_mem (scalarLine3 k) _ (one_mem_scalarLine3 k))).1]
    rw [sl3TracePairing_apply, hproj, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, htr0, smul_zero, sub_zero]
  by_contra hnone
  push Not at hnone
  apply htr
  rw [hdecomp, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, hpair 0, hpair 1, hpair 2, hnone c 0, hnone c 1, hnone c 2,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Over any field `k` with `(2 : k) ≠ 0`, split semisimple elements of `GL_3(k)` span `M_3(k)`. -/
theorem semisimpleSpan_top_eq_top (h2 : (2 : k) ≠ 0) :
    semisimpleSpan (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k)) = ⊤ := by
  set u2 : kˣ := Units.mk0 (2 : k) h2
  have hu2 : u2.inv * (2 : k) = 1 := u2.inv_val
  let topSpan := semisimpleSpan (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) k))
  have hmem_ss : ∀ g : Matrix.GeneralLinearGroup (Fin 3) k,
      IsSplitSemisimple3 g → g.1 ∈ topSpan :=
    fun g hg => Submodule.subset_span ⟨g, Subgroup.mem_top g, hg, rfl⟩
  have h1_mem : (1 : Matrix (Fin 3) (Fin 3) k) ∈ topSpan :=
    hmem_ss 1 (regDiagGL3_one k ▸ isSplitSemisimple3_regDiagGL3 (1 : Fin 3 → kˣ))
  let dj : Fin 3 → Fin 3 → kˣ := fun j m => if m = j then -1 else 1
  have hdiff : ∀ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) k) - (regDiagGL3 (dj j)).1 =
      (2 : k) • Matrix.single j j (1 : k) := fun j => Matrix.ext fun r s => by
    change (1 : Matrix (Fin 3) (Fin 3) k) r s - Matrix.diagonal (fun m => (dj j m : k)) r s =
      (2 : k) * Matrix.single j j (1 : k) r s
    match j, r, s with
    | 0, 0, 0 | 1, 1, 1 | 2, 2, 2 =>
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, dj, ↓reduceIte, Units.val_neg,
        Units.val_one, Matrix.single_apply_same, mul_one]
      ring
    | 0, 1, 1 | 0, 2, 2 | 1, 0, 0 | 1, 2, 2 | 2, 0, 0 | 2, 1, 1
    | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1
    | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1
    | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 => simp [dj, Matrix.single]
  have hdiag_mem : ∀ j : Fin 3, Matrix.single j j (1 : k) ∈ topSpan := fun j => by
    have hscale := Submodule.smul_mem topSpan u2.inv
      (hdiff j ▸ Submodule.sub_mem _ h1_mem (hmem_ss _ (isSplitSemisimple3_regDiagGL3 (dj j))))
    rw [smul_smul, hu2, one_smul] at hscale
    exact hscale
  have hsingle_mem : ∀ i j : Fin 3, Matrix.single i j (1 : k) ∈ topSpan := fun i j => by
    if hij : i = j then exact hij ▸ hdiag_mem i
    else
      let shear : Matrix.GeneralLinearGroup (Fin 3) k :=
        ⟨1 + Matrix.single i j (1 : k), 1 - Matrix.single i j (1 : k),
         by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.single_mul_single_of_ne (1 : k) i j i (Ne.symm hij) (1 : k), sub_zero,
              sub_add_cancel],
         by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
              Matrix.single_mul_single_of_ne (1 : k) i j i (Ne.symm hij) (1 : k), add_zero,
              add_sub_cancel_right]⟩
      let shearInv : Matrix.GeneralLinearGroup (Fin 3) k :=
        ⟨shear.inv, shear.val, shear.inv_val, shear.val_inv⟩
      have hshear_ej : adGL3 shear (Matrix.single j j (1 : k)) =
          Matrix.single j j (1 : k) + Matrix.single i j (1 : k) := by
        change (1 + Matrix.single i j (1 : k)) * Matrix.single j j (1 : k) *
          (1 - Matrix.single i j (1 : k)) = _
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.single_mul_single_same, mul_one,
          Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul,
          Matrix.single_mul_single_of_ne (1 : k) j j i (Ne.symm hij) (1 : k),
          Matrix.single_mul_single_of_ne (1 : k) i j i (Ne.symm hij) (1 : k), add_zero, sub_zero]
      have hcalc : (1 : Matrix (Fin 3) (Fin 3) k) - (shear * regDiagGL3 (dj j) * shearInv).1 =
          (2 : k) • (Matrix.single j j (1 : k) + Matrix.single i j (1 : k)) := by
        change (1 : Matrix (Fin 3) (Fin 3) k) - adGL3 shear (regDiagGL3 (dj j)).1 = _
        rw [← (adGL3_mem_scalarLine3 shear (one_mem_scalarLine3 k)).1, ← map_sub, hdiff j,
          map_smul, hshear_ej]
      have hsum1 := Submodule.smul_mem topSpan u2.inv (hcalc ▸ Submodule.sub_mem _ h1_mem
        (hmem_ss _ (isSplitSemisimple3_conj shear (isSplitSemisimple3_regDiagGL3 (dj j)))))
      rw [smul_smul, hu2, one_smul] at hsum1
      have hsub := Submodule.sub_mem _ hsum1 (hdiag_mem j)
      rw [add_sub_cancel_left] at hsub
      exact hsub
  refine eq_top_iff.mpr fun M _ => ?_
  have hm_eq : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Matrix.single i j (1 : k) :=
    Matrix.ext fun r s => match r, s with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        by simp [Fin.sum_univ_three]
  exact hm_eq ▸ Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (M i j) (hsingle_mem i j)

/-- Joint evaluation map `W →ₗ[k] (Fin m → k)` attached to `Λ : I → Module.Dual k W` and `s`. -/
def dualFamilyEval {W I : Type*} [AddCommMonoid W] [Module k W] {m : ℕ}
    (Λ : I → Module.Dual k W) (s : Fin m → I) : W →ₗ[k] (Fin m → k) where
  toFun w j := Λ (s j) w
  map_add' x y := funext fun j => map_add (Λ (s j)) x y
  map_smul' c x := funext fun j => map_smul (Λ (s j)) c x

/-- **Greenberg–Wiles minimal cardinality lower bound**: `ker (dualFamilyEval Λ s) = ⊥` implies
`Module.finrank k W ≤ m`. -/
theorem finrank_le_of_ker_dualFamilyEval {W I : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {m : ℕ} (Λ : I → Module.Dual k W) (s : Fin m → I)
    (hker : LinearMap.ker (dualFamilyEval Λ s) = ⊥) : Module.finrank k W ≤ m := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (dualFamilyEval Λ s)
  rw [hker, finrank_bot, add_zero] at hrk
  have hle := Submodule.finrank_le (LinearMap.range (dualFamilyEval Λ s))
  rw [Module.finrank_fin_fun] at hle
  omega

private theorem surj_of_apply_ne_zero {W : Type*} [AddCommGroup W] [Module k W]
    {φ : Module.Dual k W} {w : W} (hw : φ w ≠ 0) : Function.Surjective φ := fun c => by
  let u : kˣ := Units.mk0 (φ w) hw
  have hu : u.inv * φ w = 1 := u.inv_val
  refine ⟨(c * u.inv) • w, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, hu, mul_one]

private theorem exists_injective_aux_tuple_of_eq {I : Type*} (q : ℕ)
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (Λ : I → Module.Dual k W) (hsep : ∀ w : W, w ≠ 0 → ∃ i : I, Λ i w ≠ 0)
    (hq : Module.finrank k W = q) :
    ∃ s : Fin q → I, Function.Injective s ∧
      LinearMap.ker (dualFamilyEval Λ s) = ⊥ ∧ Function.Bijective (dualFamilyEval Λ s) := by
  induction q generalizing W with
  | zero =>
    have hw_zero : ∀ w : W, w = 0 := fun w => by
      by_contra hw
      obtain ⟨i₀, hi₀⟩ := hsep w hw
      have hrk := LinearMap.finrank_range_add_finrank_ker (Λ i₀)
      rw [LinearMap.range_eq_top.mpr (surj_of_apply_ne_zero hi₀), finrank_top,
        Module.finrank_self, hq] at hrk
      omega
    have hker0 : LinearMap.ker (dualFamilyEval Λ Fin.elim0) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun w _ => hw_zero w
    have hinj0 : Function.Injective (dualFamilyEval Λ Fin.elim0) := LinearMap.ker_eq_bot.mp hker0
    have hdim0 : Module.finrank k W = Module.finrank k (Fin 0 → k) := by
      rw [hq, Module.finrank_fin_fun]
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, hker0, hinj0,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim0).mp hinj0⟩
  | succ q ih =>
    have hne0 : ∃ w₀ : W, w₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton W := ⟨fun x y => (hall x).trans (hall y).symm⟩
      have h0 : Module.finrank k W = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨w₀, hw₀⟩ := hne0
    obtain ⟨i₀, hi₀⟩ := hsep w₀ hw₀
    let W' : Submodule k W := LinearMap.ker (Λ i₀)
    have hdimW' : Module.finrank k W' = q := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (Λ i₀)
      rw [LinearMap.range_eq_top.mpr (surj_of_apply_ne_zero hi₀), finrank_top,
        Module.finrank_self, hq] at hrk
      change 1 + Module.finrank k W' = q + 1 at hrk
      omega
    let Λ' : I → Module.Dual k W' := fun i => (Λ i).comp W'.subtype
    obtain ⟨s', hs'_inj, hs'_ker, hs'_bij⟩ :=
      ih Λ' (fun u hu => hsep u.1 fun h0 => hu (Subtype.ext h0)) hdimW'
    let s : Fin (q + 1) → I := Fin.cons i₀ s'
    have hne_i₀ : ∀ j : Fin q, s' j ≠ i₀ := fun j heq => by
      obtain ⟨u, hu⟩ := hs'_bij.2 (Pi.single j (1 : k))
      have hval := congr_fun hu j
      simp only [dualFamilyEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same, Λ',
        LinearMap.comp_apply, Submodule.coe_subtype, heq] at hval
      exact zero_ne_one ((u.2 : Λ i₀ u.1 = 0) ▸ hval)
    have hs_inj : Function.Injective s := fun a b =>
      Fin.cases (Fin.cases (fun _ => rfl) (fun b' hab => False.elim (hne_i₀ b' hab.symm)) b)
        (fun a' => Fin.cases (fun hab => False.elim (hne_i₀ a' hab))
          (fun b' hab => congr_arg Fin.succ (hs'_inj hab)) b) a
    have hs_ker : LinearMap.ker (dualFamilyEval Λ s) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun w hw => by
        rw [LinearMap.mem_ker] at hw
        have hw0 : w ∈ W' :=
          LinearMap.mem_ker.mpr (by simpa [dualFamilyEval, s] using congr_fun hw 0)
        have hu_ker : (⟨w, hw0⟩ : W') ∈ LinearMap.ker (dualFamilyEval Λ' s') :=
          LinearMap.mem_ker.mpr (funext fun j => by
            simpa [dualFamilyEval, Λ', s] using congr_fun hw j.succ)
        rw [hs'_ker, Submodule.mem_bot] at hu_ker
        exact congr_arg Subtype.val hu_ker
    have hinj : Function.Injective (dualFamilyEval Λ s) := LinearMap.ker_eq_bot.mp hs_ker
    have hdim : Module.finrank k W = Module.finrank k (Fin (q + 1) → k) := by
      rw [hq, Module.finrank_fin_fun]
    exact ⟨s, hs_inj, hs_ker, hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- **Separating-family basis-sized extraction**: any finite-dimensional `W` separated by `Λ`
admits an injective `q`-tuple `s : Fin (finrank k W) → I` with bijective `dualFamilyEval Λ s`. -/
theorem exists_injective_aux_tuple {W I : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (Λ : I → Module.Dual k W)
    (hsep : ∀ w : W, w ≠ 0 → ∃ i : I, Λ i w ≠ 0) :
    ∃ s : Fin (Module.finrank k W) → I,
      Function.Injective s ∧
        LinearMap.ker (dualFamilyEval Λ s) = ⊥ ∧ Function.Bijective (dualFamilyEval Λ s) :=
  exists_injective_aux_tuple_of_eq (Module.finrank k W) Λ hsep rfl

/-- Local Taylor–Wiles trace-pairing functional on `Ψ ≤ (I → sl3Subspace k)` at place `v`. -/
noncomputable def twLocalFunctional {I : Type*} (h3 : IsUnit (3 : k))
    (Ψ : Submodule k (I → sl3Subspace k)) (idx : I → Fin 3) (v : I) : Module.Dual k Ψ where
  toFun ψ := sl3TracePairing k (ψ.1 v) (traceZeroDiagProj h3 (idx v))
  map_add' φ ψ := by rw [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply]
  map_smul' c ψ := by
    rw [SetLike.val_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Evaluating `twLocalFunctional h3 Ψ idx v` at `ψ ∈ Ψ` extracts `(ψ.1 v).1 (idx v) (idx v)`. -/
@[scoped simp] theorem twLocalFunctional_apply {I : Type*} (h3 : IsUnit (3 : k))
    {Ψ : Submodule k (I → sl3Subspace k)} (idx : I → Fin 3) (v : I) (ψ : Ψ) :
    twLocalFunctional h3 Ψ idx v ψ = (ψ.1 v).1 (idx v) (idx v) :=
  sl3TracePairing_traceZeroDiagProj h3 (ψ.1 v) (idx v)

/-- **Thorne Proposition 2.21 (Taylor–Wiles auxiliary set selection & exact cardinality law)**:
for any finite-dimensional dual-Selmer subspace `Ψ ≤ (I → sl3Subspace k)` separated by local
Frobenius projections at split regular places `d : I → Fin 3 → kˣ`, there exists an injective
`q`-tuple `s : Fin (finrank k Ψ) → I` with bijective joint evaluation and local kernel rank `2`. -/
theorem thorne_taylorWiles_aux_selection {I : Type*} (h3 : IsUnit (3 : k))
    (Ψ : Submodule k (I → sl3Subspace k)) [FiniteDimensional k Ψ]
    (d : I → Fin 3 → kˣ) (hd : ∀ v : I, IsRegularEigen3 (d v)) (idx : I → Fin 3)
    (hsep : ∀ ψ : Ψ, ψ ≠ 0 → ∃ v : I,
      sl3TracePairing k (ψ.1 v) (traceZeroDiagProj h3 (idx v)) ≠ 0) :
    ∃ s : Fin (Module.finrank k Ψ) → I,
      Function.Injective s ∧
        LinearMap.ker (dualFamilyEval (twLocalFunctional h3 Ψ idx) s) = ⊥ ∧
        Function.Bijective (dualFamilyEval (twLocalFunctional h3 Ψ idx) s) ∧
        ∀ j : Fin (Module.finrank k Ψ),
          Module.finrank k (LinearMap.ker (oneSubAdSL3 (d (s j)))) = 2 := by
  obtain ⟨s, hs_inj, hs_ker, hs_bij⟩ :=
    exists_injective_aux_tuple (W := Ψ) (twLocalFunctional h3 Ψ idx) hsep
  exact ⟨s, hs_inj, hs_ker, hs_bij, fun j => (finrank_ker_and_range_oneSubAdSL3 (hd (s j))).1⟩

/-- Exact auxiliary `Finset` cardinality `card (Finset.univ.image s) = Module.finrank k Ψ`. -/
theorem card_image_twAuxSet {I : Type*} [DecidableEq I]
    {Ψ : Submodule k (I → sl3Subspace k)} {s : Fin (Module.finrank k Ψ) → I}
    (hs : Function.Injective s) : (Finset.univ.image s).card = Module.finrank k Ψ := by
  rw [Finset.card_image_of_injective Finset.univ hs, Finset.card_fin]

end FieldRegularAndTaylorWiles

/-- Unit-group cardinality `card (ZMod l)ˣ + 1 = l` and `6 ≤ card (ZMod l)ˣ` for primes `l ≥ 7`. -/
theorem six_le_card_units_zmod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    Fintype.card (ZMod l)ˣ + 1 = l ∧ 6 ≤ Fintype.card (ZMod l)ˣ := by
  have hunits := Fintype.card_units (α := ZMod l)
  rw [ZMod.card l] at hunits
  omega

/-- Canonical triple `(1, 2, 3)` of distinct units in `(ZMod l)ˣ` for any prime `l ≥ 7`. -/
def canonRegEigenZMod (l : ℕ) [Fact l.Prime] (hl : 7 ≤ l) : Fin 3 → (ZMod l)ˣ
  | 0 => 1
  | 1 => Units.mk0 (2 : ZMod l) (two_ne_zero_zmod hl)
  | 2 => Units.mk0 (3 : ZMod l) (three_ne_zero_zmod hl)

/-- For every prime `l ≥ 7`, `canonRegEigenZMod l hl` has pairwise distinct eigenvalues. -/
theorem isRegularEigen3_canonZMod {l : ℕ} [Fact l.Prime] (hl : 7 ≤ l) :
    IsRegularEigen3 (canonRegEigenZMod l hl) := by
  have hval : ∀ m : Fin 3, (canonRegEigenZMod l hl m : ZMod l).val = m.val + 1 := fun
    | 0 => by
      rw [canonRegEigenZMod, Units.val_one, ZMod.val_one'' (by omega)]
      rfl
    | 1 => by
      change ((2 : ℕ) : ZMod l).val = 2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    | 2 => by
      change ((3 : ℕ) : ZMod l).val = 3
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  intro i j hij
  have hv := congr_arg ZMod.val hij
  rw [hval i, hval j] at hv
  exact Fin.ext (by omega)

/-! ### 4. Closed ground realizations and sharpness counterexamples -/

section GroundRealizationsAndCounterexamples

/-- Scoped primality instance for `2`. -/
scoped instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Scoped primality instance for `3`. -/
scoped instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Scoped primality instance for `7`. -/
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped primality instance for `11`. -/
scoped instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Closed regular diagonal unit triple `(1, 2, 4)` in `(ZMod 7)ˣ` (quadratic residues mod `7`). -/
def groundEigenZMod7 : Fin 3 → (ZMod 7)ˣ
  | 0 => 1 | 1 => ⟨2, 4, by decide, by decide⟩ | 2 => ⟨4, 2, by decide, by decide⟩

/-- Closed regular diagonal matrix `diag(1, 2, 4) ∈ GL_3(ZMod 7)`. -/
def groundRegGL3ZMod7 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 7) := regDiagGL3 groundEigenZMod7

/-- Closed verification that `groundEigenZMod7` has distinct eigenvalues in `ZMod 7`. -/
theorem isRegularEigen3_groundZMod7 : IsRegularEigen3 groundEigenZMod7 := fun
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => rfl
  | 0, 1, h => False.elim ((by decide : ((1 : (ZMod 7)ˣ) : ZMod 7) ≠ 2) h)
  | 0, 2, h => False.elim ((by decide : ((1 : (ZMod 7)ˣ) : ZMod 7) ≠ 4) h)
  | 1, 0, h => False.elim ((by decide : (2 : ZMod 7) ≠ 1) h)
  | 1, 2, h => False.elim ((by decide : (2 : ZMod 7) ≠ 4) h)
  | 2, 0, h => False.elim ((by decide : (4 : ZMod 7) ≠ 1) h)
  | 2, 1, h => False.elim ((by decide : (4 : ZMod 7) ≠ 2) h)

/-- Closed ground realization of `groundRegGL3ZMod7` (`1 + 2 + 4 = 0` in `ZMod 7`) with kernel and
image dimensions `2` and `6` on `sl_3(ZMod 7)`. -/
theorem groundRegGL3ZMod7_props :
    IsSplitSemisimple3 groundRegGL3ZMod7 ∧ Matrix.trace groundRegGL3ZMod7.1 = 0 ∧
      Module.finrank (ZMod 7) (LinearMap.ker (oneSubAdSL3 groundEigenZMod7)) = 2 ∧
      Module.finrank (ZMod 7) (LinearMap.range (oneSubAdSL3 groundEigenZMod7)) = 6 := by
  refine ⟨isSplitSemisimple3_regDiagGL3 groundEigenZMod7, ?_,
    (finrank_ker_and_range_oneSubAdSL3 isRegularEigen3_groundZMod7).1,
    (finrank_ker_and_range_oneSubAdSL3 isRegularEigen3_groundZMod7).2⟩
  rw [trace_fin3_eq]
  decide

/-- Closed verification over `ZMod 7`: `sl3TracePairing` is bijective and `semisimpleSpan ⊤ = ⊤`. -/
theorem groundNondegAndSpan_zmod7 :
    Function.Bijective (sl3TracePairing (ZMod 7)) ∧
      semisimpleSpan (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 7))) = ⊤ :=
  ⟨sl3TracePairing_bijective_zmod (by decide),
   semisimpleSpan_top_eq_top (two_ne_zero_zmod (by decide))⟩

/-- Closed canonical regular unit triple `(1, 2, 3)` in `(ZMod 11)ˣ`. -/
def groundEigenZMod11 : Fin 3 → (ZMod 11)ˣ := canonRegEigenZMod 11 (by decide)

/-- Closed trace-zero matrix in `sl3Subspace (ZMod 11)` with `(2, 2)`-entry `-(1 + 2) = 8`. -/
def groundTraceZeroMat11 : sl3Subspace (ZMod 11) :=
  sl3FromCoord (ZMod 11) fun | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0

/-- Closed verification of `groundEigenZMod11` and `groundTraceZeroMat11` over `ZMod 11`. -/
theorem groundZMod11_realization :
    IsRegularEigen3 groundEigenZMod11 ∧ sl3CoordEquiv (ZMod 11) groundTraceZeroMat11 0 = 1 ∧
      groundTraceZeroMat11.1 2 2 = 8 ∧
      sl3TracePairing (ZMod 11) groundTraceZeroMat11
        (traceZeroDiagProj (isUnit_three_zmod (l := 11) (by decide)) 2) = 8 := by
  refine ⟨isRegularEigen3_canonZMod (by decide), rfl, ?_, ?_⟩
  · change -((1 : ZMod 11) + 2) = 8
    decide
  · rw [sl3TracePairing_traceZeroDiagProj]
    change -((1 : ZMod 11) + 2) = 8
    decide

/-- Closed ground proof that `(3 : ℚ)` is a unit in `ℚ`. -/
theorem isUnit_three_rat : IsUnit (3 : ℚ) := IsUnit.mk0 (3 : ℚ) (by norm_num)

/-- Closed regular diagonal unit triple `(1, 2, 3)` in `ℚˣ`. -/
def groundEigenRat : Fin 3 → ℚˣ
  | 0 => 1 | 1 => Units.mk0 (2 : ℚ) (by norm_num) | 2 => Units.mk0 (3 : ℚ) (by norm_num)

/-- Closed ground verification over `ℚ` exercising `groundEigenRat`, `scalarLineEquiv`, and
`sl3SelfDualEquiv`. -/
theorem groundRat_realization :
    IsRegularEigen3 groundEigenRat ∧ IsCompl (scalarLine3 ℚ) (sl3Subspace ℚ) ∧
      (scalarLineEquiv ℚ 1).1 = 1 ∧
      sl3SelfDualEquiv isUnit_three_rat (traceZeroDiagProj isUnit_three_rat 0)
        (traceZeroDiagProj isUnit_three_rat 0) = (2 : ℚ) * isUnit_three_rat.unit.inv :=
  ⟨fun
    | 0, 0, _ | 1, 1, _ | 2, 2, _ => rfl
    | 0, 1, h => False.elim ((by norm_num : ((1 : ℚˣ) : ℚ) ≠ 2) h)
    | 0, 2, h => False.elim ((by norm_num : ((1 : ℚˣ) : ℚ) ≠ 3) h)
    | 1, 0, h => False.elim ((by norm_num : (2 : ℚ) ≠ 1) h)
    | 1, 2, h => False.elim ((by norm_num : (2 : ℚ) ≠ 3) h)
    | 2, 0, h => False.elim ((by norm_num : (3 : ℚ) ≠ 1) h)
    | 2, 1, h => False.elim ((by norm_num : (3 : ℚ) ≠ 2) h),
   isCompl_scalarLine3_sl3 isUnit_three_rat, coe_scalarLineEquiv_one ℚ,
   (traceZeroDiagProj_ne_zero_and_self_pair isUnit_three_rat 0).2⟩

/-- Closed ground verification of `[E_{0, 1}, E_{1, 0}] = E_{0, 0} - E_{1, 1}` over `ℚ`. -/
theorem groundRat_lieBracket_offDiag :
    sl3LieBracket (offDiagSL3 (k := ℚ) 0 1 (by decide)) (offDiagSL3 (k := ℚ) 1 0 (by decide)) =
      cartanDiffSL3 0 1 := by
  apply Subtype.ext
  change Matrix.single (0 : Fin 3) 1 (1 : ℚ) * Matrix.single 1 0 1 -
    Matrix.single 1 0 1 * Matrix.single 0 1 1 = Matrix.single 0 0 1 - Matrix.single 1 1 1
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

/-- Closed `1`-dimensional ground dual-Selmer selection across `Fin 3` places over `ZMod 7`. -/
theorem groundZMod7_twSelection :
    ∃ s : Fin (Module.finrank (ZMod 7)
      (Submodule.span (ZMod 7)
        {fun v : Fin 3 => traceZeroDiagProj (isUnit_three_zmod (l := 7) (by decide)) v})) → Fin 3,
      Function.Injective s ∧
        LinearMap.ker (dualFamilyEval
          (twLocalFunctional (isUnit_three_zmod (l := 7) (by decide))
            (Submodule.span (ZMod 7)
              {fun v : Fin 3 => traceZeroDiagProj (isUnit_three_zmod (l := 7) (by decide)) v})
            id) s) = ⊥ := by
  let h3 : IsUnit (3 : ZMod 7) := isUnit_three_zmod (l := 7) (by decide)
  set v0 : Fin 3 → sl3Subspace (ZMod 7) := fun v => traceZeroDiagProj h3 v
  set Ψ0 : Submodule (ZMod 7) (Fin 3 → sl3Subspace (ZMod 7)) := Submodule.span (ZMod 7) {v0}
  have hsep : ∀ ψ : Ψ0, ψ ≠ 0 → ∃ v : Fin 3, sl3TracePairing (ZMod 7) (ψ.1 v)
      (traceZeroDiagProj h3 v) ≠ 0 := fun ψ hψ => by
    rcases Submodule.mem_span_singleton.mp ψ.2 with ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun hcz => hψ <| Subtype.ext <| by
      rw [Submodule.coe_zero, ← hc, hcz, zero_smul]
    refine ⟨0, ?_⟩
    have hv0 : ψ.1 0 = c • traceZeroDiagProj h3 0 := by rw [← hc, Pi.smul_apply]
    rw [hv0, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc0 (trace_mul_traceZeroDiagProj_ne_zero (two_ne_zero_zmod (by decide)) h3 0)
  obtain ⟨s, hs_inj, hs_ker, _⟩ := thorne_taylorWiles_aux_selection h3 Ψ0
    (fun | 0 => groundEigenZMod7 | _ => canonRegEigenZMod 7 (by decide))
    (fun | 0 => isRegularEigen3_groundZMod7 | 1 | 2 => isRegularEigen3_canonZMod (by decide))
    id hsep
  exact ⟨s, hs_inj, hs_ker⟩

/-- **Sharpness counterexample 1a (characteristic `3` inclusion)**: in `ZMod 3`, `I_3 ∈ sl_3` and
`scalarLine3 (ZMod 3) ≤ sl3Subspace (ZMod 3)`, breaking disjointness and complementarity. -/
theorem charThree_scalarLine_le_sl3 :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ sl3Subspace (ZMod 3) ∧
      scalarLine3 (ZMod 3) ≤ sl3Subspace (ZMod 3) ∧
      ¬ Disjoint (scalarLine3 (ZMod 3)) (sl3Subspace (ZMod 3)) ∧
      ¬ IsCompl (scalarLine3 (ZMod 3)) (sl3Subspace (ZMod 3)) := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ sl3Subspace (ZMod 3) := by
    rw [mem_sl3Subspace_iff, trace_one_fin3]
    decide
  have hndisj : ¬ Disjoint (scalarLine3 (ZMod 3)) (sl3Subspace (ZMod 3)) := fun hdisj => by
    have h00 := congr_fun (congr_fun
      (Submodule.disjoint_def.mp hdisj 1 (one_mem_scalarLine3 (ZMod 3)) h1) 0) 0
    simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at h00
  exact ⟨h1, (Submodule.span_singleton_le_iff_mem _ _).mpr h1, hndisj, fun hc => hndisj hc.disjoint⟩

/-- The `3 × 3` identity matrix packaged as a nonzero element of `sl3Subspace (ZMod 3)`. -/
def sl3IdZMod3 : sl3Subspace (ZMod 3) := ⟨1, charThree_scalarLine_le_sl3.1⟩

/-- **Sharpness counterexample 1b (characteristic `3` radical degeneration)**: in `ZMod 3`,
`sl3IdZMod3 ≠ 0` lies in `ker (sl3TracePairing (ZMod 3))`, refuting injectivity and surjectivity. -/
theorem charThree_sl3TracePairing_degenerate :
    sl3IdZMod3 ≠ 0 ∧ sl3TracePairing (ZMod 3) sl3IdZMod3 = 0 ∧
      ¬ Function.Injective (sl3TracePairing (ZMod 3)) ∧
      ¬ Function.Surjective (sl3TracePairing (ZMod 3)) := by
  have hne : sl3IdZMod3 ≠ 0 := fun h0 => by
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 0
    simp only [sl3IdZMod3, Matrix.one_apply_eq, Submodule.coe_zero, Matrix.zero_apply,
      one_ne_zero] at h00
  have hrad : sl3TracePairing (ZMod 3) sl3IdZMod3 = 0 := LinearMap.ext fun Y => by
    change Matrix.trace ((1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) * Y.1) = 0
    rw [Matrix.one_mul]
    exact Y.2
  have hninj : ¬ Function.Injective (sl3TracePairing (ZMod 3)) := fun hinj =>
    hne (hinj (hrad.trans (map_zero (sl3TracePairing (ZMod 3))).symm))
  exact ⟨hne, hrad, hninj, fun hsurj => hninj
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mpr
      hsurj)⟩

/-- Non-regular diagonal unit triple `(1, 1, 2)` in `(ZMod 7)ˣ` with repeated eigenvalue `1`. -/
def nonRegEigenZMod7 : Fin 3 → (ZMod 7)ˣ
  | 0 => 1 | 1 => 1 | 2 => ⟨2, 4, by decide, by decide⟩

/-- Non-regularity of `nonRegEigenZMod7` caused by the repeated eigenvalue `1` at `0 ≠ 1`. -/
theorem not_isRegularEigen3_nonRegZMod7 : ¬ IsRegularEigen3 nonRegEigenZMod7 := fun hinj =>
  (by decide : (0 : Fin 3) ≠ 1) (hinj rfl)

/-- **Sharpness counterexample 2 (repeated-eigenvalue centralizer jump)**: for `diag(1, 1, 2)` in
`GL_3(ZMod 7)`, `finrank ker (oneSubAdSL3 nonRegEigenZMod7) = 4 > 2`. -/
theorem nonRegZMod7_ker_finrank_eq_four :
    Module.finrank (ZMod 7) (LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7)) = 4 ∧
      offDiagSL3 0 1 (by decide) ∈ LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7) ∧
      offDiagSL3 1 0 (by decide) ∈ LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7) := by
  let proj4 : sl3Subspace (ZMod 7) →ₗ[ZMod 7] (Fin 4 → ZMod 7) :=
    { toFun := fun X => fun | 0 => X.1 0 2 | 1 => X.1 1 2 | 2 => X.1 2 0 | 3 => X.1 2 1
      map_add' := fun _ _ => funext fun | 0 | 1 | 2 | 3 => rfl
      map_smul' := fun _ _ => funext fun | 0 | 1 | 2 | 3 => rfl }
  have hker_eq : LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7) = LinearMap.ker proj4 := by
    ext X
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨fun hX => ?_, fun hX => Subtype.ext <| Matrix.ext fun i j => ?_⟩
    · have hent : ∀ i j : Fin 3,
          (1 - (nonRegEigenZMod7 i : ZMod 7) * (nonRegEigenZMod7 j).inv) ≠ 0 →
          X.1 i j = 0 := fun i j hnz => by
        have h := congr_fun (congr_fun (congr_arg Subtype.val hX) i) j
        rw [oneSubAdSL3_apply_entry] at h
        exact (mul_eq_zero.mp h).resolve_left hnz
      exact funext fun
        | 0 => hent 0 2 (by decide) | 1 => hent 1 2 (by decide)
        | 2 => hent 2 0 (by decide) | 3 => hent 2 1 (by decide)
    · simp only [Submodule.coe_zero, Matrix.zero_apply]
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact oneSubAdSL3_diag_eq_zero nonRegEigenZMod7 X _
      | 0, 1 | 1, 0 => simp [oneSubAdSL3_apply_entry, nonRegEigenZMod7]
      | 0, 2 => rw [oneSubAdSL3_apply_entry, show X.1 0 2 = 0 from congr_fun hX 0, mul_zero]
      | 1, 2 => rw [oneSubAdSL3_apply_entry, show X.1 1 2 = 0 from congr_fun hX 1, mul_zero]
      | 2, 0 => rw [oneSubAdSL3_apply_entry, show X.1 2 0 = 0 from congr_fun hX 2, mul_zero]
      | 2, 1 => rw [oneSubAdSL3_apply_entry, show X.1 2 1 = 0 from congr_fun hX 3, mul_zero]
  have he01 : offDiagSL3 0 1 (by decide) ∈ LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7) :=
    hker_eq.symm ▸ LinearMap.mem_ker.mpr (funext fun | 0 | 1 | 2 | 3 => rfl)
  have he10 : offDiagSL3 1 0 (by decide) ∈ LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7) :=
    hker_eq.symm ▸ LinearMap.mem_ker.mpr (funext fun | 0 | 1 | 2 | 3 => rfl)
  have hsurj4 : Function.Surjective proj4 := fun w =>
    ⟨sl3FromCoord (ZMod 7) fun | 3 => w 0 | 5 => w 1 | 6 => w 2 | 7 => w 3 | _ => 0,
     funext fun | 0 | 1 | 2 | 3 => rfl⟩
  have hdim4 : Module.finrank (ZMod 7) (LinearMap.ker (oneSubAdSL3 nonRegEigenZMod7)) = 4 := by
    rw [hker_eq]
    have hrk := LinearMap.finrank_range_add_finrank_ker proj4
    rw [LinearMap.range_eq_top.mpr hsurj4, finrank_top, Module.finrank_fin_fun,
      finrank_sl3Subspace] at hrk
    omega
  exact ⟨hdim4, he01, he10⟩

/-- **Sharpness counterexample 3a (`𝔽_2` and `𝔽_3` regular-torus obstruction)**:
`card (ZMod 2)ˣ = 1` and `card (ZMod 3)ˣ = 2` obstruct split regular diagonal elements. -/
theorem smallField_no_regularEigen3 :
    Fintype.card (ZMod 2)ˣ = 1 ∧ Fintype.card (ZMod 3)ˣ = 2 ∧
      (¬ ∃ d : Fin 3 → (ZMod 2)ˣ, IsRegularEigen3 d) ∧
      (¬ ∃ d : Fin 3 → (ZMod 3)ˣ, IsRegularEigen3 d) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    have hle := Fintype.card_le_of_injective d fun i j hij => hd (congr_arg Units.val hij)
    have hc : Fintype.card (ZMod 2)ˣ = 1 := by decide
    rw [Fintype.card_fin, hc] at hle
    omega
  · rintro ⟨d, hd⟩
    have hle := Fintype.card_le_of_injective d fun i j hij => hd (congr_arg Units.val hij)
    have hc : Fintype.card (ZMod 3)ˣ = 2 := by decide
    rw [Fintype.card_fin, hc] at hle
    omega

/-- **Sharpness counterexample 3b (prime threshold `5 ≤ l` for split regular tori)**: if a prime
field `ZMod l` admits `d : Fin 3 → (ZMod l)ˣ` with `IsRegularEigen3 d`, then `5 ≤ l`. -/
theorem five_le_of_exists_isRegularEigen3 {l : ℕ} [Fact l.Prime]
    (h : ∃ d : Fin 3 → (ZMod l)ˣ, IsRegularEigen3 d) : 5 ≤ l := by
  rcases h with ⟨d, hd⟩
  have hle := Fintype.card_le_of_injective d fun i j hij => hd (congr_arg Units.val hij)
  have hunits := Fintype.card_units (α := ZMod l)
  rw [Fintype.card_fin] at hle
  rw [ZMod.card l] at hunits
  have hne4 : l ≠ 4 := fun hl4 => (by decide : ¬ Nat.Prime 4) (hl4 ▸ Fact.out)
  omega

end GroundRealizationsAndCounterexamples

end NumberTheory.GaloisDeformation.TraceZeroNondeg3
