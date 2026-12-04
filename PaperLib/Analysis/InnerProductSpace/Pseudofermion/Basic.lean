module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Pseudofermionic Operators, Biorthogonal Bases, and Bagarello's Similarity Theorem

Bounded pseudofermionic operator pairs `(a, b)` satisfying the deformed canonical anticommutation
relations `a ∘L b + b ∘L a = 1` and `a ∘L a = 0`, `b ∘L b = 0`, canonical fermionic CAR
operators (`b = a†`), dimension-free existence of biorthogonal vacua and ladder algebra, rank-two
frame operators and two-dimensional completeness (`Module.Basis`, `UnconditionalSchauderBasis`,
`InnerProductSpace.IsRieszBasis`, `ContinuousLinearMap.IsStrictlyPositive`), and Bagarello's
positive square-root similarity theorem reducing two-dimensional pseudofermions to CAR operators
on an orthonormal basis.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsPseudofermion`,
  `PaperLib.ContinuousLinearMap.IsFermionCAR`: bounded pseudofermionic pairs and fermionic CAR
  operators with algebraic, nilpotency, idempotence, and similarity/adjoint invariance lemmas.
* `PaperLib.ContinuousLinearMap.IsPseudofermion.exists_biorthogonal_vacuum`,
  `PaperLib.ContinuousLinearMap.IsFermionCAR.exists_unit_vacuum`: dimension-free existence of
  nonzero biorthogonal vacua and unit CAR vacua on any nontrivial complete Hilbert space.
* `PaperLib.ContinuousLinearMap.frameOpOfPair`: rank-two frame operator
  `S_v x = ∑ n, ⟪v n, x⟫_𝕜 • v n` with self-adjointness, positivity, norm bounds, biorthogonal
  duality, Riesz sequence bounds, and two-dimensional completeness (`basisOfBiorthogonal`,
  `unconditionalSchauderBasisOfBiorthogonal`, `isRieszBasis_of_biorthogonal`,
  `isStrictlyPositive_frameOpOfPair_of_biorthogonal`).
* `PaperLib.ContinuousLinearMap.IsPseudofermion.isFermionCAR_similarity`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.eq_cfcSqrt_comp_car_comp_invSqrt`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.similarityOrthonormalBasis`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.exists_isFermionCAR_similarity`: Bagarello's
  similarity theorem relating `a, b` to a CAR pair `(c, c†)` via `T = CFC.sqrt S_φ` and
  `T⁻¹ = invSqrt S_φ`.

## References

* Fabio Bagarello, *Linear pseudo-fermions*, J. Phys. A 45 (2012), no. 44, 444002,
  DOI `10.1088/1751-8113/45/44/444002`.
* Fabio Bagarello and Francesco Gargano, *Model pseudofermionic systems: Connections with
  exceptional points*, Phys. Rev. A 89 (2014), no. 3, 032113,
  DOI `10.1103/PhysRevA.89.032113`.
* Fabio Bagarello, *Pseudo-Bosons and Their Coherent States*, Springer, 2022,
  DOI `10.1007/978-3-030-94999-0`.
* Ole Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  DOI `10.1007/978-0-8176-8224-8`.
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct ComplexConjugate

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Part 1: Pseudofermionic Pairs and CAR Operators -/

section PseudofermionAlgebra

variable {𝕜 H : Type*} [Semiring 𝕜] [AddCommMonoid H] [TopologicalSpace H] [ContinuousAdd H]
  [Module 𝕜 H]

/-- A pair `(a, b)` of bounded linear operators on `H` satisfies the pseudofermionic relations if
`a ∘L b + b ∘L a = 1` and both `a` and `b` are square-zero (`a ∘L a = 0` and `b ∘L b = 0`). -/
@[expose]
def IsPseudofermion (a b : H →L[𝕜] H) : Prop :=
  a ∘L b + b ∘L a = 1 ∧ a ∘L a = 0 ∧ b ∘L b = 0

/-- Definitional equation for `PaperLib.ContinuousLinearMap.IsPseudofermion`. -/
theorem isPseudofermion_def (a b : H →L[𝕜] H) :
    IsPseudofermion a b = (a ∘L b + b ∘L a = 1 ∧ a ∘L a = 0 ∧ b ∘L b = 0) := rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsPseudofermion`. -/
@[grind =]
theorem isPseudofermion_iff {a b : H →L[𝕜] H} :
    IsPseudofermion a b ↔ a ∘L b + b ∘L a = 1 ∧ a ∘L a = 0 ∧ b ∘L b = 0 := Iff.rfl

namespace IsPseudofermion

variable {a b : H →L[𝕜] H}

/-- The anticommutation relation `a ∘L b + b ∘L a = 1` of a pseudofermionic pair. -/
theorem anticomm (hab : IsPseudofermion a b) : a ∘L b + b ∘L a = 1 := hab.1

/-- The square-zero relation `a ∘L a = 0` for the lowering operator of a pseudofermionic pair. -/
theorem comp_self_left (hab : IsPseudofermion a b) : a ∘L a = 0 := hab.2.1

/-- The square-zero relation `b ∘L b = 0` for the raising operator of a pseudofermionic pair. -/
theorem comp_self_right (hab : IsPseudofermion a b) : b ∘L b = 0 := hab.2.2

/-- Every power `a ^ n` with `2 ≤ n` vanishes for a pseudofermionic lowering operator `a`. -/
theorem pow_left_eq_zero (hab : IsPseudofermion a b) {n : ℕ} (hn : 2 ≤ n) : a ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, pow_two, mul_def, mul_def, hab.comp_self_left, comp_zero]

/-- Every power `b ^ n` with `2 ≤ n` vanishes for a pseudofermionic raising operator `b`. -/
theorem pow_right_eq_zero (hab : IsPseudofermion a b) {n : ℕ} (hn : 2 ≤ n) : b ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, pow_two, mul_def, mul_def, hab.comp_self_right, comp_zero]

/-- Absorption identity `a ∘L b ∘L a = a` for a pseudofermionic pair. -/
theorem left_comp_right_comp_left (hab : IsPseudofermion a b) : a ∘L b ∘L a = a := by
  have h := congrArg (· ∘L a) hab.anticomm
  rw [add_comp, one_def, id_comp, comp_assoc b a a, hab.comp_self_left, comp_zero, add_zero] at h
  simpa [comp_assoc] using h

/-- Absorption identity `b ∘L a ∘L b = b` for a pseudofermionic pair. -/
theorem right_comp_left_comp_right (hab : IsPseudofermion a b) : b ∘L a ∘L b = b := by
  have h := congrArg (b ∘L ·) hab.anticomm
  rw [comp_add, one_def, comp_id, ← comp_assoc b b a, hab.comp_self_right, zero_comp,
    add_zero] at h
  exact h

/-- The operator `a ∘L b` is idempotent. -/
theorem isIdempotentElem_left_comp_right (hab : IsPseudofermion a b) :
    IsIdempotentElem (a ∘L b) := by
  rw [IsIdempotentElem, mul_def, comp_assoc a b (a ∘L b), hab.right_comp_left_comp_right]

/-- The number operator `b ∘L a` is idempotent. -/
theorem isIdempotentElem_right_comp_left (hab : IsPseudofermion a b) :
    IsIdempotentElem (b ∘L a) := by
  rw [IsIdempotentElem, mul_def, comp_assoc b a (b ∘L a), hab.left_comp_right_comp_left]

/-- Orthogonality `(a ∘L b) ∘L (b ∘L a) = 0` of the two complementary idempotents. -/
theorem left_comp_right_comp_right_comp_left (hab : IsPseudofermion a b) :
    (a ∘L b) ∘L (b ∘L a) = 0 := by
  rw [comp_assoc, ← comp_assoc b b a, hab.comp_self_right, zero_comp, comp_zero]

/-- Orthogonality `(b ∘L a) ∘L (a ∘L b) = 0` of the two complementary idempotents. -/
theorem right_comp_left_comp_left_comp_right (hab : IsPseudofermion a b) :
    (b ∘L a) ∘L (a ∘L b) = 0 := by
  rw [comp_assoc, ← comp_assoc a a b, hab.comp_self_left, zero_comp, comp_zero]

/-- On a nontrivial space, the lowering operator of a pseudofermionic pair is nonzero. -/
theorem ne_zero_left [Nontrivial H] (hab : IsPseudofermion a b) : a ≠ 0 := by
  intro ha
  have h1 := hab.anticomm
  simp only [ha, zero_comp, comp_zero, add_zero] at h1
  exact one_ne_zero h1.symm

/-- On a nontrivial space, the raising operator of a pseudofermionic pair is nonzero. -/
theorem ne_zero_right [Nontrivial H] (hab : IsPseudofermion a b) : b ≠ 0 := by
  intro hb
  have h1 := hab.anticomm
  simp only [hb, zero_comp, comp_zero, add_zero] at h1
  exact one_ne_zero h1.symm

/-- Similarity conjugation by invertible bounded operators `T` and `Tinv` preserves
`IsPseudofermion`. -/
theorem conj_isUnit {H' : Type*} [AddCommMonoid H'] [TopologicalSpace H'] [ContinuousAdd H']
    [Module 𝕜 H'] (hab : IsPseudofermion a b) (T : H →L[𝕜] H') (Tinv : H' →L[𝕜] H)
    (hTTinv : T ∘L Tinv = 1) (hTinvT : Tinv ∘L T = 1) :
    IsPseudofermion (T ∘L a ∘L Tinv) (T ∘L b ∘L Tinv) := by
  have h1 : (T ∘L a ∘L Tinv) ∘L (T ∘L b ∘L Tinv) = T ∘L (a ∘L b) ∘L Tinv := by
    simp only [comp_assoc, ← comp_assoc Tinv T _, hTinvT, one_def, id_comp]
  have h2 : (T ∘L b ∘L Tinv) ∘L (T ∘L a ∘L Tinv) = T ∘L (b ∘L a) ∘L Tinv := by
    simp only [comp_assoc, ← comp_assoc Tinv T _, hTinvT, one_def, id_comp]
  have h3 : (T ∘L a ∘L Tinv) ∘L (T ∘L a ∘L Tinv) = 0 := by
    simp only [comp_assoc, ← comp_assoc Tinv T _, hTinvT, one_def, id_comp]
    rw [← comp_assoc a a Tinv, hab.comp_self_left, zero_comp, comp_zero]
  have h4 : (T ∘L b ∘L Tinv) ∘L (T ∘L b ∘L Tinv) = 0 := by
    simp only [comp_assoc, ← comp_assoc Tinv T _, hTinvT, one_def, id_comp]
    rw [← comp_assoc b b Tinv, hab.comp_self_right, zero_comp, comp_zero]
  refine ⟨?_, h3, h4⟩
  rw [h1, h2, ← comp_add, ← add_comp, hab.anticomm, one_def, id_comp, hTTinv]

/-- Similarity conjugation by `e : H ≃L[𝕜] H'` preserves `IsPseudofermion`. -/
theorem conj_equiv {H' : Type*} [AddCommMonoid H'] [TopologicalSpace H'] [ContinuousAdd H']
    [Module 𝕜 H'] (hab : IsPseudofermion a b) (e : H ≃L[𝕜] H') :
    IsPseudofermion ((e : H →L[𝕜] H') ∘L a ∘L (e.symm : H' →L[𝕜] H))
      ((e : H →L[𝕜] H') ∘L b ∘L (e.symm : H' →L[𝕜] H)) :=
  hab.conj_isUnit (e : H →L[𝕜] H') (e.symm : H' →L[𝕜] H)
    (by ext x; simp) (by ext x; simp)

/-- Conjugation by a `ContinuousLinearEquiv` preserves `IsPseudofermion` in both directions. -/
theorem conj_equiv_iff {H' : Type*} [AddCommMonoid H'] [TopologicalSpace H'] [ContinuousAdd H']
    [Module 𝕜 H'] (e : H ≃L[𝕜] H') :
    IsPseudofermion ((e : H →L[𝕜] H') ∘L a ∘L (e.symm : H' →L[𝕜] H))
        ((e : H →L[𝕜] H') ∘L b ∘L (e.symm : H' →L[𝕜] H)) ↔
      IsPseudofermion a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj_equiv e⟩
  simpa only [comp_assoc, ← comp_assoc (e.symm : H' →L[𝕜] H) (e : H →L[𝕜] H'),
    show (e.symm : H' →L[𝕜] H) ∘L (e : H →L[𝕜] H') = 1 by ext x; simp,
    one_def, id_comp, comp_id] using
    h.conj_isUnit (e.symm : H' →L[𝕜] H) (e : H →L[𝕜] H')
      (by ext x; simp) (by ext x; simp)

/-- Ladder identity `a (b φ₀) = φ₀` on a vacuum `a φ₀ = 0`. -/
theorem apply_right_left_vacuum (hab : IsPseudofermion a b) {φ₀ : H} (hφ₀ : a φ₀ = 0) :
    a (b φ₀) = φ₀ := by
  have h1 := congrArg (· φ₀) hab.anticomm
  simp only [add_apply, comp_apply, hφ₀, map_zero, add_zero, one_apply_eq_self] at h1
  exact h1

/-- The excited state `b φ₀` is an eigenvector of `N = b ∘L a` with eigenvalue `1`. -/
theorem numberOp_apply_excited (hab : IsPseudofermion a b) {φ₀ : H} (hφ₀ : a φ₀ = 0) :
    (b ∘L a) (b φ₀) = b φ₀ := by
  rw [comp_apply, hab.apply_right_left_vacuum hφ₀]

/-- Eigenvalue equation `(b ∘L a) (![φ₀, b φ₀] n) = (n.val : 𝕜) • ![φ₀, b φ₀] n` for the number
operator `N = b ∘L a` on the ladder pair `![φ₀, b φ₀]`. -/
theorem numberOp_apply_pair (hab : IsPseudofermion a b) {φ₀ : H} (hφ₀ : a φ₀ = 0) (n : Fin 2) :
    (b ∘L a) (![φ₀, b φ₀] n) = (n.val : 𝕜) • ![φ₀, b φ₀] n := by
  fin_cases n
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, comp_apply, hφ₀, map_zero, Nat.cast_zero,
      zero_smul]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      hab.numberOp_apply_excited hφ₀, Nat.cast_one, one_smul]

/-- Higher powers `b ^ n` annihilate `φ₀` for `2 ≤ n`. -/
theorem pow_right_apply_vacuum (hab : IsPseudofermion a b) (φ₀ : H) {n : ℕ}
    (hn : 2 ≤ n) : (b ^ n) φ₀ = 0 := by
  rw [hab.pow_right_eq_zero hn, zero_apply]

end IsPseudofermion

end PseudofermionAlgebra

section PseudofermionRing

variable {𝕜 H : Type*} [Ring 𝕜] [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]
  [IsTopologicalAddGroup H]

/-- Over a ring, `a ∘L b = 1 - b ∘L a` for a pseudofermionic pair. -/
theorem IsPseudofermion.left_comp_right_eq_one_sub {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    a ∘L b = 1 - b ∘L a :=
  eq_sub_of_add_eq hab.anticomm

/-- Over a ring, `b ∘L a = 1 - a ∘L b` for a pseudofermionic pair. -/
theorem IsPseudofermion.right_comp_left_eq_one_sub {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    b ∘L a = 1 - a ∘L b :=
  eq_sub_of_add_eq' hab.anticomm

/-- Conjugation by a unit `T` via `Ring.inverse T` preserves `IsPseudofermion`. -/
theorem IsPseudofermion.conj_ringInverse {a b T : H →L[𝕜] H} (hab : IsPseudofermion a b)
    (hT : IsUnit T) : IsPseudofermion (T ∘L a ∘L Ring.inverse T) (T ∘L b ∘L Ring.inverse T) :=
  hab.conj_isUnit T (Ring.inverse T) (Ring.mul_inverse_cancel T hT)
    (Ring.inverse_mul_cancel T hT)

end PseudofermionRing

section FermionCAR

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A bounded operator `c` on a complete Hilbert space `H` satisfies the canonical fermionic
anticommutation relations (CAR) if `c ∘L c† + c† ∘L c = 1` and `c ∘L c = 0`. -/
@[expose]
def IsFermionCAR (c : H →L[𝕜] H) : Prop :=
  c ∘L c.adjoint + c.adjoint ∘L c = 1 ∧ c ∘L c = 0

/-- Definitional equation for `PaperLib.ContinuousLinearMap.IsFermionCAR`. -/
theorem isFermionCAR_def (c : H →L[𝕜] H) :
    IsFermionCAR c = (c ∘L c.adjoint + c.adjoint ∘L c = 1 ∧ c ∘L c = 0) := rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsFermionCAR`. -/
@[grind =]
theorem isFermionCAR_iff {c : H →L[𝕜] H} :
    IsFermionCAR c ↔ c ∘L c.adjoint + c.adjoint ∘L c = 1 ∧ c ∘L c = 0 := Iff.rfl

/-- Anticommutation relation `c ∘L c† + c† ∘L c = 1` of a CAR operator. -/
theorem IsFermionCAR.anticomm {c : H →L[𝕜] H} (hc : IsFermionCAR c) :
    c ∘L c.adjoint + c.adjoint ∘L c = 1 := hc.1

/-- Square-zero relation `c ∘L c = 0` of a CAR operator. -/
theorem IsFermionCAR.comp_self {c : H →L[𝕜] H} (hc : IsFermionCAR c) : c ∘L c = 0 := hc.2

/-- Every CAR operator `c` forms a pseudofermionic pair `(c, c†)`. -/
theorem IsFermionCAR.isPseudofermion {c : H →L[𝕜] H} (hc : IsFermionCAR c) :
    IsPseudofermion c c.adjoint :=
  ⟨hc.1, hc.2, by rw [← adjoint_comp, hc.2, map_zero]⟩

/-- On a nontrivial Hilbert space, a CAR operator is nonzero. -/
theorem IsFermionCAR.ne_zero [Nontrivial H] {c : H →L[𝕜] H} (hc : IsFermionCAR c) : c ≠ 0 :=
  hc.isPseudofermion.ne_zero_left

/-- Taking adjoints reverses and preserves the pseudofermionic relations: if `(a, b)` is
pseudofermionic, then `(b†, a†)` is pseudofermionic. -/
theorem IsPseudofermion.adjoint {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    IsPseudofermion b.adjoint a.adjoint := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← adjoint_comp, ← adjoint_comp, ← map_add, hab.anticomm, adjoint_one]
  · rw [← adjoint_comp, hab.comp_self_right, map_zero]
  · rw [← adjoint_comp, hab.comp_self_left, map_zero]

/-- Characterization of `IsPseudofermion` under taking adjoints. -/
theorem isPseudofermion_adjoint_iff {a b : H →L[𝕜] H} :
    IsPseudofermion b.adjoint a.adjoint ↔ IsPseudofermion a b :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using h.adjoint, IsPseudofermion.adjoint⟩

/-- The adjoint of a CAR operator is again a CAR operator. -/
theorem IsFermionCAR.adjoint {c : H →L[𝕜] H} (hc : IsFermionCAR c) : IsFermionCAR c.adjoint := by
  refine ⟨?_, ?_⟩
  · rw [adjoint_adjoint, add_comm, hc.anticomm]
  · rw [← adjoint_comp, hc.comp_self, map_zero]

/-- Characterization of `IsFermionCAR` under taking adjoints. -/
theorem isFermionCAR_adjoint_iff {c : H →L[𝕜] H} : IsFermionCAR c.adjoint ↔ IsFermionCAR c :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using h.adjoint, IsFermionCAR.adjoint⟩

/-- Unitary conjugation by a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'` preserves
`IsFermionCAR`. -/
theorem IsFermionCAR.conj_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {c : H →L[𝕜] H} (hc : IsFermionCAR c)
    (e : H ≃ₗᵢ[𝕜] H') :
    IsFermionCAR ((e : H →L[𝕜] H') ∘L c ∘L (e.symm : H' →L[𝕜] H)) := by
  let f : H →L[𝕜] H' := e
  let g : H' →L[𝕜] H := e.symm
  have hf_adj : f.adjoint = g := by
    rw [eq_comm, eq_adjoint_iff]
    intro x y
    simpa [f, g] using (e.inner_map_map (e.symm x) y).symm
  have hg_adj : g.adjoint = f := by rw [← hf_adj, adjoint_adjoint]
  have hadj : (f ∘L c ∘L g).adjoint = f ∘L c.adjoint ∘L g := by
    rw [adjoint_comp, adjoint_comp, hg_adj, hf_adj, comp_assoc]
  have hp := hc.isPseudofermion.conj_equiv e.toContinuousLinearEquiv
  change IsFermionCAR (f ∘L c ∘L g)
  refine ⟨?_, hp.comp_self_left⟩
  rw [hadj]
  exact hp.anticomm

/-- Every CAR operator is a contraction (`‖c‖ ≤ 1`). -/
theorem IsFermionCAR.opNorm_le_one {c : H →L[𝕜] H} (hc : IsFermionCAR c) : ‖c‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  calc ‖c x‖ ^ 2 ≤ ‖c.adjoint x‖ ^ 2 + ‖c x‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    _ = RCLike.re ⟪(c ∘L c.adjoint + c.adjoint ∘L c) x, x⟫_𝕜 := by
        rw [apply_norm_sq_eq_inner_adjoint_left, apply_norm_sq_eq_inner_adjoint_left,
          adjoint_adjoint, add_apply, inner_add_left, map_add, add_comm]
    _ = ‖x‖ ^ 2 := by rw [hc.anticomm, one_apply_eq_self, inner_self_eq_norm_sq]

/-- On a nontrivial Hilbert space, every CAR operator has operator norm `1`. -/
theorem IsFermionCAR.opNorm_eq_one [Nontrivial H] {c : H →L[𝕜] H} (hc : IsFermionCAR c) :
    ‖c‖ = 1 := by
  refine le_antisymm hc.opNorm_le_one ?_
  have h1 : ‖c ∘L c.adjoint‖ = ‖c‖ * ‖c‖ := by
    calc ‖c ∘L c.adjoint‖ = ‖(c.adjoint).adjoint ∘L c.adjoint‖ := by rw [adjoint_adjoint]
      _ = ‖c.adjoint‖ * ‖c.adjoint‖ := norm_adjoint_comp_self c.adjoint
      _ = ‖c‖ * ‖c‖ := by rw [LinearIsometryEquiv.norm_map]
  have h2 : (1 : ℝ) ≤ ‖c‖ * ‖c‖ + ‖c‖ * ‖c‖ := by
    calc (1 : ℝ) = ‖c ∘L c.adjoint + c.adjoint ∘L c‖ := by rw [hc.anticomm, norm_one]
      _ ≤ ‖c ∘L c.adjoint‖ + ‖c.adjoint ∘L c‖ := norm_add_le _ _
      _ = ‖c‖ * ‖c‖ + ‖c‖ * ‖c‖ := by rw [h1, norm_adjoint_comp_self]
  have hpos : (0 : ℝ) < ‖c‖ := by nlinarith [norm_nonneg c]
  have hidem : IsIdempotentElem (c.adjoint ∘L c) :=
    hc.isPseudofermion.isIdempotentElem_right_comp_left
  have hnorm_gram : ‖c.adjoint ∘L c‖ = ‖c.adjoint ∘L c‖ * ‖c.adjoint ∘L c‖ := by
    conv_lhs => arg 1; rw [← hidem.eq, mul_def]
    have hself : (c.adjoint ∘L c).adjoint = c.adjoint ∘L c := by simp
    conv_lhs => arg 1; arg 1; rw [← hself]
    exact norm_adjoint_comp_self (c.adjoint ∘L c)
  have hgram_pos : 0 < ‖c.adjoint ∘L c‖ := by
    rw [norm_adjoint_comp_self]
    exact mul_pos hpos hpos
  have hgram_one : ‖c.adjoint ∘L c‖ = 1 := by nlinarith [hnorm_gram, hgram_pos]
  rw [norm_adjoint_comp_self] at hgram_one
  nlinarith [norm_nonneg c, hgram_one]

end FermionCAR

/-! ### Part 2: Dimension-Free Vacua, Ladder Theory, and Rank-Two Frame Operators -/

section VacuaAndLadder

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Dimension-free biorthogonal vacuum existence**: on any nontrivial complete Hilbert space `H`,
every pseudofermionic pair `(a, b)` admits vacua `φ₀ ∈ ker a` and `Ψ₀ ∈ ker b†` with
`⟪φ₀, Ψ₀⟫_𝕜 = 1`. -/
theorem IsPseudofermion.exists_biorthogonal_vacuum [Nontrivial H] {a b : H →L[𝕜] H}
    (hab : IsPseudofermion a b) :
    ∃ φ₀ Ψ₀ : H, a φ₀ = 0 ∧ b.adjoint Ψ₀ = 0 ∧ ⟪φ₀, Ψ₀⟫_𝕜 = 1 := by
  have hp_ne : a ∘L b ≠ 0 := by
    intro hp
    have hb : b = 0 := by
      rw [← hab.right_comp_left_comp_right, hp, comp_zero]
    exact hab.ne_zero_right hb
  obtain ⟨x, hx⟩ : ∃ x : H, (a ∘L b) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hp_ne (ext h)
  let φ₀ : H := (a ∘L b) x
  have hnorm_ne : ((‖φ₀‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    rw [RCLike.ofReal_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  let Ψ₀ : H := ((‖φ₀‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (a ∘L b).adjoint φ₀
  refine ⟨φ₀, Ψ₀, ?_, ?_, ?_⟩
  · change (a ∘L a ∘L b) x = 0
    rw [← comp_assoc, hab.comp_self_left, zero_comp, zero_apply]
  · simp only [Ψ₀, map_smul]
    have hpb : b.adjoint ∘L (a ∘L b).adjoint = 0 := by
      rw [← adjoint_comp, comp_assoc, hab.comp_self_right, comp_zero, map_zero]
    rw [← comp_apply b.adjoint (a ∘L b).adjoint φ₀, hpb, zero_apply, smul_zero]
  · simp only [Ψ₀, inner_smul_right, adjoint_inner_right]
    have hidem : (a ∘L b) φ₀ = φ₀ := by
      change ((a ∘L b) ∘L (a ∘L b)) x = (a ∘L b) x
      rw [← mul_def, hab.isIdempotentElem_left_comp_right.eq]
    rw [hidem, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, inv_mul_cancel₀ hnorm_ne]

/-- Every CAR operator on a nontrivial complete Hilbert space admits a unit vacuum `φ₀` with
`c φ₀ = 0` and `‖φ₀‖ = 1`. -/
theorem IsFermionCAR.exists_unit_vacuum [Nontrivial H] {c : H →L[𝕜] H} (hc : IsFermionCAR c) :
    ∃ φ₀ : H, c φ₀ = 0 ∧ ‖φ₀‖ = 1 := by
  obtain ⟨u, _, hu, _, hpair⟩ := hc.isPseudofermion.exists_biorthogonal_vacuum
  have hu_ne : u ≠ 0 := fun h ↦ by
    simp only [h, inner_zero_left] at hpair
    exact one_ne_zero hpair.symm
  refine ⟨((‖u‖⁻¹ : ℝ) : 𝕜) • u, ?_, ?_⟩
  · rw [map_smul, hu, smul_zero]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]

section Ladder

variable {a b : H →L[𝕜] H} {φ₀ Ψ₀ : H}

/-- Dual ladder identity `b† (a† Ψ₀) = Ψ₀` on a dual vacuum `b† Ψ₀ = 0`. -/
theorem IsPseudofermion.apply_adjoint_vacuum (hab : IsPseudofermion a b)
    (hΨ₀ : b.adjoint Ψ₀ = 0) : b.adjoint (a.adjoint Ψ₀) = Ψ₀ :=
  hab.adjoint.apply_right_left_vacuum hΨ₀

/-- The excited dual state `a† Ψ₀` is an eigenvector of `N† = (b ∘L a)†` with eigenvalue `1`. -/
theorem IsPseudofermion.adjoint_numberOp_apply_excited (hab : IsPseudofermion a b)
    (hΨ₀ : b.adjoint Ψ₀ = 0) : (b ∘L a).adjoint (a.adjoint Ψ₀) = a.adjoint Ψ₀ := by
  rw [adjoint_comp, comp_apply, hab.apply_adjoint_vacuum hΨ₀]

/-- Eigenvalue equation `(b ∘L a)† (![Ψ₀, a† Ψ₀] n) = (n.val : 𝕜) • ![Ψ₀, a† Ψ₀] n` for the dual
number operator `N† = (b ∘L a)†` on the dual ladder pair `![Ψ₀, a† Ψ₀]`. -/
theorem IsPseudofermion.adjoint_numberOp_apply_pair (hab : IsPseudofermion a b)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (n : Fin 2) :
    (b ∘L a).adjoint (![Ψ₀, a.adjoint Ψ₀] n) = (n.val : 𝕜) • ![Ψ₀, a.adjoint Ψ₀] n := by
  rw [adjoint_comp]
  exact hab.adjoint.numberOp_apply_pair hΨ₀ n

/-- Diagonal biorthogonality `⟪b φ₀, a† Ψ₀⟫_𝕜 = 1` on the excited states. -/
theorem IsPseudofermion.inner_excited_dual_excited (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) : ⟪b φ₀, a.adjoint Ψ₀⟫_𝕜 = 1 := by
  rw [adjoint_inner_right, hab.apply_right_left_vacuum hφ₀, hpair]

/-- Complete `2 × 2` biorthogonality relation `⟪φ_i, Ψ_j⟫_𝕜 = δ_{ij}` for `φ = ![φ₀, b φ₀]`
and `Ψ = ![Ψ₀, a† Ψ₀]`. -/
theorem IsPseudofermion.biorthogonal_pair (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (i j : Fin 2) :
    ⟪![φ₀, b φ₀] i, ![Ψ₀, a.adjoint Ψ₀] j⟫_𝕜 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq]
  · exact hpair
  · rw [adjoint_inner_right, hφ₀, inner_zero_left]
  · rw [← adjoint_inner_right, hΨ₀, inner_zero_right]
  · exact hab.inner_excited_dual_excited hφ₀ hpair

/-- Higher powers `(a†) ^ n` annihilate `Ψ₀` for `2 ≤ n`. -/
theorem IsPseudofermion.pow_adjoint_left_apply_vacuum (hab : IsPseudofermion a b) {n : ℕ}
    (hn : 2 ≤ n) : (a.adjoint ^ n) Ψ₀ = 0 :=
  hab.adjoint.pow_right_apply_vacuum Ψ₀ hn

end Ladder

end VacuaAndLadder

section RankTwoFrame

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma biorthogonal_symm {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) (i j : Fin 2) :
    ⟪w i, v j⟫_𝕜 = if i = j then 1 else 0 := by
  rw [← inner_conj_symm (𝕜 := 𝕜), hvw j i]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Symmetric `2 × 2` biorthogonality relation `⟪Ψ_i, φ_j⟫_𝕜 = δ_{ij}` for `φ = ![φ₀, b φ₀]`
and `Ψ = ![Ψ₀, a† Ψ₀]`. -/
theorem IsPseudofermion.biorthogonal_pair_symm [CompleteSpace H] {a b : H →L[𝕜] H} {φ₀ Ψ₀ : H}
    (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0)
    (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (i j : Fin 2) :
    ⟪![Ψ₀, a.adjoint Ψ₀] i, ![φ₀, b φ₀] j⟫_𝕜 = if i = j then 1 else 0 :=
  biorthogonal_symm (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) i j

/-- Rank-two frame operator `S_v x = ∑ n : Fin 2, ⟪v n, x⟫_𝕜 • v n` associated with a pair of
vectors `v : Fin 2 → H`. -/
def frameOpOfPair (v : Fin 2 → H) : H →L[𝕜] H :=
  ∑ n : Fin 2, (innerSL 𝕜 (v n)).smulRight (v n)

/-- Definitional equation for `PaperLib.ContinuousLinearMap.frameOpOfPair`. -/
theorem frameOpOfPair_def (v : Fin 2 → H) :
    (frameOpOfPair v : H →L[𝕜] H) = ∑ n : Fin 2, (innerSL 𝕜 (v n)).smulRight (v n) := by rfl

/-- Evaluation of `frameOpOfPair v` on a vector `x`. -/
@[simp, grind =]
theorem frameOpOfPair_apply (v : Fin 2 → H) (x : H) :
    (frameOpOfPair v : H →L[𝕜] H) x = ∑ n : Fin 2, ⟪v n, x⟫_𝕜 • v n := by
  simp [frameOpOfPair]

/-- Expanded two-term formula `frameOpOfPair v x = ⟪v 0, x⟫_𝕜 • v 0 + ⟪v 1, x⟫_𝕜 • v 1`. -/
theorem frameOpOfPair_apply_eq_add (v : Fin 2 → H) (x : H) :
    (frameOpOfPair v : H →L[𝕜] H) x = ⟪v 0, x⟫_𝕜 • v 0 + ⟪v 1, x⟫_𝕜 • v 1 := by
  rw [frameOpOfPair_apply, Fin.sum_univ_two]

/-- Quadratic form identity `Re ⟪frameOpOfPair v x, x⟫_𝕜 = ‖⟪v 0, x⟫_𝕜‖^2 + ‖⟪v 1, x⟫_𝕜‖^2`. -/
theorem re_inner_frameOpOfPair_self (v : Fin 2 → H) (x : H) :
    RCLike.re ⟪(frameOpOfPair v : H →L[𝕜] H) x, x⟫_𝕜 =
      ‖⟪v 0, x⟫_𝕜‖ ^ 2 + ‖⟪v 1, x⟫_𝕜‖ ^ 2 := by
  rw [frameOpOfPair_apply_eq_add, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_mul, RCLike.conj_mul, map_add, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
    RCLike.ofReal_re, RCLike.ofReal_re]

/-- Operator norm bound `‖frameOpOfPair v‖ ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2`. -/
theorem norm_frameOpOfPair_le (v : Fin 2 → H) :
    ‖(frameOpOfPair v : H →L[𝕜] H)‖ ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  refine (norm_sum_le Finset.univ _).trans ?_
  rw [Fin.sum_univ_two]
  simp only [norm_smulRight_apply, innerSL_apply_norm, ← sq]
  exact le_rfl

/-- Any biorthogonal pair `(v, w)` indexed by `Fin 2` is linearly independent on the left. -/
theorem linearIndependent_of_biorthogonal_left {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) : LinearIndependent 𝕜 v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrArg (⟪·, w i⟫_𝕜) hc
  simp only [sum_inner, inner_smul_left, hvw, inner_zero_left] at hi
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)] at hi
  simpa using hi

/-- Any biorthogonal pair `(v, w)` indexed by `Fin 2` is linearly independent on the right. -/
theorem linearIndependent_of_biorthogonal_right {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) : LinearIndependent 𝕜 w :=
  linearIndependent_of_biorthogonal_left (biorthogonal_symm hvw)

/-- Action of `frameOpOfPair v` on its biorthogonal dual family `w`: `S_v (w n) = v n`. -/
theorem frameOpOfPair_apply_dual_left {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) (n : Fin 2) :
    (frameOpOfPair v : H →L[𝕜] H) (w n) = v n := by
  rw [frameOpOfPair_apply]
  simp_rw [hvw]
  rw [Finset.sum_eq_single n (fun k _ hkn ↦ by simp [hkn]) (by simp)]
  simp

/-- Action of `frameOpOfPair w` on `v`: `S_w (v n) = w n`. -/
theorem frameOpOfPair_apply_dual_right {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) (n : Fin 2) :
    (frameOpOfPair w : H →L[𝕜] H) (v n) = w n :=
  frameOpOfPair_apply_dual_left (biorthogonal_symm hvw) n

private lemma biorthogonal_w_norm_sq_pos {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) :
    0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
  have h10 : (1 : ℝ) ≤ ‖v 0‖ * ‖w 0‖ := by
    have h00 := hvw 0 0
    simp only [↓reduceIte] at h00
    calc (1 : ℝ) = ‖⟪v 0, w 0⟫_𝕜‖ := by rw [h00, norm_one]
      _ ≤ ‖v 0‖ * ‖w 0‖ := norm_inner_le_norm _ _
  have hw0 : 0 < ‖w 0‖ := by nlinarith [norm_nonneg (v 0), norm_nonneg (w 0)]
  positivity

private lemma biorthogonal_norm_sum_bounds {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) (c : Fin 2 → 𝕜) :
    (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹ * (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) ≤
      ‖c 0 • v 0 + c 1 • v 1‖ ^ 2 ∧
    ‖c 0 • v 0 + c 1 • v 1‖ ^ 2 ≤
      (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) * (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) := by
  let z : H := c 0 • v 0 + c 1 • v 1
  have h01 : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := biorthogonal_w_norm_sq_pos hvw
  have hcw : ∀ i : Fin 2, c i = ⟪w i, z⟫_𝕜 := fun i ↦ by
    fin_cases i <;> simp [z, inner_add_right, inner_smul_right, biorthogonal_symm hvw]
  have hlow_mul : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 ≤ (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) * ‖z‖ ^ 2 := by
    have hb : ∀ i : Fin 2, ‖c i‖ ^ 2 ≤ ‖w i‖ ^ 2 * ‖z‖ ^ 2 := fun i ↦ by
      rw [hcw i, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    linarith [hb 0, hb 1]
  have hlow : (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹ * (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [inv_mul_le_iff₀ h01]
    exact hlow_mul
  have hup : ‖z‖ ^ 2 ≤ (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) * (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) := by
    have htri : ‖z‖ ≤ ‖c 0‖ * ‖v 0‖ + ‖c 1‖ * ‖v 1‖ := by
      calc ‖c 0 • v 0 + c 1 • v 1‖ ≤ ‖c 0 • v 0‖ + ‖c 1 • v 1‖ := norm_add_le _ _
        _ = ‖c 0‖ * ‖v 0‖ + ‖c 1‖ * ‖v 1‖ := by simp only [norm_smul]
    have htri_sq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (‖c 0‖ * ‖v 0‖ + ‖c 1‖ * ‖v 1‖) ^ 2 ≤
        (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) * (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖c 0‖ * ‖v 1‖ - ‖c 1‖ * ‖v 0‖)]
    exact htri_sq.trans hcs
  exact ⟨hlow, hup⟩

/-- Every biorthogonal pair `(v, w)` indexed by `Fin 2` is a Riesz sequence in any inner product
space, with explicit bounds `(‖w 0‖^2 + ‖w 1‖^2)⁻¹` and `‖v 0‖^2 + ‖v 1‖^2`. -/
theorem isRieszSequence_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0) :
    InnerProductSpace.IsRieszSequence 𝕜 v (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹
      (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨?_, ?_, fun s c ↦ ?_⟩
  · have hw := biorthogonal_w_norm_sq_pos hvw
    positivity
  · have h10 : (1 : ℝ) ≤ ‖v 0‖ * ‖w 0‖ := by
      have h00 := hvw 0 0
      simp only [↓reduceIte] at h00
      calc (1 : ℝ) = ‖⟪v 0, w 0⟫_𝕜‖ := by rw [h00, norm_one]
        _ ≤ ‖v 0‖ * ‖w 0‖ := norm_inner_le_norm _ _
    have hw_pos := biorthogonal_w_norm_sq_pos hvw
    rw [inv_le_iff_one_le_mul₀ hw_pos]
    nlinarith [sq_nonneg (‖v 0‖ * ‖w 0‖), sq_nonneg ‖v 1‖, sq_nonneg ‖w 1‖,
      sq_nonneg ‖v 0‖, sq_nonneg ‖w 0‖]
  · let c' : Fin 2 → 𝕜 := fun i ↦ if i ∈ s then c i else 0
    have hsum_vec : ∑ i ∈ s, c i • v i = c' 0 • v 0 + c' 1 • v 1 := by
      have hsub : ∑ i ∈ s, c i • v i = ∑ i ∈ s, c' i • v i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      rw [hsub, Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [c', hi]),
        Fin.sum_univ_two]
    have hsum_norm : ∑ i ∈ s, ‖c i‖ ^ 2 = ‖c' 0‖ ^ 2 + ‖c' 1‖ ^ 2 := by
      have hsub : ∑ i ∈ s, ‖c i‖ ^ 2 = ∑ i ∈ s, ‖c' i‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
      rw [hsub, Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [c', hi]),
        Fin.sum_univ_two]
    rw [hsum_vec, hsum_norm]
    exact biorthogonal_norm_sum_bounds hvw c'

section CompleteFrameOp

variable [CompleteSpace H]

/-- `frameOpOfPair v` is self-adjoint (`(frameOpOfPair v)† = frameOpOfPair v`). -/
@[simp]
theorem adjoint_frameOpOfPair (v : Fin 2 → H) :
    (frameOpOfPair v : H →L[𝕜] H).adjoint = frameOpOfPair v := by
  rw [frameOpOfPair_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (InnerProductSpace.rankOne 𝕜 (v n) (v n)).adjoint = _
  rw [InnerProductSpace.adjoint_rankOne]
  rfl

/-- `frameOpOfPair v` is self-adjoint. -/
theorem isSelfAdjoint_frameOpOfPair (v : Fin 2 → H) :
    IsSelfAdjoint (frameOpOfPair v : H →L[𝕜] H) :=
  adjoint_frameOpOfPair v

/-- `frameOpOfPair v` is positive (`0 ≤ frameOpOfPair v`) in the Loewner order. -/
theorem frameOpOfPair_nonneg (v : Fin 2 → H) :
    (0 : H →L[𝕜] H) ≤ frameOpOfPair v := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_frameOpOfPair v, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, re_inner_frameOpOfPair_self]
  positivity

end CompleteFrameOp

section PseudofermionFrame

variable [CompleteSpace H] {a b : H →L[𝕜] H} {φ₀ Ψ₀ : H}

/-- Linear independence of the pseudofermionic ladder pair `![φ₀, b φ₀]` in any dimension. -/
theorem IsPseudofermion.linearIndependent_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) :
    LinearIndependent 𝕜 ![φ₀, b φ₀] :=
  linearIndependent_of_biorthogonal_left (hab.biorthogonal_pair hφ₀ hΨ₀ hpair)

/-- Linear independence of the dual pseudofermionic ladder pair `![Ψ₀, a† Ψ₀]` in any
dimension. -/
theorem IsPseudofermion.linearIndependent_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) :
    LinearIndependent 𝕜 ![Ψ₀, a.adjoint Ψ₀] :=
  linearIndependent_of_biorthogonal_right (hab.biorthogonal_pair hφ₀ hΨ₀ hpair)

/-- Every finite-dimensional nontrivial Hilbert space admitting a pseudofermionic pair has
dimension at least `2`. -/
theorem IsPseudofermion.two_le_finrank [FiniteDimensional 𝕜 H] [Nontrivial H]
    {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) : 2 ≤ Module.finrank 𝕜 H := by
  obtain ⟨φ₀, Ψ₀, hφ₀, hΨ₀, hpair⟩ := hab.exists_biorthogonal_vacuum
  have hli := hab.linearIndependent_phi hφ₀ hΨ₀ hpair
  simpa using hli.fintype_card_le_finrank

/-- `S_φ Ψ_n = φ_n` for the pseudofermionic frame operator `S_φ = frameOpOfPair ![φ₀, b φ₀]`. -/
theorem IsPseudofermion.frameOpOfPair_phi_dual (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (n : Fin 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) (![Ψ₀, a.adjoint Ψ₀] n) = ![φ₀, b φ₀] n :=
  frameOpOfPair_apply_dual_left (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) n

/-- `S_Ψ φ_n = Ψ_n` for the dual pseudofermionic frame operator
`S_Ψ = frameOpOfPair ![Ψ₀, a† Ψ₀]`. -/
theorem IsPseudofermion.frameOpOfPair_psi_dual (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (n : Fin 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] n) =
      ![Ψ₀, a.adjoint Ψ₀] n :=
  frameOpOfPair_apply_dual_right (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) n

/-- The pseudofermionic ladder pair `![φ₀, b φ₀]` is a Riesz sequence in any Hilbert space. -/
theorem IsPseudofermion.isRieszSequence_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) :
    InnerProductSpace.IsRieszSequence 𝕜 ![φ₀, b φ₀] (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2)⁻¹
      (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2) := by
  simpa using isRieszSequence_of_biorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair)

/-- The dual pseudofermionic ladder pair `![Ψ₀, a† Ψ₀]` is a Riesz sequence in any Hilbert
space. -/
theorem IsPseudofermion.isRieszSequence_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) :
    InnerProductSpace.IsRieszSequence 𝕜 ![Ψ₀, a.adjoint Ψ₀] (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2)⁻¹
      (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2) := by
  simpa using isRieszSequence_of_biorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair)

end PseudofermionFrame

section TwoDimCompleteness

/-- A `2`-element biorthogonal pair `(v, w)` in a two-dimensional space forms a `Module.Basis` of
`H`. -/
def basisOfBiorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) : Module.Basis (Fin 2) 𝕜 H :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_biorthogonal_left hvw) (by simp [hdim])

/-- The basis vectors of `basisOfBiorthogonal` are `v`. -/
@[simp]
theorem coe_basisOfBiorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    ⇑(basisOfBiorthogonal hvw hdim) = v :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- In dimension `2`, the frame operators `frameOpOfPair v` and `frameOpOfPair w` of a
biorthogonal pair are mutual two-sided inverses: `S_v ∘L S_w = 1`. -/
theorem frameOpOfPair_comp_dual_eq_one {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair v : H →L[𝕜] H) ∘L frameOpOfPair w = 1 := by
  let b := basisOfBiorthogonal hvw hdim
  apply _root_.ContinuousLinearMap.coe_inj.mp
  apply b.ext
  intro n
  simp [b, frameOpOfPair_apply_dual_right hvw n, frameOpOfPair_apply_dual_left hvw n]

/-- In dimension `2`, `frameOpOfPair v` is a unit in `H →L[𝕜] H`. -/
theorem isUnit_frameOpOfPair_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    IsUnit (frameOpOfPair v : H →L[𝕜] H) :=
  ⟨⟨frameOpOfPair v, frameOpOfPair w,
      frameOpOfPair_comp_dual_eq_one hvw hdim,
      frameOpOfPair_comp_dual_eq_one (biorthogonal_symm hvw) hdim⟩, rfl⟩

/-- In dimension `2`, the ring inverse of `frameOpOfPair v` is `frameOpOfPair w`. -/
theorem ringInverse_frameOpOfPair_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    Ring.inverse (frameOpOfPair v : H →L[𝕜] H) = frameOpOfPair w :=
  Ring.inverse_unit
    ⟨frameOpOfPair v, frameOpOfPair w,
      frameOpOfPair_comp_dual_eq_one hvw hdim,
      frameOpOfPair_comp_dual_eq_one (biorthogonal_symm hvw) hdim⟩

/-- Biorthogonal resolution of the identity: `∑ n : Fin 2, ⟪w n, x⟫_𝕜 • v n = x` in dimension
`2`. -/
theorem biorthogonal_expansion {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) (x : H) :
    ∑ n : Fin 2, ⟪w n, x⟫_𝕜 • v n = x := by
  have h : (frameOpOfPair v : H →L[𝕜] H) ((frameOpOfPair w : H →L[𝕜] H) x) = x := by
    rw [← comp_apply, frameOpOfPair_comp_dual_eq_one hvw hdim, one_apply_eq_self]
  have hinner : ∀ n : Fin 2, ⟪v n, (frameOpOfPair w : H →L[𝕜] H) x⟫_𝕜 = ⟪w n, x⟫_𝕜 := by
    intro n
    rw [frameOpOfPair_apply_eq_add, inner_add_right, inner_smul_right, inner_smul_right]
    fin_cases n <;> simp [hvw 0 0, hvw 0 1, hvw 1 0, hvw 1 1]
  calc ∑ n : Fin 2, ⟪w n, x⟫_𝕜 • v n
      = ∑ n : Fin 2, ⟪v n, (frameOpOfPair w : H →L[𝕜] H) x⟫_𝕜 • v n := by simp_rw [hinner]
    _ = (frameOpOfPair v : H →L[𝕜] H) ((frameOpOfPair w : H →L[𝕜] H) x) :=
        (frameOpOfPair_apply v _).symm
    _ = x := h

/-- In dimension `2`, `frameOpOfPair v` satisfies the uniform lower quadratic-form bound
`(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ Re ⟪frameOpOfPair v x, x⟫_𝕜`. -/
theorem lowerFormBoundOn_frameOpOfPair_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair v : H →L[𝕜] H).LowerFormBoundOn ⊤ (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹ := by
  rw [lowerFormBoundOn_iff]
  intro x _
  have hexp : x = ⟪v 0, x⟫_𝕜 • w 0 + ⟪v 1, x⟫_𝕜 • w 1 := by
    simpa [Fin.sum_univ_two] using
      (biorthogonal_expansion (biorthogonal_symm hvw) hdim x).symm
  have htri : ‖x‖ ≤ ‖⟪v 0, x⟫_𝕜‖ * ‖w 0‖ + ‖⟪v 1, x⟫_𝕜‖ * ‖w 1‖ := by
    calc ‖x‖ = ‖⟪v 0, x⟫_𝕜 • w 0 + ⟪v 1, x⟫_𝕜 • w 1‖ := congrArg norm hexp
      _ ≤ ‖⟪v 0, x⟫_𝕜 • w 0‖ + ‖⟪v 1, x⟫_𝕜 • w 1‖ := norm_add_le _ _
      _ = ‖⟪v 0, x⟫_𝕜‖ * ‖w 0‖ + ‖⟪v 1, x⟫_𝕜‖ * ‖w 1‖ := by simp only [norm_smul]
  have hsq : ‖x‖ ^ 2 ≤ (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) * (‖⟪v 0, x⟫_𝕜‖ ^ 2 + ‖⟪v 1, x⟫_𝕜‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖⟪v 0, x⟫_𝕜‖ * ‖w 0‖ + ‖⟪v 1, x⟫_𝕜‖ * ‖w 1‖) ^ 2 ≤
        (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) * (‖⟪v 0, x⟫_𝕜‖ ^ 2 + ‖⟪v 1, x⟫_𝕜‖ ^ 2) := by
      nlinarith [sq_nonneg (‖⟪v 0, x⟫_𝕜‖ * ‖w 1‖ - ‖⟪v 1, x⟫_𝕜‖ * ‖w 0‖)]
    exact h1.trans h2
  rw [re_inner_frameOpOfPair_self, inv_mul_le_iff₀ (biorthogonal_w_norm_sq_pos hvw)]
  exact hsq

/-- `UnconditionalSchauderBasis (Fin 2) 𝕜 H` formed by a `2`-element biorthogonal pair `(v, w)`
in dimension `2`. -/
def unconditionalSchauderBasisOfBiorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) : UnconditionalSchauderBasis (Fin 2) 𝕜 H where
  basis := v
  coord i := innerSL 𝕜 (w i)
  ortho i j := by
    simp only [innerSL_apply_apply, Pi.single_apply, biorthogonal_symm hvw i j]
    by_cases hij : i = j <;> simp [hij]
  expansion x := by
    convert hasSum_fintype (fun i : Fin 2 ↦ (innerSL 𝕜 (w i)) x • v i)
    exact (biorthogonal_expansion hvw hdim x).symm

/-- Basis vectors of `unconditionalSchauderBasisOfBiorthogonal`. -/
@[simp]
theorem unconditionalSchauderBasisOfBiorthogonal_apply {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) (i : Fin 2) :
    (unconditionalSchauderBasisOfBiorthogonal hvw hdim) i = v i := by rfl

/-- Coordinate functionals of `unconditionalSchauderBasisOfBiorthogonal`. -/
@[simp]
theorem unconditionalSchauderBasisOfBiorthogonal_coord {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) (i : Fin 2) :
    (unconditionalSchauderBasisOfBiorthogonal hvw hdim).coord i = innerSL 𝕜 (w i) := by rfl

/-- In dimension `2`, any `2`-element biorthogonal pair `(v, w)` makes `v` a Riesz basis. -/
theorem isRieszBasis_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    InnerProductSpace.IsRieszBasis 𝕜 v (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)⁻¹
      (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨isRieszSequence_of_biorthogonal hvw, ?_⟩
  have hsp : Submodule.span 𝕜 (Set.range v) = ⊤ :=
    (linearIndependent_of_biorthogonal_left hvw).span_eq_top_of_card_eq_finrank
      (by simp [hdim])
  rw [hsp]
  exact dense_univ

section CompleteSpaceTwoDim

variable [CompleteSpace H]

/-- In dimension `2`, the frame operator `frameOpOfPair v` of a biorthogonal pair `(v, w)` is
strictly positive. -/
theorem isStrictlyPositive_frameOpOfPair_of_biorthogonal {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    IsStrictlyPositive (frameOpOfPair v : H →L[𝕜] H) :=
  IsStrictlyPositive.iff_of_unital.mpr
    ⟨frameOpOfPair_nonneg v, isUnit_frameOpOfPair_of_biorthogonal hvw hdim⟩

variable {a b : H →L[𝕜] H} {φ₀ Ψ₀ : H}

/-- The two-dimensional pseudofermionic `Module.Basis` `![φ₀, b φ₀]`. -/
def IsPseudofermion.basisPhi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    Module.Basis (Fin 2) 𝕜 H :=
  basisOfBiorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- Basis vectors of `IsPseudofermion.basisPhi`. -/
@[simp]
theorem IsPseudofermion.coe_basisPhi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    ⇑(hab.basisPhi hφ₀ hΨ₀ hpair hdim) = ![φ₀, b φ₀] :=
  coe_basisOfBiorthogonal _ _

/-- The two-dimensional dual pseudofermionic `Module.Basis` `![Ψ₀, a† Ψ₀]`. -/
def IsPseudofermion.basisPsi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    Module.Basis (Fin 2) 𝕜 H :=
  basisOfBiorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- Basis vectors of `IsPseudofermion.basisPsi`. -/
@[simp]
theorem IsPseudofermion.coe_basisPsi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    ⇑(hab.basisPsi hφ₀ hΨ₀ hpair hdim) = ![Ψ₀, a.adjoint Ψ₀] :=
  coe_basisOfBiorthogonal _ _

/-- In dimension `2`, `S_φ ∘L S_Ψ = 1`. -/
theorem IsPseudofermion.frameOpOfPair_phi_comp_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] = 1 :=
  frameOpOfPair_comp_dual_eq_one (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, `S_Ψ ∘L S_φ = 1`. -/
theorem IsPseudofermion.frameOpOfPair_psi_comp_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) ∘L frameOpOfPair ![φ₀, b φ₀] = 1 :=
  frameOpOfPair_comp_dual_eq_one (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- `Ring.inverse S_φ = S_Ψ` for the pseudofermionic frame operators in dimension `2`. -/
theorem IsPseudofermion.ringInverse_frameOpOfPair_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    Ring.inverse (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) = frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] :=
  ringInverse_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- `Ring.inverse S_Ψ = S_φ` for the pseudofermionic frame operators in dimension `2`. -/
theorem IsPseudofermion.ringInverse_frameOpOfPair_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    Ring.inverse (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) = frameOpOfPair ![φ₀, b φ₀] :=
  ringInverse_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, the frame operator `S_φ = frameOpOfPair ![φ₀, b φ₀]` is strictly
positive. -/
theorem IsPseudofermion.isStrictlyPositive_frameOpOfPair_phi (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    IsStrictlyPositive (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) :=
  isStrictlyPositive_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, the dual frame operator `S_Ψ = frameOpOfPair ![Ψ₀, a† Ψ₀]` is strictly
positive. -/
theorem IsPseudofermion.isStrictlyPositive_frameOpOfPair_psi (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    IsStrictlyPositive (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) :=
  isStrictlyPositive_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- Uniform lower quadratic-form bound for `S_φ` in dimension `2`. -/
theorem IsPseudofermion.lowerFormBoundOn_frameOpOfPair_phi (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H).LowerFormBoundOn ⊤
      (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2)⁻¹ := by
  simpa using
    lowerFormBoundOn_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- Uniform lower quadratic-form bound for `S_Ψ` in dimension `2`. -/
theorem IsPseudofermion.lowerFormBoundOn_frameOpOfPair_psi (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H).LowerFormBoundOn ⊤
      (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2)⁻¹ := by
  simpa using
    lowerFormBoundOn_frameOpOfPair_of_biorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- Biorthogonal expansion in the `φ`-basis: `⟪Ψ₀, x⟫_𝕜 • φ₀ + ⟪a† Ψ₀, x⟫_𝕜 • b φ₀ = x`. -/
theorem IsPseudofermion.expansion_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (x : H) : ⟪Ψ₀, x⟫_𝕜 • φ₀ + ⟪a.adjoint Ψ₀, x⟫_𝕜 • b φ₀ = x := by
  simpa [Fin.sum_univ_two] using
    biorthogonal_expansion (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim x

/-- Biorthogonal expansion in the `Ψ`-basis: `⟪φ₀, x⟫_𝕜 • Ψ₀ + ⟪b φ₀, x⟫_𝕜 • a† Ψ₀ = x`. -/
theorem IsPseudofermion.expansion_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (x : H) : ⟪φ₀, x⟫_𝕜 • Ψ₀ + ⟪b φ₀, x⟫_𝕜 • a.adjoint Ψ₀ = x := by
  simpa [Fin.sum_univ_two] using
    biorthogonal_expansion (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim x

/-- `UnconditionalSchauderBasis (Fin 2) 𝕜 H` given by `![φ₀, b φ₀]` with coordinate functionals
`innerSL 𝕜 (![Ψ₀, a† Ψ₀] i)`. -/
def IsPseudofermion.unconditionalSchauderBasisPhi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    UnconditionalSchauderBasis (Fin 2) 𝕜 H :=
  unconditionalSchauderBasisOfBiorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- Dual `UnconditionalSchauderBasis (Fin 2) 𝕜 H` given by `![Ψ₀, a† Ψ₀]` with coordinate
functionals `innerSL 𝕜 (![φ₀, b φ₀] i)`. -/
def IsPseudofermion.unconditionalSchauderBasisPsi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    UnconditionalSchauderBasis (Fin 2) 𝕜 H :=
  unconditionalSchauderBasisOfBiorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, `![φ₀, b φ₀]` is a Riesz basis of `H`. -/
theorem IsPseudofermion.isRieszBasis_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    InnerProductSpace.IsRieszBasis 𝕜 ![φ₀, b φ₀] (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2)⁻¹
      (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2) := by
  simpa using isRieszBasis_of_biorthogonal (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, `![Ψ₀, a† Ψ₀]` is a Riesz basis of `H`. -/
theorem IsPseudofermion.isRieszBasis_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    InnerProductSpace.IsRieszBasis 𝕜 ![Ψ₀, a.adjoint Ψ₀] (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2)⁻¹
      (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2) := by
  simpa using isRieszBasis_of_biorthogonal (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- In dimension `2`, `![φ₀, b φ₀]` is a Hilbert frame of `H`. -/
theorem IsPseudofermion.isHilbertFrame_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    InnerProductSpace.IsHilbertFrame 𝕜 ![φ₀, b φ₀] (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2)⁻¹
      (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2) :=
  (hab.isRieszBasis_phi hφ₀ hΨ₀ hpair hdim).isHilbertFrame

/-- In dimension `2`, `![Ψ₀, a† Ψ₀]` is a Hilbert frame of `H`. -/
theorem IsPseudofermion.isHilbertFrame_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    InnerProductSpace.IsHilbertFrame 𝕜 ![Ψ₀, a.adjoint Ψ₀] (‖φ₀‖ ^ 2 + ‖b φ₀‖ ^ 2)⁻¹
      (‖Ψ₀‖ ^ 2 + ‖a.adjoint Ψ₀‖ ^ 2) :=
  (hab.isRieszBasis_psi hφ₀ hΨ₀ hpair hdim).isHilbertFrame

/-- Intertwining identity `S_Ψ ∘L a = b† ∘L S_Ψ` in dimension `2`. -/
theorem IsPseudofermion.frameOpOfPair_psi_comp_left (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) ∘L a =
      b.adjoint ∘L frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] := by
  apply _root_.ContinuousLinearMap.coe_inj.mp
  apply (hab.basisPhi hφ₀ hΨ₀ hpair hdim).ext
  intro i
  simp only [coe_coe, comp_apply, hab.coe_basisPhi]
  fin_cases i
  · change (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (a φ₀) =
      b.adjoint ((frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] 0))
    rw [hφ₀, map_zero, hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 0, Matrix.cons_val_zero, hΨ₀]
  · change (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (a (b φ₀)) =
      b.adjoint ((frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] 1))
    rw [hab.apply_right_left_vacuum hφ₀, hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 1,
      show φ₀ = ![φ₀, b φ₀] 0 from rfl,
      hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, hab.apply_adjoint_vacuum hΨ₀]

/-- Intertwining identity `S_Ψ ∘L b = a† ∘L S_Ψ` in dimension `2`. -/
theorem IsPseudofermion.frameOpOfPair_psi_comp_right (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) ∘L b =
      a.adjoint ∘L frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] := by
  apply _root_.ContinuousLinearMap.coe_inj.mp
  apply (hab.basisPhi hφ₀ hΨ₀ hpair hdim).ext
  intro i
  simp only [coe_coe, comp_apply, hab.coe_basisPhi]
  fin_cases i
  · change (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] 1) =
      a.adjoint ((frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] 0))
    rw [hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 1, hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 0,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
  · change (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (b (b φ₀)) =
      a.adjoint ((frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) (![φ₀, b φ₀] 1))
    rw [hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair 1, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← comp_apply b b φ₀, hab.comp_self_right, zero_apply, map_zero,
      ← comp_apply a.adjoint a.adjoint Ψ₀, hab.adjoint.comp_self_right, zero_apply]

/-- Intertwining identity `S_φ ∘L a† = b ∘L S_φ` in dimension `2`. -/
theorem IsPseudofermion.frameOpOfPair_phi_comp_adjoint_left (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a.adjoint =
      b ∘L frameOpOfPair ![φ₀, b φ₀] := by
  have h := hab.frameOpOfPair_psi_comp_right hφ₀ hΨ₀ hpair hdim
  have h1 := congrArg (fun T ↦ (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L T ∘L
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)) h
  simp only [← comp_assoc, hab.frameOpOfPair_phi_comp_psi hφ₀ hΨ₀ hpair hdim, one_def, id_comp]
    at h1
  simpa only [comp_assoc, hab.frameOpOfPair_psi_comp_phi hφ₀ hΨ₀ hpair hdim, one_def, comp_id]
    using h1.symm

/-- Intertwining identity `S_φ ∘L b† = a ∘L S_φ` in dimension `2`. -/
theorem IsPseudofermion.frameOpOfPair_phi_comp_adjoint_right (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L b.adjoint =
      a ∘L frameOpOfPair ![φ₀, b φ₀] := by
  have h := hab.frameOpOfPair_psi_comp_left hφ₀ hΨ₀ hpair hdim
  have h1 := congrArg (fun T ↦ (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L T ∘L
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)) h
  simp only [← comp_assoc, hab.frameOpOfPair_phi_comp_psi hφ₀ hΨ₀ hpair hdim, one_def, id_comp]
    at h1
  simpa only [comp_assoc, hab.frameOpOfPair_psi_comp_phi hφ₀ hΨ₀ hpair hdim, one_def, comp_id]
    using h1.symm

/-- Intertwining of the number operator `N = b ∘L a`: `S_Ψ ∘L (b ∘L a) = (b ∘L a)† ∘L S_Ψ`. -/
theorem IsPseudofermion.frameOpOfPair_psi_comp_numberOp (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) ∘L (b ∘L a) =
      (b ∘L a).adjoint ∘L frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] := by
  rw [← comp_assoc, hab.frameOpOfPair_psi_comp_right hφ₀ hΨ₀ hpair hdim, comp_assoc,
    hab.frameOpOfPair_psi_comp_left hφ₀ hΨ₀ hpair hdim, ← comp_assoc, adjoint_comp]

/-- Intertwining of the dual number operator `N† = (b ∘L a)†`:
`S_φ ∘L (b ∘L a)† = (b ∘L a) ∘L S_φ`. -/
theorem IsPseudofermion.frameOpOfPair_phi_comp_adjoint_numberOp (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L (b ∘L a).adjoint =
      (b ∘L a) ∘L frameOpOfPair ![φ₀, b φ₀] := by
  rw [adjoint_comp, ← comp_assoc, hab.frameOpOfPair_phi_comp_adjoint_left hφ₀ hΨ₀ hpair hdim,
    comp_assoc, hab.frameOpOfPair_phi_comp_adjoint_right hφ₀ hΨ₀ hpair hdim, ← comp_assoc]

end CompleteSpaceTwoDim

end TwoDimCompleteness

end RankTwoFrame

/-! ### Part 3: Bagarello's Similarity Theorem -/

section BagarelloSimilarity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- For a `2`-element biorthogonal pair `(v, w)` in dimension `2`,
`invSqrt (frameOpOfPair v) = CFC.sqrt (frameOpOfPair w)`. -/
theorem invSqrt_frameOpOfPair_eq_cfcSqrt {v w : Fin 2 → H}
    (hvw : ∀ i j : Fin 2, ⟪v i, w j⟫_𝕜 = if i = j then 1 else 0)
    (hdim : Module.finrank 𝕜 H = 2) :
    invSqrt (frameOpOfPair v : H →L[𝕜] H) = CFC.sqrt (frameOpOfPair w : H →L[𝕜] H) := by
  have hS := isStrictlyPositive_frameOpOfPair_of_biorthogonal hvw hdim
  have hinv := ringInverse_frameOpOfPair_of_biorthogonal hvw hdim
  rw [eq_cfcSqrt_iff (frameOpOfPair_nonneg w)]
  refine ⟨invSqrt_nonneg _, ?_⟩
  rw [invSqrt_comp_invSqrt_eq_inv hS, hinv]

namespace IsPseudofermion

variable {a b : H →L[𝕜] H} {φ₀ Ψ₀ : H}

/-- `invSqrt S_φ = CFC.sqrt S_Ψ` for the pseudofermionic frame operators in dimension `2`. -/
theorem invSqrt_frameOpOfPair_phi_eq_cfcSqrt_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) =
      CFC.sqrt (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) :=
  invSqrt_frameOpOfPair_eq_cfcSqrt (hab.biorthogonal_pair hφ₀ hΨ₀ hpair) hdim

/-- `invSqrt S_Ψ = CFC.sqrt S_φ` for the pseudofermionic frame operators in dimension `2`. -/
theorem invSqrt_frameOpOfPair_psi_eq_cfcSqrt_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    invSqrt (frameOpOfPair ![Ψ₀, a.adjoint Ψ₀] : H →L[𝕜] H) =
      CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) :=
  invSqrt_frameOpOfPair_eq_cfcSqrt (hab.biorthogonal_pair_symm hφ₀ hΨ₀ hpair) hdim

/-- `CFC.sqrt S_φ ∘L invSqrt S_φ = 1` in dimension `2`. -/
theorem cfcSqrt_frameOpOfPair_phi_comp_invSqrt (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) = 1 :=
  cfcSqrt_comp_invSqrt (hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim)

/-- `invSqrt S_φ ∘L CFC.sqrt S_φ = 1` in dimension `2`. -/
theorem invSqrt_comp_cfcSqrt_frameOpOfPair_phi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L
      CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) = 1 :=
  invSqrt_comp_cfcSqrt (hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim)

/-- Adjoint intertwining in Bagarello's similarity:
`(invSqrt S_φ ∘L a ∘L CFC.sqrt S_φ)† = invSqrt S_φ ∘L b ∘L CFC.sqrt S_φ`. -/
theorem adjoint_car_similarity (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)).adjoint =
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L b ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) := by
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  let T : H →L[𝕜] H := CFC.sqrt Sφ
  let Tinv : H →L[𝕜] H := invSqrt Sφ
  have hSφ := hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim
  have hTTinv : T ∘L Tinv = 1 := hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim
  have hTinvT : Tinv ∘L T = 1 := hab.invSqrt_comp_cfcSqrt_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim
  have hT_adj : T.adjoint = T := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Sφ)).isSelfAdjoint
  have hTinv_adj : Tinv.adjoint = Tinv := isSelfAdjoint_invSqrt Sφ
  have hT_sq : T ∘L T = Sφ := CFC.sqrt_mul_sqrt_self Sφ hSφ.nonneg
  have hinter := hab.frameOpOfPair_phi_comp_adjoint_left hφ₀ hΨ₀ hpair hdim
  change (Tinv ∘L a ∘L T).adjoint = Tinv ∘L b ∘L T
  rw [adjoint_comp, adjoint_comp, hT_adj, hTinv_adj, comp_assoc]
  calc T ∘L a.adjoint ∘L Tinv
      = (Tinv ∘L T) ∘L (T ∘L a.adjoint ∘L Tinv) := by rw [hTinvT, one_def, id_comp]
    _ = Tinv ∘L ((T ∘L T) ∘L a.adjoint) ∘L Tinv := by simp only [comp_assoc]
    _ = Tinv ∘L (Sφ ∘L a.adjoint) ∘L Tinv := by rw [hT_sq]
    _ = Tinv ∘L (b ∘L Sφ) ∘L Tinv := by rw [hinter]
    _ = Tinv ∘L (b ∘L (T ∘L T)) ∘L Tinv := by rw [hT_sq]
    _ = Tinv ∘L b ∘L T ∘L (T ∘L Tinv) := by simp only [comp_assoc]
    _ = Tinv ∘L b ∘L T := by rw [hTTinv, one_def, comp_id]

/-- **Bagarello's Similarity Theorem (CAR reduction)**: the conjugated operator
`c := invSqrt S_φ ∘L a ∘L CFC.sqrt S_φ` satisfies the fermionic CAR relations `IsFermionCAR c`. -/
theorem isFermionCAR_similarity (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    IsFermionCAR (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
      CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)) := by
  have hp := hab.conj_isUnit (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H))
    (CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H))
    (hab.invSqrt_comp_cfcSqrt_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim)
    (hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim)
  rw [← hab.adjoint_car_similarity hφ₀ hΨ₀ hpair hdim] at hp
  exact ⟨hp.anticomm, hp.comp_self_left⟩

/-- Reconstruction of the lowering operator `a` from its CAR conjugate `c`:
`a = CFC.sqrt S_φ ∘L c ∘L invSqrt S_φ`. -/
theorem eq_cfcSqrt_comp_car_comp_invSqrt (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    a = CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L
      (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)) ∘L
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) := by
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  have h1 : CFC.sqrt Sφ ∘L invSqrt Sφ = 1 :=
    hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim
  calc a = 1 ∘L a ∘L 1 := by rw [one_def, id_comp, comp_id]
    _ = (CFC.sqrt Sφ ∘L invSqrt Sφ) ∘L a ∘L (CFC.sqrt Sφ ∘L invSqrt Sφ) := by rw [h1]
    _ = CFC.sqrt Sφ ∘L (invSqrt Sφ ∘L a ∘L CFC.sqrt Sφ) ∘L invSqrt Sφ := by
      simp only [comp_assoc]

/-- Reconstruction of the raising operator `b` from the adjoint `c†` of its CAR conjugate:
`b = CFC.sqrt S_φ ∘L c† ∘L invSqrt S_φ`. -/
theorem right_eq_cfcSqrt_comp_car_adjoint_comp_invSqrt (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    b = CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L
      (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)).adjoint ∘L
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) := by
  rw [hab.adjoint_car_similarity hφ₀ hΨ₀ hpair hdim]
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  have h1 : CFC.sqrt Sφ ∘L invSqrt Sφ = 1 :=
    hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim
  calc b = 1 ∘L b ∘L 1 := by rw [one_def, id_comp, comp_id]
    _ = (CFC.sqrt Sφ ∘L invSqrt Sφ) ∘L b ∘L (CFC.sqrt Sφ ∘L invSqrt Sφ) := by rw [h1]
    _ = CFC.sqrt Sφ ∘L (invSqrt Sφ ∘L b ∘L CFC.sqrt Sφ) ∘L invSqrt Sφ := by
      simp only [comp_assoc]

/-- Similarity conjugation of the number operator `N = b ∘L a` to the self-adjoint CAR number
operator `c† ∘L c`: `b ∘L a = CFC.sqrt S_φ ∘L (c† ∘L c) ∘L invSqrt S_φ`. -/
theorem numberOp_eq_cfcSqrt_comp_car_comp_invSqrt (hab : IsPseudofermion a b)
    (hφ₀ : a φ₀ = 0) (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1)
    (hdim : Module.finrank 𝕜 H = 2) :
    b ∘L a = CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L
      ((invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
          CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)).adjoint ∘L
        (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
          CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H))) ∘L
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) := by
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  let c := invSqrt Sφ ∘L a ∘L CFC.sqrt Sφ
  have h2 : invSqrt Sφ ∘L CFC.sqrt Sφ = 1 :=
    hab.invSqrt_comp_cfcSqrt_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim
  calc b ∘L a
      = (CFC.sqrt Sφ ∘L c.adjoint ∘L invSqrt Sφ) ∘L (CFC.sqrt Sφ ∘L c ∘L invSqrt Sφ) := by
        rw [← hab.right_eq_cfcSqrt_comp_car_adjoint_comp_invSqrt hφ₀ hΨ₀ hpair hdim,
          ← hab.eq_cfcSqrt_comp_car_comp_invSqrt hφ₀ hΨ₀ hpair hdim]
    _ = CFC.sqrt Sφ ∘L (c.adjoint ∘L (invSqrt Sφ ∘L CFC.sqrt Sφ) ∘L (c ∘L invSqrt Sφ)) := by
        simp only [comp_assoc]
    _ = CFC.sqrt Sφ ∘L (c.adjoint ∘L c) ∘L invSqrt Sφ := by
        rw [h2, one_def, id_comp, ← comp_assoc c.adjoint c (invSqrt Sφ)]

/-- The orthonormal basis `e n = invSqrt S_φ (φ n)` witnessing Bagarello's similarity theorem in
dimension `2`. -/
def similarityOrthonormalBasis (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    OrthonormalBasis (Fin 2) 𝕜 H :=
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  let SΨ : H →L[𝕜] H := frameOpOfPair ![Ψ₀, a.adjoint Ψ₀]
  let Tinv : H →L[𝕜] H := invSqrt Sφ
  have hon : Orthonormal 𝕜 (fun n : Fin 2 ↦ Tinv (![φ₀, b φ₀] n)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hTinv_adj : Tinv.adjoint = Tinv := isSelfAdjoint_invSqrt Sφ
    have hsq : Tinv ∘L Tinv = SΨ := by
      rw [invSqrt_comp_invSqrt_eq_inv (hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim),
        hab.ringInverse_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim]
    rw [← adjoint_inner_right, hTinv_adj, ← comp_apply Tinv Tinv, hsq,
      hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair j, hab.biorthogonal_pair hφ₀ hΨ₀ hpair i j]
  have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range fun n : Fin 2 ↦ Tinv (![φ₀, b φ₀] n)) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdim])]
  OrthonormalBasis.mk hon hsp

/-- Evaluation of `similarityOrthonormalBasis` on `n : Fin 2`. -/
@[simp]
theorem similarityOrthonormalBasis_apply (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (n : Fin 2) :
    hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim n =
      invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) (![φ₀, b φ₀] n) := by
  simp [similarityOrthonormalBasis]

/-- Alternative formula `e n = CFC.sqrt S_φ (Ψ n)` for Bagarello's orthonormal basis. -/
theorem similarityOrthonormalBasis_eq_cfcSqrt_psi (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (n : Fin 2) :
    hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim n =
      CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) (![Ψ₀, a.adjoint Ψ₀] n) := by
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  have hSφ := hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim
  have hTsq : CFC.sqrt Sφ ∘L CFC.sqrt Sφ = Sφ := CFC.sqrt_mul_sqrt_self Sφ hSφ.nonneg
  have hTinvT : invSqrt Sφ ∘L CFC.sqrt Sφ = 1 :=
    hab.invSqrt_comp_cfcSqrt_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim
  rw [similarityOrthonormalBasis_apply, ← hab.frameOpOfPair_phi_dual hφ₀ hΨ₀ hpair n]
  change invSqrt Sφ (Sφ (![Ψ₀, a.adjoint Ψ₀] n)) = CFC.sqrt Sφ (![Ψ₀, a.adjoint Ψ₀] n)
  conv_lhs => arg 2; arg 1; rw [← hTsq]
  rw [comp_apply, ← comp_apply (invSqrt Sφ) (CFC.sqrt Sφ), hTinvT, one_apply_eq_self]

/-- `CFC.sqrt S_φ (e n) = φ n` for Bagarello's orthonormal basis. -/
theorem cfcSqrt_similarityOrthonormalBasis (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (n : Fin 2) :
    CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim n) = ![φ₀, b φ₀] n := by
  rw [similarityOrthonormalBasis_apply, ← comp_apply (CFC.sqrt _) (invSqrt _),
    hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim, one_apply_eq_self]

/-- `invSqrt S_φ (e n) = Ψ n` for Bagarello's orthonormal basis. -/
theorem invSqrt_similarityOrthonormalBasis (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2)
    (n : Fin 2) :
    invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim n) = ![Ψ₀, a.adjoint Ψ₀] n := by
  rw [similarityOrthonormalBasis_apply, ← comp_apply (invSqrt _) (invSqrt _),
    invSqrt_comp_invSqrt_eq_inv (hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim),
    hab.ringInverse_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim,
    hab.frameOpOfPair_psi_dual hφ₀ hΨ₀ hpair n]

/-- CAR ladder action `c (e 0) = 0` on Bagarello's orthonormal basis. -/
theorem car_similarity_apply_zero (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H))
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 0) = 0 := by
  rw [comp_apply, comp_apply, hab.cfcSqrt_similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 0,
    Matrix.cons_val_zero, hφ₀, map_zero]

/-- CAR ladder action `c (e 1) = e 0` on Bagarello's orthonormal basis. -/
theorem car_similarity_apply_one (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H))
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 1) =
    hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 0 := by
  rw [comp_apply, comp_apply, hab.cfcSqrt_similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 1,
    show ![φ₀, b φ₀] 1 = b φ₀ from rfl, hab.apply_right_left_vacuum hφ₀,
    similarityOrthonormalBasis_apply, Matrix.cons_val_zero]

/-- CAR ladder action `c† (e 0) = e 1` on Bagarello's orthonormal basis. -/
theorem car_similarity_adjoint_apply_zero (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)).adjoint
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 0) =
    hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 1 := by
  rw [hab.adjoint_car_similarity hφ₀ hΨ₀ hpair hdim, comp_apply, comp_apply,
    hab.cfcSqrt_similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 0, Matrix.cons_val_zero,
    similarityOrthonormalBasis_apply, show ![φ₀, b φ₀] 1 = b φ₀ from rfl]

/-- CAR ladder action `c† (e 1) = 0` on Bagarello's orthonormal basis. -/
theorem car_similarity_adjoint_apply_one (hab : IsPseudofermion a b) (hφ₀ : a φ₀ = 0)
    (hΨ₀ : b.adjoint Ψ₀ = 0) (hpair : ⟪φ₀, Ψ₀⟫_𝕜 = 1) (hdim : Module.finrank 𝕜 H = 2) :
    (invSqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H) ∘L a ∘L
        CFC.sqrt (frameOpOfPair ![φ₀, b φ₀] : H →L[𝕜] H)).adjoint
      (hab.similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 1) = 0 := by
  rw [hab.adjoint_car_similarity hφ₀ hΨ₀ hpair hdim, comp_apply, comp_apply,
    hab.cfcSqrt_similarityOrthonormalBasis hφ₀ hΨ₀ hpair hdim 1,
    show ![φ₀, b φ₀] 1 = b φ₀ from rfl, ← comp_apply b b φ₀, hab.comp_self_right, zero_apply,
    map_zero]

/-- Existential summary of **Bagarello's Similarity Theorem**: on any two-dimensional Hilbert space
`H`, every pseudofermionic pair `(a, b)` is similar via a strictly positive invertible operator
`T` to a CAR pair `(c, c†)`. -/
theorem exists_isFermionCAR_similarity {a b : H →L[𝕜] H} (hab : IsPseudofermion a b)
    (hdim : Module.finrank 𝕜 H = 2) :
    ∃ (T : H ≃L[𝕜] H) (c : H →L[𝕜] H),
      IsStrictlyPositive (T : H →L[𝕜] H) ∧ IsFermionCAR c ∧
      a = (T : H →L[𝕜] H) ∘L c ∘L (T.symm : H →L[𝕜] H) ∧
      b = (T : H →L[𝕜] H) ∘L c.adjoint ∘L (T.symm : H →L[𝕜] H) := by
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos (R := 𝕜) (M := H) (by omega)
  obtain ⟨φ₀, Ψ₀, hφ₀, hΨ₀, hpair⟩ := hab.exists_biorthogonal_vacuum
  let Sφ : H →L[𝕜] H := frameOpOfPair ![φ₀, b φ₀]
  let T : H ≃L[𝕜] H :=
    ContinuousLinearEquiv.equivOfInverse (CFC.sqrt Sφ) (invSqrt Sφ)
      (fun x ↦ by
        rw [← comp_apply (invSqrt Sφ) (CFC.sqrt Sφ),
          hab.invSqrt_comp_cfcSqrt_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim, one_apply_eq_self])
      (fun x ↦ by
        rw [← comp_apply (CFC.sqrt Sφ) (invSqrt Sφ),
          hab.cfcSqrt_frameOpOfPair_phi_comp_invSqrt hφ₀ hΨ₀ hpair hdim, one_apply_eq_self])
  refine ⟨T, invSqrt Sφ ∘L a ∘L CFC.sqrt Sφ, ?_,
    hab.isFermionCAR_similarity hφ₀ hΨ₀ hpair hdim,
    hab.eq_cfcSqrt_comp_car_comp_invSqrt hφ₀ hΨ₀ hpair hdim,
    hab.right_eq_cfcSqrt_comp_car_adjoint_comp_invSqrt hφ₀ hΨ₀ hpair hdim⟩
  exact _root_.ContinuousLinearMap.isStrictlyPositive_cfcSqrt
    (hab.isStrictlyPositive_frameOpOfPair_phi hφ₀ hΨ₀ hpair hdim)

end IsPseudofermion

end BagarelloSimilarity

end PaperLib.ContinuousLinearMap
