module

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Symplectic Weight, Stabilizer QECC Predicates, and Basis Transport

This module introduces the basic definitions and Knill–Laflamme criteria for finite-field quantum
error-correcting codes (`[[n, k, d]]_q`) over prime-power alphabets `F` of characteristic `p`,
built on `Matrix.quditPauli` from `PaperLib.InformationTheory.UnitaryDesign.QuditPauli`:

1. **Symplectic weight (`PaperLib.QuantumCoding.symplecticWeight`)**: coordinate-pair weight on
   `(Fin n → F) × (Fin n → F)`, nonnegativity, length upper bound, zero/positivity
   characterizations, negation invariance, triangle inequalities, and coordinate projection bound.
2. **Quantum error-correcting codes (`PaperLib.QuantumCoding.IsQECC`,
   `PaperLib.QuantumCoding.IsPureQECC`)**: Knill–Laflamme characterization on
   `EuclideanSpace ℂ (Fin n → I → ZMod p)`, distance monotonicity, linear extension to spans of
   low-weight Pauli operators and finite weighted sums, and the Knill–Laflamme error-pair criterion
   `⟪u, (E₁ᴴ * E₂) v⟫ = c ⟪u, v⟫` for errors of weight `< d / 2`.
3. **Basis-transport invariance**: invariance of `FiniteField.IsTraceDualBasis`, `IsQECC`, and
   `IsPureQECC` under `ZMod p`-algebra equivalences `F ≃ₐ[ZMod p] F'`.

## Main declarations

- `PaperLib.QuantumCoding.symplecticWeight`, `PaperLib.QuantumCoding.symplecticWeight_def`,
  `PaperLib.QuantumCoding.symplecticWeight_add_le`.
- `PaperLib.QuantumCoding.IsQECC`, `PaperLib.QuantumCoding.isQECC_def`,
  `PaperLib.QuantumCoding.IsPureQECC`, `PaperLib.QuantumCoding.isPureQECC_def`,
  `PaperLib.QuantumCoding.IsQECC.exists_inner_eq_mul_of_mem_span`,
  `PaperLib.QuantumCoding.IsPureQECC.inner_eq_zero_of_mem_span`,
  `PaperLib.QuantumCoding.IsQECC.exists_inner_eq_mul_conjTranspose_mul_of_mem_span`.
- `PaperLib.QuantumCoding.isTraceDualBasis_map_algEquiv_iff`,
  `PaperLib.QuantumCoding.isQECC_map_algEquiv_iff`,
  `PaperLib.QuantumCoding.isPureQECC_map_algEquiv_iff`.
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.QuantumCoding

/-! ### Symplectic Weight -/

section SymplecticWeight

variable {F : Type*} {n : ℕ}

/-- Symplectic weight of a pair `(a, b) : (Fin n → F) × (Fin n → F)`: the number of coordinates
`j : Fin n` where at least one of `a j` or `b j` is nonzero. -/
def symplecticWeight [Zero F] [DecidableEq F] (a b : Fin n → F) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a j ≠ 0 ∨ b j ≠ 0).card

/-- Definitional expansion of `PaperLib.QuantumCoding.symplecticWeight`. -/
theorem symplecticWeight_def [Zero F] [DecidableEq F] (a b : Fin n → F) :
    symplecticWeight a b = (Finset.univ.filter fun j : Fin n ↦ a j ≠ 0 ∨ b j ≠ 0).card := by
  rfl

/-- The symplectic weight of `(0, 0)` is `0`. -/
@[simp]
theorem symplecticWeight_zero_zero [Zero F] [DecidableEq F] :
    symplecticWeight (0 : Fin n → F) 0 = 0 := by
  simp [symplecticWeight_def]

/-- Symplectic weight is bounded above by the code length `n`. -/
@[simp]
theorem symplecticWeight_le [Zero F] [DecidableEq F] (a b : Fin n → F) :
    symplecticWeight a b ≤ n := by
  simpa [symplecticWeight_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ a j ≠ 0 ∨ b j ≠ 0)

/-- Symplectic weight vanishes if and only if both coordinate vectors are zero. -/
@[simp]
theorem symplecticWeight_eq_zero_iff [Zero F] [DecidableEq F] (a b : Fin n → F) :
    symplecticWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [symplecticWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, not_or, not_ne_iff, true_implies, funext_iff, Pi.zero_apply,
    forall_and]

/-- Symplectic weight is positive if and only if at least one coordinate vector is nonzero. -/
@[simp]
theorem symplecticWeight_pos_iff [Zero F] [DecidableEq F] (a b : Fin n → F) :
    0 < symplecticWeight a b ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symplecticWeight_eq_zero_iff, not_and_or]

/-- Symplectic weight is invariant under negation. -/
@[simp]
theorem symplecticWeight_neg [AddGroup F] [DecidableEq F] (a b : Fin n → F) :
    symplecticWeight (-a) (-b) = symplecticWeight a b := by
  simp [symplecticWeight_def]

/-- Triangle inequality for symplectic weight under addition. -/
theorem symplecticWeight_add_le [AddZeroClass F] [DecidableEq F] (a₁ b₁ a₂ b₂ : Fin n → F) :
    symplecticWeight (a₁ + a₂) (b₁ + b₂) ≤ symplecticWeight a₁ b₁ + symplecticWeight a₂ b₂ := by
  simp only [symplecticWeight_def]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, Pi.add_apply, ne_eq, true_and,
    Finset.mem_union] at hj ⊢
  by_contra h
  push Not at h
  rcases h with ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
  rcases hj with h | h
  · exact h (by simp [ha1, ha2])
  · exact h (by simp [hb1, hb2])

/-- Triangle inequality for symplectic weight under subtraction. -/
theorem symplecticWeight_sub_le [AddGroup F] [DecidableEq F] (a₁ b₁ a₂ b₂ : Fin n → F) :
    symplecticWeight (a₁ - a₂) (b₁ - b₂) ≤ symplecticWeight a₁ b₁ + symplecticWeight a₂ b₂ := by
  simpa only [sub_eq_add_neg, symplecticWeight_neg] using symplecticWeight_add_le a₁ b₁ (-a₂) (-b₂)

/-- Deleting the final coordinate does not increase symplectic weight. -/
theorem symplecticWeight_castSucc_le [Zero F] [DecidableEq F] (a b : Fin (n + 1) → F) :
    symplecticWeight (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) ≤ symplecticWeight a b := by
  simp only [symplecticWeight_def]
  let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  rw [← Finset.card_map f]
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, Function.comp_apply,
    true_and, f, Fin.castSuccEmb_apply] at hk ⊢
  rcases hk with ⟨j, hj, rfl⟩
  exact hj

end SymplecticWeight

/-! ### QECC and Pure QECC Predicates -/

section QECCPredicate

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [DecidableEq F]

/-- An `[[n, k, d]]_q` quantum error-correcting code (`q = |F|`) on `EuclideanSpace ℂ
(Fin n → I → ZMod p)`: a subspace `Q` of dimension `|F| ^ k` satisfying the Knill–Laflamme
condition `⟪u, E_{a,b} v⟫ = c_{a,b} ⟪u, v⟫` for every multi-qudit Pauli error of symplectic weight
strictly below `d`. -/
def IsQECC (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = Fintype.card F ^ k ∧
    ∀ a b : Fin n → F, symplecticWeight a b < d →
      ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
        ⟪u, (Matrix.quditPauli α β a b).toEuclideanLin v⟫_ℂ = c * ⟪u, v⟫_ℂ

/-- Definitional expansion of `PaperLib.QuantumCoding.IsQECC`. -/
theorem isQECC_def (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) :
    IsQECC α β Q k d ↔
      Module.finrank ℂ Q = Fintype.card F ^ k ∧
        ∀ a b : Fin n → F, symplecticWeight a b < d →
          ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
            ⟪u, (Matrix.quditPauli α β a b).toEuclideanLin v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  rfl

/-- An `[[n, k, d]]_q` QECC `Q` is *pure* if every multi-qudit Pauli operator of positive symplectic
weight strictly below `d` maps `Q` orthogonally to `Q`. -/
def IsPureQECC (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) : Prop :=
  IsQECC α β Q k d ∧
    ∀ a b : Fin n → F, 0 < symplecticWeight a b → symplecticWeight a b < d →
      ∀ u ∈ Q, ∀ v ∈ Q,
        ⟪u, (Matrix.quditPauli α β a b).toEuclideanLin v⟫_ℂ = 0

/-- Definitional expansion of `PaperLib.QuantumCoding.IsPureQECC`. -/
theorem isPureQECC_def (α β : Module.Basis I (ZMod p) F) {n : ℕ}
    (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) :
    IsPureQECC α β Q k d ↔
      IsQECC α β Q k d ∧
        ∀ a b : Fin n → F, 0 < symplecticWeight a b → symplecticWeight a b < d →
          ∀ u ∈ Q, ∀ v ∈ Q,
            ⟪u, (Matrix.quditPauli α β a b).toEuclideanLin v⟫_ℂ = 0 := by
  rfl

/-- A pure `[[n, k, d]]_q` QECC is an `[[n, k, d]]_q` QECC. -/
theorem IsPureQECC.isQECC {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsPureQECC α β Q k d) : IsQECC α β Q k d :=
  hQ.1

/-- Distance monotonicity for `PaperLib.QuantumCoding.IsQECC`. -/
theorem IsQECC.mono_dist {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d d' : ℕ}
    (hQ : IsQECC α β Q k d) (hd : d' ≤ d) : IsQECC α β Q k d' :=
  ⟨hQ.1, fun a b hw ↦ hQ.2 a b (lt_of_lt_of_le hw hd)⟩

/-- Distance monotonicity for `PaperLib.QuantumCoding.IsPureQECC`. -/
theorem IsPureQECC.mono_dist {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d d' : ℕ}
    (hQ : IsPureQECC α β Q k d) (hd : d' ≤ d) : IsPureQECC α β Q k d' :=
  ⟨hQ.1.mono_dist hd, fun a b hpos hw ↦ hQ.2 a b hpos (lt_of_lt_of_le hw hd)⟩

/-- Knill–Laflamme linearity extension: for any `[[n, k, d]]_q` QECC `Q` and any matrix `E` in the
`ℂ`-linear span of multi-qudit Pauli operators of symplectic weight `< d`, `⟪u, E v⟫ = c ⟪u, v⟫`
for a scalar `c` independent of `u, v ∈ Q`. -/
theorem IsQECC.exists_inner_eq_mul_of_mem_span {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsQECC α β Q k d)
    {E : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE : E ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M }) :
    ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E.toEuclideanLin v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  induction hE using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, hw, rfl⟩ := hM
    exact hQ.2 a b hw
  | zero =>
    exact ⟨0, fun u _ v _ ↦ by simp⟩
  | add A B _ _ ihA ihB =>
    obtain ⟨cA, hcA⟩ := ihA
    obtain ⟨cB, hcB⟩ := ihB
    refine ⟨cA + cB, fun u hu v hv ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, inner_add_right, hcA u hu v hv, hcB u hu v hv]
    ring
  | smul r A _ ihA =>
    obtain ⟨cA, hcA⟩ := ihA
    refine ⟨r * cA, fun u hu v hv ↦ ?_⟩
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, hcA u hu v hv]
    ring

/-- Knill–Laflamme linearity extension for finite weighted sums of weight-`< d` Paulis. -/
theorem IsQECC.exists_inner_eq_mul_sum {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsQECC α β Q k d) (s : Finset ((Fin n → F) × (Fin n → F)))
    (hs : ∀ ab ∈ s, symplecticWeight ab.1 ab.2 < d)
    (coeff : (Fin n → F) × (Fin n → F) → ℂ) :
    ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q,
      ⟪u, (∑ ab ∈ s, coeff ab • Matrix.quditPauli α β ab.1 ab.2).toEuclideanLin v⟫_ℂ =
        c * ⟪u, v⟫_ℂ := by
  refine hQ.exists_inner_eq_mul_of_mem_span (Submodule.sum_mem _ fun ab hab ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab.1, ab.2, hs ab hab, rfl⟩)

/-- Purity linearity extension: for a pure `[[n, k, d]]_q` QECC `Q` and any matrix `E` in the
`ℂ`-span of Pauli operators of positive symplectic weight `< d`, `⟪u, E v⟫ = 0` for all `u, v ∈ Q`.
-/
theorem IsPureQECC.inner_eq_zero_of_mem_span {α β : Module.Basis I (ZMod p) F} {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsPureQECC α β Q k d)
    {E : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE : E ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F,
        0 < symplecticWeight a b ∧ symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M }) :
    ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E.toEuclideanLin v⟫_ℂ = 0 := by
  induction hE using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, hpos, hw, rfl⟩ := hM
    exact hQ.2 a b hpos hw
  | zero => intro u _ v _; simp
  | add A B _ _ ihA ihB =>
    intro u hu v hv
    rw [map_add, LinearMap.add_apply, inner_add_right, ihA u hu v hv, ihB u hu v hv, add_zero]
  | smul r A _ ihA =>
    intro u hu v hv
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, ihA u hu v hv, mul_zero]

end QECCPredicate

section QECCErrorPairs

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [DecidableEq F]

private lemma mem_pauliSpan_conjTranspose {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n m : ℕ}
    {E : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE : E ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < m ∧ Matrix.quditPauli α β a b = M }) :
    Eᴴ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < m ∧ Matrix.quditPauli α β a b = M } := by
  induction hE using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, hw, rfl⟩ := hM
    rw [Matrix.quditPauli_conjTranspose hαβ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-a, -b, by simpa using hw, rfl⟩)
  | zero => simp
  | add A B _ _ ihA ihB => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ ihA ihB
  | smul r A _ ihA => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ ihA

private lemma quditPauli_mul_mem_pauliSpan_lt {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n d : ℕ} {a₁ b₁ : Fin n → F}
    (hw₁ : 2 * symplecticWeight a₁ b₁ < d)
    {E₂ : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE₂ : E₂ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M }) :
    Matrix.quditPauli α β a₁ b₁ * E₂ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M } := by
  induction hE₂ using Submodule.span_induction with
  | mem M₂ hM₂ =>
    obtain ⟨a₂, b₂, hw₂, rfl⟩ := hM₂
    rw [Matrix.quditPauli_mul hαβ]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, ?_, rfl⟩)
    have htri := symplecticWeight_add_le a₁ b₁ a₂ b₂
    omega
  | zero => simp
  | add A B _ _ ihA ihB => rw [Matrix.mul_add]; exact Submodule.add_mem _ ihA ihB
  | smul r A _ ihA => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ihA

private lemma mul_mem_pauliSpan_lt {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) {n d : ℕ}
    {E₁ E₂ : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE₁ : E₁ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M })
    (hE₂ : E₂ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M }) :
    E₁ * E₂ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M } := by
  induction hE₁ using Submodule.span_induction with
  | mem M₁ hM₁ =>
    obtain ⟨a₁, b₁, hw₁, rfl⟩ := hM₁
    exact quditPauli_mul_mem_pauliSpan_lt hαβ hw₁ hE₂
  | zero => simp
  | add A B _ _ ihA ihB => rw [Matrix.add_mul]; exact Submodule.add_mem _ ihA ihB
  | smul r A _ ihA => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ihA

end QECCErrorPairs

section QECCErrorPairThm

variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [DecidableEq F]

/-- **Knill–Laflamme error-pair criterion**: for a `[[n, k, d]]_q` QECC `Q` and any two correctable
errors `E₁, E₂` in the `ℂ`-span of Pauli operators of weight `< d / 2` (i.e., `2 * wt < d`),
`⟪u, (E₁ᴴ * E₂) v⟫ = c ⟪u, v⟫` for a scalar `c` independent of `u, v ∈ Q`. -/
theorem IsQECC.exists_inner_eq_mul_conjTranspose_mul_of_mem_span
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β) {n : ℕ}
    {Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))} {k d : ℕ}
    (hQ : IsQECC α β Q k d)
    {E₁ E₂ : Matrix (Fin n → I → ZMod p) (Fin n → I → ZMod p) ℂ}
    (hE₁ : E₁ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M })
    (hE₂ : E₂ ∈ Submodule.span ℂ
      { M | ∃ a b : Fin n → F, 2 * symplecticWeight a b < d ∧ Matrix.quditPauli α β a b = M }) :
    ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, (E₁ᴴ * E₂).toEuclideanLin v⟫_ℂ = c * ⟪u, v⟫_ℂ :=
  hQ.exists_inner_eq_mul_of_mem_span
    (mul_mem_pauliSpan_lt hαβ (mem_pauliSpan_conjTranspose hαβ hE₁) hE₂)

end QECCErrorPairThm

/-! ### Basis-Transport Invariance -/

section BasisTransport

variable {p : ℕ} [Fact p.Prime] {F F' I : Type*} [Field F] [Algebra (ZMod p) F]
  [Field F'] [Algebra (ZMod p) F']

private lemma quditPauli_map_algEquiv [Fintype I] (e : F ≃ₐ[ZMod p] F')
    (α β : Module.Basis I (ZMod p) F) {n : ℕ} (a b : Fin n → F) :
    Matrix.quditPauli (α.map e.toLinearEquiv) (β.map e.toLinearEquiv)
        (fun j ↦ e (a j)) (fun j ↦ e (b j)) =
      Matrix.quditPauli α β a b := by
  ext y x
  have hrepr : ∀ (γ : Module.Basis I (ZMod p) F) (z : F),
      (γ.map e.toLinearEquiv).repr (e z) = γ.repr z := fun γ z ↦ by
    ext i
    simp [Module.Basis.map_repr]
  simp only [Matrix.quditPauli_apply, Matrix.singleQuditPauli_apply, hrepr]

private lemma quditPauli_map_algEquiv_symm [Fintype I] (e : F ≃ₐ[ZMod p] F')
    (α β : Module.Basis I (ZMod p) F) {n : ℕ} (a b : Fin n → F') :
    Matrix.quditPauli (α.map e.toLinearEquiv) (β.map e.toLinearEquiv) a b =
      Matrix.quditPauli α β (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j)) := by
  have h := quditPauli_map_algEquiv e α β (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j))
  simpa only [AlgEquiv.apply_symm_apply] using h

private lemma symplecticWeight_map_algEquiv [DecidableEq F] [DecidableEq F']
    (e : F ≃ₐ[ZMod p] F') {n : ℕ} (a b : Fin n → F) :
    symplecticWeight (fun j ↦ e (a j)) (fun j ↦ e (b j)) = symplecticWeight a b := by
  simp [symplecticWeight_def]

private lemma symplecticWeight_map_algEquiv_symm [DecidableEq F] [DecidableEq F']
    (e : F ≃ₐ[ZMod p] F') {n : ℕ} (a b : Fin n → F') :
    symplecticWeight (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j)) = symplecticWeight a b := by
  simp [symplecticWeight_def]

/-- Trace-duality of bases is invariant under `ZMod p`-algebra equivalence. -/
theorem isTraceDualBasis_map_algEquiv_iff [DecidableEq I] (e : F ≃ₐ[ZMod p] F')
    (α β : Module.Basis I (ZMod p) F) :
    FiniteField.IsTraceDualBasis p (α.map e.toLinearEquiv) (β.map e.toLinearEquiv) ↔
      FiniteField.IsTraceDualBasis p α β := by
  simp only [FiniteField.isTraceDualBasis_def, Module.Basis.map_apply, AlgEquiv.coe_toLinearEquiv,
    ← map_mul, Algebra.trace_eq_of_algEquiv e]

/-- `PaperLib.QuantumCoding.IsQECC` is invariant under transporting `(α, β)` along a
`ZMod p`-algebra equivalence `F ≃ₐ[ZMod p] F'`. -/
theorem isQECC_map_algEquiv_iff [Fintype F] [Fintype F'] [Fintype I] [DecidableEq I]
    [DecidableEq F] [DecidableEq F'] (e : F ≃ₐ[ZMod p] F') (α β : Module.Basis I (ZMod p) F)
    {n : ℕ} (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) :
    IsQECC (α.map e.toLinearEquiv) (β.map e.toLinearEquiv) Q k d ↔ IsQECC α β Q k d := by
  have hcard : Fintype.card F' = Fintype.card F := Fintype.card_congr e.toEquiv.symm
  simp only [isQECC_def, hcard]
  constructor <;> rintro ⟨hdim, hkl⟩ <;> refine ⟨hdim, fun a b hw ↦ ?_⟩
  · have h := hkl (fun j ↦ e (a j)) (fun j ↦ e (b j))
      (by rwa [symplecticWeight_map_algEquiv])
    rwa [quditPauli_map_algEquiv] at h
  · have h := hkl (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j))
      (by rwa [symplecticWeight_map_algEquiv_symm])
    rwa [← quditPauli_map_algEquiv_symm] at h

/-- `PaperLib.QuantumCoding.IsPureQECC` is invariant under transporting `(α, β)` along a
`ZMod p`-algebra equivalence `F ≃ₐ[ZMod p] F'`. -/
theorem isPureQECC_map_algEquiv_iff [Fintype F] [Fintype F'] [Fintype I] [DecidableEq I]
    [DecidableEq F] [DecidableEq F'] (e : F ≃ₐ[ZMod p] F') (α β : Module.Basis I (ZMod p) F)
    {n : ℕ} (Q : Submodule ℂ (EuclideanSpace ℂ (Fin n → I → ZMod p))) (k d : ℕ) :
    IsPureQECC (α.map e.toLinearEquiv) (β.map e.toLinearEquiv) Q k d ↔
      IsPureQECC α β Q k d := by
  simp only [isPureQECC_def, isQECC_map_algEquiv_iff]
  constructor <;> rintro ⟨hQ, hpure⟩ <;> refine ⟨hQ, fun a b hpos hw ↦ ?_⟩
  · have h := hpure (fun j ↦ e (a j)) (fun j ↦ e (b j))
      (by rwa [symplecticWeight_map_algEquiv]) (by rwa [symplecticWeight_map_algEquiv])
    rwa [quditPauli_map_algEquiv] at h
  · have h := hpure (fun j ↦ e.symm (a j)) (fun j ↦ e.symm (b j))
      (by rwa [symplecticWeight_map_algEquiv_symm])
      (by rwa [symplecticWeight_map_algEquiv_symm])
    rwa [← quditPauli_map_algEquiv_symm] at h

end BasisTransport

end PaperLib.QuantumCoding
