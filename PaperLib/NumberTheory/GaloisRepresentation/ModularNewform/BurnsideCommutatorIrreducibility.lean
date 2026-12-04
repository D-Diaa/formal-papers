module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Burnside `GL₂` Commutator-Trace Criterion and Topological Quadratic Reducibility Splitting

For any group `G`, field `K`, and representation `ρ : G →* GL (Fin 2) K`, this module establishes
the intrinsic `2 × 2` Burnside commutator-trace characterization of absolute irreducibility
(`Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ`) together with topological quadratic
character triangularization over `[TopologicalSpace K] [IsTopologicalRing K]`:

1. **Upper-triangular conjugation on invariant lines**: any `1`-dimensional `G`-invariant subspace
   of `F²` conjugates `ρ` into upper-triangular matrices in `GL₂(F)`, extracting multiplicative
   diagonal characters `ψ₁, ψ₂ : G →* Fˣ` with `tr ρ(g) = ψ₁(g) + ψ₂(g)`,
   `det ρ(g) = ψ₁(g) ψ₂(g)`, and `ρ.ker ≤ ψ₁.ker ⊓ ψ₂.ker`.
2. **Intrinsic `GL₂` Burnside theorem and commutator-trace criterion**: `ρ` is absolutely
   irreducible on `⊤` if and only if there exist `x, g, h ∈ G` with
   `tr ρ(x g h g⁻¹ h⁻¹) ≠ tr ρ(x)`. Moreover, if `¬ IsAbsIrreducibleOnSubgroup ⊤ ρ`, then `ρ`
   already admits a `1`-dimensional `G`-invariant subspace over a field extension `L / K` with
   `FiniteDimensional K L` (explicitly `K` or `AdjoinRoot` of an irreducible quadratic
   characteristic polynomial).
3. **Topological `ModuleTopology` splitting**: when `K` is a topological
   field and `ρ : G →* GL (Fin 2) K` is entrywise continuous and fails
   `IsAbsIrreducibleOnSubgroup ⊤ ρ`, there exist a finite field extension `L / K` equipped with
   `moduleTopology K L` and two continuous characters `ψ₁, ψ₂ : G →* Lˣ` trivial on `ρ.ker` and
   matching all traces and determinants of `ρ` in `L`.

## Main results

* `BurnsideCommutatorIrreducibility.exists_characters_of_invariant_line`: upper-triangularization
  and character extraction from a `1`-dimensional `G`-invariant subspace.
* `BurnsideCommutatorIrreducibility.isAbsIrreducibleOnSubgroup_top_iff_exists_commutator_trace_ne`:
  exact `GL₂` Burnside commutator-trace equivalence for `IsAbsIrreducibleOnSubgroup ⊤ ρ`.
* `BurnsideCommutatorIrreducibility.exists_finiteDimensional_continuous_characters_of_not_absIrr`:
  continuous character splitting over a finite extension `(L, moduleTopology K L)`.
* `BurnsideCommutatorIrreducibility.isAbsIrreducible_of_no_continuous_character_split`:
  contrapositive topological character-splitting criterion for `IsAbsIrreducibleOnSubgroup ⊤ ρ`.

## References

* W. Burnside, *On the condition of reducibility of any group of linear substitutions*, Proc.
  London Math. Soc. (2) **3** (1905), 430–434.
* S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics **211**, Springer (2002),
  Chapter XVII, §3.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Lecture Notes in
  Math. **601**, Springer (1977), Theorem 2.3.
-/

public section

open Matrix Polynomial
open scoped MatrixGroups Polynomial

namespace PaperLib.GaloisRepresentation.ModularNewform.BurnsideCommutatorIrreducibility

universe u

/-! ### 1. Explicit `2 × 2` Change-of-Basis Matrices and Upper-Triangular Characters -/

private theorem matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem one_eq_of_fin2 (R : Type*) [Semiring R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![1, 0], ![0, 1]] :=
  matrix_fin2_ext
    (Matrix.one_apply_eq 0)
    (Matrix.one_apply_ne Fin.zero_ne_one)
    (Matrix.one_apply_ne Fin.zero_ne_one.symm)
    (Matrix.one_apply_eq 1)

private theorem mul_mat_fin2 {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B = Matrix.of
      ![![A 0 0 * B 0 0 + A 0 1 * B 1 0, A 0 0 * B 0 1 + A 0 1 * B 1 1],
        ![A 1 0 * B 0 0 + A 1 1 * B 1 0, A 1 0 * B 0 1 + A 1 1 * B 1 1]] := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    rfl

private theorem smul_of_fin2 {R : Type*} [Semiring R] (r a b c d : R) :
    r • Matrix.of ![![a, b], ![c, d]] =
      Matrix.of ![![r * a, r * b], ![r * c, r * d]] :=
  matrix_fin2_ext rfl rfl rfl rfl

private theorem det_ne_zero_of_gl2 {F : Type*} [Field F] (M : GL (Fin 2) F) :
    (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
  intro hz
  have h1 : (M : Matrix (Fin 2) (Fin 2) F).det *
      (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

private theorem exists_gl2_mulVec_e0 {F : Type*} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) :
    ∃ P : GL (Fin 2) F,
      (P : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = v ∧
      ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ v = ![1, 0] := by
  have hP : ∃ P : GL (Fin 2) F, (P : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = v := by
    by_cases hv0 : v 0 ≠ 0
    · refine ⟨{ val := Matrix.of ![![v 0, 0], ![v 1, 1]]
                inv := Matrix.of ![![(v 0)⁻¹, 0], ![-(v 1 * (v 0)⁻¹), 1]]
                val_inv := by
                  rw [mul_mat_fin2, one_eq_of_fin2]
                  refine matrix_fin2_ext ?_ ?_ ?_ ?_
                  · dsimp
                    rw [mul_inv_cancel₀ hv0, zero_mul, add_zero]
                  · dsimp
                    ring
                  · dsimp
                    ring
                  · dsimp
                    ring
                inv_val := by
                  rw [mul_mat_fin2, one_eq_of_fin2]
                  refine matrix_fin2_ext ?_ ?_ ?_ ?_
                  · dsimp
                    rw [inv_mul_cancel₀ hv0, zero_mul, add_zero]
                  · dsimp
                    ring
                  · dsimp
                    rw [neg_mul, mul_assoc, inv_mul_cancel₀ hv0, mul_one, one_mul, neg_add_cancel]
                  · dsimp
                    ring }, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp
    · have hv0_eq : v 0 = 0 := not_ne_iff.mp hv0
      have hv1 : v 1 ≠ 0 := fun hv1_eq ↦
        hv (funext (Fin.forall_fin_two.mpr ⟨hv0_eq, hv1_eq⟩))
      refine ⟨{ val := Matrix.of ![![0, 1], ![v 1, 0]]
                inv := Matrix.of ![![0, (v 1)⁻¹], ![1, 0]]
                val_inv := by
                  rw [mul_mat_fin2, one_eq_of_fin2]
                  refine matrix_fin2_ext ?_ ?_ ?_ ?_
                  · dsimp
                    ring
                  · dsimp
                    ring
                  · dsimp
                    ring
                  · dsimp
                    rw [mul_inv_cancel₀ hv1, zero_mul, add_zero]
                inv_val := by
                  rw [mul_mat_fin2, one_eq_of_fin2]
                  refine matrix_fin2_ext ?_ ?_ ?_ ?_
                  · dsimp
                    rw [inv_mul_cancel₀ hv1, zero_mul, zero_add]
                  · dsimp
                    ring
                  · dsimp
                    ring
                  · dsimp
                    ring }, ?_⟩
      ext i
      fin_cases i
      · simp [hv0_eq]
      · simp
  obtain ⟨P, hPe0⟩ := hP
  refine ⟨P, hPe0, ?_⟩
  rw [← hPe0, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Given a `1`-dimensional `G`-invariant subspace `W ≤ (Fin 2 → F)` of `ρ : G →* GL (Fin 2) F`,
`ρ` conjugates by an explicit `P : GL (Fin 2) F` to an upper-triangular representation `B` whose
diagonal entries form multiplicative characters `ψ₁, ψ₂ : G →* Fˣ` matching traces, determinants,
and kernels. -/
theorem exists_characters_of_invariant_line {G F : Type*} [Group G] [Field F]
    (ρ : G →* GL (Fin 2) F) (W : Submodule F (Fin 2 → F)) (hW : Module.finrank F W = 1)
    (hinvar : ∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ v ∈ W) :
    ∃ (P : GL (Fin 2) F) (ψ₁ ψ₂ : G →* Fˣ),
      (∀ g : G,
        (Matrix.GeneralLinearGroup.conjRep P⁻¹ ρ g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
        (Matrix.GeneralLinearGroup.conjRep P⁻¹ ρ g : Matrix (Fin 2) (Fin 2) F) 0 0 =
          (ψ₁ g : F) ∧
        (Matrix.GeneralLinearGroup.conjRep P⁻¹ ρ g : Matrix (Fin 2) (Fin 2) F) 1 1 =
          (ψ₂ g : F)) ∧
      ρ.ker ≤ ψ₁.ker ∧ ρ.ker ≤ ψ₂.ker ∧
      ∀ g : G,
        (ρ g : Matrix (Fin 2) (Fin 2) F).trace = (ψ₁ g : F) + (ψ₂ g : F) ∧
        (ρ g : Matrix (Fin 2) (Fin 2) F).det = (ψ₁ g : F) * (ψ₂ g : F) := by
  obtain ⟨v0, hv0_ne, hv0_span⟩ := _root_.finrank_eq_one_iff'.mp hW
  let v₁ : Fin 2 → F := v0.1
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ hv0_ne (Subtype.ext h)
  obtain ⟨P, hPe0, hPinv⟩ := exists_gl2_mulVec_e0 hv₁_ne
  let B : G →* GL (Fin 2) F := Matrix.GeneralLinearGroup.conjRep P⁻¹ ρ
  have hB10 : ∀ g : G, (B g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    intro g
    have hmem : (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ v₁ ∈ W := hinvar g v₁ v0.2
    obtain ⟨c, hc⟩ := hv0_span ⟨(ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ v₁, hmem⟩
    have hc_val : (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ v₁ = c • v₁ :=
      (congrArg Subtype.val hc).symm
    have hBe0 : (B g : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0] = c • ![1, 0] := by
      have hexp : (B g : Matrix (Fin 2) (Fin 2) F) =
          ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (ρ g : Matrix (Fin 2) (Fin 2) F) * (P : Matrix (Fin 2) (Fin 2) F) := by
        dsimp only [B]
        rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul]
      rw [hexp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPe0,
        hc_val, Matrix.mulVec_smul, hPinv]
    have h1 := congr_fun hBe0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hmul00 : ∀ g h : G,
      (B (g * h) : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (B g : Matrix (Fin 2) (Fin 2) F) 0 0 * (B h : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    intro g h
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB10 h, mul_zero, add_zero]
  have hmul11 : ∀ g h : G,
      (B (g * h) : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (B g : Matrix (Fin 2) (Fin 2) F) 1 1 * (B h : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    intro g h
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hB10 g, zero_mul, zero_add]
  let ψ₁ : G →* Fˣ :=
    { toFun := fun g ↦
        { val := (B g : Matrix (Fin 2) (Fin 2) F) 0 0
          inv := (B g⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0
          val_inv := by
            rw [← hmul00, mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_eq]
          inv_val := by
            rw [← hmul00, inv_mul_cancel, map_one, Units.val_one, Matrix.one_apply_eq] }
      map_one' := Units.ext (by
        change (B 1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
        rw [map_one, Units.val_one, Matrix.one_apply_eq])
      map_mul' := fun g h ↦ Units.ext (hmul00 g h) }
  let ψ₂ : G →* Fˣ :=
    { toFun := fun g ↦
        { val := (B g : Matrix (Fin 2) (Fin 2) F) 1 1
          inv := (B g⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1
          val_inv := by
            rw [← hmul11, mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_eq]
          inv_val := by
            rw [← hmul11, inv_mul_cancel, map_one, Units.val_one, Matrix.one_apply_eq] }
      map_one' := Units.ext (by
        change (B 1 : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
        rw [map_one, Units.val_one, Matrix.one_apply_eq])
      map_mul' := fun g h ↦ Units.ext (hmul11 g h) }
  refine ⟨P, ψ₁, ψ₂, fun g ↦ ⟨hB10 g, rfl, rfl⟩, ?_, ?_, fun g ↦ ?_⟩
  · intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    apply Units.ext
    change (B g : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
    have hBg : B g = 1 := by simp [B, Matrix.GeneralLinearGroup.conjRep_apply, hg]
    rw [hBg, Units.val_one, Matrix.one_apply_eq]
  · intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    apply Units.ext
    change (B g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1
    have hBg : B g = 1 := by simp [B, Matrix.GeneralLinearGroup.conjRep_apply, hg]
    rw [hBg, Units.val_one, Matrix.one_apply_eq]
  · have htr : (ρ g : Matrix (Fin 2) (Fin 2) F).trace = (B g : Matrix (Fin 2) (Fin 2) F).trace :=
      (Matrix.GeneralLinearGroup.trace_conjRep_apply P⁻¹ ρ g).symm
    have hdet : (ρ g : Matrix (Fin 2) (Fin 2) F).det = (B g : Matrix (Fin 2) (Fin 2) F).det :=
      (Matrix.GeneralLinearGroup.det_conjRep_apply P⁻¹ ρ g).symm
    refine ⟨?_, ?_⟩
    · rw [htr, Matrix.trace_fin_two]
      rfl
    · rw [hdet, Matrix.det_fin_two, hB10 g, mul_zero, sub_zero]
      rfl

/-! ### 2. `2 × 2` Burnside Span Theorem Over Quadratic Extensions -/

private theorem exists_nonzero_mulVec_eq_zero_of_det_eq_zero {L : Type*} [Field L]
    (M : Matrix (Fin 2) (Fin 2) L) (hdet : M.det = 0) :
    ∃ v : Fin 2 → L, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet
  by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], ?_, ?_⟩
    · intro hv
      rcases h0 with h00 | h01
      · exact h00 (congr_fun hv 1)
      · exact h01 (neg_eq_zero.mp (congr_fun hv 0))
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination hdet2
  · push Not at h0
    by_cases h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
    · refine ⟨![-M 1 1, M 1 0], ?_, ?_⟩
      · intro hv
        rcases h1 with h10 | h11
        · exact h10 (congr_fun hv 1)
        · exact h11 (neg_eq_zero.mp (congr_fun hv 0))
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
    · push Not at h1
      refine ⟨![1, 0], fun hv ↦ one_ne_zero (congr_fun hv 0), ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1.1, h1.2]

private theorem mul_mem_span_range_rep {G L : Type*} [Group G] [Field L]
    (σ : G →* GL (Fin 2) L) {X Y : Matrix (Fin 2) (Fin 2) L}
    (hX : X ∈ Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L)))
    (hY : Y ∈ Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L))) :
    X * Y ∈ Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L)) := by
  let S := Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L))
  refine Submodule.span_induction (p := fun A _ ↦ A * Y ∈ S) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨g, rfl⟩
    refine Submodule.span_induction (p := fun B _ ↦
        (σ g : Matrix (Fin 2) (Fin 2) L) * B ∈ S) ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨h, rfl⟩
      have hgh : (σ g : Matrix (Fin 2) (Fin 2) L) * (σ h : Matrix (Fin 2) (Fin 2) L) =
          (σ (g * h) : Matrix (Fin 2) (Fin 2) L) := by
        rw [map_mul, Units.val_mul]
      rw [hgh]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    · simp [S.zero_mem]
    · intro B₁ B₂ _ _ hB₁ hB₂
      rw [Matrix.mul_add]
      exact S.add_mem hB₁ hB₂
    · intro c B _ hB
      rw [Matrix.mul_smul]
      exact S.smul_mem c hB
  · simp [S.zero_mem]
  · intro A₁ A₂ _ _ hA₁ hA₂
    rw [Matrix.add_mul]
    exact S.add_mem hA₁ hA₂
  · intro c A _ hA
    rw [Matrix.smul_mul]
    exact S.smul_mem c hA

private theorem conj_mem_span_range_conjRep {G L : Type*} [Group G] [Field L]
    (P : GL (Fin 2) L) (σ : G →* GL (Fin 2) L) {X : Matrix (Fin 2) (Fin 2) L}
    (hX : X ∈ Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L))) :
    ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * X * (P : Matrix (Fin 2) (Fin 2) L) ∈
      Submodule.span L (Set.range fun g : G ↦
        (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L)) := by
  let S' := Submodule.span L (Set.range fun g : G ↦
    (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L))
  refine Submodule.span_induction
    (p := fun Y _ ↦ ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * Y *
      (P : Matrix (Fin 2) (Fin 2) L) ∈ S') ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨g, rfl⟩
    have hEq : (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) =
        ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *
          (σ g : Matrix (Fin 2) (Fin 2) L) * (P : Matrix (Fin 2) (Fin 2) L) := by
      rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul]
    exact Submodule.subset_span ⟨g, hEq⟩
  · simp [S'.zero_mem]
  · intro A B _ _ hA hB
    have hadd : ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (A + B) *
        (P : Matrix (Fin 2) (Fin 2) L) =
        ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * A *
          (P : Matrix (Fin 2) (Fin 2) L) +
        ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * B *
          (P : Matrix (Fin 2) (Fin 2) L) := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd]
    exact S'.add_mem hA hB
  · intro c A _ hA
    have hsmul : ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * (c • A) *
        (P : Matrix (Fin 2) (Fin 2) L) =
        c • (((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * A *
          (P : Matrix (Fin 2) (Fin 2) L)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul]
    exact S'.smul_mem c hA

private theorem exists_invariant_line_of_conjRep {G L : Type*} [Group G] [Field L]
    (P : GL (Fin 2) L) (σ : G →* GL (Fin 2) L)
    (W' : Submodule L (Fin 2 → L)) (hW' : Module.finrank L W' = 1)
    (hinvar' : ∀ g : G, ∀ v ∈ W',
      (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈ W') :
    ∃ W : Submodule L (Fin 2 → L),
      Module.finrank L W = 1 ∧
      ∀ g : G, ∀ v ∈ W, (σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈ W := by
  let e : (Fin 2 → L) ≃ₗ[L] (Fin 2 → L) :=
    LinearEquiv.ofLinearMap
      (Matrix.mulVecLin (P : Matrix (Fin 2) (Fin 2) L))
      (Matrix.mulVecLin ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L))
      (LinearMap.ext fun x ↦ by
        change (P : Matrix (Fin 2) (Fin 2) L) *ᵥ
          (((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        change ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *ᵥ
          ((P : Matrix (Fin 2) (Fin 2) L) *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
  let W : Submodule L (Fin 2 → L) := W'.map e.toLinearMap
  have hfin : Module.finrank L W = 1 :=
    (LinearEquiv.finrank_map_eq e W').trans hW'
  refine ⟨W, hfin, fun g v hv ↦ ?_⟩
  rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
  have hu' : (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ u ∈ W' :=
    hinvar' g u hu
  refine Submodule.mem_map.mpr ⟨_, hu', ?_⟩
  change (P : Matrix (Fin 2) (Fin 2) L) *ᵥ
      ((Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ u) =
    (σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ ((P : Matrix (Fin 2) (Fin 2) L) *ᵥ u)
  have hconj : (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) =
      ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *
        (σ g : Matrix (Fin 2) (Fin 2) L) * (P : Matrix (Fin 2) (Fin 2) L) := by
    rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul]
  rw [hconj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul, Matrix.mulVec_mulVec]

private theorem span_range_eq_top_of_conjRep {G L : Type*} [Group G] [Field L]
    (P : GL (Fin 2) L) (σ : G →* GL (Fin 2) L)
    (htop : Submodule.span L (Set.range fun g : G ↦
      (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L)) = ⊤) :
    Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  let S := Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L))
  let M' : Matrix (Fin 2) (Fin 2) L :=
    ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) * M * (P : Matrix (Fin 2) (Fin 2) L)
  have hM' : M' ∈ Submodule.span L (Set.range fun g : G ↦
      (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L)) := by
    rw [htop]
    exact Submodule.mem_top
  have hconj_mem :
      (P : Matrix (Fin 2) (Fin 2) L) * M' *
        ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) ∈ S := by
    refine Submodule.span_induction
      (p := fun X _ ↦ (P : Matrix (Fin 2) (Fin 2) L) * X *
        ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) ∈ S) ?_ ?_ ?_ ?_ hM'
    · rintro _ ⟨g, rfl⟩
      have heq : (P : Matrix (Fin 2) (Fin 2) L) *
          (Matrix.GeneralLinearGroup.conjRep P⁻¹ σ g : Matrix (Fin 2) (Fin 2) L) *
          ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
          (σ g : Matrix (Fin 2) (Fin 2) L) := by
        rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
          Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [heq]
      exact Submodule.subset_span ⟨g, rfl⟩
    · simp [S.zero_mem]
    · intro A B _ _ hA hB
      have hadd : (P : Matrix (Fin 2) (Fin 2) L) * (A + B) *
          ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
          (P : Matrix (Fin 2) (Fin 2) L) * A *
            ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) +
          (P : Matrix (Fin 2) (Fin 2) L) * B *
            ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) := by
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [hadd]
      exact S.add_mem hA hB
    · intro c A _ hA
      have hsmul : (P : Matrix (Fin 2) (Fin 2) L) * (c • A) *
          ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
          c • ((P : Matrix (Fin 2) (Fin 2) L) * A *
            ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul]
      exact S.smul_mem c hA
  have hMM' : (P : Matrix (Fin 2) (Fin 2) L) * M' *
      ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) = M := by
    dsimp only [M']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rwa [hMM'] at hconj_mem

private theorem not_e0_invar_exists_10_ne_zero {G L : Type*} [Group G] [Field L]
    (τ : G →* GL (Fin 2) L)
    (hnot : ¬ ∀ g : G, ∀ v ∈ Submodule.span L ({![1, 0]} : Set (Fin 2 → L)),
      (τ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈
        Submodule.span L ({![1, 0]} : Set (Fin 2 → L))) :
    ∃ g : G, (τ g : Matrix (Fin 2) (Fin 2) L) 1 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hnot fun g v hv ↦ ?_
  rw [Submodule.mem_span_singleton] at hv ⊢
  rcases hv with ⟨c, rfl⟩
  refine ⟨c * (τ g : Matrix (Fin 2) (Fin 2) L) 0 0, ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hall g]

private theorem not_e1_invar_exists_01_ne_zero {G L : Type*} [Group G] [Field L]
    (τ : G →* GL (Fin 2) L)
    (hnot : ¬ ∀ g : G, ∀ v ∈ Submodule.span L ({![0, 1]} : Set (Fin 2 → L)),
      (τ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈
        Submodule.span L ({![0, 1]} : Set (Fin 2 → L))) :
    ∃ g : G, (τ g : Matrix (Fin 2) (Fin 2) L) 0 1 ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hnot fun g v hv ↦ ?_
  rw [Submodule.mem_span_singleton] at hv ⊢
  rcases hv with ⟨c, rfl⟩
  refine ⟨c * (τ g : Matrix (Fin 2) (Fin 2) L) 1 1, ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hall g]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem exists_invariant_line_or_span_eq_top {G L : Type*} [Group G] [Field L]
    (σ : G →* GL (Fin 2) L) {g₀ : G}
    (hnonscalar : ¬ Matrix.GeneralLinearGroup.IsScalarGL2 (σ g₀))
    {r : L} {v₁ : Fin 2 → L} (hv₁ : v₁ ≠ 0)
    (heig : (σ g₀ : Matrix (Fin 2) (Fin 2) L) *ᵥ v₁ = r • v₁) :
    (∃ W : Submodule L (Fin 2 → L),
      Module.finrank L W = 1 ∧
      ∀ g : G, ∀ v ∈ W, (σ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈ W) ∨
    Submodule.span L (Set.range fun g : G ↦ (σ g : Matrix (Fin 2) (Fin 2) L)) = ⊤ := by
  obtain ⟨P₁, hP₁_e0, hP₁_inv⟩ := exists_gl2_mulVec_e0 hv₁
  let τ₁ : G →* GL (Fin 2) L := Matrix.GeneralLinearGroup.conjRep P₁⁻¹ σ
  have he0_ne : (![1, 0] : Fin 2 → L) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have he1_ne : (![0, 1] : Fin 2 → L) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
  by_cases hinvar0 : ∀ g : G, ∀ v ∈ Submodule.span L ({![1, 0]} : Set (Fin 2 → L)),
      (τ₁ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈ Submodule.span L ({![1, 0]} : Set (Fin 2 → L))
  · exact Or.inl (exists_invariant_line_of_conjRep P₁ σ _ (finrank_span_singleton he0_ne) hinvar0)
  · obtain ⟨g₁, hg₁⟩ := not_e0_invar_exists_10_ne_zero τ₁ hinvar0
    let S₁ := Submodule.span L (Set.range fun g : G ↦ (τ₁ g : Matrix (Fin 2) (Fin 2) L))
    have h1_mem_S₁ : (1 : Matrix (Fin 2) (Fin 2) L) ∈ S₁ := by
      have h1 : (τ₁ 1 : Matrix (Fin 2) (Fin 2) L) = 1 := by rw [map_one, Units.val_one]
      rw [← h1]
      exact Submodule.subset_span ⟨1, rfl⟩
    let B₀ : Matrix (Fin 2) (Fin 2) L := (τ₁ g₀ : Matrix (Fin 2) (Fin 2) L)
    have hB₀_e0 : B₀ *ᵥ ![1, 0] = r • ![1, 0] := by
      have hexp : B₀ = ((P₁⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *
          (σ g₀ : Matrix (Fin 2) (Fin 2) L) * (P₁ : Matrix (Fin 2) (Fin 2) L) := by
        dsimp only [B₀, τ₁]
        rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul]
      rw [hexp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP₁_e0,
        heig, Matrix.mulVec_smul, hP₁_inv]
    have hB₀_00 : B₀ 0 0 = r := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hB₀_e0 0
    have hB₀_10 : B₀ 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hB₀_e0 1
    let M₀ : Matrix (Fin 2) (Fin 2) L := B₀ - r • (1 : Matrix (Fin 2) (Fin 2) L)
    have hM₀_mem : M₀ ∈ S₁ :=
      S₁.sub_mem (Submodule.subset_span ⟨g₀, rfl⟩) (S₁.smul_mem r h1_mem_S₁)
    have hM₀_00 : M₀ 0 0 = 0 := by simp [M₀, hB₀_00]
    have hM₀_10 : M₀ 1 0 = 0 := by simp [M₀, hB₀_10]
    have hM₀_nontriv : M₀ 0 1 ≠ 0 ∨ M₀ 1 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hB₀_eq : B₀ = r • (1 : Matrix (Fin 2) (Fin 2) L) :=
        sub_eq_zero.mp (matrix_fin2_ext hM₀_00 hboth.1 hM₀_10 hboth.2)
      have hr0 : r ≠ 0 := by
        intro hr_zero
        have hdet0 : B₀.det = 0 := by simp [hB₀_eq, hr_zero]
        exact det_ne_zero_of_gl2 (τ₁ g₀) hdet0
      have hσ_eq : (σ g₀ : Matrix (Fin 2) (Fin 2) L) =
          Matrix.scalar (Fin 2) (Units.mk0 r hr0 : L) := by
        have hconj : (P₁ : Matrix (Fin 2) (Fin 2) L) * B₀ *
            ((P₁⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
            (σ g₀ : Matrix (Fin 2) (Fin 2) L) := by
          dsimp only [B₀, τ₁]
          rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
            Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        rw [← hconj, hB₀_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
        refine matrix_fin2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp
      exact hnonscalar ⟨Units.mk0 r hr0, hσ_eq⟩
    have hex_β : ∃ β : L, Matrix.of ![![0, β], ![0, 1]] ∈ S₁ := by
      by_cases hδ : M₀ 1 1 ≠ 0
      · refine ⟨(M₀ 1 1)⁻¹ * M₀ 0 1, ?_⟩
        have hEq : (M₀ 1 1)⁻¹ • M₀ = Matrix.of ![![0, (M₀ 1 1)⁻¹ * M₀ 0 1], ![0, 1]] := by
          refine matrix_fin2_ext ?_ ?_ ?_ ?_
          · simp [hM₀_00]
          · simp
          · simp [hM₀_10]
          · simp [inv_mul_cancel₀ hδ]
        rw [← hEq]
        exact S₁.smul_mem _ hM₀_mem
      · have hδ0 : M₀ 1 1 = 0 := not_ne_iff.mp hδ
        have hb : M₀ 0 1 ≠ 0 := hM₀_nontriv.resolve_right (not_not.mpr hδ0)
        have hE01_mem : Matrix.of ![![0, (1 : L)], ![0, 0]] ∈ S₁ := by
          have hEq : (M₀ 0 1)⁻¹ • M₀ = Matrix.of ![![0, (1 : L)], ![0, 0]] := by
            refine matrix_fin2_ext ?_ ?_ ?_ ?_
            · simp [hM₀_00]
            · simp [inv_mul_cancel₀ hb]
            · simp [hM₀_10]
            · simp [hδ0]
          rw [← hEq]
          exact S₁.smul_mem _ hM₀_mem
        let C : Matrix (Fin 2) (Fin 2) L := (τ₁ g₁ : Matrix (Fin 2) (Fin 2) L)
        have hEC_mem : Matrix.of ![![0, (1 : L)], ![0, 0]] * C ∈ S₁ :=
          mul_mem_span_range_rep τ₁ hE01_mem (Submodule.subset_span ⟨g₁, rfl⟩)
        let q : L := (C 1 0)⁻¹ * C 1 1
        have hQ_mem : Matrix.of ![![1, q], ![0, 0]] ∈ S₁ := by
          have hEq : (C 1 0)⁻¹ • (Matrix.of ![![0, (1 : L)], ![0, 0]] * C) =
              Matrix.of ![![1, q], ![0, 0]] := by
            rw [mul_mat_fin2, smul_of_fin2]
            refine matrix_fin2_ext ?_ ?_ ?_ ?_
            · dsimp
              rw [zero_mul, one_mul, zero_add, inv_mul_cancel₀ hg₁]
            · dsimp [q]
              ring
            · dsimp
              ring
            · dsimp
              ring
          rw [← hEq]
          exact S₁.smul_mem _ hEC_mem
        refine ⟨-q, ?_⟩
        have hSub : (1 : Matrix (Fin 2) (Fin 2) L) - Matrix.of ![![1, q], ![0, 0]] =
            Matrix.of ![![0, -q], ![0, 1]] := by
          rw [one_eq_of_fin2]
          refine matrix_fin2_ext ?_ ?_ ?_ ?_
          · simp
          · simp
          · simp
          · simp
        rw [← hSub]
        exact S₁.sub_mem h1_mem_S₁ hQ_mem
    obtain ⟨β, hN₀_mem⟩ := hex_β
    let P₂ : GL (Fin 2) L :=
      { val := Matrix.of ![![1, β], ![0, 1]]
        inv := Matrix.of ![![1, -β], ![0, 1]]
        val_inv := by
          rw [mul_mat_fin2, one_eq_of_fin2]
          refine matrix_fin2_ext ?_ ?_ ?_ ?_
          · dsimp
            ring
          · dsimp
            ring
          · dsimp
            ring
          · dsimp
            ring
        inv_val := by
          rw [mul_mat_fin2, one_eq_of_fin2]
          refine matrix_fin2_ext ?_ ?_ ?_ ?_
          · dsimp
            ring
          · dsimp
            ring
          · dsimp
            ring
          · dsimp
            ring }
    let τ₂ : G →* GL (Fin 2) L := Matrix.GeneralLinearGroup.conjRep P₂⁻¹ τ₁
    let S₂ := Submodule.span L (Set.range fun g : G ↦ (τ₂ g : Matrix (Fin 2) (Fin 2) L))
    have hE11_mem : Matrix.of ![![(0 : L), 0], ![0, 1]] ∈ S₂ := by
      have hconj := conj_mem_span_range_conjRep P₂ τ₁ hN₀_mem
      have hP₂_inv : ((P₂⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) =
          Matrix.of ![![1, -β], ![0, 1]] := rfl
      have hP₂_val : (P₂ : Matrix (Fin 2) (Fin 2) L) =
          Matrix.of ![![1, β], ![0, 1]] := rfl
      have hEq : ((P₂⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L) *
          Matrix.of ![![0, β], ![0, 1]] * (P₂ : Matrix (Fin 2) (Fin 2) L) =
          Matrix.of ![![(0 : L), 0], ![0, 1]] := by
        rw [hP₂_inv, hP₂_val, mul_mat_fin2, mul_mat_fin2]
        refine matrix_fin2_ext ?_ ?_ ?_ ?_
        · dsimp
          ring
        · dsimp
          ring
        · dsimp
          ring
        · dsimp
          ring
      rwa [hEq] at hconj
    have h1_mem_S₂ : (1 : Matrix (Fin 2) (Fin 2) L) ∈ S₂ := by
      have h1 : (τ₂ 1 : Matrix (Fin 2) (Fin 2) L) = 1 := by rw [map_one, Units.val_one]
      rw [← h1]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hE00_mem : Matrix.of ![![(1 : L), 0], ![0, 0]] ∈ S₂ := by
      have hEq : (1 : Matrix (Fin 2) (Fin 2) L) - Matrix.of ![![(0 : L), 0], ![0, 1]] =
          Matrix.of ![![(1 : L), 0], ![0, 0]] := by
        rw [one_eq_of_fin2]
        refine matrix_fin2_ext ?_ ?_ ?_ ?_
        · simp
        · simp
        · simp
        · simp
      rw [← hEq]
      exact S₂.sub_mem h1_mem_S₂ hE11_mem
    by_cases hinvar2_0 : ∀ g : G, ∀ v ∈ Submodule.span L ({![1, 0]} : Set (Fin 2 → L)),
        (τ₂ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈
          Submodule.span L ({![1, 0]} : Set (Fin 2 → L))
    · obtain ⟨W₁, hW₁, hinvar₁⟩ :=
        exists_invariant_line_of_conjRep P₂ τ₁ _ (finrank_span_singleton he0_ne) hinvar2_0
      exact Or.inl (exists_invariant_line_of_conjRep P₁ σ W₁ hW₁ hinvar₁)
    · by_cases hinvar2_1 : ∀ g : G, ∀ v ∈ Submodule.span L ({![0, 1]} : Set (Fin 2 → L)),
          (τ₂ g : Matrix (Fin 2) (Fin 2) L) *ᵥ v ∈
            Submodule.span L ({![0, 1]} : Set (Fin 2 → L))
      · obtain ⟨W₁, hW₁, hinvar₁⟩ :=
          exists_invariant_line_of_conjRep P₂ τ₁ _ (finrank_span_singleton he1_ne) hinvar2_1
        exact Or.inl (exists_invariant_line_of_conjRep P₁ σ W₁ hW₁ hinvar₁)
      · obtain ⟨g₂, hg₂⟩ := not_e0_invar_exists_10_ne_zero τ₂ hinvar2_0
        obtain ⟨g₃, hg₃⟩ := not_e1_invar_exists_01_ne_zero τ₂ hinvar2_1
        have hE10_mem : Matrix.of ![![(0 : L), 0], ![1, 0]] ∈ S₂ := by
          let X : Matrix (Fin 2) (Fin 2) L := (τ₂ g₂ : Matrix (Fin 2) (Fin 2) L)
          have hprod : Matrix.of ![![(0 : L), 0], ![0, 1]] * X *
              Matrix.of ![![(1 : L), 0], ![0, 0]] ∈ S₂ :=
            mul_mem_span_range_rep τ₂
              (mul_mem_span_range_rep τ₂ hE11_mem (Submodule.subset_span ⟨g₂, rfl⟩)) hE00_mem
          have hEq : (X 1 0)⁻¹ • (Matrix.of ![![(0 : L), 0], ![0, 1]] * X *
              Matrix.of ![![(1 : L), 0], ![0, 0]]) =
              Matrix.of ![![(0 : L), 0], ![1, 0]] := by
            rw [mul_mat_fin2, mul_mat_fin2, smul_of_fin2]
            refine matrix_fin2_ext ?_ ?_ ?_ ?_
            · dsimp
              ring
            · dsimp
              ring
            · dsimp
              rw [zero_mul, one_mul, zero_add, mul_one, mul_zero, add_zero, inv_mul_cancel₀ hg₂]
            · dsimp
              ring
          rw [← hEq]
          exact S₂.smul_mem _ hprod
        have hE01_mem : Matrix.of ![![(0 : L), 1], ![0, 0]] ∈ S₂ := by
          let Y : Matrix (Fin 2) (Fin 2) L := (τ₂ g₃ : Matrix (Fin 2) (Fin 2) L)
          have hprod : Matrix.of ![![(1 : L), 0], ![0, 0]] * Y *
              Matrix.of ![![(0 : L), 0], ![0, 1]] ∈ S₂ :=
            mul_mem_span_range_rep τ₂
              (mul_mem_span_range_rep τ₂ hE00_mem (Submodule.subset_span ⟨g₃, rfl⟩)) hE11_mem
          have hEq : (Y 0 1)⁻¹ • (Matrix.of ![![(1 : L), 0], ![0, 0]] * Y *
              Matrix.of ![![(0 : L), 0], ![0, 1]]) =
              Matrix.of ![![(0 : L), 1], ![0, 0]] := by
            rw [mul_mat_fin2, mul_mat_fin2, smul_of_fin2]
            refine matrix_fin2_ext ?_ ?_ ?_ ?_
            · dsimp
              ring
            · dsimp
              rw [mul_zero, zero_add, mul_one, one_mul, zero_mul, add_zero, inv_mul_cancel₀ hg₃]
            · dsimp
              ring
            · dsimp
              ring
          rw [← hEq]
          exact S₂.smul_mem _ hprod
        have hS₂_top : S₂ = ⊤ := by
          rw [eq_top_iff]
          intro M _
          have hdecomp : M =
              M 0 0 • Matrix.of ![![(1 : L), 0], ![0, 0]] +
              M 0 1 • Matrix.of ![![(0 : L), 1], ![0, 0]] +
              M 1 0 • Matrix.of ![![(0 : L), 0], ![1, 0]] +
              M 1 1 • Matrix.of ![![(0 : L), 0], ![0, 1]] :=
            matrix_fin2_ext (by simp) (by simp) (by simp) (by simp)
          rw [hdecomp]
          exact S₂.add_mem
            (S₂.add_mem
              (S₂.add_mem (S₂.smul_mem _ hE00_mem) (S₂.smul_mem _ hE01_mem))
              (S₂.smul_mem _ hE10_mem))
            (S₂.smul_mem _ hE11_mem)
        exact Or.inr
          (span_range_eq_top_of_conjRep P₁ σ (span_range_eq_top_of_conjRep P₂ τ₁ hS₂_top))

/-! ### 3. Scalar Retraction, Full-Span Irreducibility, and Quadratic Extension Splitting -/

private theorem span_range_eq_top_of_retraction {G : Type*} [Group G] {K L : Type u}
    [Field K] [Field L] [Algebra K L] (π : L →ₗ[K] K) (hπ1 : π 1 = 1)
    (ρ : G →* GL (Fin 2) K)
    (htop : Submodule.span L (Set.range fun g : G ↦
      ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L))) = ⊤) :
    Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤ := by
  let SK := Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K))
  let πM : Matrix (Fin 2) (Fin 2) L → Matrix (Fin 2) (Fin 2) K :=
    fun X i j ↦ π (X i j)
  have hπ_alg : ∀ a : K, π (algebraMap K L a) = a := fun a ↦ by
    have h1 : algebraMap K L a = a • (1 : L) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, hπ1, smul_eq_mul, mul_one]
  have hind : ∀ X ∈ Submodule.span L (Set.range fun g : G ↦
      ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L))),
      ∀ c : L, πM (c • X) ∈ SK := by
    intro X hX
    refine Submodule.span_induction
      (p := fun Y _ ↦ ∀ c : L, πM (c • Y) ∈ SK) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨g, rfl⟩ c
      have hEq : πM (c • ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L))) =
          π c • (ρ g : Matrix (Fin 2) (Fin 2) K) := by
        ext i j
        change π (c * algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K) i j)) =
          π c * (ρ g : Matrix (Fin 2) (Fin 2) K) i j
        have hsmul : c * algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K) i j) =
            ((ρ g : Matrix (Fin 2) (Fin 2) K) i j) • c := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsmul, map_smul, smul_eq_mul, mul_comm]
      rw [hEq]
      exact SK.smul_mem (π c) (Submodule.subset_span ⟨g, rfl⟩)
    · intro c
      have h0 : πM (c • (0 : Matrix (Fin 2) (Fin 2) L)) = 0 := by
        ext i j
        simp [πM]
      rw [h0]
      exact SK.zero_mem
    · intro A B _ _ hA hB c
      have hadd : πM (c • (A + B)) = πM (c • A) + πM (c • B) := by
        ext i j
        change π (c * (A i j + B i j)) = π (c * A i j) + π (c * B i j)
        rw [mul_add, map_add]
      rw [hadd]
      exact SK.add_mem (hA c) (hB c)
    · intro d A _ hA c
      rw [smul_smul]
      exact hA (c * d)
  rw [eq_top_iff]
  intro M _
  have hML : M.map (algebraMap K L) ∈ Submodule.span L (Set.range fun g : G ↦
      ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L))) := by
    rw [htop]
    exact Submodule.mem_top
  have hmem := hind (M.map (algebraMap K L)) hML 1
  have hEq : πM ((1 : L) • M.map (algebraMap K L)) = M := by
    ext i j
    simp [πM, hπ_alg]
  rwa [hEq] at hmem

private theorem isAbsIrreducibleOnSubgroup_top_of_span_eq_top {G : Type*} [Group G]
    {K : Type u} [Field K] (ρ : G →* GL (Fin 2) K)
    (htop : Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤) :
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ := by
  intro k' _ _ W hW hinvar
  obtain ⟨v0, hv0_ne, _⟩ := _root_.finrank_eq_one_iff'.mp hW
  let v : Fin 2 → k' := v0.1
  have hv_ne : v ≠ 0 := fun h ↦ hv0_ne (Subtype.ext h)
  have hspan_invar : ∀ M ∈ Submodule.span K (Set.range fun g : G ↦
      (ρ g : Matrix (Fin 2) (Fin 2) K)),
      M.map (algebraMap K k') *ᵥ v ∈ W := by
    intro M hM
    refine Submodule.span_induction
      (p := fun X _ ↦ X.map (algebraMap K k') *ᵥ v ∈ W) ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨g, rfl⟩
      exact hinvar g (Subgroup.mem_top g) v v0.2
    · simp [W.zero_mem]
    · intro A B _ _ hA hB
      have hmap_add : (A + B).map (algebraMap K k') =
          A.map (algebraMap K k') + B.map (algebraMap K k') := by
        ext i j
        simp
      rw [hmap_add, Matrix.add_mulVec]
      exact W.add_mem hA hB
    · intro c A _ hA
      have hmap_smul : (c • A).map (algebraMap K k') =
          algebraMap K k' c • A.map (algebraMap K k') := by
        ext i j
        change algebraMap K k' (c * A i j) = algebraMap K k' c * algebraMap K k' (A i j)
        exact map_mul (algebraMap K k') c (A i j)
      rw [hmap_smul, Matrix.smul_mulVec]
      exact W.smul_mem (algebraMap K k' c) hA
  have hAny : ∀ M : Matrix (Fin 2) (Fin 2) K, M.map (algebraMap K k') *ᵥ v ∈ W := fun M ↦
    hspan_invar M (htop ▸ Submodule.mem_top)
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro u _
    by_cases hv0 : v 0 ≠ 0
    · have he0 : (![1, 0] : Fin 2 → k') ∈ W := by
        have hm := W.smul_mem (v 0)⁻¹ (hAny (Matrix.of ![![1, 0], ![0, 0]]))
        have hEq :
            (v 0)⁻¹ • ((Matrix.of ![![(1 : K), 0], ![0, 0]]).map (algebraMap K k') *ᵥ v) =
              ![1, 0] := by
          ext i
          fin_cases i
          · simp [inv_mul_cancel₀ hv0]
          · simp
        rwa [hEq] at hm
      have he1 : (![0, 1] : Fin 2 → k') ∈ W := by
        have hm := W.smul_mem (v 0)⁻¹ (hAny (Matrix.of ![![0, 0], ![1, 0]]))
        have hEq :
            (v 0)⁻¹ • ((Matrix.of ![![(0 : K), 0], ![1, 0]]).map (algebraMap K k') *ᵥ v) =
              ![0, 1] := by
          ext i
          fin_cases i
          · simp
          · simp [inv_mul_cancel₀ hv0]
        rwa [hEq] at hm
      have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
        ext i
        fin_cases i
        · simp
        · simp
      rw [hu]
      exact W.add_mem (W.smul_mem (u 0) he0) (W.smul_mem (u 1) he1)
    · have hv0_eq : v 0 = 0 := not_ne_iff.mp hv0
      have hv1 : v 1 ≠ 0 := fun hv1_eq ↦
        hv_ne (funext (Fin.forall_fin_two.mpr ⟨hv0_eq, hv1_eq⟩))
      have he0 : (![1, 0] : Fin 2 → k') ∈ W := by
        have hm := W.smul_mem (v 1)⁻¹ (hAny (Matrix.of ![![0, 1], ![0, 0]]))
        have hEq :
            (v 1)⁻¹ • ((Matrix.of ![![(0 : K), 1], ![0, 0]]).map (algebraMap K k') *ᵥ v) =
              ![1, 0] := by
          ext i
          fin_cases i
          · simp [inv_mul_cancel₀ hv1]
          · simp
        rwa [hEq] at hm
      have he1 : (![0, 1] : Fin 2 → k') ∈ W := by
        have hm := W.smul_mem (v 1)⁻¹ (hAny (Matrix.of ![![0, 0], ![0, 1]]))
        have hEq :
            (v 1)⁻¹ • ((Matrix.of ![![(0 : K), 0], ![0, 1]]).map (algebraMap K k') *ᵥ v) =
              ![0, 1] := by
          ext i
          fin_cases i
          · simp
          · simp [inv_mul_cancel₀ hv1]
        rwa [hEq] at hm
      have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
        ext i
        fin_cases i
        · simp
        · simp
      rw [hu]
      exact W.add_mem (W.smul_mem (u 0) he0) (W.smul_mem (u 1) he1)
  have hfin_top : Module.finrank k' (⊤ : Submodule k' (Fin 2 → k')) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  rw [hW_top, hfin_top] at hW
  omega

private theorem irreducible_monic_quad_of_no_root {K : Type*} [Field K] (a b : K)
    (hnoroot : ∀ r : K, r ^ 2 - a * r + b ≠ 0) :
    Irreducible (X ^ 2 - C a * X + C b : K[X]) := by
  let p : K[X] := X ^ 2 - C a * X + C b
  have hdeg_lt : (C a * X - C b : K[X]).degree < (X ^ 2 : K[X]).degree := by
    calc
      (C a * X - C b : K[X]).degree ≤ max (C a * X).degree (C b).degree := degree_sub_le _ _
      _ ≤ max 1 0 := max_le (degree_C_mul_X_le a) (degree_C_le.trans (le_max_right 1 0))
      _ < 2 := by norm_num
      _ = (X ^ 2 : K[X]).degree := (degree_X_pow 2).symm
  have heq : p = X ^ 2 - (C a * X - C b) := by
    dsimp only [p]
    ring
  have hp_monic : p.Monic := by
    rw [heq]
    exact (monic_X_pow 2).sub_of_left hdeg_lt
  have hp_deg : p.natDegree = 2 := by
    rw [heq, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hdeg_lt), natDegree_X_pow]
  have hp_not_unit : ¬ IsUnit p := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hp_not_unit, ?_⟩
  intro q s hqs
  have hq0 : q ≠ 0 := by
    intro h
    have hp0 : p = 0 := by
      dsimp only [p]
      rw [hqs, h, zero_mul]
    exact hp_monic.ne_zero hp0
  have hs0 : s ≠ 0 := by
    intro h
    have hp0 : p = 0 := by
      dsimp only [p]
      rw [hqs, h, mul_zero]
    exact hp_monic.ne_zero hp0
  have hsum : q.natDegree + s.natDegree = 2 := by
    rw [← natDegree_mul hq0 hs0, ← hqs]
    exact hp_deg
  by_cases hq_deg0 : q.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hq_deg0
    have hc : c ≠ 0 := fun hc0 ↦ hq0 (by simp [hc0])
    exact Or.inl (Polynomial.isUnit_C.mpr hc.isUnit)
  · by_cases hs_deg0 : s.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hs_deg0
      have hc : c ≠ 0 := fun hc0 ↦ hs0 (by simp [hc0])
      exact Or.inr (Polynomial.isUnit_C.mpr hc.isUnit)
    · exfalso
      have hq1 : q.natDegree = 1 := by omega
      have hq_lc : q.coeff 1 ≠ 0 := by
        rw [← hq1]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      let r : K := -q.coeff 0 * (q.coeff 1)⁻¹
      have hq_eval : q.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le]
        dsimp only [r]
        simp only [eval_add, eval_mul, eval_C, eval_X, neg_mul]
        rw [mul_neg, ← mul_assoc, mul_comm (q.coeff 1) (q.coeff 0), mul_assoc,
          mul_inv_cancel₀ hq_lc, mul_one, neg_add_cancel]
      have hp_eval : p.eval r = 0 := by
        dsimp only [p]
        rw [hqs, eval_mul, hq_eval, zero_mul]
      have hp_eval' : r ^ 2 - a * r + b = 0 := by
        simpa [p] using hp_eval
      exact hnoroot r hp_eval'

private theorem exists_finiteDimensional_invariant_line_of_not_absIrr {G : Type*} [Group G]
    {K : Type u} [Field K] {ρ : G →* GL (Fin 2) K}
    (hnot : ¬ Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (W : Submodule L (Fin 2 → L)),
      Module.finrank L W = 1 ∧
      ∀ g : G, ∀ v ∈ W,
        ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K L)) *ᵥ v ∈ W := by
  by_cases hscal : ∀ g : G, Matrix.GeneralLinearGroup.IsScalarGL2 (ρ g)
  · have he0_ne : (![1, 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    refine ⟨K, inferInstance, inferInstance, inferInstance,
      Submodule.span K ({![1, 0]} : Set (Fin 2 → K)), finrank_span_singleton he0_ne, ?_⟩
    intro g v hv
    obtain ⟨u, hu⟩ := hscal g
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    refine ⟨(u : K) * c, ?_⟩
    have hid : ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K K)) =
        (ρ g : Matrix (Fin 2) (Fin 2) K) := by
      ext i j
      simp
    rw [hid, hu]
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · push Not at hscal
    obtain ⟨g₀, hg₀⟩ := hscal
    let A₀ : Matrix (Fin 2) (Fin 2) K := (ρ g₀ : Matrix (Fin 2) (Fin 2) K)
    by_cases hroot : ∃ r : K, r ^ 2 - A₀.trace * r + A₀.det = 0
    · obtain ⟨r, hr⟩ := hroot
      have hdet0 : (A₀ - r • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
        rw [Matrix.det_fin_two]
        have htr : A₀.trace = A₀ 0 0 + A₀ 1 1 := Matrix.trace_fin_two A₀
        have hdt : A₀.det = A₀ 0 0 * A₀ 1 1 - A₀ 0 1 * A₀ 1 0 := Matrix.det_fin_two A₀
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm), smul_eq_mul,
          mul_one, mul_zero, sub_zero]
        linear_combination hr + r * htr - hdt
      obtain ⟨v₁, hv₁, hker⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero _ hdet0
      have heig : A₀ *ᵥ v₁ = r • v₁ := by
        refine sub_eq_zero.mp ?_
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hker
      rcases exists_invariant_line_or_span_eq_top ρ hg₀ hv₁ heig with ⟨W, hW, hinvar⟩ | htop
      · refine ⟨K, inferInstance, inferInstance, inferInstance, W, hW, fun g v hv ↦ ?_⟩
        have hid : ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K K)) =
            (ρ g : Matrix (Fin 2) (Fin 2) K) := by
          ext i j
          simp
        rw [hid]
        exact hinvar g v hv
      · exfalso
        exact hnot (isAbsIrreducibleOnSubgroup_top_of_span_eq_top ρ htop)
    · push Not at hroot
      let p₀ : K[X] := X ^ 2 - C A₀.trace * X + C A₀.det
      have hirr : Irreducible p₀ := irreducible_monic_quad_of_no_root A₀.trace A₀.det hroot
      let _ : Fact (Irreducible p₀) := ⟨hirr⟩
      let L : Type u := AdjoinRoot p₀
      let pb : PowerBasis K L := AdjoinRoot.powerBasis hirr.ne_zero
      let _ : FiniteDimensional K L := pb.finite
      let σL : G →* GL (Fin 2) L := (Matrix.GeneralLinearGroup.map (algebraMap K L)).comp ρ
      have hg₀L : ¬ Matrix.GeneralLinearGroup.IsScalarGL2 (σL g₀) := by
        rintro ⟨u, hu⟩
        have h01 : algebraMap K L (A₀ 0 1) = 0 := by
          simpa [σL, A₀] using congr_fun (congr_fun hu 0) 1
        have h10 : algebraMap K L (A₀ 1 0) = 0 := by
          simpa [σL, A₀] using congr_fun (congr_fun hu 1) 0
        have hdiag : algebraMap K L (A₀ 0 0) = algebraMap K L (A₀ 1 1) := by
          have h00 : algebraMap K L (A₀ 0 0) = (u : L) := by
            simpa [σL, A₀] using congr_fun (congr_fun hu 0) 0
          have h11 : algebraMap K L (A₀ 1 1) = (u : L) := by
            simpa [σL, A₀] using congr_fun (congr_fun hu 1) 1
          exact h00.trans h11.symm
        have ha01 : A₀ 0 1 = 0 :=
          (algebraMap K L).injective (h01.trans (map_zero _).symm)
        have ha10 : A₀ 1 0 = 0 :=
          (algebraMap K L).injective (h10.trans (map_zero _).symm)
        have had : A₀ 0 0 = A₀ 1 1 := (algebraMap K L).injective hdiag
        have ha00_ne : A₀ 0 0 ≠ 0 := by
          intro hz
          have hdet0 : A₀.det = 0 := by
            rw [Matrix.det_fin_two, had.symm, hz, ha01]
            ring
          exact det_ne_zero_of_gl2 (ρ g₀) hdet0
        refine hg₀ ⟨Units.mk0 (A₀ 0 0) ha00_ne, ?_⟩
        refine matrix_fin2_ext ?_ ?_ ?_ ?_
        · simp [A₀]
        · simp [A₀, ha01]
        · simp [A₀, ha10]
        · simp [A₀, had.symm]
      let r : L := AdjoinRoot.root p₀
      have hr_eq : r ^ 2 - algebraMap K L A₀.trace * r + algebraMap K L A₀.det = 0 := by
        have hrootL : Polynomial.aeval r p₀ = 0 :=
          (AdjoinRoot.aeval_eq p₀).trans AdjoinRoot.mk_self
        simpa [p₀, Polynomial.aeval_def] using hrootL
      let AL : Matrix (Fin 2) (Fin 2) L := (σL g₀ : Matrix (Fin 2) (Fin 2) L)
      have hAL_tr : AL.trace = algebraMap K L A₀.trace := by
        simp [AL, σL, A₀, Matrix.trace_fin_two]
      have hAL_det : AL.det = algebraMap K L A₀.det := by
        simp [AL, σL, A₀, Matrix.det_fin_two]
      have hdet0 : (AL - r • (1 : Matrix (Fin 2) (Fin 2) L)).det = 0 := by
        rw [Matrix.det_fin_two]
        have htr : AL.trace = AL 0 0 + AL 1 1 := Matrix.trace_fin_two AL
        have hdt : AL.det = AL 0 0 * AL 1 1 - AL 0 1 * AL 1 0 := Matrix.det_fin_two AL
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm), smul_eq_mul,
          mul_one, mul_zero, sub_zero]
        rw [← hAL_tr, ← hAL_det] at hr_eq
        linear_combination hr_eq + r * htr - hdt
      obtain ⟨v₁, hv₁, hker⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero _ hdet0
      have heig : AL *ᵥ v₁ = r • v₁ := by
        refine sub_eq_zero.mp ?_
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hker
      rcases exists_invariant_line_or_span_eq_top σL hg₀L hv₁ heig with ⟨W, hW, hinvar⟩ | htopL
      · refine ⟨L, inferInstance, inferInstance, inferInstance, W, hW, fun g v hv ↦ ?_⟩
        exact hinvar g v hv
      · exfalso
        have hp_deg : p₀.natDegree = 2 := by
          have hdeg_lt :
              (C A₀.trace * X - C A₀.det : K[X]).degree < (X ^ 2 : K[X]).degree := by
            calc
              (C A₀.trace * X - C A₀.det : K[X]).degree ≤
                  max (C A₀.trace * X).degree (C A₀.det).degree := degree_sub_le _ _
              _ ≤ max 1 0 :=
                max_le (degree_C_mul_X_le _) (degree_C_le.trans (le_max_right 1 0))
              _ < 2 := by norm_num
              _ = (X ^ 2 : K[X]).degree := (degree_X_pow 2).symm
          have heq : p₀ = X ^ 2 - (C A₀.trace * X - C A₀.det) := by
            dsimp only [p₀]
            ring
          rw [heq, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hdeg_lt),
            natDegree_X_pow]
        have hdim_pos : 0 < pb.dim := by
          rw [AdjoinRoot.powerBasis_dim hirr.ne_zero, hp_deg]
          omega
        let idx0 : Fin pb.dim := ⟨0, hdim_pos⟩
        let π : L →ₗ[K] K := pb.basis.coord idx0
        have hπ1 : π 1 = 1 := by
          have hb0 : pb.basis idx0 = 1 := by simp [idx0, PowerBasis.coe_basis]
          dsimp only [π]
          rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
        have htopK := span_range_eq_top_of_retraction π hπ1 ρ htopL
        exact hnot (isAbsIrreducibleOnSubgroup_top_of_span_eq_top ρ htopK)

/-! ### 4. Burnside Commutator-Trace Criterion and Topological `ModuleTopology` Splitting -/

/-- **Intrinsic `GL₂` Burnside commutator-trace characterization**: over any field `K`,
`ρ : G →* GL (Fin 2) K` satisfies `IsAbsIrreducibleOnSubgroup ⊤ ρ` if and only if there exist
`x, g, h ∈ G` such that `tr ρ(x g h g⁻¹ h⁻¹) ≠ tr ρ(x)`. -/
theorem isAbsIrreducibleOnSubgroup_top_iff_exists_commutator_trace_ne
    {G : Type*} [Group G] {K : Type u} [Field K] (ρ : G →* GL (Fin 2) K) :
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ ↔
      ∃ x g h : G,
        (ρ (x * (g * h * g⁻¹ * h⁻¹)) : Matrix (Fin 2) (Fin 2) K).trace ≠
          (ρ x : Matrix (Fin 2) (Fin 2) K).trace := by
  refine ⟨fun hirr ↦ ?_, fun ⟨x, g, h, hne⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    by_cases hscal : ∀ g : G, Matrix.GeneralLinearGroup.IsScalarGL2 (ρ g)
    · have he0_ne : (![1, 0] : Fin 2 → K) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
      refine hirr K (Submodule.span K ({![1, 0]} : Set (Fin 2 → K)))
        (finrank_span_singleton he0_ne) fun g _ v hv ↦ ?_
      obtain ⟨u, hu⟩ := hscal g
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      refine ⟨(u : K) * c, ?_⟩
      have hid : ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K K)) =
          (ρ g : Matrix (Fin 2) (Fin 2) K) := by
        ext i j
        simp
      rw [hid, hu]
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · push Not at hscal
      obtain ⟨g₀, hg₀⟩ := hscal
      let F : Type u := AlgebraicClosure K
      let σF : G →* GL (Fin 2) F := (Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ρ
      let A₀ : Matrix (Fin 2) (Fin 2) K := (ρ g₀ : Matrix (Fin 2) (Fin 2) K)
      have hg₀F : ¬ Matrix.GeneralLinearGroup.IsScalarGL2 (σF g₀) := by
        rintro ⟨u, hu⟩
        have h01 : algebraMap K F (A₀ 0 1) = 0 := by
          simpa [σF, A₀] using congr_fun (congr_fun hu 0) 1
        have h10 : algebraMap K F (A₀ 1 0) = 0 := by
          simpa [σF, A₀] using congr_fun (congr_fun hu 1) 0
        have hdiag : algebraMap K F (A₀ 0 0) = algebraMap K F (A₀ 1 1) := by
          have h00 : algebraMap K F (A₀ 0 0) = (u : F) := by
            simpa [σF, A₀] using congr_fun (congr_fun hu 0) 0
          have h11 : algebraMap K F (A₀ 1 1) = (u : F) := by
            simpa [σF, A₀] using congr_fun (congr_fun hu 1) 1
          exact h00.trans h11.symm
        have ha01 : A₀ 0 1 = 0 :=
          (algebraMap K F).injective (h01.trans (map_zero _).symm)
        have ha10 : A₀ 1 0 = 0 :=
          (algebraMap K F).injective (h10.trans (map_zero _).symm)
        have had : A₀ 0 0 = A₀ 1 1 := (algebraMap K F).injective hdiag
        have ha00_ne : A₀ 0 0 ≠ 0 := by
          intro hz
          have hdet0 : A₀.det = 0 := by
            rw [Matrix.det_fin_two, had.symm, hz, ha01]
            ring
          exact det_ne_zero_of_gl2 (ρ g₀) hdet0
        refine hg₀ ⟨Units.mk0 (A₀ 0 0) ha00_ne, ?_⟩
        refine matrix_fin2_ext ?_ ?_ ?_ ?_
        · simp [A₀]
        · simp [A₀, ha01]
        · simp [A₀, ha10]
        · simp [A₀, had.symm]
      let AF : Matrix (Fin 2) (Fin 2) F := (σF g₀ : Matrix (Fin 2) (Fin 2) F)
      have hdeg : AF.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree AF.charpoly_monic.ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        norm_num
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root AF.charpoly hdeg
      have hdet0 : (AF - r • (1 : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
        have heval : Polynomial.eval r AF.charpoly = 0 := hr
        rw [Matrix.charpoly_fin_two] at heval
        have htr : AF.trace = AF 0 0 + AF 1 1 := Matrix.trace_fin_two AF
        have hdt : AF.det = AF 0 0 * AF 1 1 - AF 0 1 * AF 1 0 := Matrix.det_fin_two AF
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm), smul_eq_mul,
          mul_one, mul_zero, sub_zero]
        have heval' : r ^ 2 - AF.trace * r + AF.det = 0 := by simpa using heval
        linear_combination heval' + r * htr - hdt
      obtain ⟨v₁, hv₁, hker⟩ := exists_nonzero_mulVec_eq_zero_of_det_eq_zero _ hdet0
      have heig : AF *ᵥ v₁ = r • v₁ := sub_eq_zero.mp (by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hker)
      rcases exists_invariant_line_or_span_eq_top σF hg₀F hv₁ heig with
        ⟨W, hW, hinvar⟩ | htopF
      · exact hirr F W hW fun g _ v hv ↦ hinvar g v hv
      · by_cases hcomm : ∀ g h : G, ρ (g * h * g⁻¹ * h⁻¹) = 1
        · have hcomm_span : ∀ X ∈ Submodule.span F (Set.range fun g : G ↦
              (σF g : Matrix (Fin 2) (Fin 2) F)),
              ∀ Y ∈ Submodule.span F (Set.range fun g : G ↦
              (σF g : Matrix (Fin 2) (Fin 2) F)), X * Y = Y * X := by
            intro X hX
            refine Submodule.span_induction
              (p := fun A _ ↦ ∀ Y ∈ Submodule.span F (Set.range fun g : G ↦
                (σF g : Matrix (Fin 2) (Fin 2) F)), A * Y = Y * A) ?_ ?_ ?_ ?_ hX
            · rintro _ ⟨g, rfl⟩ Y hY
              refine Submodule.span_induction
                (p := fun B _ ↦ (σF g : Matrix (Fin 2) (Fin 2) F) * B =
                  B * (σF g : Matrix (Fin 2) (Fin 2) F)) ?_ ?_ ?_ ?_ hY
              · rintro _ ⟨h, rfl⟩
                have hgh : σF g * σF h = σF h * σF g := by
                  have hc : ρ (g * h * g⁻¹ * h⁻¹) = 1 := hcomm g h
                  have hcF : σF (g * h * g⁻¹ * h⁻¹) = 1 := by simp [σF, hc]
                  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at hcF
                  have hmul1 := congrArg (· * (σF h * σF g)) hcF
                  simpa [mul_assoc] using hmul1
                exact congrArg Units.val hgh
              · simp
              · intro B₁ B₂ _ _ hB₁ hB₂
                rw [Matrix.mul_add, Matrix.add_mul, hB₁, hB₂]
              · intro c B _ hB
                rw [Matrix.mul_smul, Matrix.smul_mul, hB]
            · intro Y _
              simp
            · intro A₁ A₂ _ _ hA₁ hA₂ Y hY
              rw [Matrix.add_mul, Matrix.mul_add, hA₁ Y hY, hA₂ Y hY]
            · intro c A _ hA Y hY
              rw [Matrix.smul_mul, Matrix.mul_smul, hA Y hY]
          have hnoncomm := hcomm_span
            (Matrix.of ![![(0 : F), 1], ![0, 0]]) (htopF ▸ Submodule.mem_top)
            (Matrix.of ![![(0 : F), 0], ![1, 0]]) (htopF ▸ Submodule.mem_top)
          rw [mul_mat_fin2, mul_mat_fin2] at hnoncomm
          have h00 := congr_fun (congr_fun hnoncomm 0) 0
          dsimp at h00
          norm_num at h00
        · push Not at hcomm
          obtain ⟨g₁, g₂, hcomm_ne⟩ := hcomm
          let u : G := g₁ * g₂ * g₁⁻¹ * g₂⁻¹
          let DF : Matrix (Fin 2) (Fin 2) F := (σF u : Matrix (Fin 2) (Fin 2) F) - 1
          have hDF_ne : DF ≠ 0 := by
            intro hDF0
            have hvalF : (σF u : Matrix (Fin 2) (Fin 2) F) = 1 := sub_eq_zero.mp hDF0
            have hvalK : (ρ u : Matrix (Fin 2) (Fin 2) K) = 1 := by
              refine matrix_fin2_ext ?_ ?_ ?_ ?_
              · exact (algebraMap K F).injective
                  (by simpa [σF] using congr_fun (congr_fun hvalF 0) 0)
              · exact (algebraMap K F).injective
                  (by simpa [σF, one_eq_of_fin2] using congr_fun (congr_fun hvalF 0) 1)
              · exact (algebraMap K F).injective
                  (by simpa [σF, one_eq_of_fin2] using congr_fun (congr_fun hvalF 1) 0)
              · exact (algebraMap K F).injective
                  (by simpa [σF] using congr_fun (congr_fun hvalF 1) 1)
            exact hcomm_ne (Units.ext hvalK)
          have htr0 : ∀ M ∈ Submodule.span F (Set.range fun g : G ↦
              (σF g : Matrix (Fin 2) (Fin 2) F)), (M * DF).trace = 0 := by
            intro M hM
            refine Submodule.span_induction
              (p := fun X _ ↦ (X * DF).trace = 0) ?_ ?_ ?_ ?_ hM
            · rintro _ ⟨x, rfl⟩
              have hmul : (σF x : Matrix (Fin 2) (Fin 2) F) * DF =
                  (σF (x * u) : Matrix (Fin 2) (Fin 2) F) -
                    (σF x : Matrix (Fin 2) (Fin 2) F) := by
                dsimp only [DF]
                rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, ← map_mul]
              have hmap_tr : ∀ z : G, (σF z : Matrix (Fin 2) (Fin 2) F).trace =
                  algebraMap K F ((ρ z : Matrix (Fin 2) (Fin 2) K).trace) := fun z ↦ by
                simp [σF, Matrix.trace_fin_two]
              rw [hmul, Matrix.trace_sub, hmap_tr (x * u), hmap_tr x, sub_eq_zero]
              exact congrArg (algebraMap K F) (hno x g₁ g₂)
            · simp
            · intro A B _ _ hA hB
              rw [Matrix.add_mul, Matrix.trace_add, hA, hB, add_zero]
            · intro c A _ hA
              rw [Matrix.smul_mul, Matrix.trace_smul, hA, smul_zero]
          have h00 : DF 0 0 = 0 := by
            have h := htr0 (Matrix.of ![![(1 : F), 0], ![0, 0]]) (htopF ▸ Submodule.mem_top)
            rw [mul_mat_fin2, Matrix.trace_fin_two] at h
            dsimp at h
            linear_combination h
          have h10 : DF 1 0 = 0 := by
            have h := htr0 (Matrix.of ![![(0 : F), 1], ![0, 0]]) (htopF ▸ Submodule.mem_top)
            rw [mul_mat_fin2, Matrix.trace_fin_two] at h
            dsimp at h
            linear_combination h
          have h01 : DF 0 1 = 0 := by
            have h := htr0 (Matrix.of ![![(0 : F), 0], ![1, 0]]) (htopF ▸ Submodule.mem_top)
            rw [mul_mat_fin2, Matrix.trace_fin_two] at h
            dsimp at h
            linear_combination h
          have h11 : DF 1 1 = 0 := by
            have h := htr0 (Matrix.of ![![(0 : F), 0], ![0, 1]]) (htopF ▸ Submodule.mem_top)
            rw [mul_mat_fin2, Matrix.trace_fin_two] at h
            dsimp at h
            linear_combination h
          exact hDF_ne (matrix_fin2_ext h00 h01 h10 h11)
  · by_contra hnot
    obtain ⟨L, _, _, _, W, hW, hinvar⟩ :=
      exists_finiteDimensional_invariant_line_of_not_absIrr hnot
    let σL : G →* GL (Fin 2) L := (Matrix.GeneralLinearGroup.map (algebraMap K L)).comp ρ
    obtain ⟨_, ψ₁, ψ₂, _, _, _, htrdet⟩ :=
      exists_characters_of_invariant_line σL W hW hinvar
    let u : G := g * h * g⁻¹ * h⁻¹
    have hψ₁u : ψ₁ u = 1 := by
      dsimp only [u]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (ψ₁ g) (ψ₁ h) (ψ₁ g)⁻¹,
        mul_inv_cancel, one_mul, mul_inv_cancel]
    have hψ₂u : ψ₂ u = 1 := by
      dsimp only [u]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (ψ₂ g) (ψ₂ h) (ψ₂ g)⁻¹,
        mul_inv_cancel, one_mul, mul_inv_cancel]
    have htr_xu : (σL (x * u) : Matrix (Fin 2) (Fin 2) L).trace =
        (σL x : Matrix (Fin 2) (Fin 2) L).trace := by
      rw [(htrdet (x * u)).1, (htrdet x).1, map_mul ψ₁ x u, map_mul ψ₂ x u,
        hψ₁u, hψ₂u, mul_one, mul_one]
    have hmap_tr : ∀ z : G, (σL z : Matrix (Fin 2) (Fin 2) L).trace =
        algebraMap K L ((ρ z : Matrix (Fin 2) (Fin 2) K).trace) := fun z ↦ by
      simp [σL, Matrix.trace_fin_two]
    rw [hmap_tr (x * u), hmap_tr x] at htr_xu
    exact hne ((algebraMap K L).injective htr_xu)

/-- **Topological quadratic reducibility splitting**: if `K` is a topological field and an
entrywise continuous representation `ρ : G →* GL (Fin 2) K` is not absolutely irreducible on `⊤`,
then over a finite field extension `L / K` equipped with `moduleTopology K L`, there exist two
continuous characters `ψ₁, ψ₂ : G →* Lˣ` trivial on `ρ.ker` matching all traces and determinants
of `ρ`. -/
theorem exists_finiteDimensional_continuous_characters_of_not_absIrr
    {G : Type*} [Group G] [TopologicalSpace G] {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {ρ : G →* GL (Fin 2) K}
    (hcont : Continuous (fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)))
    (hnot : ¬ Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : TopologicalSpace L) (_ : IsModuleTopology K L) (ψ₁ ψ₂ : G →* Lˣ),
      Continuous (fun g : G ↦ (ψ₁ g : L)) ∧
      Continuous (fun g : G ↦ (ψ₂ g : L)) ∧
      ρ.ker ≤ ψ₁.ker ∧
      ρ.ker ≤ ψ₂.ker ∧
      ∀ g : G,
        algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).trace) = (ψ₁ g : L) + (ψ₂ g : L) ∧
        algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).det) = (ψ₁ g : L) * (ψ₂ g : L) := by
  obtain ⟨L, hFieldL, hAlgL, hFinL, W, hW, hinvar⟩ :=
    exists_finiteDimensional_invariant_line_of_not_absIrr hnot
  let τL : TopologicalSpace L := moduleTopology K L
  let hModTopL : IsModuleTopology K L := ⟨rfl⟩
  let _ : IsTopologicalRing L := IsModuleTopology.isTopologicalRing K L
  have hcont_alg : Continuous (algebraMap K L) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap K L)
  let σL : G →* GL (Fin 2) L := (Matrix.GeneralLinearGroup.map (algebraMap K L)).comp ρ
  have hcont_σL : Continuous (fun g : G ↦ (σL g : Matrix (Fin 2) (Fin 2) L)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : (fun g : G ↦ ((σL g : Matrix (Fin 2) (Fin 2) L) i j)) =
        (algebraMap K L) ∘ (fun g : G ↦ ((ρ g : Matrix (Fin 2) (Fin 2) K) i j)) := by
      funext g
      rfl
    rw [hentry]
    exact hcont_alg.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont))
  obtain ⟨P, ψ₁, ψ₂, hB, hker₁, hker₂, htrdet⟩ :=
    exists_characters_of_invariant_line σL W hW hinvar
  let B : G →* GL (Fin 2) L := Matrix.GeneralLinearGroup.conjRep P⁻¹ σL
  let Pinv : Matrix (Fin 2) (Fin 2) L := ((P⁻¹ : GL (Fin 2) L) : Matrix (Fin 2) (Fin 2) L)
  have hcont_B : Continuous (fun g : G ↦ (B g : Matrix (Fin 2) (Fin 2) L)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : (fun g : G ↦ ((B g : Matrix (Fin 2) (Fin 2) L) i j)) =
        fun g : G ↦
          ((Pinv i 0 * (σL g : Matrix (Fin 2) (Fin 2) L) 0 0 +
              Pinv i 1 * (σL g : Matrix (Fin 2) (Fin 2) L) 1 0) *
            (P : Matrix (Fin 2) (Fin 2) L) 0 j +
          (Pinv i 0 * (σL g : Matrix (Fin 2) (Fin 2) L) 0 1 +
              Pinv i 1 * (σL g : Matrix (Fin 2) (Fin 2) L) 1 1) *
            (P : Matrix (Fin 2) (Fin 2) L) 1 j) := by
      funext g
      have hBg : (B g : Matrix (Fin 2) (Fin 2) L) =
          Pinv * (σL g : Matrix (Fin 2) (Fin 2) L) * (P : Matrix (Fin 2) (Fin 2) L) := by
        dsimp only [B, Pinv]
        rw [Matrix.GeneralLinearGroup.conjRep_apply, inv_inv, Units.val_mul, Units.val_mul]
      rw [hBg]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry]
    have c00 :=
      (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hcont_σL)
    have c10 :=
      (continuous_apply (0 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hcont_σL)
    have c01 :=
      (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hcont_σL)
    have c11 :=
      (continuous_apply (1 : Fin 2)).comp ((continuous_apply (1 : Fin 2)).comp hcont_σL)
    exact (((continuous_const.mul c00).add (continuous_const.mul c10)).mul continuous_const).add
      (((continuous_const.mul c01).add (continuous_const.mul c11)).mul continuous_const)
  have hcont_ψ₁ : Continuous (fun g : G ↦ (ψ₁ g : L)) := by
    have hfn : (fun g : G ↦ (ψ₁ g : L)) =
        fun g : G ↦ (B g : Matrix (Fin 2) (Fin 2) L) 0 0 :=
      funext fun g ↦ (hB g).2.1.symm
    rw [hfn]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hcont_B)
  have hcont_ψ₂ : Continuous (fun g : G ↦ (ψ₂ g : L)) := by
    have hfn : (fun g : G ↦ (ψ₂ g : L)) =
        fun g : G ↦ (B g : Matrix (Fin 2) (Fin 2) L) 1 1 :=
      funext fun g ↦ (hB g).2.2.symm
    rw [hfn]
    exact (continuous_apply 1).comp ((continuous_apply 1).comp hcont_B)
  have hker_ρ_le : ρ.ker ≤ σL.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker] at hg ⊢
    simp [σL, hg]
  refine ⟨L, hFieldL, hAlgL, hFinL, τL, hModTopL, ψ₁, ψ₂, hcont_ψ₁, hcont_ψ₂,
    hker_ρ_le.trans hker₁, hker_ρ_le.trans hker₂, fun g ↦ ?_⟩
  have htr : algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).trace) =
      (σL g : Matrix (Fin 2) (Fin 2) L).trace := by
    simp [σL, Matrix.trace_fin_two]
  have hdet : algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).det) =
      (σL g : Matrix (Fin 2) (Fin 2) L).det := by
    simp [σL, Matrix.det_fin_two]
  exact ⟨htr.trans (htrdet g).1, hdet.trans (htrdet g).2⟩

/-- Contrapositive Burnside topological criterion establishing
`IsAbsIrreducibleOnSubgroup ⊤ ρ` whenever no finite `ModuleTopology` extension of `K` admits
continuous splitting characters for `ρ`. -/
theorem isAbsIrreducible_of_no_continuous_character_split {G : Type*} [Group G]
    [TopologicalSpace G] {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] (ρ : G →* GL (Fin 2) K)
    (hcont : Continuous (fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)))
    (hno_split : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      [TopologicalSpace L] [IsModuleTopology K L] (ψ₁ ψ₂ : G →* Lˣ),
      Continuous (fun g : G ↦ (ψ₁ g : L)) →
      Continuous (fun g : G ↦ (ψ₂ g : L)) →
      ρ.ker ≤ ψ₁.ker →
      ρ.ker ≤ ψ₂.ker →
      (∀ g : G,
        algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).trace) = (ψ₁ g : L) + (ψ₂ g : L) ∧
        algebraMap K L ((ρ g : Matrix (Fin 2) (Fin 2) K).det) = (ψ₁ g : L) * (ψ₂ g : L)) →
      False) :
    Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ := by
  by_contra hnot
  obtain ⟨L, hFieldL, hAlgL, hFinL, τL, hModTopL, ψ₁, ψ₂, hcont₁, hcont₂, hker₁, hker₂, htrdet⟩ :=
    exists_finiteDimensional_continuous_characters_of_not_absIrr hcont hnot
  exact @hno_split L hFieldL hAlgL hFinL τL hModTopL ψ₁ ψ₂ hcont₁ hcont₂ hker₁ hker₂ htrdet

end PaperLib.GaloisRepresentation.ModularNewform.BurnsideCommutatorIrreducibility

end
