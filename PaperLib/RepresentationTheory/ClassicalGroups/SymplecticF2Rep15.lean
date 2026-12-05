module

public import PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2Classes
public import PaperLib.RepresentationTheory.ClassicalGroups.SymplecticF2Lagrangians
public import PaperLib.RepresentationTheory.Rep.ScottFixedSubspace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Irreducible

/-!
# The $15$-Dimensional Irreducible Complex Representation of $\mathrm{Sp}(6, \mathbb{F}_2)$

This module constructs the canonical $15$-dimensional irreducible complex representation
`TauCeti.sp6F2Rep15` of $\mathrm{Sp}(6, \mathbb{F}_2) = \mathrm{GLSymplecticFin}\,3\,\mathbb{F}_2$
as the $(-7)$-eigenspace of the dual polar graph adjacency operator on the $135$ Lagrangian
$3$-subspaces of $(\mathbb{F}_2^6, \omega)$:

1. **Dual polar Bose–Mesner algebra and spectral decomposition**:
   the four distance operators $A_0, A_1, A_2, A_3$ on $\mathbb{C}^{\mathcal{L}}$ satisfy the
   exact collapsed intersection relations for $C_3(2)$
   (`TauCeti.card_dual_polar_intersection`), yielding explicit spectral idempotents
   $P_{14}, P_5, P_{-1}, P_{-7}$ decomposing $\mathbb{C}^{135} = \mathbf{1} \oplus \mathbf{35}
   \oplus \mathbf{84} \oplus \mathbf{15}$.
2. **Irreducibility and vanishing invariants**:
   Witt pair-transitivity (`TauCeti.exists_sp6_smul_pair_eq`) bounds
   $\dim_{\mathbb{C}} \mathrm{End}_G(\mathbb{C}^{135}) \le 4$; averaging a linear projection
   over the finite group $\mathrm{Sp}(6, \mathbb{F}_2)$ rules out any proper nonzero
   subrepresentation of $E_{-7}$, proving `TauCeti.isIrreducible_sp6F2Rep15`,
   `TauCeti.invariants_sp6F2Rep15`, and `TauCeti.dual_invariants_sp6F2Rep15`.
3. **Class-2B and class-2A fixed codimensions and Scott non-generation obstruction**:
   for the class-2B representative `TauCeti.sp6F2Class2BRep`, every Lagrangian $L$ satisfies
   $\mathrm{lagDist}(L, g_{2B} \cdot L) \in \{0, 2\}$ with exact counts $(39, 0, 96, 0)$, giving
   character value $\mathrm{tr}(\rho_{15}(g_{2B})) = 7$ and fixed-point codimension
   `TauCeti.fixedCodim_sp6F2Rep15_of_isConj_class2B` $= 4$. By contrast, the class-2A transvection
   `TauCeti.sp6F2Class2ARep` has distance counts $(15, 120, 0, 0)$, character value $-5$, and
   fixed-point codimension $10$ (`TauCeti.fixedCodim_sp6F2Rep15_class2ARep`). Applying Scott's
   theorem (`Representation.scott_fixedCodim_sum_ge`) proves
   `TauCeti.not_closure_eq_top_three_one_or_class2B`: no three elements of $\{1\} \cup 2B$
   generate $\mathrm{Sp}(6, \mathbb{F}_2)$.

## Main declarations

* `TauCeti.sp6F2LagRep`, `TauCeti.lagDistOp`, `TauCeti.lagAdjOp`, `TauCeti.sp6F2Rep15Space`,
  `TauCeti.sp6F2Rep15`
* `TauCeti.finrank_sp6F2Rep15`, `TauCeti.isIrreducible_sp6F2Rep15`,
  `TauCeti.invariants_sp6F2Rep15`, `TauCeti.dual_invariants_sp6F2Rep15`
* `TauCeti.groupFixedCodim_sp6F2Rep15`, `TauCeti.dualGroupFixedCodim_sp6F2Rep15`,
  `TauCeti.trace_sp6F2Rep15_class2BRep`, `TauCeti.fixedCodim_sp6F2Rep15_class2BRep`,
  `TauCeti.fixedCodim_sp6F2Rep15_of_isConj_class2B`, `TauCeti.fixedCodim_sp6F2Rep15_one`,
  `TauCeti.trace_sp6F2Rep15_class2ARep`, `TauCeti.fixedCodim_sp6F2Rep15_class2ARep`
* `TauCeti.not_closure_eq_top_three_one_or_class2B`
-/

@[expose] public section

open Finset Matrix

namespace TauCeti

/-! ### Section 1: Dual polar Bose–Mesner algebra and spectral idempotents -/

section BoseMesnerAlgebra

/-- Permutation representation of $\mathrm{Sp}(6, \mathbb{F}_2)$ on $\mathbb{C}^{\mathcal{L}}$
(functions on the $135$ Lagrangians). -/
def sp6F2LagRep : Representation ℂ (GLSymplecticFin 3 (ZMod 2)) (LagrangianSp6 → ℂ) where
  toFun g :=
    { toFun := fun f L ↦ f (g⁻¹ • L)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f L; simp
  map_mul' g₁ g₂ := by ext f L; simp [_root_.mul_inv_rev, mul_smul]

/-- Definitional expansion of `TauCeti.sp6F2LagRep`. -/
theorem sp6F2LagRep_def (g : GLSymplecticFin 3 (ZMod 2)) :
    sp6F2LagRep g =
      { toFun := fun f L ↦ f (g⁻¹ • L)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem sp6F2LagRep_apply (g : GLSymplecticFin 3 (ZMod 2)) (f : LagrangianSp6 → ℂ)
    (L : LagrangianSp6) : sp6F2LagRep g f L = f (g⁻¹ • L) := rfl

/-- Distance-$k$ linear operator $A_k$ on $\mathbb{C}^{\mathcal{L}}$:
$(A_k f)(L) = \sum_{d(L, L') = k} f(L')$. -/
noncomputable def lagDistOp (k : ℕ) : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ) where
  toFun f L := ∑ L' : LagrangianSp6, if lagDist L L' = k then f L' else 0
  map_add' f₁ f₂ := by ext L; simp [Finset.sum_add_distrib, ite_add_zero]
  map_smul' c f := by ext L; simp [Finset.mul_sum, mul_ite]

/-- Definitional expansion of `TauCeti.lagDistOp`. -/
theorem lagDistOp_def (k : ℕ) (f : LagrangianSp6 → ℂ) (L : LagrangianSp6) :
    lagDistOp k f L = ∑ L' : LagrangianSp6, if lagDist L L' = k then f L' else 0 := rfl

/-- The dual polar graph adjacency operator $A := A_1$ on $\mathbb{C}^{\mathcal{L}}$. -/
noncomputable abbrev lagAdjOp : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ) := lagDistOp 1

@[simp]
theorem lagDistOp_zero : lagDistOp 0 = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  simp only [lagDistOp_def, lagDist_eq_zero_iff, LinearMap.id_apply]
  simp [Finset.sum_ite_eq]

/-- Every distance operator $A_k$ commutes with the $\mathrm{Sp}(6, \mathbb{F}_2)$ permutation
action. -/
theorem lagDistOp_comm_sp6F2LagRep (k : ℕ) (g : GLSymplecticFin 3 (ZMod 2)) :
    lagDistOp k ∘ₗ sp6F2LagRep g = sp6F2LagRep g ∘ₗ lagDistOp k := by
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  simp only [LinearMap.comp_apply, lagDistOp_def, sp6F2LagRep_apply]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun L' ↦ ?_
  simp only [MulAction.toPerm_apply, lagDist_smul]

private lemma lagDistOp_comp_apply (i j : ℕ) (f : LagrangianSp6 → ℂ) (L : LagrangianSp6) :
    (lagDistOp i ∘ₗ lagDistOp j) f L =
      ∑ L'' : LagrangianSp6,
        (∑ L' : LagrangianSp6,
          if lagDist L L' = i ∧ lagDist L' L'' = j then (1 : ℂ) else 0) * f L'' := by
  simp only [LinearMap.comp_apply, lagDistOp_def]
  have h1 : ∀ L' : LagrangianSp6,
      (if lagDist L L' = i then ∑ L'' : LagrangianSp6, if lagDist L' L'' = j then f L'' else 0
        else 0) =
      ∑ L'' : LagrangianSp6,
        (if lagDist L L' = i ∧ lagDist L' L'' = j then (1 : ℂ) else 0) * f L'' := fun L' ↦ by
    by_cases hi : lagDist L L' = i
    · simp only [hi, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun L'' _ ↦ ?_
      by_cases hj : lagDist L' L'' = j <;> simp [hj]
    · simp [hi]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L'' _ ↦ (Finset.sum_mul _ _ _).symm

private lemma lagAdjOp_comp_lagDistOp (j : ℕ) :
    lagAdjOp ∘ₗ lagDistOp j =
      (dualPolarB 0 j : ℂ) • lagDistOp 0 + (dualPolarB 1 j : ℂ) • lagDistOp 1 +
      (dualPolarB 2 j : ℂ) • lagDistOp 2 + (dualPolarB 3 j : ℂ) • lagDistOp 3 := by
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  rw [lagDistOp_comp_apply]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lagDistOp_def]
  calc ∑ L'' : LagrangianSp6,
          (∑ L' : LagrangianSp6,
            if lagDist L L' = 1 ∧ lagDist L' L'' = j then (1 : ℂ) else 0) * f L''
      = ∑ L'' : LagrangianSp6, (dualPolarB (lagDist L L'') j : ℂ) * f L'' := by
        refine Finset.sum_congr rfl fun L'' _ ↦ congrArg (· * f L'') ?_
        classical
        have hcnt := card_dual_polar_intersection L L'' j
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcnt
        simpa [Finset.sum_boole] using congrArg (Nat.cast (R := ℂ)) hcnt
    _ = (dualPolarB 0 j : ℂ) * (∑ L'' : LagrangianSp6, if lagDist L L'' = 0 then f L'' else 0) +
        (dualPolarB 1 j : ℂ) * (∑ L'' : LagrangianSp6, if lagDist L L'' = 1 then f L'' else 0) +
        (dualPolarB 2 j : ℂ) * (∑ L'' : LagrangianSp6, if lagDist L L'' = 2 then f L'' else 0) +
        (dualPolarB 3 j : ℂ) * (∑ L'' : LagrangianSp6, if lagDist L L'' = 3 then f L'' else 0) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun L'' _ ↦ ?_
        have hd :
            lagDist L L'' = 0 ∨ lagDist L L'' = 1 ∨ lagDist L L'' = 2 ∨ lagDist L L'' = 3 := by
          have := lagDist_le_three L L''; omega
        rcases hd with h | h | h | h <;> simp [h]

private lemma lagDistOp_comp_lagAdjOp (j : ℕ) :
    lagDistOp j ∘ₗ lagAdjOp = lagAdjOp ∘ₗ lagDistOp j := by
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  rw [lagDistOp_comp_apply, lagDistOp_comp_apply]
  refine Finset.sum_congr rfl fun L'' _ ↦ congrArg (· * f L'') ?_
  have hL :
      (∑ L' : LagrangianSp6,
        if lagDist L L' = j ∧ lagDist L' L'' = 1 then (1 : ℂ) else 0) =
      (∑ L' : LagrangianSp6,
        if lagDist L'' L' = 1 ∧ lagDist L' L = j then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun L' _ ↦ by
      have hiff : (lagDist L L' = j ∧ lagDist L' L'' = 1) ↔
          (lagDist L'' L' = 1 ∧ lagDist L' L = j) := by
        rw [lagDist_comm L L', lagDist_comm L' L'', and_comm]
      by_cases h : lagDist L L' = j ∧ lagDist L' L'' = 1
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
  rw [hL]
  classical
  have hc1 := card_dual_polar_intersection L'' L j
  have hc2 := card_dual_polar_intersection L L'' j
  rw [lagDist_comm L'' L] at hc1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc1 hc2
  simpa [Finset.sum_boole] using congrArg (Nat.cast (R := ℂ)) (hc1.trans hc2.symm)

/-- Linear combination in the dual polar Bose–Mesner algebra $\mathrm{span}_{\mathbb{C}}(A_0,
A_1, A_2, A_3)$. -/
private noncomputable def bmComb (c0 c1 c2 c3 : ℂ) :
    (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ) :=
  c0 • lagDistOp 0 + c1 • lagDistOp 1 + c2 • lagDistOp 2 + c3 • lagDistOp 3

private noncomputable def lagProj14 := bmComb (1 / 135) (1 / 135) (1 / 135) (1 / 135)

private noncomputable def lagProj5 := bmComb (7 / 27) (5 / 54) (1 / 108) (-7 / 216)

private noncomputable def lagProjM1 := bmComb (28 / 45) (-2 / 45) (-2 / 45) (7 / 180)

private noncomputable def lagProjM7 := bmComb (1 / 9) (-1 / 18) (1 / 36) (-1 / 72)

private lemma bmComb_comm_sp6F2LagRep (c0 c1 c2 c3 : ℂ) (g : GLSymplecticFin 3 (ZMod 2)) :
    bmComb c0 c1 c2 c3 ∘ₗ sp6F2LagRep g = sp6F2LagRep g ∘ₗ bmComb c0 c1 c2 c3 := by
  simp only [bmComb, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, lagDistOp_comm_sp6F2LagRep]

private lemma lagAdjOp_comp_bmComb (c0 c1 c2 c3 : ℂ) :
    lagAdjOp ∘ₗ bmComb c0 c1 c2 c3 =
      bmComb (14 * c1) (c0 + c1 + 12 * c2) (3 * c1 + 3 * c2 + 8 * c3) (7 * c2 + 7 * c3) := by
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  simp only [bmComb, LinearMap.comp_add, LinearMap.comp_smul, lagAdjOp_comp_lagDistOp,
    dualPolarB_zero_zero, dualPolarB_zero_one, dualPolarB_zero_two, dualPolarB_zero_three,
    dualPolarB_one_zero, dualPolarB_one_one, dualPolarB_one_two, dualPolarB_one_three,
    dualPolarB_two_zero, dualPolarB_two_one, dualPolarB_two_two, dualPolarB_two_three,
    dualPolarB_three_zero, dualPolarB_three_one, dualPolarB_three_two, dualPolarB_three_three,
    LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma bmComb_comp_lagAdjOp (c0 c1 c2 c3 : ℂ) :
    bmComb c0 c1 c2 c3 ∘ₗ lagAdjOp = lagAdjOp ∘ₗ bmComb c0 c1 c2 c3 := by
  simp only [bmComb, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
    LinearMap.comp_smul, lagDistOp_comp_lagAdjOp]

private lemma lagProj_eigen :
    lagAdjOp ∘ₗ lagProj14 = (14 : ℂ) • lagProj14 ∧
    lagAdjOp ∘ₗ lagProj5 = (5 : ℂ) • lagProj5 ∧
    lagAdjOp ∘ₗ lagProjM1 = (-1 : ℂ) • lagProjM1 ∧
    lagAdjOp ∘ₗ lagProjM7 = (-7 : ℂ) • lagProjM7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [lagProj14, lagProj5, lagProjM1, lagProjM7]; rw [lagAdjOp_comp_bmComb];
      refine LinearMap.ext fun f ↦ funext fun L ↦ ?_;
      simp only [bmComb, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul];
      ring)

private lemma lagProj_sum_eq_id :
    lagProj14 + lagProj5 + lagProjM1 + lagProjM7 = LinearMap.id := by
  rw [← lagDistOp_zero]
  refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
  simp only [lagProj14, lagProj5, lagProjM1, lagProjM7, bmComb, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lagProj_ortho {P Q : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ)} {a b : ℂ}
    (hP : P ∘ₗ lagAdjOp = a • P) (hQ : lagAdjOp ∘ₗ Q = b • Q) (hab : a ≠ b) :
    P ∘ₗ Q = 0 := by
  have h1 : a • (P ∘ₗ Q) = b • (P ∘ₗ Q) := by
    calc a • (P ∘ₗ Q) = (a • P) ∘ₗ Q := by rw [LinearMap.smul_comp]
      _ = (P ∘ₗ lagAdjOp) ∘ₗ Q := by rw [hP]
      _ = P ∘ₗ (lagAdjOp ∘ₗ Q) := LinearMap.comp_assoc Q lagAdjOp P
      _ = P ∘ₗ (b • Q) := by rw [hQ]
      _ = b • (P ∘ₗ Q) := by rw [LinearMap.comp_smul]
  have h2 : (a - b) • (P ∘ₗ Q) = 0 := by
    refine LinearMap.ext fun f ↦ funext fun L ↦ ?_
    have hf := congrFun (DFunLike.congr_fun h1 f) L
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hf ⊢
    linear_combination hf
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

private lemma lagProj_idempotent_and_ortho :
    lagProj14 ∘ₗ lagProj14 = lagProj14 ∧ lagProj5 ∘ₗ lagProj5 = lagProj5 ∧
    lagProjM1 ∘ₗ lagProjM1 = lagProjM1 ∧ lagProjM7 ∘ₗ lagProjM7 = lagProjM7 ∧
    lagProj14 ∘ₗ lagProjM7 = 0 ∧ lagProj5 ∘ₗ lagProjM7 = 0 ∧ lagProjM1 ∘ₗ lagProjM7 = 0 ∧
    lagProjM7 ∘ₗ lagProj14 = 0 ∧ lagProjM7 ∘ₗ lagProj5 = 0 ∧ lagProjM7 ∘ₗ lagProjM1 = 0 ∧
    lagProj14 ∘ₗ lagProj5 = 0 ∧ lagProj14 ∘ₗ lagProjM1 = 0 ∧ lagProj5 ∘ₗ lagProj14 = 0 ∧
    lagProj5 ∘ₗ lagProjM1 = 0 ∧ lagProjM1 ∘ₗ lagProj14 = 0 ∧ lagProjM1 ∘ₗ lagProj5 = 0 := by
  obtain ⟨h14, h5, hm1, hm7⟩ := lagProj_eigen
  have h14' : lagProj14 ∘ₗ lagAdjOp = (14 : ℂ) • lagProj14 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans h14
  have h5' : lagProj5 ∘ₗ lagAdjOp = (5 : ℂ) • lagProj5 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans h5
  have hm1' : lagProjM1 ∘ₗ lagAdjOp = (-1 : ℂ) • lagProjM1 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans hm1
  have hm7' : lagProjM7 ∘ₗ lagAdjOp = (-7 : ℂ) • lagProjM7 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans hm7
  have o14_5 := lagProj_ortho h14' h5 (by norm_num)
  have o14_m1 := lagProj_ortho h14' hm1 (by norm_num)
  have o14_m7 := lagProj_ortho h14' hm7 (by norm_num)
  have o5_14 := lagProj_ortho h5' h14 (by norm_num)
  have o5_m1 := lagProj_ortho h5' hm1 (by norm_num)
  have o5_m7 := lagProj_ortho h5' hm7 (by norm_num)
  have om1_14 := lagProj_ortho hm1' h14 (by norm_num)
  have om1_5 := lagProj_ortho hm1' h5 (by norm_num)
  have om1_m7 := lagProj_ortho hm1' hm7 (by norm_num)
  have om7_14 := lagProj_ortho hm7' h14 (by norm_num)
  have om7_5 := lagProj_ortho hm7' h5 (by norm_num)
  have om7_m1 := lagProj_ortho hm7' hm1 (by norm_num)
  have idem : ∀ P : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ),
      P ∘ₗ (lagProj14 + lagProj5 + lagProjM1 + lagProjM7) = P := fun P ↦ by
    rw [lagProj_sum_eq_id, LinearMap.comp_id]
  refine ⟨?_, ?_, ?_, ?_, o14_m7, o5_m7, om1_m7, om7_14, om7_5, om7_m1, o14_5, o14_m1, o5_14,
    o5_m1, om1_14, om1_5⟩
  · have h := idem lagProj14
    rw [LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add, o14_5, o14_m1, o14_m7,
      add_zero, add_zero, add_zero] at h
    exact h
  · have h := idem lagProj5
    rw [LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add, o5_14, o5_m1, o5_m7,
      zero_add, add_zero, add_zero] at h
    exact h
  · have h := idem lagProjM1
    rw [LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add, om1_14, om1_5, om1_m7,
      zero_add, zero_add, add_zero] at h
    exact h
  · have h := idem lagProjM7
    rw [LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add, om7_14, om7_5, om7_m1,
      zero_add, zero_add, zero_add] at h
    exact h

private lemma trace_eq_finrank_range_of_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (P : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  let i : LinearMap.range P →ₗ[ℂ] V := (LinearMap.range P).subtype
  let q : V →ₗ[ℂ] LinearMap.range P := P.rangeRestrict
  have hiq : i ∘ₗ q = P := by ext v; rfl
  have hqi : q ∘ₗ i = LinearMap.id := by
    ext ⟨_, v, rfl⟩; exact DFunLike.congr_fun hP v
  calc LinearMap.trace ℂ V P = LinearMap.trace ℂ V (i ∘ₗ q) := by rw [hiq]
    _ = LinearMap.trace ℂ (LinearMap.range P) (q ∘ₗ i) := LinearMap.trace_comp_comm' q i
    _ = LinearMap.trace ℂ (LinearMap.range P) LinearMap.id := by rw [hqi]
    _ = (Module.finrank ℂ (LinearMap.range P) : ℂ) := LinearMap.trace_id ℂ (LinearMap.range P)

private lemma trace_restrict_eq_trace_comp_of_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (P T : V →ₗ[ℂ] V) (hP : P ∘ₗ P = P) (hcomm : T ∘ₗ P = P ∘ₗ T)
    (hinv : ∀ x ∈ LinearMap.range P, T x ∈ LinearMap.range P) :
    LinearMap.trace ℂ (LinearMap.range P) (T.restrict hinv) =
      LinearMap.trace ℂ V (T ∘ₗ P) := by
  let i : LinearMap.range P →ₗ[ℂ] V := (LinearMap.range P).subtype
  let q : V →ₗ[ℂ] LinearMap.range P := P.rangeRestrict
  have hiq : i ∘ₗ q = P := by ext v; rfl
  have hsub : T.restrict hinv = q ∘ₗ (T ∘ₗ i) := by
    ext ⟨_, v, rfl⟩
    change T (P v) = P (T (P v))
    have hPv : P (P v) = P v := DFunLike.congr_fun hP v
    calc T (P v) = T (P (P v)) := by rw [hPv]
      _ = P (T (P v)) := by rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply]
  calc LinearMap.trace ℂ (LinearMap.range P) (T.restrict hinv)
      = LinearMap.trace ℂ (LinearMap.range P) (q ∘ₗ (T ∘ₗ i)) := by rw [hsub]
    _ = LinearMap.trace ℂ V ((T ∘ₗ i) ∘ₗ q) := LinearMap.trace_comp_comm' (T ∘ₗ i) q
    _ = LinearMap.trace ℂ V (T ∘ₗ (i ∘ₗ q)) := by rw [LinearMap.comp_assoc]
    _ = LinearMap.trace ℂ V (T ∘ₗ P) := by rw [hiq]

private lemma trace_sp6F2LagRep_comp_lagDistOp (g : GLSymplecticFin 3 (ZMod 2)) (k : ℕ) :
    LinearMap.trace ℂ (LagrangianSp6 → ℂ) (sp6F2LagRep g ∘ₗ lagDistOp k) =
      (Nat.card {L : LagrangianSp6 // lagDist L (g⁻¹ • L) = k} : ℂ) := by
  classical
  let b := Pi.basisFun ℂ LagrangianSp6
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ L : LagrangianSp6,
      Matrix.diag (LinearMap.toMatrix b b (sp6F2LagRep g ∘ₗ lagDistOp k)) L =
        if lagDist L (g⁻¹ • L) = k then (1 : ℂ) else 0 := fun L ↦ by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply,
      LinearMap.comp_apply, sp6F2LagRep_apply, lagDistOp_def]
    rw [Finset.sum_eq_single L (fun L' _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
    simp [lagDist_comm]
  simp_rw [hdiag]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

private lemma trace_bmComb (c0 c1 c2 c3 : ℂ) :
    LinearMap.trace ℂ (LagrangianSp6 → ℂ) (bmComb c0 c1 c2 c3) = 135 * c0 := by
  have h1 : ∀ k, LinearMap.trace ℂ (LagrangianSp6 → ℂ) (lagDistOp k) =
      (Nat.card {L : LagrangianSp6 // lagDist L L = k} : ℂ) := fun k ↦ by
    have h := trace_sp6F2LagRep_comp_lagDistOp 1 k
    have hone : sp6F2LagRep (1 : GLSymplecticFin 3 (ZMod 2)) ∘ₗ lagDistOp k = lagDistOp k := by
      ext f L; simp
    rw [hone, inv_one] at h
    simpa [one_smul] using h
  have h0 : Nat.card {L : LagrangianSp6 // lagDist L L = 0} = 135 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun L ↦ lagDist_self L), Nat.card_eq_fintype_card,
      card_lagrangianSp6]
  have hne0 : ∀ k, k ≠ 0 → Nat.card {L : LagrangianSp6 // lagDist L L = k} = 0 := fun k hk ↦ by
    have : IsEmpty {L : LagrangianSp6 // lagDist L L = k} :=
      ⟨fun ⟨L, hL⟩ ↦ hk (hL.symm.trans (lagDist_self L))⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  simp only [bmComb, map_add, map_smul, smul_eq_mul, h1, h0, hne0 1 (by decide),
    hne0 2 (by decide), hne0 3 (by decide), Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
  ring

end BoseMesnerAlgebra

/-! ### Section 2: The $15$-dimensional irreducible representation `TauCeti.sp6F2Rep15` -/

section Rep15DefinitionAndIrreducibility

/-- The $15$-dimensional $(-7)$-eigenspace $\ker(A + 7 I) \le \mathbb{C}^{\mathcal{L}}$ of the
dual polar graph adjacency operator on the $135$ Lagrangians of $(\mathbb{F}_2^6, \omega)$. -/
noncomputable def sp6F2Rep15Space : Submodule ℂ (LagrangianSp6 → ℂ) :=
  LinearMap.ker (lagAdjOp + (7 : ℂ) • LinearMap.id)

/-- Definitional expansion of `TauCeti.sp6F2Rep15Space`. -/
theorem sp6F2Rep15Space_def :
    sp6F2Rep15Space = LinearMap.ker (lagAdjOp + (7 : ℂ) • LinearMap.id) := rfl

@[simp, grind =]
theorem mem_sp6F2Rep15Space_iff (f : LagrangianSp6 → ℂ) :
    f ∈ sp6F2Rep15Space ↔ lagAdjOp f = (-7 : ℂ) • f := by
  rw [sp6F2Rep15Space_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, neg_smul, add_eq_zero_iff_eq_neg]

private lemma sp6F2Rep15Space_eq_range_lagProjM7 :
    sp6F2Rep15Space = LinearMap.range lagProjM7 := by
  obtain ⟨h14, h5, hm1, hm7⟩ := lagProj_eigen
  have h14' : lagProj14 ∘ₗ lagAdjOp = (14 : ℂ) • lagProj14 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans h14
  have h5' : lagProj5 ∘ₗ lagAdjOp = (5 : ℂ) • lagProj5 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans h5
  have hm1' : lagProjM1 ∘ₗ lagAdjOp = (-1 : ℂ) • lagProjM1 :=
    (bmComb_comp_lagAdjOp _ _ _ _).trans hm1
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [mem_sp6F2Rep15Space_iff] at hf
    have kill : ∀ (P : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ)) (a : ℂ),
        P ∘ₗ lagAdjOp = a • P → a ≠ -7 → P f = 0 := fun P a hPa ha ↦ by
      have h1 : a • P f = (-7 : ℂ) • P f := by
        calc a • P f = (a • P) f := rfl
          _ = (P ∘ₗ lagAdjOp) f := by rw [hPa]
          _ = P (lagAdjOp f) := rfl
          _ = P ((-7 : ℂ) • f) := by rw [hf]
          _ = (-7 : ℂ) • P f := map_smul P _ _
      exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left (sub_ne_zero.mpr ha)
    have hf14 := kill lagProj14 14 h14' (by norm_num)
    have hf5 := kill lagProj5 5 h5' (by norm_num)
    have hfm1 := kill lagProjM1 (-1) hm1' (by norm_num)
    refine ⟨f, ?_⟩
    have hsum := DFunLike.congr_fun lagProj_sum_eq_id f
    simp only [LinearMap.add_apply, LinearMap.id_apply, hf14, hf5, hfm1, zero_add] at hsum
    exact hsum
  · rintro _ ⟨f, rfl⟩
    rw [mem_sp6F2Rep15Space_iff]
    exact DFunLike.congr_fun hm7 f

/-- The $15$-dimensional irreducible complex representation of $\mathrm{Sp}(6, \mathbb{F}_2)$ on
`TauCeti.sp6F2Rep15Space`. -/
noncomputable def sp6F2Rep15 :
    Representation ℂ (GLSymplecticFin 3 (ZMod 2)) sp6F2Rep15Space :=
  sp6F2LagRep.subrepresentation sp6F2Rep15Space fun g f hf ↦ by
    rw [Submodule.mem_comap, mem_sp6F2Rep15Space_iff]
    rw [mem_sp6F2Rep15Space_iff] at hf
    calc lagAdjOp (sp6F2LagRep g f) = (lagAdjOp ∘ₗ sp6F2LagRep g) f := rfl
      _ = (sp6F2LagRep g ∘ₗ lagAdjOp) f := by rw [lagDistOp_comm_sp6F2LagRep]
      _ = sp6F2LagRep g ((-7 : ℂ) • f) := by rw [LinearMap.comp_apply, hf]
      _ = (-7 : ℂ) • sp6F2LagRep g f := map_smul _ _ _

/-- Definitional expansion of `TauCeti.sp6F2Rep15`. -/
theorem sp6F2Rep15_def (g : GLSymplecticFin 3 (ZMod 2)) (f : sp6F2Rep15Space) :
    (sp6F2Rep15 g f : LagrangianSp6 → ℂ) = sp6F2LagRep g f.1 := rfl

@[simp, grind =]
theorem coe_sp6F2Rep15_apply (g : GLSymplecticFin 3 (ZMod 2)) (f : sp6F2Rep15Space)
    (L : LagrangianSp6) : (sp6F2Rep15 g f : LagrangianSp6 → ℂ) L = f.1 (g⁻¹ • L) := rfl

/-- Exact dimension of `TauCeti.sp6F2Rep15`: $\dim_{\mathbb{C}} U = 15$. -/
theorem finrank_sp6F2Rep15 : Module.finrank ℂ sp6F2Rep15Space = 15 := by
  have htr := trace_eq_finrank_range_of_idempotent lagProjM7 lagProj_idempotent_and_ortho.2.2.2.1
  rw [← sp6F2Rep15Space_eq_range_lagProjM7, lagProjM7, trace_bmComb] at htr
  have h15 : (Module.finrank ℂ sp6F2Rep15Space : ℂ) = (15 : ℕ) := by
    rw [← htr]; norm_num
  exact Nat.cast_injective h15

/-- Non-vacuity witness: the carrier `TauCeti.sp6F2Rep15Space` is nontrivial. -/
instance instNontrivialSp6F2Rep15Space : Nontrivial sp6F2Rep15Space :=
  Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_sp6F2Rep15]; omega)

private def sp6F2LagRepEndSubmodule :
    Submodule ℂ ((LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ)) where
  carrier := {T | ∀ g : GLSymplecticFin 3 (ZMod 2), T ∘ₗ sp6F2LagRep g = sp6F2LagRep g ∘ₗ T}
  zero_mem' _ := by simp
  add_mem' {T₁ T₂} h₁ h₂ g := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, h₁ g, h₂ g]
  smul_mem' c {T} h g := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, h g]

private lemma exists_inj_sp6F2LagRepEnd_fin4 :
    ∃ Φ : sp6F2LagRepEndSubmodule →ₗ[ℂ] (Fin 4 → ℂ), Function.Injective Φ := by
  choose Lrep Mrep hrep using exists_lagrangian_pair_at_dist
  let Φ : sp6F2LagRepEndSubmodule →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun T k ↦ T.1 (Pi.single (Mrep k) 1) (Lrep k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨Φ, ?_⟩
  rw [injective_iff_map_eq_zero]; intro T hT
  refine Subtype.ext (LinearMap.ext fun f ↦ funext fun L₁ ↦ ?_)
  have hf : f = ∑ L₂ : LagrangianSp6, f L₂ • Pi.single L₂ (1 : ℂ) := by
    ext L; simp [Pi.single_apply]
  rw [hf, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun L₂ _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hd_lt : lagDist L₁ L₂ < 4 := Nat.lt_succ_of_le (lagDist_le_three L₁ L₂)
  let k : Fin 4 := ⟨lagDist L₁ L₂, hd_lt⟩
  obtain ⟨g, hg1, hg2⟩ := exists_sp6_smul_pair_eq (hrep k) (L₁ := Lrep k) (L₂ := Mrep k)
    (M₁ := L₁) (M₂ := L₂)
  have hsingle : sp6F2LagRep g (Pi.single (Mrep k) (1 : ℂ)) = Pi.single L₂ 1 := by
    ext L; simp only [sp6F2LagRep_apply, Pi.single_apply]
    rw [← hg2]; simp [inv_smul_eq_iff]
  have hval : T.1 (Pi.single L₂ 1) L₁ = 0 := by
    calc T.1 (Pi.single L₂ 1) L₁
        = T.1 (sp6F2LagRep g (Pi.single (Mrep k) 1)) L₁ := by rw [hsingle]
      _ = (T.1 ∘ₗ sp6F2LagRep g) (Pi.single (Mrep k) 1) L₁ := rfl
      _ = (sp6F2LagRep g ∘ₗ T.1) (Pi.single (Mrep k) 1) L₁ := by rw [T.2 g]
      _ = T.1 (Pi.single (Mrep k) 1) (g⁻¹ • L₁) := rfl
      _ = T.1 (Pi.single (Mrep k) 1) (Lrep k) := by rw [← hg1, inv_smul_smul]
      _ = Φ T k := rfl
      _ = 0 := congrFun hT k
  rw [hval, mul_zero]

private lemma exists_equivariant_proj_subrep (W : Subrepresentation sp6F2Rep15) :
    ∃ π : sp6F2Rep15Space →ₗ[ℂ] sp6F2Rep15Space,
      (∀ h : GLSymplecticFin 3 (ZMod 2), π ∘ₗ sp6F2Rep15 h = sp6F2Rep15 h ∘ₗ π) ∧
      (∀ x, π x ∈ W.toSubmodule) ∧
      (∀ x ∈ W.toSubmodule, π x = x) := by
  let _ : Fintype (GLSymplecticFin 3 (ZMod 2)) := Fintype.ofFinite _
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W.toSubmodule
  let π₀ : sp6F2Rep15Space →ₗ[ℂ] sp6F2Rep15Space :=
    W.toSubmodule.subtype ∘ₗ Submodule.projectionOnto W.toSubmodule W' hcompl
  have hπ₀_mem : ∀ x, π₀ x ∈ W.toSubmodule := fun x ↦
    (Submodule.projectionOnto _ _ hcompl x).2
  have hπ₀_fix : ∀ x ∈ W.toSubmodule, π₀ x = x := fun x hx ↦
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)
  have hGcard_ne : (Fintype.card (GLSymplecticFin 3 (ZMod 2)) : ℂ) ≠ 0 := by
    have hcard : Fintype.card (GLSymplecticFin 3 (ZMod 2)) = 1451520 := by
      rw [← Nat.card_eq_fintype_card]; exact natCard_glSymplecticFin_three_zmod_two
    rw [hcard]; norm_num
  let π : sp6F2Rep15Space →ₗ[ℂ] sp6F2Rep15Space :=
    ((Fintype.card (GLSymplecticFin 3 (ZMod 2)) : ℂ)⁻¹) •
      ∑ g : GLSymplecticFin 3 (ZMod 2), sp6F2Rep15 g ∘ₗ π₀ ∘ₗ sp6F2Rep15 g⁻¹
  refine ⟨π, ?_, ?_, ?_⟩
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simp only [π, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹)
      (fun g ↦ sp6F2Rep15 g (π₀ (sp6F2Rep15 g⁻¹ (sp6F2Rep15 h v))))
      (fun g ↦ sp6F2Rep15 h (sp6F2Rep15 g (π₀ (sp6F2Rep15 g⁻¹ v)))) fun g ↦ ?_
    change sp6F2Rep15 g (π₀ (sp6F2Rep15 g⁻¹ (sp6F2Rep15 h v))) =
      sp6F2Rep15 h (sp6F2Rep15 (h⁻¹ * g) (π₀ (sp6F2Rep15 (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (sp6F2Rep15 h), ← map_mul, mul_inv_cancel_left,
      _root_.mul_inv_rev, inv_inv, ← mul_apply_eq_comp (sp6F2Rep15 g⁻¹), ← map_mul]
  · intro x
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦
      W.apply_mem_toSubmodule g (hπ₀_mem _))
  · intro x hx
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : GLSymplecticFin 3 (ZMod 2),
        sp6F2Rep15 g (π₀ (sp6F2Rep15 g⁻¹ x)) = x := fun g ↦ by
      rw [hπ₀_fix _ (W.apply_mem_toSubmodule g⁻¹ hx), ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, one_apply_eq_self]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hGcard_ne, one_smul]

private lemma not_five_diag_of_inj_fin4
    {V : Type*} [AddCommGroup V] [Module ℂ V] {E : Submodule ℂ (V →ₗ[ℂ] V)}
    (Φ : E →ₗ[ℂ] (Fin 4 → ℂ)) (hΦ : Function.Injective Φ)
    (T₀ T₁ T₂ T₃ T₄ : E) (v₀ v₁ v₂ v₃ v₄ : V)
    (h00 : T₀.1 v₀ = v₀) (h11 : T₁.1 v₁ = v₁) (h22 : T₂.1 v₂ = v₂)
    (h33 : T₃.1 v₃ = v₃) (h44 : T₄.1 v₄ = v₄)
    (h01 : T₀.1 v₁ = 0) (h02 : T₀.1 v₂ = 0) (h03 : T₀.1 v₃ = 0) (h04 : T₀.1 v₄ = 0)
    (h10 : T₁.1 v₀ = 0) (h12 : T₁.1 v₂ = 0) (h13 : T₁.1 v₃ = 0) (h14 : T₁.1 v₄ = 0)
    (h20 : T₂.1 v₀ = 0) (h21 : T₂.1 v₁ = 0) (h23 : T₂.1 v₃ = 0) (h24 : T₂.1 v₄ = 0)
    (h30 : T₃.1 v₀ = 0) (h31 : T₃.1 v₁ = 0) (h32 : T₃.1 v₂ = 0) (h34 : T₃.1 v₄ = 0)
    (h40 : T₄.1 v₀ = 0) (h41 : T₄.1 v₁ = 0) (h42 : T₄.1 v₂ = 0) (h43 : T₄.1 v₃ = 0)
    (hv0 : v₀ ≠ 0) (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (hv3 : v₃ ≠ 0) (hv4 : v₄ ≠ 0) :
    False := by
  let fam : Fin 5 → E := ![T₀, T₁, T₂, T₃, T₄]
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval : ∀ v : V,
        c 0 • T₀.1 v + c 1 • T₁.1 v + c 2 • T₂.1 v + c 3 • T₃.1 v + c 4 • T₄.1 v = 0 := by
      intro v
      have h0 : (∑ i : Fin 5, c i • (fam i).1) v = 0 := by
        have hsum : (∑ i : Fin 5, c i • (fam i).1) = 0 := by
          simpa using congrArg Subtype.val hc
        rw [hsum, LinearMap.zero_apply]
      simpa [fam, Fin.sum_univ_five, LinearMap.sum_apply, LinearMap.smul_apply, add_assoc] using h0
    have hc0 : c 0 = 0 := by
      have h := hval v₀
      rw [h00, h10, h20, h30, h40] at h
      simp only [smul_zero, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv0
    have hc1 : c 1 = 0 := by
      have h := hval v₁
      rw [h01, h11, h21, h31, h41] at h
      simp only [smul_zero, zero_add, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv1
    have hc2 : c 2 = 0 := by
      have h := hval v₂
      rw [h02, h12, h22, h32, h42] at h
      simp only [smul_zero, zero_add, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv2
    have hc3 : c 3 = 0 := by
      have h := hval v₃
      rw [h03, h13, h23, h33, h43] at h
      simp only [smul_zero, zero_add, add_zero] at h
      exact (smul_eq_zero.mp h).resolve_right hv3
    have hc4 : c 4 = 0 := by
      have h := hval v₄
      rw [h04, h14, h24, h34, h44] at h
      simp only [smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hv4
    intro i; fin_cases i <;> assumption
  have hli' : LinearIndependent ℂ (Φ ∘ fam) :=
    hli.map' Φ (LinearMap.ker_eq_bot.mpr hΦ)
  have h5le := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at h5le
  omega

private noncomputable def lagProjM7ToRep15 : (LagrangianSp6 → ℂ) →ₗ[ℂ] sp6F2Rep15Space :=
  lagProjM7.codRestrict sp6F2Rep15Space fun f ↦
    sp6F2Rep15Space_eq_range_lagProjM7.symm ▸ ⟨f, rfl⟩

private lemma coe_lagProjM7ToRep15 (f : LagrangianSp6 → ℂ) :
    (lagProjM7ToRep15 f : LagrangianSp6 → ℂ) = lagProjM7 f := rfl

private lemma lagProjM7ToRep15_comm (g : GLSymplecticFin 3 (ZMod 2)) :
    lagProjM7ToRep15 ∘ₗ sp6F2LagRep g = sp6F2Rep15 g ∘ₗ lagProjM7ToRep15 := by
  have hcomm : lagProjM7 ∘ₗ sp6F2LagRep g = sp6F2LagRep g ∘ₗ lagProjM7 :=
    bmComb_comm_sp6F2LagRep (1 / 9) (-1 / 18) (1 / 36) (-1 / 72) g
  exact LinearMap.ext fun f ↦ Subtype.ext (DFunLike.congr_fun hcomm f)

private lemma lagProj_mem_end :
    lagProj14 ∈ sp6F2LagRepEndSubmodule ∧ lagProj5 ∈ sp6F2LagRepEndSubmodule ∧
    lagProjM1 ∈ sp6F2LagRepEndSubmodule ∧ lagProjM7 ∈ sp6F2LagRepEndSubmodule :=
  ⟨fun g ↦ bmComb_comm_sp6F2LagRep (1 / 135) (1 / 135) (1 / 135) (1 / 135) g,
    fun g ↦ bmComb_comm_sp6F2LagRep (7 / 27) (5 / 54) (1 / 108) (-7 / 216) g,
    fun g ↦ bmComb_comm_sp6F2LagRep (28 / 45) (-2 / 45) (-2 / 45) (7 / 180) g,
    fun g ↦ bmComb_comm_sp6F2LagRep (1 / 9) (-1 / 18) (1 / 36) (-1 / 72) g⟩

private lemma exists_nonzero_lagProj :
    (∃ v, lagProjM1 v ≠ 0) ∧ (∃ v, lagProj5 v ≠ 0) ∧ (∃ v, lagProj14 v ≠ 0) := by
  have hnz : ∀ (P : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ)),
      LinearMap.trace ℂ (LagrangianSp6 → ℂ) P ≠ 0 → ∃ v, P v ≠ 0 := fun P htr ↦ by
    by_contra h0; push Not at h0
    have hP0 : P = 0 := LinearMap.ext h0
    rw [hP0, map_zero] at htr; exact htr rfl
  refine ⟨hnz lagProjM1 (by rw [lagProjM1, trace_bmComb]; norm_num),
    hnz lagProj5 (by rw [lagProj5, trace_bmComb]; norm_num),
    hnz lagProj14 (by rw [lagProj14, trace_bmComb]; norm_num)⟩

private lemma lagProj_on_rep15 (y : sp6F2Rep15Space) :
    lagProjM7ToRep15 y.1 = y ∧ lagProjM7 y.1 = y.1 ∧ lagProjM1 y.1 = 0 ∧
      lagProj5 y.1 = 0 ∧ lagProj14 y.1 = 0 := by
  obtain ⟨_, _, _, hpm7, o14_m7, o5_m7, om1_m7, _⟩ := lagProj_idempotent_and_ortho
  obtain ⟨v, hv⟩ : y.1 ∈ LinearMap.range lagProjM7 := by
    rw [← sp6F2Rep15Space_eq_range_lagProjM7]; exact y.2
  have hPm7y : lagProjM7 y.1 = y.1 := by rw [← hv]; exact DFunLike.congr_fun hpm7 v
  refine ⟨Subtype.ext hPm7y, hPm7y, ?_, ?_, ?_⟩
  · rw [← hv]; exact DFunLike.congr_fun om1_m7 v
  · rw [← hv]; exact DFunLike.congr_fun o5_m7 v
  · rw [← hv]; exact DFunLike.congr_fun o14_m7 v

private lemma sp6F2Rep15_not_proper_subrep (W : Subrepresentation sp6F2Rep15)
    (hWbot : W ≠ ⊥) (hWtop : W ≠ ⊤) : False := by
  obtain ⟨Φ, hΦ⟩ := exists_inj_sp6F2LagRepEnd_fin4
  have hWsub_bot : W.toSubmodule ≠ ⊥ := fun h ↦ hWbot (Subrepresentation.ext h)
  have hWsub_top : W.toSubmodule ≠ ⊤ := fun h ↦ hWtop (Subrepresentation.ext h)
  obtain ⟨π, hπ_comm, hπ_mem, hπ_fix⟩ := exists_equivariant_proj_subrep W
  obtain ⟨hp14, hp5, hpm1, _, _, _, _, om7_14, om7_5, om7_m1,
    o14_5, o14_m1, o5_14, o5_m1, om1_14, om1_5⟩ := lagProj_idempotent_and_ortho
  obtain ⟨hP14E, hP5E, hPm1E, hPm7E⟩ := lagProj_mem_end
  obtain ⟨⟨v_m1, hvm1⟩, ⟨v_5, hv5⟩, ⟨v_14, hv14⟩⟩ := exists_nonzero_lagProj
  let Q₁ : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ) :=
    sp6F2Rep15Space.subtype ∘ₗ π ∘ₗ lagProjM7ToRep15
  let Q₂ : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ) := lagProjM7 - Q₁
  have hQ₁_apply : ∀ f, Q₁ f = (π (lagProjM7ToRep15 f) : LagrangianSp6 → ℂ) := fun _ ↦ rfl
  have hQ₁E : Q₁ ∈ sp6F2LagRepEndSubmodule := fun g ↦ LinearMap.ext fun f ↦ by
    simp only [LinearMap.comp_apply, hQ₁_apply]
    have hq' := DFunLike.congr_fun (lagProjM7ToRep15_comm g) f
    have hπ' := DFunLike.congr_fun (hπ_comm g) (lagProjM7ToRep15 f)
    simp only [LinearMap.comp_apply] at hq' hπ'
    rw [hq', hπ']; rfl
  have hQ₂E : Q₂ ∈ sp6F2LagRepEndSubmodule := sp6F2LagRepEndSubmodule.sub_mem hPm7E hQ₁E
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWsub_bot
  obtain ⟨hqw, hPm7w, hm1w, h5w, h14w⟩ := lagProj_on_rep15 w
  have hQ1w : Q₁ w.1 = w.1 := by rw [hQ₁_apply, hqw, hπ_fix w hwW]
  have hQ2w : Q₂ w.1 = 0 := by simp only [Q₂, LinearMap.sub_apply, hPm7w, hQ1w, sub_self]
  obtain ⟨u, huW⟩ : ∃ u : sp6F2Rep15Space, u ∉ W.toSubmodule := by
    by_contra hall; push Not at hall
    exact hWsub_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let z : sp6F2Rep15Space := u - π u
  have hz0 : z ≠ 0 := fun h ↦ huW (by
    have heq : u = π u := sub_eq_zero.mp h; rw [heq]; exact hπ_mem u)
  have hπz : π z = 0 := by rw [map_sub, hπ_fix (π u) (hπ_mem u), sub_self]
  obtain ⟨hqz, hPm7z, hm1z, h5z, h14z⟩ := lagProj_on_rep15 z
  have hQ1z : Q₁ z.1 = 0 := by rw [hQ₁_apply, hqz, hπz]; rfl
  have hQ2z : Q₂ z.1 = z.1 := by simp only [Q₂, LinearMap.sub_apply, hPm7z, hQ1z, sub_zero]
  have hQ1_kill : ∀ (P : (LagrangianSp6 → ℂ) →ₗ[ℂ] (LagrangianSp6 → ℂ)),
      lagProjM7 ∘ₗ P = 0 → ∀ v, Q₁ (P v) = 0 ∧ Q₂ (P v) = 0 := fun P h0 v ↦ by
    have hPm7 : lagProjM7 (P v) = 0 := DFunLike.congr_fun h0 v
    have hq0 : lagProjM7ToRep15 (P v) = 0 := Subtype.ext hPm7
    have hQ1 : Q₁ (P v) = 0 := by rw [hQ₁_apply, hq0, map_zero]; rfl
    exact ⟨hQ1, by simp only [Q₂, LinearMap.sub_apply, hPm7, hQ1, sub_self]⟩
  obtain ⟨hQ1_m1, hQ2_m1⟩ := hQ1_kill lagProjM1 om7_m1 v_m1
  obtain ⟨hQ1_5, hQ2_5⟩ := hQ1_kill lagProj5 om7_5 v_5
  obtain ⟨hQ1_14, hQ2_14⟩ := hQ1_kill lagProj14 om7_14 v_14
  exact not_five_diag_of_inj_fin4 Φ hΦ
    ⟨Q₁, hQ₁E⟩ ⟨Q₂, hQ₂E⟩ ⟨lagProjM1, hPm1E⟩ ⟨lagProj5, hP5E⟩ ⟨lagProj14, hP14E⟩
    w.1 z.1 (lagProjM1 v_m1) (lagProj5 v_5) (lagProj14 v_14)
    hQ1w hQ2z (DFunLike.congr_fun hpm1 v_m1) (DFunLike.congr_fun hp5 v_5)
    (DFunLike.congr_fun hp14 v_14)
    hQ1z hQ1_m1 hQ1_5 hQ1_14 hQ2w hQ2_m1 hQ2_5 hQ2_14
    hm1w hm1z (DFunLike.congr_fun om1_5 v_5) (DFunLike.congr_fun om1_14 v_14)
    h5w h5z (DFunLike.congr_fun o5_m1 v_m1) (DFunLike.congr_fun o5_14 v_14)
    h14w h14z (DFunLike.congr_fun o14_m1 v_m1) (DFunLike.congr_fun o14_5 v_5)
    (fun h ↦ hw0 (Subtype.ext h)) (fun h ↦ hz0 (Subtype.ext h)) hvm1 hv5 hv14

/-- **Irreducibility of `TauCeti.sp6F2Rep15`**: the $15$-dimensional representation on
`TauCeti.sp6F2Rep15Space` is irreducible (`Representation.IsIrreducible`). -/
theorem isIrreducible_sp6F2Rep15 : Representation.IsIrreducible sp6F2Rep15 :=
  { toNontrivial := by
      refine ⟨⊥, ⊤, fun h ↦ ?_⟩
      have hsub : (⊥ : Submodule ℂ sp6F2Rep15Space) = ⊤ :=
        congrArg Subrepresentation.toSubmodule h
      have h0 : Module.finrank ℂ sp6F2Rep15Space = 0 := by
        rw [← finrank_top (R := ℂ) (M := sp6F2Rep15Space), ← hsub, finrank_bot]
      rw [finrank_sp6F2Rep15] at h0; omega
    eq_bot_or_eq_top := fun W ↦ by
      by_contra hne
      push Not at hne
      exact sp6F2Rep15_not_proper_subrep W hne.1 hne.2 }

/-- `TauCeti.sp6F2Rep15` has trivial group invariants ($U^G = 0$). -/
@[simp]
theorem invariants_sp6F2Rep15 : sp6F2Rep15.invariants = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  by_contra hv0
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (h ▸ Submodule.zero_mem _)
  let W : Subrepresentation sp6F2Rep15 :=
    { toSubmodule := Submodule.span ℂ ({v} : Set sp6F2Rep15Space)
      apply_mem_toSubmodule := fun g x hx ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [map_smul, (Representation.mem_invariants sp6F2Rep15 v).mp hv g]
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl) }
  rcases isIrreducible_sp6F2Rep15.eq_bot_or_eq_top W with hbot | htop
  · have hWbot : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have hmem : v ∈ W.toSubmodule := Submodule.subset_span rfl
    rw [hWbot] at hmem
    exact hv0 hmem
  · have hWtop : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
    have hdim : Module.finrank ℂ sp6F2Rep15Space = 1 := by
      rw [← finrank_top (R := ℂ) (M := sp6F2Rep15Space), ← hWtop]
      exact finrank_span_singleton hv_ne
    rw [finrank_sp6F2Rep15] at hdim; omega

/-- The contragredient representation `TauCeti.sp6F2Rep15.dual` has trivial group invariants
($(U^*)^G = 0$). -/
@[simp]
theorem dual_invariants_sp6F2Rep15 : sp6F2Rep15.dual.invariants = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ
  by_contra hφ0
  let W : Subrepresentation sp6F2Rep15 :=
    { toSubmodule := LinearMap.ker φ
      apply_mem_toSubmodule := fun g x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        have hinv := (Representation.mem_invariants sp6F2Rep15.dual φ).mp hφ g⁻¹
        have happ := LinearMap.congr_fun hinv x
        change φ (sp6F2Rep15 g⁻¹⁻¹ x) = φ x at happ
        rw [inv_inv] at happ; rw [happ, hx] }
  rcases isIrreducible_sp6F2Rep15.eq_bot_or_eq_top W with hbot | htop
  · have hker : LinearMap.ker φ = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, finrank_sp6F2Rep15] at hrn
    have hle1 : Module.finrank ℂ (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_self ℂ)
    omega
  · have hker : LinearMap.ker φ = ⊤ := congrArg Subrepresentation.toSubmodule htop
    exact hφ0 ((Submodule.mem_bot ℂ).mpr (LinearMap.ker_eq_top.mp hker))

/-- Group-invariant codimension of `TauCeti.sp6F2Rep15`: $\mathrm{codim}(U^G) = 15$. -/
@[simp]
theorem groupFixedCodim_sp6F2Rep15 : sp6F2Rep15.groupFixedCodim = 15 := by
  rw [Representation.groupFixedCodim_def, invariants_sp6F2Rep15, finrank_bot, finrank_sp6F2Rep15]

/-- Dual group-invariant codimension of `TauCeti.sp6F2Rep15`: $\mathrm{codim}((U^*)^G) = 15$. -/
@[simp]
theorem dualGroupFixedCodim_sp6F2Rep15 : sp6F2Rep15.dualGroupFixedCodim = 15 := by
  rw [Representation.dualGroupFixedCodim_def, Representation.groupFixedCodim_def,
    dual_invariants_sp6F2Rep15, finrank_bot, Subspace.dual_finrank_eq, finrank_sp6F2Rep15]

end Rep15DefinitionAndIrreducibility

/-! ### Section 3: Class-2B fixed-point codimension and Scott non-generation theorem -/

section Class2BFixedCodimAndScott

private lemma sp6F2Class2BRep_inv : sp6F2Class2BRep⁻¹ = sp6F2Class2BRep :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using sp6F2Class2BRep_sq)

private lemma sp6F2Class2BRep_lagDist_cases (L : LagrangianSp6) :
    (L.1 ⊓ sp6F2Class2BImSubspace ≠ ⊥ → lagDist L (sp6F2Class2BRep • L) = 0) ∧
    (L.1 ⊓ sp6F2Class2BImSubspace = ⊥ → lagDist L (sp6F2Class2BRep • L) = 2) := by
  set W := sp6F2Class2BImSubspace
  have hWdim : Module.finrank (ZMod 2) W = 2 := finrank_sp6F2Class2BImSubspace
  have hmul : ∀ x : Fin 6 → ZMod 2,
      sp6Mat sp6F2Class2BRep *ᵥ x = x + sp6DispLin sp6F2Class2BRep x := fun x ↦ by
    ext i
    simp only [sp6DispLin_apply, Pi.add_apply]
    have h2 : (x i : ZMod 2) + (sp6Mat sp6F2Class2BRep *ᵥ x) i + x i =
        (sp6Mat sp6F2Class2BRep *ᵥ x) i := by
      rw [add_comm (x i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [add_comm ((sp6Mat sp6F2Class2BRep *ᵥ x) i) (x i), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  constructor
  · intro hne
    rw [lagDist_eq_zero_iff]
    refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
      (sp6_map_finrank sp6F2Class2BRep L.1)).symm
    change L.1.map (sp6Mat sp6F2Class2BRep).mulVecLin ≤ L.1
    obtain ⟨w₁, hw₁mem, hw₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hW_sdiff := natCard_sdiff_submodules (U := W)
      (W := Submodule.span (ZMod 2) ({w₁} : Set (Fin 6 → ZMod 2)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁mem.2))
    rw [hWdim, finrank_span_singleton hw₁0] at hW_sdiff
    obtain ⟨⟨w₂, hw₂W, hw₂not⟩⟩ :=
      Nat.card_pos_iff.mp (by rw [hW_sdiff]; norm_num : 0 < Nat.card _)
    have hli : LinearIndependent (ZMod 2) ![w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hsum : c 0 • w₁ + c 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h01 (c 0) with h0 | h0 <;> rcases h01 (c 1) with h1 | h1
      · fin_cases i <;> assumption
      · rw [h0, h1, zero_smul, one_smul, zero_add] at hsum
        exact absurd (hsum ▸ mem_span_singleton_zmod_two.mpr (Or.inl rfl)) hw₂not
      · rw [h0, h1, one_smul, zero_smul, add_zero] at hsum; exact absurd hsum hw₁0
      · rw [h0, h1, one_smul, one_smul] at hsum
        have heq : w₂ = w₁ := funext fun k ↦ (CharTwo.add_eq_zero.mp (congrFun hsum k)).symm
        exact absurd (heq ▸ mem_span_singleton_zmod_two.mpr (Or.inr rfl)) hw₂not
    rintro _ ⟨x, hxL, rfl⟩
    rw [Matrix.mulVecLin_apply, hmul x, sp6F2Class2B_disp_of_basis hw₁mem.2 hw₂W hli x]
    have hxw1 : sp6F2Bilin x w₁ = 0 :=
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp L.2.2 x hxL w₁ hw₁mem.1
    rw [hxw1, zero_smul, add_zero]
    exact Submodule.add_mem _ hxL (Submodule.smul_mem _ _ hw₁mem.1)
  · intro hbot
    have hinf : L.1 ⊓ (sp6F2Class2BRep • L).1 = L.1 ⊓ sp6F2Bilin.orthogonal W := by
      ext x
      simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
      refine ⟨fun ⟨hxL, hxG⟩ ↦ ⟨hxL, fun w hw ↦ ?_⟩, fun ⟨hxL, hxorth⟩ ↦ ⟨hxL, ?_⟩⟩
      · obtain ⟨y, hyL, hyx⟩ := hxG
        have hxG' : sp6Mat sp6F2Class2BRep *ᵥ x ∈ L.1 := by
          have hmat : sp6Mat sp6F2Class2BRep * sp6Mat sp6F2Class2BRep = 1 :=
            sp6F2Class2BMatrix_mul_self
          have h1 : sp6Mat sp6F2Class2BRep *ᵥ x = y := by
            rw [← hyx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
          rwa [h1]
        have hdisp_L : sp6DispLin sp6F2Class2BRep x ∈ L.1 := by
          have h1 := Submodule.add_mem L.1 hxL hxG'
          rw [hmul x] at h1
          have h2 : x + (x + sp6DispLin sp6F2Class2BRep x) = sp6DispLin sp6F2Class2BRep x := by
            ext k
            simp only [Pi.add_apply]
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          rwa [h2] at h1
        have hdisp_W : sp6DispLin sp6F2Class2BRep x ∈ W := ⟨x, rfl⟩
        have hdisp0 : sp6DispLin sp6F2Class2BRep x = 0 := by
          have hmem : sp6DispLin sp6F2Class2BRep x ∈ (⊥ : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
            hbot ▸ ⟨hdisp_L, hdisp_W⟩
          exact (Submodule.mem_bot (ZMod 2)).mp hmem
        obtain ⟨wb, hwb_li, _, hwb_disp⟩ := exists_basis_sp6F2Class2BImSubspace
        have hsum0 : sp6F2Bilin x (wb 1) • wb 0 + sp6F2Bilin x (wb 0) • wb 1 = 0 := by
          rw [← hwb_disp x, hdisp0]
        have hcoef := Fintype.linearIndependent_iff.mp hwb_li
          ![sp6F2Bilin x (wb 1), sp6F2Bilin x (wb 0)] (by simpa [Fin.sum_univ_two] using hsum0)
        have hspanW : Submodule.span (ZMod 2) (Set.range wb) = W := by
          have hdim2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range wb)) = 2 := by
            rw [finrank_span_eq_card hwb_li, Fintype.card_fin]
          have hle : W ≤ Submodule.span (ZMod 2) (Set.range wb) := by
            rintro _ ⟨v, rfl⟩; rw [hwb_disp v]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          exact (Submodule.eq_of_le_of_finrank_eq hle (hWdim.trans hdim2.symm)).symm
        rw [← hspanW] at hw
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [map_smul, LinearMap.smul_apply, ha, smul_zero]) hw
        rcases hz with ⟨i, rfl⟩; fin_cases i
        · rw [sp6F2Bilin_comm]; exact hcoef 1
        · rw [sp6F2Bilin_comm]; exact hcoef 0
      · refine ⟨x, hxL, ?_⟩
        obtain ⟨wb, hwb_li, _, hwb_disp⟩ := exists_basis_sp6F2Class2BImSubspace
        have hspanW : Submodule.span (ZMod 2) (Set.range wb) = W := by
          have hdim2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range wb)) = 2 := by
            rw [finrank_span_eq_card hwb_li, Fintype.card_fin]
          have hle : W ≤ Submodule.span (ZMod 2) (Set.range wb) := by
            rintro _ ⟨v, rfl⟩; rw [hwb_disp v]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
          exact (Submodule.eq_of_le_of_finrank_eq hle (hWdim.trans hdim2.symm)).symm
        have hleW : ∀ i, wb i ∈ W := fun i ↦ hspanW ▸ Submodule.subset_span ⟨i, rfl⟩
        rw [Matrix.mulVecLin_apply, hmul x, hwb_disp x,
          sp6F2Bilin_comm x (wb 1), hxorth _ (hleW 1),
          sp6F2Bilin_comm x (wb 0), hxorth _ (hleW 0)]
        simp
    have hdim1 : Module.finrank (ZMod 2) ((L.1 ⊓ sp6F2Bilin.orthogonal W :
        Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 1 := by
      have heq : L.1 ⊓ sp6F2Bilin.orthogonal W = sp6F2Bilin.orthogonal (L.1 ⊔ W) := by
        rw [sp6_orthogonal_sup, lagrangianSp6_orthogonal_eq L]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq L.1 W
      rw [hbot, finrank_bot, add_zero, L.2.1, hWdim] at hsup
      rw [heq, finrank_orthogonal_sp6, hsup]
    rw [lagDist_def, hinf, hdim1]

private lemma card_sp6F2Class2BRep_lagDist :
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 0} = 39 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 1} = 0 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 2} = 96 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 3} = 0 := by
  classical
  set W : IsotropicPlaneSp6 :=
    ⟨sp6F2Class2BImSubspace, finrank_sp6F2Class2BImSubspace,
      isTotallyIsotropic_sp6F2Class2BImSubspace⟩
  have h1 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 1} = 0 := by
    have : IsEmpty {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 1} :=
      ⟨fun ⟨L, hL⟩ ↦ by
        by_cases h : L.1 ⊓ W.1 = ⊥
        · have := (sp6F2Class2BRep_lagDist_cases L).2 h; omega
        · have := (sp6F2Class2BRep_lagDist_cases L).1 h; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have h3 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 3} = 0 := by
    have : IsEmpty {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 3} :=
      ⟨fun ⟨L, hL⟩ ↦ by
        by_cases h : L.1 ⊓ W.1 = ⊥
        · have := (sp6F2Class2BRep_lagDist_cases L).2 h; omega
        · have := (sp6F2Class2BRep_lagDist_cases L).1 h; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have h0_iff : ∀ L : LagrangianSp6,
      lagDist L (sp6F2Class2BRep • L) = 0 ↔ L.1 ⊓ W.1 ≠ ⊥ := fun L ↦
    ⟨fun h hbot ↦ by have := (sp6F2Class2BRep_lagDist_cases L).2 hbot; omega,
      (sp6F2Class2BRep_lagDist_cases L).1⟩
  have h2_iff : ∀ L : LagrangianSp6,
      lagDist L (sp6F2Class2BRep • L) = 2 ↔ L.1 ⊓ W.1 = ⊥ := fun L ↦
    ⟨fun h ↦ by by_contra hne; have := (sp6F2Class2BRep_lagDist_cases L).1 hne; omega,
      (sp6F2Class2BRep_lagDist_cases L).2⟩
  have h0 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 0} = 39 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight h0_iff)]
    let sAll := Finset.univ.filter (fun L : LagrangianSp6 ↦ L.1 ⊓ W.1 ≠ ⊥)
    let s2 := Finset.univ.filter (fun L : LagrangianSp6 ↦ W.1 ≤ L.1)
    let s1 := Finset.univ.filter (fun L : LagrangianSp6 ↦ L.1 ⊓ W.1 ≠ ⊥ ∧ ¬ W.1 ≤ L.1)
    have hdisj : Disjoint s2 s1 := Finset.disjoint_left.mpr fun L hL2 hL1 ↦
      (Finset.mem_filter.mp hL1).2.2 (Finset.mem_filter.mp hL2).2
    have hunion : sAll = s2 ∪ s1 := by
      ext L; simp only [sAll, s2, s1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · intro h; exact if hW : W.1 ≤ L.1 then Or.inl hW else Or.inr ⟨h, hW⟩
      · rintro (hW | ⟨h, _⟩)
        · intro hbot; rw [inf_eq_right.mpr hW] at hbot
          have := W.2.1; rw [hbot, finrank_bot] at this; omega
        · exact h
    have hs2 : s2.card = 3 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_lagrangian_containing_plane W
    have hs1 : s1.card = 36 := by
      let Wnz := {v : Fin 6 → ZMod 2 // v ∈ W.1 ∧ v ≠ 0}
      have hWnz : Nat.card Wnz = 3 := by
        calc Nat.card Wnz = 2 ^ Module.finrank (ZMod 2) W.1 - 1 :=
              natCard_nonzero_mem_submodule W.1
          _ = 3 := by rw [W.2.1]; norm_num
      let f : {L : LagrangianSp6 // L.1 ⊓ W.1 ≠ ⊥ ∧ ¬ W.1 ≤ L.1} → Wnz := fun ⟨L, hne, _⟩ ↦
        let v := Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
        have hv : v ∈ L.1 ⊓ W.1 ∧ v ≠ 0 :=
          Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)
        ⟨v, hv.1.2, hv.2⟩
      have hdim1 : ∀ L : LagrangianSp6, L.1 ⊓ W.1 ≠ ⊥ → ¬ W.1 ≤ L.1 →
          Module.finrank (ZMod 2) ((L.1 ⊓ W.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) = 1 := by
        intro L hne hnot
        have hge :
            1 ≤ Module.finrank (ZMod 2) ((L.1 ⊓ W.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
          by_contra h0; exact hne (Submodule.finrank_eq_zero.mp (by omega))
        have hlt :
            Module.finrank (ZMod 2) ((L.1 ⊓ W.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) < 2 := by
          by_contra h2
          have hle2 :=
            (Submodule.finrank_mono (inf_le_right : L.1 ⊓ W.1 ≤ W.1)).trans_eq W.2.1
          have heq_dim :
              Module.finrank (ZMod 2) ((L.1 ⊓ W.1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) =
                Module.finrank (ZMod 2) W.1 := by rw [W.2.1]; omega
          have heq : L.1 ⊓ W.1 = W.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right heq_dim
          exact hnot (heq ▸ inf_le_left)
        omega
      have hf_eq : ∀ (a : {L : LagrangianSp6 // L.1 ⊓ W.1 ≠ ⊥ ∧ ¬ W.1 ≤ L.1}) (v : Wnz),
          f a = v ↔ v.1 ∈ a.1.1 := fun ⟨L, hne, hnot⟩ ⟨v, hvW, hv0⟩ ↦ by
        have h1 := hdim1 L hne hnot
        have hspec := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)
        have hspan : L.1 ⊓ W.1 = Submodule.span (ZMod 2) ({(f ⟨L, hne, hnot⟩).1} :
            Set (Fin 6 → ZMod 2)) :=
          (Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hspec.1))
            ((finrank_span_singleton hspec.2).trans h1.symm)).symm
        constructor
        · intro heq; rw [← heq]; exact hspec.1.1
        · intro hvL
          have hmem :
              v ∈ Submodule.span (ZMod 2) ({(f ⟨L, hne, hnot⟩).1} : Set (Fin 6 → ZMod 2)) :=
            hspan ▸ ⟨hvL, hvW⟩
          rcases mem_span_singleton_zmod_two.mp hmem with h0 | heq
          · exact absurd h0 hv0
          · exact Subtype.ext heq.symm
      have hcard := natCard_eq_mul_of_fiber_card f 12 fun v ↦ by
        have h15 := natCard_lagrangian_containing_vec v.2.2
        have hsplit : Nat.card {L : LagrangianSp6 // v.1 ∈ L.1} =
            Nat.card {L : LagrangianSp6 // v.1 ∈ L.1 ∧ ¬ W.1 ≤ L.1} +
            Nat.card {L : LagrangianSp6 // W.1 ≤ L.1} := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
          have hdisj' : Disjoint
              (Finset.univ.filter (fun L : LagrangianSp6 ↦ v.1 ∈ L.1 ∧ ¬ W.1 ≤ L.1))
              (Finset.univ.filter (fun L : LagrangianSp6 ↦ W.1 ≤ L.1)) :=
            Finset.disjoint_left.mpr fun L h1 h2 ↦
              (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
          have hunion' : Finset.univ.filter (fun L : LagrangianSp6 ↦ v.1 ∈ L.1) =
              Finset.univ.filter (fun L : LagrangianSp6 ↦ v.1 ∈ L.1 ∧ ¬ W.1 ≤ L.1) ∪
              Finset.univ.filter (fun L : LagrangianSp6 ↦ W.1 ≤ L.1) := by
            ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            exact ⟨fun hvL ↦ if hW : W.1 ≤ L.1 then Or.inr hW else Or.inl ⟨hvL, hW⟩,
              fun h ↦ h.elim And.left fun hW ↦ hW v.2.1⟩
          rw [hunion', Finset.card_union_of_disjoint hdisj']
        have h12 : Nat.card {L : LagrangianSp6 // v.1 ∈ L.1 ∧ ¬ W.1 ≤ L.1} = 12 := by
          rw [h15, natCard_lagrangian_containing_plane W] at hsplit; omega
        let eqv : {a : {L : LagrangianSp6 // L.1 ⊓ W.1 ≠ ⊥ ∧ ¬ W.1 ≤ L.1} // f a = v} ≃
            {L : LagrangianSp6 // v.1 ∈ L.1 ∧ ¬ W.1 ≤ L.1} :=
          { toFun := fun ⟨a, hfa⟩ ↦ ⟨a.1, (hf_eq a v).mp hfa, a.2.2⟩
            invFun := fun ⟨L, hvL, hnot⟩ ↦
              have hne : L.1 ⊓ W.1 ≠ ⊥ := fun hbot ↦ by
                have hmem : v.1 ∈ (⊥ : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
                  hbot ▸ ⟨hvL, v.2.1⟩
                exact v.2.2 ((Submodule.mem_bot (ZMod 2)).mp hmem)
              ⟨⟨L, hne, hnot⟩, (hf_eq ⟨L, hne, hnot⟩ v).mpr hvL⟩
            left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        exact (Nat.card_congr eqv).trans h12
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
      rw [hWnz] at hcard; exact hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change sAll.card = 39
    rw [hunion, Finset.card_union_of_disjoint hdisj, hs2, hs1]
  have h2 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2BRep • L) = 2} = 96 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight h2_iff)]
    have h0' : Nat.card {L : LagrangianSp6 // ¬ L.1 ⊓ W.1 = ⊥} = 39 := by
      rwa [Nat.card_congr (Equiv.subtypeEquivRight h0_iff)] at h0
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h0' ⊢
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset LagrangianSp6)) (p := fun L : LagrangianSp6 ↦ L.1 ⊓ W.1 = ⊥)
    rw [Finset.card_univ, card_lagrangianSp6] at hadd
    omega
  exact ⟨h0, h1, h2, h3⟩

/-- Character value of `TauCeti.sp6F2Rep15` on `TauCeti.sp6F2Class2BRep`: $\chi_{15}(2B) = 7$. -/
theorem trace_sp6F2Rep15_class2BRep :
    LinearMap.trace ℂ sp6F2Rep15Space (sp6F2Rep15 sp6F2Class2BRep) = 7 := by
  have hcomm :
      sp6F2LagRep sp6F2Class2BRep ∘ₗ lagProjM7 = lagProjM7 ∘ₗ sp6F2LagRep sp6F2Class2BRep :=
    (bmComb_comm_sp6F2LagRep _ _ _ _ sp6F2Class2BRep).symm
  have hinv : ∀ x ∈ LinearMap.range lagProjM7,
      sp6F2LagRep sp6F2Class2BRep x ∈ LinearMap.range lagProjM7 := fun x hx ↦ by
    rcases hx with ⟨f, rfl⟩
    exact ⟨sp6F2LagRep sp6F2Class2BRep f, (DFunLike.congr_fun hcomm f).symm⟩
  let e : sp6F2Rep15Space ≃ₗ[ℂ] LinearMap.range lagProjM7 :=
    LinearEquiv.ofEq sp6F2Rep15Space (LinearMap.range lagProjM7) sp6F2Rep15Space_eq_range_lagProjM7
  have hconj : e.conj (sp6F2Rep15 sp6F2Class2BRep) =
      (sp6F2LagRep sp6F2Class2BRep).restrict hinv := by
    ext ⟨f, hf⟩ L; rfl
  rw [← LinearMap.trace_conj' (sp6F2Rep15 sp6F2Class2BRep) e, hconj,
    trace_restrict_eq_trace_comp_of_idempotent lagProjM7 (sp6F2LagRep sp6F2Class2BRep)
      lagProj_idempotent_and_ortho.2.2.2.1 hcomm hinv]
  simp only [lagProjM7, bmComb, LinearMap.comp_add, LinearMap.comp_smul, map_add, map_smul,
    smul_eq_mul, trace_sp6F2LagRep_comp_lagDistOp, sp6F2Class2BRep_inv]
  obtain ⟨h0, h1, h2, h3⟩ := card_sp6F2Class2BRep_lagDist
  rw [h0, h1, h2, h3]; norm_num

private lemma fixedCodim_sp6F2Rep15_of_sq_eq_one {g : GLSymplecticFin 3 (ZMod 2)}
    (hgsq : g ^ 2 = 1) {d : ℕ}
    (htr : LinearMap.trace ℂ sp6F2Rep15Space (sp6F2Rep15 g) = 15 - 2 * (d : ℂ)) :
    sp6F2Rep15.fixedCodim g = d := by
  let T : sp6F2Rep15Space →ₗ[ℂ] sp6F2Rep15Space := sp6F2Rep15 g
  have hTsq : T ∘ₗ T = LinearMap.id := by
    refine LinearMap.ext fun v ↦ Subtype.ext (funext fun L ↦ ?_)
    change (sp6F2Rep15 g (sp6F2Rep15 g v) : LagrangianSp6 → ℂ) L = v.1 L
    rw [← mul_apply_eq_comp, ← map_mul, ← sq, hgsq, map_one, one_apply_eq_self]
  let Q : sp6F2Rep15Space →ₗ[ℂ] sp6F2Rep15Space := (2 : ℂ)⁻¹ • (LinearMap.id + T)
  have hQidem : Q ∘ₗ Q = Q := by
    simp only [Q, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.id_comp, LinearMap.comp_id, hTsq]
    ext v L
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hQrange : LinearMap.range Q = sp6F2Rep15.fixedSubspace g := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [Representation.mem_fixedSubspace_iff]
      change T (Q v) = Q v
      have h1 : T ∘ₗ Q = Q := by
        simp only [Q, LinearMap.comp_smul, LinearMap.comp_add, LinearMap.comp_id, hTsq, add_comm]
      exact DFunLike.congr_fun h1 v
    · intro v hv
      rw [Representation.mem_fixedSubspace_iff] at hv
      refine ⟨v, ?_⟩
      change (2 : ℂ)⁻¹ • (v + T v) = v
      rw [hv]; module
  have hQtr : LinearMap.trace ℂ sp6F2Rep15Space Q =
      (Module.finrank ℂ (sp6F2Rep15.fixedSubspace g) : ℂ) := by
    rw [← hQrange]; exact trace_eq_finrank_range_of_idempotent Q hQidem
  have hQtr_val : LinearMap.trace ℂ sp6F2Rep15Space Q = 15 - (d : ℂ) := by
    change LinearMap.trace ℂ sp6F2Rep15Space ((2 : ℂ)⁻¹ • (LinearMap.id + T)) = 15 - (d : ℂ)
    rw [map_smul, map_add, LinearMap.trace_id, finrank_sp6F2Rep15, htr, smul_eq_mul]
    ring
  have hsum : Module.finrank ℂ (sp6F2Rep15.fixedSubspace g) + d = 15 := by
    have hcast : (Module.finrank ℂ (sp6F2Rep15.fixedSubspace g) : ℂ) = 15 - (d : ℂ) :=
      hQtr.symm.trans hQtr_val
    refine Nat.cast_injective (R := ℂ) ?_
    push_cast
    linear_combination hcast
  rw [Representation.fixedCodim_def, finrank_sp6F2Rep15]
  omega

/-- Concrete witness: `TauCeti.sp6F2Class2BRep` has fixed-point codimension $4$ on
`TauCeti.sp6F2Rep15`. -/
@[simp]
theorem fixedCodim_sp6F2Rep15_class2BRep :
    sp6F2Rep15.fixedCodim sp6F2Class2BRep = 4 :=
  fixedCodim_sp6F2Rep15_of_sq_eq_one sp6F2Class2BRep_sq
    (by rw [trace_sp6F2Rep15_class2BRep]; norm_num)

/-- Every element in conjugacy class `2B` of $\mathrm{Sp}(6, \mathbb{F}_2)$ has fixed-point
codimension $4$ on `TauCeti.sp6F2Rep15`. -/
theorem fixedCodim_sp6F2Rep15_of_isConj_class2B {x : GLSymplecticFin 3 (ZMod 2)}
    (hx : IsConj x sp6F2Class2BRep) : sp6F2Rep15.fixedCodim x = 4 :=
  (sp6F2Rep15.fixedCodim_eq_of_isConj hx).trans fixedCodim_sp6F2Rep15_class2BRep

/-- Sharpness witness: the identity element has fixed-point codimension $0$ on
`TauCeti.sp6F2Rep15`. -/
theorem fixedCodim_sp6F2Rep15_one : sp6F2Rep15.fixedCodim 1 = 0 :=
  sp6F2Rep15.fixedCodim_one

private lemma sp6Mat_transvection_mulVec_rep15 (w v : Fin 6 → ZMod 2) :
    sp6Mat (GLSymplecticFin.symplecticTransvection (m := 3) w 1) *ᵥ v =
      v + sp6F2Bilin v w • w := by
  rw [show sp6Mat (GLSymplecticFin.symplecticTransvection (m := 3) w 1) *ᵥ v =
      v + ((1 : ZMod 2) * (w ⬝ᵥ (JFin 3 (ZMod 2) *ᵥ v))) • w from
    GLSymplecticFin.coe_symplecticTransvection_mulVec (m := 3) (R := ZMod 2) w 1 v,
    one_mul, ← stdJFinBilin_apply (m := 3) (R := ZMod 2) w v, sp6F2Bilin_comm]

private lemma sp6F2Class2ARep_sq : sp6F2Class2ARep ^ 2 = 1 := by
  rw [sq, sp6F2Class2ARep_def, ← GLSymplecticFin.symplecticTransvection_add,
    CharTwo.add_self_eq_zero (1 : ZMod 2), GLSymplecticFin.symplecticTransvection_zero_right]

private lemma sp6F2Class2ARep_inv : sp6F2Class2ARep⁻¹ = sp6F2Class2ARep :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using sp6F2Class2ARep_sq)

private lemma lagDist_sp6F2Class2ARep_le_one (L : LagrangianSp6) :
    lagDist L (sp6F2Class2ARep • L) ≤ 1 := by
  let e0 : Fin 6 → ZMod 2 := Pi.single 0 1
  have hact : ∀ v : Fin 6 → ZMod 2,
      sp6Mat sp6F2Class2ARep *ᵥ v = v + sp6F2Bilin v e0 • e0 := fun v ↦ by
    rw [sp6F2Class2ARep_def, sp6Mat_transvection_mulVec_rep15]
  let φ : L.1 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ sp6F2Bilin x.1 e0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hker_le : LinearMap.ker φ ≤
      (L.1 ⊓ (sp6F2Class2ARep • L).1).comap L.1.subtype := by
    intro x hx
    have hx' : sp6F2Bilin x.1 e0 = 0 := LinearMap.mem_ker.mp hx
    refine ⟨x.2, x.1, x.2, ?_⟩
    change sp6Mat sp6F2Class2ARep *ᵥ x.1 = x.1
    rw [hact x.1, hx', zero_smul, add_zero]
  have hrn := φ.finrank_range_add_finrank_ker
  have hrle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
  have hker_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    rw [L.2.1] at hrn; omega
  have hcomap_eq :
      Module.finrank (ZMod 2) ((L.1 ⊓ (sp6F2Class2ARep • L).1).comap L.1.subtype) =
        Module.finrank (ZMod 2)
          ((L.1 ⊓ (sp6F2Class2ARep • L).1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
    let eqv : (L.1 ⊓ (sp6F2Class2ARep • L).1).comap L.1.subtype ≃ₗ[ZMod 2]
        (L.1 ⊓ (sp6F2Class2ARep • L).1 : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact eqv.finrank_eq
  have hinf_ge : 2 ≤ Module.finrank (ZMod 2)
      ((L.1 ⊓ (sp6F2Class2ARep • L).1 : Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
    rw [← hcomap_eq]
    exact hker_ge.trans (Submodule.finrank_mono hker_le)
  rw [lagDist_def]
  omega

private lemma card_sp6F2Class2ARep_lagDist :
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 0} = 15 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 1} = 120 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 2} = 0 ∧
    Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 3} = 0 := by
  classical
  let e0 : Fin 6 → ZMod 2 := Pi.single 0 1
  have he0_ne : e0 ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [e0] using congrFun h 0)
  have hact : ∀ v : Fin 6 → ZMod 2,
      sp6Mat sp6F2Class2ARep *ᵥ v = v + sp6F2Bilin v e0 • e0 := fun v ↦ by
    rw [sp6F2Class2ARep_def, sp6Mat_transvection_mulVec_rep15]
  have h0_iff : ∀ L : LagrangianSp6, lagDist L (sp6F2Class2ARep • L) = 0 ↔ e0 ∈ L.1 := by
    intro L
    rw [lagDist_eq_zero_iff]
    constructor
    · intro hL
      rw [← lagrangianSp6_orthogonal_eq L, LinearMap.BilinForm.mem_orthogonal_iff]
      intro u hu
      have hmap : sp6Mat sp6F2Class2ARep *ᵥ u ∈ L.1 := by
        have hmem : sp6Mat sp6F2Class2ARep *ᵥ u ∈ (sp6F2Class2ARep • L).1 := ⟨u, hu, rfl⟩
        rwa [← hL] at hmem
      have hdiff : sp6F2Bilin u e0 • e0 ∈ L.1 := by
        have hsum := L.1.add_mem hu hmap
        rw [hact u] at hsum
        have hc : u + (u + sp6F2Bilin u e0 • e0) = sp6F2Bilin u e0 • e0 := by
          ext k; simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rwa [hc] at hsum
      by_contra hne
      have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have hc1 : sp6F2Bilin u e0 = 1 := (h01 (sp6F2Bilin u e0)).resolve_left hne
      rw [hc1, one_smul] at hdiff
      exact hne (PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp L.2.2 u hu e0 hdiff)
    · intro he0L
      refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_
        (sp6_map_finrank sp6F2Class2ARep L.1)).symm
      rintro _ ⟨u, huL, rfl⟩
      change sp6Mat sp6F2Class2ARep *ᵥ u ∈ L.1
      rw [hact u, PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp L.2.2 u huL e0 he0L,
        zero_smul, add_zero]
      exact huL
  have h0 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 0} = 15 :=
    (Nat.card_congr (Equiv.subtypeEquivRight h0_iff)).trans
      (natCard_lagrangian_containing_vec he0_ne)
  have h2 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 2} = 0 := by
    have : IsEmpty {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 2} :=
      ⟨fun ⟨L, hL⟩ ↦ by have := lagDist_sp6F2Class2ARep_le_one L; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have h3 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 3} = 0 := by
    have : IsEmpty {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 3} :=
      ⟨fun ⟨L, hL⟩ ↦ by have := lagDist_sp6F2Class2ARep_le_one L; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have h1_iff : ∀ L : LagrangianSp6,
      lagDist L (sp6F2Class2ARep • L) = 1 ↔ ¬ lagDist L (sp6F2Class2ARep • L) = 0 := fun L ↦ by
    have := lagDist_sp6F2Class2ARep_le_one L; omega
  have h1 : Nat.card {L : LagrangianSp6 // lagDist L (sp6F2Class2ARep • L) = 1} = 120 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight h1_iff)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h0 ⊢
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset LagrangianSp6))
      (p := fun L : LagrangianSp6 ↦ lagDist L (sp6F2Class2ARep • L) = 0)
    rw [Finset.card_univ, card_lagrangianSp6] at hadd
    omega
  exact ⟨h0, h1, h2, h3⟩

/-- Character value of `TauCeti.sp6F2Rep15` on the class-`2A` transvection
`TauCeti.sp6F2Class2ARep`: $\chi_{15}(2A) = -5$. -/
theorem trace_sp6F2Rep15_class2ARep :
    LinearMap.trace ℂ sp6F2Rep15Space (sp6F2Rep15 sp6F2Class2ARep) = -5 := by
  have hcomm :
      sp6F2LagRep sp6F2Class2ARep ∘ₗ lagProjM7 = lagProjM7 ∘ₗ sp6F2LagRep sp6F2Class2ARep :=
    (bmComb_comm_sp6F2LagRep _ _ _ _ sp6F2Class2ARep).symm
  have hinv : ∀ x ∈ LinearMap.range lagProjM7,
      sp6F2LagRep sp6F2Class2ARep x ∈ LinearMap.range lagProjM7 := fun x hx ↦ by
    rcases hx with ⟨f, rfl⟩
    exact ⟨sp6F2LagRep sp6F2Class2ARep f, (DFunLike.congr_fun hcomm f).symm⟩
  let e : sp6F2Rep15Space ≃ₗ[ℂ] LinearMap.range lagProjM7 :=
    LinearEquiv.ofEq sp6F2Rep15Space (LinearMap.range lagProjM7) sp6F2Rep15Space_eq_range_lagProjM7
  have hconj : e.conj (sp6F2Rep15 sp6F2Class2ARep) =
      (sp6F2LagRep sp6F2Class2ARep).restrict hinv := by
    ext ⟨f, hf⟩ L; rfl
  rw [← LinearMap.trace_conj' (sp6F2Rep15 sp6F2Class2ARep) e, hconj,
    trace_restrict_eq_trace_comp_of_idempotent lagProjM7 (sp6F2LagRep sp6F2Class2ARep)
      lagProj_idempotent_and_ortho.2.2.2.1 hcomm hinv]
  simp only [lagProjM7, bmComb, LinearMap.comp_add, LinearMap.comp_smul, map_add, map_smul,
    smul_eq_mul, trace_sp6F2LagRep_comp_lagDistOp, sp6F2Class2ARep_inv]
  obtain ⟨h0, h1, h2, h3⟩ := card_sp6F2Class2ARep_lagDist
  rw [h0, h1, h2, h3]; norm_num

/-- Exact fixed-space codimension of the class-`2A` involution `TauCeti.sp6F2Class2ARep` on
`TauCeti.sp6F2Rep15`: $\mathrm{codim}_U U^{2A} = 10$ (corresponding to character value
$\chi_{15}(2A) = -5$ and $\dim U^{2A} = 5$). -/
@[simp]
theorem fixedCodim_sp6F2Rep15_class2ARep :
    sp6F2Rep15.fixedCodim sp6F2Class2ARep = 10 :=
  fixedCodim_sp6F2Rep15_of_sq_eq_one sp6F2Class2ARep_sq
    (by rw [trace_sp6F2Rep15_class2ARep]; norm_num)

/-- **Non-generation of $\mathrm{Sp}(6, \mathbb{F}_2)$ by three elements of $\{1\} \cup 2B$**:
for any three elements $x_0, x_1, x_2 \in \{1\} \cup 2B$, their generated subgroup is proper,
proved via Scott's fixed-point codimension theorem on `TauCeti.sp6F2Rep15`. -/
theorem not_closure_eq_top_three_one_or_class2B
    (x₀ x₁ x₂ : GLSymplecticFin 3 (ZMod 2))
    (h₀ : x₀ = 1 ∨ IsConj x₀ sp6F2Class2BRep)
    (h₁ : x₁ = 1 ∨ IsConj x₁ sp6F2Class2BRep)
    (h₂ : x₂ = 1 ∨ IsConj x₂ sp6F2Class2BRep) :
    Subgroup.closure ({x₀, x₁, x₂} : Set (GLSymplecticFin 3 (ZMod 2))) ≠ ⊤ := by
  intro hgen
  let t : Fin 4 → GLSymplecticFin 3 (ZMod 2) := ![x₀, x₁, x₂, (x₀ * x₁ * x₂)⁻¹]
  have hprod : (List.ofFn t).prod = 1 := by
    simp [t, List.ofFn_succ, mul_assoc]
  have hgen_t : Subgroup.closure (Set.range t) = ⊤ := by
    refine top_unique (hgen ▸ Subgroup.closure_mono ?_)
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hscott := sp6F2Rep15.scott_fixedCodim_sum_ge t hprod hgen_t
  have hle4 : ∀ x : GLSymplecticFin 3 (ZMod 2),
      x = 1 ∨ IsConj x sp6F2Class2BRep → sp6F2Rep15.fixedCodim x ≤ 4 := fun x hx ↦ by
    rcases hx with rfl | hconj
    · simp
    · rw [fixedCodim_sp6F2Rep15_of_isConj_class2B hconj]
  have h3le : sp6F2Rep15.fixedCodim (x₀ * x₁ * x₂)⁻¹ ≤ 15 :=
    (sp6F2Rep15.fixedCodim_le_finrank _).trans_eq finrank_sp6F2Rep15
  have hsum : ∑ j : Fin 4, sp6F2Rep15.fixedCodim (t j) ≤ 27 := by
    rw [Fin.sum_univ_four]
    have c0 := hle4 x₀ h₀
    have c1 := hle4 x₁ h₁
    have c2 := hle4 x₂ h₂
    change sp6F2Rep15.fixedCodim x₀ + sp6F2Rep15.fixedCodim x₁ + sp6F2Rep15.fixedCodim x₂ +
      sp6F2Rep15.fixedCodim (x₀ * x₁ * x₂)⁻¹ ≤ 27
    omega
  rw [groupFixedCodim_sp6F2Rep15, dualGroupFixedCodim_sp6F2Rep15] at hscott
  omega

end Class2BFixedCodimAndScott

end TauCeti
