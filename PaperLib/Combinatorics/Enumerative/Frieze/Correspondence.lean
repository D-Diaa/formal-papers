module

public import PaperLib.Combinatorics.Enumerative.Frieze.Basic
public import PaperLib.Combinatorics.Enumerative.Frieze.FareyGraph
public import Mathlib.Data.Nat.Totient

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Correspondence between Friezes and Walks in the Farey Digraph

This module establishes the canonical bijections between tame friezes over an arbitrary commutative
ring `R` and $\mathrm{SL}_2(R)$-orbits of walks in the Farey directed graph `fareyDigraph R` with
projectively equivalent or negated endpoints:

1. **Constrained walk subtypes and $\mathrm{SL}_2(R)$-actions**:
   `fareyDigraph.EquivEndWalk` (`EquivVertex (w 0) (w (Fin.last m))`),
   `fareyDigraph.SemiclosedWalk` (`w (Fin.last m) = -w 0`), and the normalized walk families
   `fareyDigraph.BaseEquivWalk`, `fareyDigraph.BaseSemiclosedWalk`, and
   `fareyDigraph.BaseRegularWalk`, together with extensionality, `Finite`/`Fintype` instances, and
   `MulAction (SL(2, R))` on `EquivEndWalk` and `SemiclosedWalk`.
2. **Canonical $\mathrm{SL}_2(R)$ orbit representatives (`1 ≤ m`)**:
   explicit orbit-representative bijections
   `fareyDigraph.equivEndWalkQuotientEquivBaseEquivWalk` and
   `fareyDigraph.semiclosedWalkQuotientEquivBaseRegularWalk` via simple edge transitivity of
   `SL(2, R)`, plus the unipotent-stabilizer splitting
   `fareyDigraph.baseSemiclosedWalkEquivProdBaseRegularWalk`.
3. **Bi-infinite twisted periodic extension and frieze correspondence (`2 ≤ m`)**:
   extension `EquivEndWalk.extend` of any `w : EquivEndWalk R m` with twist unit
   `EquivEndWalk.twistUnit` satisfying `w.extend (i + m) = (if Even i then lam else lam⁻¹) •
   w.extend i` and adjacent consecutive vertices; mutual-inverse equivalences
   `fareyDigraph.baseEquivWalkEquivSemiregularTameFrieze`,
   `fareyDigraph.equivEndWalkQuotientEquivSemiregularTameFrieze`,
   `fareyDigraph.equivEndWalkQuotientEquivTameFriezeQuotient`,
   `Frieze.tameFriezeEquivProdBaseEquivWalk`,
   `fareyDigraph.baseRegularWalkEquivRegularTameFrieze`,
   `fareyDigraph.semiclosedWalkQuotientEquivRegularTameFrieze`, and
   `fareyDigraph.baseSemiclosedWalkEquivProdRegularTameFrieze`.
4. **`ZMod n` cardinalities and CRT multiplicativity**:
   exact totient and modular cardinality decompositions, and Chinese Remainder product equivalences
   and cardinality multiplicativity over `ZMod (a * b)` for coprime `a, b`.

## Main declarations

- `PaperLib.fareyDigraph.EquivEndWalk`, `PaperLib.fareyDigraph.SemiclosedWalk`,
  `PaperLib.fareyDigraph.BaseEquivWalk`, `PaperLib.fareyDigraph.BaseSemiclosedWalk`,
  `PaperLib.fareyDigraph.BaseRegularWalk`
- `PaperLib.fareyDigraph.equivEndWalkQuotientEquivBaseEquivWalk`,
  `PaperLib.fareyDigraph.semiclosedWalkQuotientEquivBaseRegularWalk`,
  `PaperLib.fareyDigraph.baseSemiclosedWalkEquivProdBaseRegularWalk`
- `PaperLib.fareyDigraph.EquivEndWalk.twistUnit`,
  `PaperLib.fareyDigraph.EquivEndWalk.extend`,
  `PaperLib.fareyDigraph.EquivEndWalk.extend_add_m`,
  `PaperLib.fareyDigraph.EquivEndWalk.extend_adj`
- `PaperLib.fareyDigraph.baseEquivWalkEquivSemiregularTameFrieze`,
  `PaperLib.fareyDigraph.equivEndWalkQuotientEquivSemiregularTameFrieze`,
  `PaperLib.fareyDigraph.equivEndWalkQuotientEquivTameFriezeQuotient`,
  `PaperLib.Frieze.tameFriezeEquivProdBaseEquivWalk`,
  `PaperLib.fareyDigraph.baseRegularWalkEquivRegularTameFrieze`,
  `PaperLib.fareyDigraph.semiclosedWalkQuotientEquivRegularTameFrieze`,
  `PaperLib.fareyDigraph.baseSemiclosedWalkEquivProdRegularTameFrieze`
- `PaperLib.Frieze.card_tameFrieze_zmod_eq_totient_mul_baseEquivWalk`,
  `PaperLib.fareyDigraph.card_baseSemiclosedWalk_zmod_eq_mul_regularTameFrieze`,
  `PaperLib.fareyDigraph.baseEquivWalkZModMulEquiv`,
  `PaperLib.fareyDigraph.card_baseEquivWalk_zmod_mul`,
  `PaperLib.fareyDigraph.baseSemiclosedWalkZModMulEquiv`,
  `PaperLib.fareyDigraph.card_baseSemiclosedWalk_zmod_mul`,
  `PaperLib.Frieze.tameFriezeZModMulEquiv`, `PaperLib.Frieze.card_tameFrieze_zmod_mul`,
  `PaperLib.Frieze.regularTameFriezeZModMulEquiv`,
  `PaperLib.Frieze.card_regularTameFrieze_zmod_mul`

## References

* Ian Short, Matty van Son, and Andrei Zabolotskii, *Frieze patterns and Farey complexes*,
  Advances in Mathematics (2025), 110269, `doi:10.1016/j.aim.2025.110269`.
* Sophie Morier-Genoud, *Counting Coxeter's friezes over a finite field via moduli spaces*,
  Algebraic Combinatorics (2021), `doi:10.5802/alco.140`.
* Michael Cuntz and Thorsten Holm, *Frieze patterns over integers and other subsets of the complex
  numbers*, Journal of Combinatorial Algebra (2019), `doi:10.4171/jca/29`.
* John H. Conway and Harold S. M. Coxeter, *Triangulated polygons and frieze patterns*, The
  Mathematical Gazette (1973), `doi:10.2307/3615561`.
* John H. Conway and Richard K. Guy, *The Book of Numbers*, Springer (1996),
  `doi:10.1007/978-1-4612-4072-3`.
-/

public section

open scoped MatrixGroups

namespace PaperLib

namespace fareyDigraph

/-! ### 1. Walk Subtypes, Actions, and Finiteness -/

section WalkSubtypes

/-- Length-`m` walks in `fareyDigraph R` whose endpoints are projectively equivalent under `Rˣ`. -/
@[expose] def EquivEndWalk (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  { w : (fareyDigraph R).FinWalk m // FareyVertex.EquivVertex (w 0) (w (Fin.last m)) }

/-- Length-`m` semiclosed walks in `fareyDigraph R`, ending at the negation of their start. -/
@[expose] def SemiclosedWalk (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  { w : (fareyDigraph R).FinWalk m // w (Fin.last m) = -w 0 }

/-- Normalized walks in `fareyDigraph R` starting with `e1 → e2` and ending projectively equivalent
to `e1`. -/
@[expose] def BaseEquivWalk (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  { w : (fareyDigraph R).FinWalk m //
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) }

/-- Semiclosed walks in `fareyDigraph R` normalized only at their endpoints `e1` and `-e1`. -/
@[expose] def BaseSemiclosedWalk (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  { w : (fareyDigraph R).FinWalk m // w 0 = FareyVertex.e1 ∧ w (Fin.last m) = -FareyVertex.e1 }

/-- Normalized regular walks in `fareyDigraph R` starting with `e1 → e2` and ending at `-e1`. -/
@[expose] def BaseRegularWalk (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  { w : (fareyDigraph R).FinWalk m //
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧ w (Fin.last m) = -FareyVertex.e1 }

variable {R : Type*} [CommRing R] {m : ℕ}

private lemma finite_finWalk [Finite R] (n : ℕ) : Finite ((fareyDigraph R).FinWalk n) :=
  Finite.of_injective (fun w : (fareyDigraph R).FinWalk n ↦ (w : Fin (n + 1) → FareyVertex R))
    DFunLike.coe_injective

/-! #### `EquivEndWalk` API -/

instance EquivEndWalk.instFunLike : FunLike (EquivEndWalk R m) (Fin (m + 1)) (FareyVertex R) where
  coe w i := w.1 i
  coe_injective := fun _ _ h ↦ Subtype.ext (Digraph.FinWalk.ext (congrFun h))

@[ext] theorem EquivEndWalk.ext {w₁ w₂ : EquivEndWalk R m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem EquivEndWalk.coe_apply (w : EquivEndWalk R m) (i : Fin (m + 1)) :
    w.1 i = w i := rfl

instance EquivEndWalk.instFinite [Finite R] : Finite (EquivEndWalk R m) :=
  let _ : Finite ((fareyDigraph R).FinWalk m) := finite_finWalk m; Subtype.finite

noncomputable instance EquivEndWalk.instFintype [Fintype R] : Fintype (EquivEndWalk R m) :=
  Fintype.ofFinite _

instance EquivEndWalk.instSMulSL2 : SMul (SL(2, R)) (EquivEndWalk R m) where
  smul A w := ⟨smulFinWalk A w.1,
    (FareyVertex.equivVertex_sl2_smul_iff A (w.1 0) (w.1 (Fin.last m))).mpr w.2⟩

@[simp, grind =] theorem EquivEndWalk.smul_coe (A : SL(2, R)) (w : EquivEndWalk R m) :
    (A • w).1 = smulFinWalk A w.1 := rfl

@[simp, grind =] theorem EquivEndWalk.smul_apply (A : SL(2, R)) (w : EquivEndWalk R m)
    (i : Fin (m + 1)) : (A • w) i = A • w i := rfl

instance EquivEndWalk.instMulActionSL2 : MulAction (SL(2, R)) (EquivEndWalk R m) where
  one_smul w := by ext i <;> simp
  mul_smul A B w := by ext i <;> simp [mul_smul]

noncomputable instance EquivEndWalk.instFintypeQuotient [Fintype R] :
    Fintype (Quotient (MulAction.orbitRel (SL(2, R)) (EquivEndWalk R m))) := Fintype.ofFinite _

/-! #### `SemiclosedWalk` API -/

instance SemiclosedWalk.instFunLike :
    FunLike (SemiclosedWalk R m) (Fin (m + 1)) (FareyVertex R) where
  coe w i := w.1 i
  coe_injective := fun _ _ h ↦ Subtype.ext (Digraph.FinWalk.ext (congrFun h))

@[ext] theorem SemiclosedWalk.ext {w₁ w₂ : SemiclosedWalk R m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem SemiclosedWalk.coe_apply (w : SemiclosedWalk R m) (i : Fin (m + 1)) :
    w.1 i = w i := rfl

theorem SemiclosedWalk.last_eq_neg (w : SemiclosedWalk R m) : w (Fin.last m) = -w 0 := w.2

instance SemiclosedWalk.instFinite [Finite R] : Finite (SemiclosedWalk R m) :=
  let _ : Finite ((fareyDigraph R).FinWalk m) := finite_finWalk m; Subtype.finite

noncomputable instance SemiclosedWalk.instFintype [Fintype R] : Fintype (SemiclosedWalk R m) :=
  Fintype.ofFinite _

instance SemiclosedWalk.instSMulSL2 : SMul (SL(2, R)) (SemiclosedWalk R m) where
  smul A w := ⟨smulFinWalk A w.1, by simp [w.2, FareyVertex.sl2_smul_neg]⟩

@[simp, grind =] theorem SemiclosedWalk.smul_coe (A : SL(2, R)) (w : SemiclosedWalk R m) :
    (A • w).1 = smulFinWalk A w.1 := rfl

@[simp, grind =] theorem SemiclosedWalk.smul_apply (A : SL(2, R)) (w : SemiclosedWalk R m)
    (i : Fin (m + 1)) : (A • w) i = A • w i := rfl

instance SemiclosedWalk.instMulActionSL2 : MulAction (SL(2, R)) (SemiclosedWalk R m) where
  one_smul w := by ext i <;> simp
  mul_smul A B w := by ext i <;> simp [mul_smul]

noncomputable instance SemiclosedWalk.instFintypeQuotient [Fintype R] :
    Fintype (Quotient (MulAction.orbitRel (SL(2, R)) (SemiclosedWalk R m))) := Fintype.ofFinite _

/-! #### `BaseEquivWalk`, `BaseSemiclosedWalk`, and `BaseRegularWalk` APIs -/

instance BaseEquivWalk.instFunLike : FunLike (BaseEquivWalk R m) (Fin (m + 1)) (FareyVertex R) where
  coe w i := w.1 i
  coe_injective := fun _ _ h ↦ Subtype.ext (Digraph.FinWalk.ext (congrFun h))

@[ext] theorem BaseEquivWalk.ext {w₁ w₂ : BaseEquivWalk R m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem BaseEquivWalk.coe_apply (w : BaseEquivWalk R m) (i : Fin (m + 1)) :
    w.1 i = w i := rfl

theorem BaseEquivWalk.zero_eq (w : BaseEquivWalk R m) : w 0 = FareyVertex.e1 := w.2.1

theorem BaseEquivWalk.one_eq (w : BaseEquivWalk R m) : w 1 = FareyVertex.e2 := w.2.2.1

theorem BaseEquivWalk.equiv_last (w : BaseEquivWalk R m) :
    FareyVertex.EquivVertex FareyVertex.e1 (w (Fin.last m)) := w.2.2.2

/-- View a `BaseEquivWalk` as an `EquivEndWalk`. -/
@[expose] def BaseEquivWalk.toEquivEndWalk (w : BaseEquivWalk R m) : EquivEndWalk R m :=
  ⟨w.1, by simpa [w.2.1] using w.2.2.2⟩

@[simp, grind =] theorem BaseEquivWalk.toEquivEndWalk_apply (w : BaseEquivWalk R m)
    (i : Fin (m + 1)) : w.toEquivEndWalk i = w i := rfl

instance BaseEquivWalk.instFinite [Finite R] : Finite (BaseEquivWalk R m) :=
  let _ : Finite ((fareyDigraph R).FinWalk m) := finite_finWalk m; Subtype.finite

noncomputable instance BaseEquivWalk.instFintype [Fintype R] : Fintype (BaseEquivWalk R m) :=
  Fintype.ofFinite _

instance BaseSemiclosedWalk.instFunLike :
    FunLike (BaseSemiclosedWalk R m) (Fin (m + 1)) (FareyVertex R) where
  coe w i := w.1 i
  coe_injective := fun _ _ h ↦ Subtype.ext (Digraph.FinWalk.ext (congrFun h))

@[ext] theorem BaseSemiclosedWalk.ext {w₁ w₂ : BaseSemiclosedWalk R m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem BaseSemiclosedWalk.coe_apply (w : BaseSemiclosedWalk R m)
    (i : Fin (m + 1)) : w.1 i = w i := rfl

theorem BaseSemiclosedWalk.zero_eq (w : BaseSemiclosedWalk R m) : w 0 = FareyVertex.e1 := w.2.1

theorem BaseSemiclosedWalk.last_eq (w : BaseSemiclosedWalk R m) :
    w (Fin.last m) = -FareyVertex.e1 := w.2.2

instance BaseSemiclosedWalk.instFinite [Finite R] : Finite (BaseSemiclosedWalk R m) :=
  let _ : Finite ((fareyDigraph R).FinWalk m) := finite_finWalk m; Subtype.finite

noncomputable instance BaseSemiclosedWalk.instFintype [Fintype R] :
    Fintype (BaseSemiclosedWalk R m) := Fintype.ofFinite _

instance BaseRegularWalk.instFunLike :
    FunLike (BaseRegularWalk R m) (Fin (m + 1)) (FareyVertex R) where
  coe w i := w.1 i
  coe_injective := fun _ _ h ↦ Subtype.ext (Digraph.FinWalk.ext (congrFun h))

@[ext] theorem BaseRegularWalk.ext {w₁ w₂ : BaseRegularWalk R m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ := DFunLike.ext _ _ h

@[simp, grind =] theorem BaseRegularWalk.coe_apply (w : BaseRegularWalk R m) (i : Fin (m + 1)) :
    w.1 i = w i := rfl

theorem BaseRegularWalk.zero_eq (w : BaseRegularWalk R m) : w 0 = FareyVertex.e1 := w.2.1

theorem BaseRegularWalk.one_eq (w : BaseRegularWalk R m) : w 1 = FareyVertex.e2 := w.2.2.1

theorem BaseRegularWalk.last_eq (w : BaseRegularWalk R m) :
    w (Fin.last m) = -FareyVertex.e1 := w.2.2.2

/-- View a `BaseRegularWalk` as a `SemiclosedWalk`. -/
@[expose] def BaseRegularWalk.toSemiclosedWalk (w : BaseRegularWalk R m) : SemiclosedWalk R m :=
  ⟨w.1, by simp [w.2.1, w.2.2.2]⟩

/-- View a `BaseRegularWalk` as a `BaseEquivWalk`. -/
@[expose] def BaseRegularWalk.toBaseEquivWalk (w : BaseRegularWalk R m) : BaseEquivWalk R m :=
  ⟨w.1, w.2.1, w.2.2.1, by simp [w.2.2.2]⟩

@[simp, grind =] theorem BaseRegularWalk.toSemiclosedWalk_apply (w : BaseRegularWalk R m)
    (i : Fin (m + 1)) : w.toSemiclosedWalk i = w i := rfl

@[simp, grind =] theorem BaseRegularWalk.toBaseEquivWalk_apply (w : BaseRegularWalk R m)
    (i : Fin (m + 1)) : w.toBaseEquivWalk i = w i := rfl

instance BaseRegularWalk.instFinite [Finite R] : Finite (BaseRegularWalk R m) :=
  let _ : Finite ((fareyDigraph R).FinWalk m) := finite_finWalk m; Subtype.finite

noncomputable instance BaseRegularWalk.instFintype [Fintype R] :
    Fintype (BaseRegularWalk R m) := Fintype.ofFinite _

end WalkSubtypes

/-! ### 2. Canonical `SL(2, R)` Orbit Representatives (`1 ≤ m`) -/

section OrbitRepresentatives

section OrbitHelpers

variable {R : Type*} [CommRing R]

private lemma fin_one_eq_mk {m : ℕ} (hm : 1 ≤ m) :
    (1 : Fin (m + 1)) = ⟨1, Nat.succ_lt_succ hm⟩ := by
  apply Fin.ext
  change 1 % (m + 1) = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Every indexed walk of positive length `1 ≤ m` has a directed edge `w 0 → w 1`. -/
theorem finWalk_adj_zero_one {m : ℕ} (hm : 1 ≤ m) (w : (fareyDigraph R).FinWalk m) :
    (fareyDigraph R).Adj (w 0) (w 1) := by
  have h := w.adj' ⟨0, hm⟩
  simpa [fin_one_eq_mk hm] using h

/-- The unique `SL(2, R)` matrix mapping `(e1, e2)` to a directed edge `(u, v)`. -/
@[expose] def edgeMatrix {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) : SL(2, R) :=
  ⟨Matrix.of ![![u.fst, v.fst], ![u.snd, v.snd]], by
    rw [Matrix.det_fin_two_of]
    linear_combination (fareyDigraph_adj u v).mp h⟩

@[simp] theorem edgeMatrix_00 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h 0 0 = u.fst := rfl

@[simp] theorem edgeMatrix_01 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h 0 1 = v.fst := rfl

@[simp] theorem edgeMatrix_10 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h 1 0 = u.snd := rfl

@[simp] theorem edgeMatrix_11 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h 1 1 = v.snd := rfl

@[simp] theorem edgeMatrix_smul_e1 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h • (FareyVertex.e1 : FareyVertex R) = u := by ext <;> simp

@[simp] theorem edgeMatrix_smul_e2 {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    edgeMatrix h • (FareyVertex.e2 : FareyVertex R) = v := by ext <;> simp

theorem edgeMatrix_eq_of_smul {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v)
    {B : SL(2, R)} (h1 : B • (FareyVertex.e1 : FareyVertex R) = u) (h2 : B • FareyVertex.e2 = v) :
    B = edgeMatrix h := by
  obtain ⟨A, -, hAu⟩ := existsUnique_sl2_smul_e1_e2 h
  have hE :
      edgeMatrix h • (FareyVertex.e1 : FareyVertex R) = u ∧ edgeMatrix h • FareyVertex.e2 = v :=
    ⟨edgeMatrix_smul_e1 h, edgeMatrix_smul_e2 h⟩
  exact (hAu B ⟨h1, h2⟩).trans (hAu (edgeMatrix h) hE).symm

theorem edgeMatrix_smul {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) (B : SL(2, R)) :
    edgeMatrix ((smul_adj_smul_iff B u v).mpr h) = B * edgeMatrix h := by
  symm; apply edgeMatrix_eq_of_smul
  · rw [mul_smul, edgeMatrix_smul_e1]
  · rw [mul_smul, edgeMatrix_smul_e2]

/-- Canonical `SL(2, R)`-orbit representative in `BaseEquivWalk R m` for `w : EquivEndWalk R m`. -/
@[expose] def EquivEndWalk.normalize {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) :
    BaseEquivWalk R m :=
  let A := edgeMatrix (finWalk_adj_zero_one hm w.1)
  ⟨(A⁻¹ • w).1, ⟨by simp [A, inv_smul_eq_iff], by simp [A, inv_smul_eq_iff], by
    have h0 : (A⁻¹ • w).1 0 = FareyVertex.e1 := by simp [A, inv_smul_eq_iff]
    have heq : FareyVertex.EquivVertex ((A⁻¹ • w).1 0) ((A⁻¹ • w).1 (Fin.last m)) := (A⁻¹ • w).2
    rwa [h0] at heq⟩⟩

@[simp]
theorem EquivEndWalk.normalize_toEquivEndWalk {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) :
    (w.normalize hm).toEquivEndWalk = (edgeMatrix (finWalk_adj_zero_one hm w.1))⁻¹ • w := by
  ext i <;> rfl

/-- Canonical `SL(2, R)`-orbit representative in `BaseRegularWalk R m` for
`w : SemiclosedWalk R m`. -/
@[expose] def SemiclosedWalk.normalize {m : ℕ} (hm : 1 ≤ m) (w : SemiclosedWalk R m) :
    BaseRegularWalk R m :=
  let A := edgeMatrix (finWalk_adj_zero_one hm w.1)
  ⟨(A⁻¹ • w).1, ⟨by simp [A, inv_smul_eq_iff], by simp [A, inv_smul_eq_iff], by
    have h0 : (A⁻¹ • w).1 0 = FareyVertex.e1 := by simp [A, inv_smul_eq_iff]
    have hl : (A⁻¹ • w).1 (Fin.last m) = -(A⁻¹ • w).1 0 := (A⁻¹ • w).2
    rwa [h0] at hl⟩⟩

@[simp]
theorem SemiclosedWalk.normalize_toSemiclosedWalk {m : ℕ} (hm : 1 ≤ m) (w : SemiclosedWalk R m) :
    (w.normalize hm).toSemiclosedWalk = (edgeMatrix (finWalk_adj_zero_one hm w.1))⁻¹ • w := by
  ext i <;> rfl

/-- Upper-triangular unipotent element `[[1, t], [0, 1]]` in `SL(2, R)`. -/
@[expose] def unipotent (t : R) : SL(2, R) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem unipotent_00 (t : R) : unipotent t 0 0 = 1 := rfl

@[simp] theorem unipotent_01 (t : R) : unipotent t 0 1 = t := rfl

@[simp] theorem unipotent_10 (t : R) : unipotent t 1 0 = 0 := rfl

@[simp] theorem unipotent_11 (t : R) : unipotent t 1 1 = 1 := rfl

@[simp] theorem unipotent_zero : unipotent (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem unipotent_add (t s : R) : unipotent (t + s) = unipotent t * unipotent s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] theorem unipotent_smul_e1 (t : R) :
    unipotent t • (FareyVertex.e1 : FareyVertex R) = FareyVertex.e1 := by ext <;> simp

theorem unipotent_smul_neg_e1 (t : R) :
    unipotent t • (-FareyVertex.e1 : FareyVertex R) = -FareyVertex.e1 := by
  rw [FareyVertex.sl2_smul_neg, unipotent_smul_e1]

end OrbitHelpers

/-- For `1 ≤ m`, `SL(2, R)`-orbits of `EquivEndWalk R m` are canonically represented by
`BaseEquivWalk R m`. -/
@[expose] def equivEndWalkQuotientEquivBaseEquivWalk (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    Quotient (MulAction.orbitRel (SL(2, R)) (EquivEndWalk R m)) ≃ BaseEquivWalk R m where
  toFun := Quotient.lift (fun w ↦ w.normalize hm) fun w₁ w₂ h ↦ by
    rcases h with ⟨B, rfl⟩
    apply BaseEquivWalk.ext
    intro i
    have hA : edgeMatrix (finWalk_adj_zero_one hm (B • w₂).1) =
        B * edgeMatrix (finWalk_adj_zero_one hm w₂.1) := by
      simpa using edgeMatrix_smul (finWalk_adj_zero_one hm w₂.1) B
    change ((edgeMatrix (finWalk_adj_zero_one hm (B • w₂).1))⁻¹ • (B • w₂)) i =
      ((edgeMatrix (finWalk_adj_zero_one hm w₂.1))⁻¹ • w₂) i
    rw [hA, mul_inv_rev, mul_smul, inv_smul_smul]
  invFun b := Quotient.mk (MulAction.orbitRel (SL(2, R)) (EquivEndWalk R m)) b.toEquivEndWalk
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w =>
      apply Quotient.sound
      exact ⟨(edgeMatrix (finWalk_adj_zero_one hm w.1))⁻¹, (w.normalize_toEquivEndWalk hm).symm⟩
  right_inv b := by
    apply BaseEquivWalk.ext
    intro i
    have hA : edgeMatrix (finWalk_adj_zero_one hm b.toEquivEndWalk.1) = 1 := by
      symm
      apply edgeMatrix_eq_of_smul
      · rw [one_smul]; exact b.zero_eq.symm
      · rw [one_smul]; exact b.one_eq.symm
    change ((edgeMatrix (finWalk_adj_zero_one hm b.toEquivEndWalk.1))⁻¹ • b.toEquivEndWalk) i = b i
    rw [hA, inv_one, one_smul, b.toEquivEndWalk_apply]

@[simp]
theorem equivEndWalkQuotientEquivBaseEquivWalk_mk {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (w : EquivEndWalk R m) :
    equivEndWalkQuotientEquivBaseEquivWalk R hm (Quotient.mk _ w) = w.normalize hm := rfl

/-- For `1 ≤ m`, `SL(2, R)`-orbits of `SemiclosedWalk R m` are canonically represented by
`BaseRegularWalk R m`. -/
@[expose] def semiclosedWalkQuotientEquivBaseRegularWalk (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    Quotient (MulAction.orbitRel (SL(2, R)) (SemiclosedWalk R m)) ≃ BaseRegularWalk R m where
  toFun := Quotient.lift (fun w ↦ w.normalize hm) fun w₁ w₂ h ↦ by
    rcases h with ⟨B, rfl⟩
    apply BaseRegularWalk.ext
    intro i
    have hA : edgeMatrix (finWalk_adj_zero_one hm (B • w₂).1) =
        B * edgeMatrix (finWalk_adj_zero_one hm w₂.1) := by
      simpa using edgeMatrix_smul (finWalk_adj_zero_one hm w₂.1) B
    change ((edgeMatrix (finWalk_adj_zero_one hm (B • w₂).1))⁻¹ • (B • w₂)) i =
      ((edgeMatrix (finWalk_adj_zero_one hm w₂.1))⁻¹ • w₂) i
    rw [hA, mul_inv_rev, mul_smul, inv_smul_smul]
  invFun b := Quotient.mk (MulAction.orbitRel (SL(2, R)) (SemiclosedWalk R m)) b.toSemiclosedWalk
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w =>
      apply Quotient.sound
      exact ⟨(edgeMatrix (finWalk_adj_zero_one hm w.1))⁻¹,
        (w.normalize_toSemiclosedWalk hm).symm⟩
  right_inv b := by
    apply BaseRegularWalk.ext
    intro i
    have hA : edgeMatrix (finWalk_adj_zero_one hm b.toSemiclosedWalk.1) = 1 := by
      symm
      apply edgeMatrix_eq_of_smul
      · rw [one_smul]; exact b.zero_eq.symm
      · rw [one_smul]; exact b.one_eq.symm
    change ((edgeMatrix (finWalk_adj_zero_one hm b.toSemiclosedWalk.1))⁻¹ •
      b.toSemiclosedWalk) i = b i
    rw [hA, inv_one, one_smul, b.toSemiclosedWalk_apply]

/-- For `1 ≤ m`, `BaseSemiclosedWalk R m` splits via the unipotent stabilizer of `e1` as
`R × BaseRegularWalk R m`. -/
@[expose] def baseSemiclosedWalkEquivProdBaseRegularWalk (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    BaseSemiclosedWalk R m ≃ R × BaseRegularWalk R m where
  toFun w :=
    let t : R := (w 1).fst
    (t, ⟨smulFinWalk (unipotent (-t)) w.1, by
      have hadj : (fareyDigraph R).Adj FareyVertex.e1 (w 1) := by
        simpa [w.zero_eq] using finWalk_adj_zero_one hm w.1
      have hsnd : (w 1).snd = 1 := (adj_e1_iff (w 1)).mp hadj
      refine ⟨?_, ?_, ?_⟩
      · simp [w.zero_eq]
      · ext <;> simp [t, hsnd]
      · simp [w.last_eq]⟩)
  invFun p :=
    ⟨smulFinWalk (unipotent p.1) p.2.1, ⟨by simp [p.2.zero_eq], by simp [p.2.last_eq]⟩⟩
  left_inv w := by
    apply BaseSemiclosedWalk.ext
    intro i
    change unipotent (w 1).fst • (unipotent (-(w 1).fst) • w i) = w i
    rw [← mul_smul, ← unipotent_add, add_neg_cancel, unipotent_zero, one_smul]
  right_inv p := by
    rcases p with ⟨t, b⟩
    apply Prod.ext
    · change (unipotent t • b 1).fst = t
      simp [b.one_eq]
    · apply BaseRegularWalk.ext
      intro i
      change unipotent (-(unipotent t • b 1).fst) • (unipotent t • b i) = b i
      have ht : (unipotent t • b 1).fst = t := by simp [b.one_eq]
      rw [ht, ← mul_smul, ← unipotent_add, neg_add_cancel, unipotent_zero, one_smul]

@[simp]
theorem baseSemiclosedWalkEquivProdBaseRegularWalk_apply_fst {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (w : BaseSemiclosedWalk R m) :
    (baseSemiclosedWalkEquivProdBaseRegularWalk R hm w).1 = (w 1).fst := rfl

@[simp]
theorem baseSemiclosedWalkEquivProdBaseRegularWalk_symm_apply {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) (p : R × BaseRegularWalk R m) (i : Fin (m + 1)) :
    (baseSemiclosedWalkEquivProdBaseRegularWalk R hm).symm p i = unipotent p.1 • p.2 i := rfl

end OrbitRepresentatives

/-! ### 3. Bi-Infinite Twisted Periodic Extension and Correspondence with Friezes -/

section TwistedExtension

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The unique unit `lam : Rˣ` satisfying `lam • w 0 = w (Fin.last m)` for
`w : EquivEndWalk R m`. -/
noncomputable def EquivEndWalk.twistUnit (w : EquivEndWalk R m) : Rˣ :=
  Classical.choose w.2

theorem EquivEndWalk.twistUnit_spec (w : EquivEndWalk R m) :
    w.twistUnit • w 0 = w (Fin.last m) :=
  Classical.choose_spec w.2

theorem EquivEndWalk.twistUnit_unique {w : EquivEndWalk R m} {lam : Rˣ}
    (h : lam • w 0 = w (Fin.last m)) : lam = w.twistUnit :=
  FareyVertex.units_smul_injective (w 0) (h.trans w.twistUnit_spec.symm)

@[simp]
theorem EquivEndWalk.twistUnit_sl2_smul (A : SL(2, R)) (w : EquivEndWalk R m) :
    (A • w).twistUnit = w.twistUnit := by
  symm
  apply EquivEndWalk.twistUnit_unique
  rw [EquivEndWalk.smul_apply, EquivEndWalk.smul_apply, ← FareyVertex.sl2_smul_comm_unit,
    w.twistUnit_spec]

theorem EquivEndWalk.val_twistUnit_of_head_eq_e1 {w : EquivEndWalk R m}
    (h0 : w 0 = FareyVertex.e1) : (w.twistUnit : R) = (w (Fin.last m)).fst := by
  have h := congrArg FareyVertex.fst w.twistUnit_spec
  simpa [h0] using h

theorem EquivEndWalk.twistUnit_of_last_eq_neg {w : EquivEndWalk R m}
    (hl : w (Fin.last m) = -w 0) : w.twistUnit = -1 := by
  symm
  apply EquivEndWalk.twistUnit_unique
  simp [hl]

/-- Twisted periodicity exponent for Euclidean quotient `q` and remainder `r` mod `m`. -/
@[expose] def twistExp (m : ℕ) (q r : ℤ) : ℤ :=
  if Even (m : ℤ) then q * (if Even r then 1 else -1)
  else if Even q then 0 else if Even r then 1 else -1

@[simp] theorem twistExp_zero_q (m : ℕ) (r : ℤ) : twistExp m 0 r = 0 := by simp [twistExp]

@[simp] theorem twistExp_one_zero (m : ℕ) : twistExp m 1 0 = 1 := by simp [twistExp]

private lemma twistExp_succ_q (m : ℕ) (q r : ℤ) :
    twistExp m (q + 1) r = twistExp m q r + if Even (q * (m : ℤ) + r) then 1 else -1 := by
  unfold twistExp
  by_cases hm : Even (m : ℤ)
  · have hqm : Even (q * (m : ℤ)) := hm.mul_left q
    have hev : Even (q * (m : ℤ) + r) ↔ Even r := by simp [Int.even_add, hqm]
    simp only [hm, ↓reduceIte, hev]
    split_ifs <;> ring
  · have hqm : Even (q * (m : ℤ)) ↔ Even q := by simp [Int.even_mul, hm]
    have hq1 : Even (q + 1) ↔ ¬Even q := Int.even_add_one
    by_cases hq : Even q <;> by_cases hr : Even r <;>
      simp [hm, hq, hr, hq1, Int.even_add, hqm]

private lemma twistExp_succ_r (m : ℕ) (q r : ℤ) :
    twistExp m q (r + 1) = -twistExp m q r := by
  unfold twistExp
  have hr1 : Even (r + 1) ↔ ¬Even r := Int.even_add_one
  by_cases hm : Even (m : ℤ) <;> by_cases hq : Even q <;> by_cases hr : Even r <;>
    simp [hm, hq, hr, hr1]

private lemma twistExp_wrap {m : ℕ} (q : ℤ) :
    twistExp m (q + 1) 0 - 1 = -twistExp m q ((m : ℤ) - 1) := by
  unfold twistExp
  have h1 : Even ((m : ℤ) - 1) ↔ ¬Even (m : ℤ) := by
    have ha := Int.even_add_one (n := (m : ℤ) - 1)
    rw [sub_add_cancel] at ha
    exact iff_not_comm.mp ha
  have hq1 : Even (q + 1) ↔ ¬Even q := Int.even_add_one
  by_cases hm : Even (m : ℤ) <;> by_cases hq : Even q <;> simp [hm, h1, hq, hq1]

/-- Remainder index `(i % m)` in `Fin (m + 1)` for `1 ≤ m`. -/
@[expose] def modFin (m : ℕ) (hm : 1 ≤ m) (i : ℤ) : Fin (m + 1) :=
  ⟨(i % (m : ℤ)).toNat, by
    have hm0 : (0 : ℤ) < (m : ℤ) := by omega
    have h1 : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
    have h2 : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i hm0
    omega⟩

private lemma modFin_eq_mk {m : ℕ} (hm : 1 ≤ m) {i r : ℤ} (hmod : i % (m : ℤ) = r)
    {k : ℕ} (hk : r.toNat = k) (hklt : k < m + 1) :
    modFin m hm i = ⟨k, hklt⟩ :=
  Fin.ext (by simp [modFin, hmod, hk])

/-- Bi-infinite twisted periodic extension of `w : EquivEndWalk R m` (`1 ≤ m`) to
`ℤ → FareyVertex R`. -/
@[expose] noncomputable def EquivEndWalk.extend {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m)
    (i : ℤ) : FareyVertex R :=
  (w.twistUnit ^ twistExp m (i / (m : ℤ)) (i % (m : ℤ))) • w (modFin m hm i)

theorem EquivEndWalk.extend_of_lt {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) {k : ℕ}
    (hk : k < m) : w.extend hm (k : ℤ) = w ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  have hdiv : (k : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hmod : (k : ℤ) % (m : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have hfin : modFin m hm (k : ℤ) = ⟨k, Nat.lt_succ_of_lt hk⟩ := modFin_eq_mk hm hmod (by simp) _
  simp [EquivEndWalk.extend, hdiv, hfin]

@[simp]
theorem EquivEndWalk.extend_zero {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) :
    w.extend hm 0 = w 0 := by
  simpa using w.extend_of_lt hm hm

@[simp]
theorem EquivEndWalk.extend_one {m : ℕ} (hm : 2 ≤ m) (w : EquivEndWalk R m) :
    w.extend (by omega) 1 = w 1 := by
  have h := w.extend_of_lt (by omega) (k := 1) hm
  simpa [fin_one_eq_mk (m := m) (by omega)] using h

@[simp]
theorem EquivEndWalk.extend_m {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) :
    w.extend hm (m : ℤ) = w (Fin.last m) := by
  have hdiv : (m : ℤ) / (m : ℤ) = 1 := Int.ediv_self (by omega)
  have hfin : modFin m hm (m : ℤ) = 0 := modFin_eq_mk hm Int.emod_self rfl _
  simp [EquivEndWalk.extend, hdiv, hfin, w.twistUnit_spec]

theorem EquivEndWalk.extend_of_le {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) {k : ℕ}
    (hk : k ≤ m) : w.extend hm (k : ℤ) = w ⟨k, Nat.lt_succ_of_le hk⟩ := by
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · exact w.extend_of_lt hm hlt
  · simp [Fin.last]

theorem EquivEndWalk.extend_add_m {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) (i : ℤ) :
    w.extend hm (i + (m : ℤ)) =
      (if Even i then w.twistUnit else w.twistUnit⁻¹) • w.extend hm i := by
  have hdiv : (i + (m : ℤ)) / (m : ℤ) = i / (m : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)), Int.ediv_self (by omega)]
  have hmod : (i + (m : ℤ)) % (m : ℤ) = i % (m : ℤ) := Int.add_emod_right i (m : ℤ)
  have hfin : modFin m hm (i + (m : ℤ)) = modFin m hm i := Fin.ext (by simp [modFin, hmod])
  have hi_eq : (i / (m : ℤ)) * (m : ℤ) + i % (m : ℤ) = i := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod i (m : ℤ)
  have hexp :
      twistExp m ((i + (m : ℤ)) / (m : ℤ)) ((i + (m : ℤ)) % (m : ℤ)) =
        (if Even i then (1 : ℤ) else -1) + twistExp m (i / (m : ℤ)) (i % (m : ℤ)) := by
    rw [hdiv, hmod, twistExp_succ_q m (i / (m : ℤ)) (i % (m : ℤ)), hi_eq, add_comm]
  dsimp only [EquivEndWalk.extend]
  rw [hexp, hfin, zpow_add, mul_smul]
  by_cases hi : Even i <;> simp [hi]

theorem EquivEndWalk.extend_adj {m : ℕ} (hm : 1 ≤ m) (w : EquivEndWalk R m) (i : ℤ) :
    (fareyDigraph R).Adj (w.extend hm i) (w.extend hm (i + 1)) := by
  have hm0 : (0 : ℤ) < (m : ℤ) := by omega
  have hr_nonneg : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
  have hr_lt : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i hm0
  set q : ℤ := i / (m : ℤ)
  set r : ℤ := i % (m : ℤ)
  have hi_eq : i = q * (m : ℤ) + r := by
    simpa [q, r, mul_comm] using (Int.mul_ediv_add_emod i (m : ℤ)).symm
  have hmod_idx : modFin m hm i = ⟨r.toNat, by omega⟩ := Fin.ext rfl
  by_cases hwrap : r + 1 < (m : ℤ)
  · have hdiv1 : (i + 1) / (m : ℤ) = q := by
      rw [hi_eq, add_assoc, add_comm (q * (m : ℤ)) (r + 1),
        Int.add_mul_ediv_right (r + 1) q (by omega)]
      simp [Int.ediv_eq_zero_of_lt (by omega) hwrap]
    have hmod1 : (i + 1) % (m : ℤ) = r + 1 := by
      rw [hi_eq, add_assoc, add_comm (q * (m : ℤ)) (r + 1), Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) hwrap
    have hfin1 : modFin m hm (i + 1) = ⟨r.toNat + 1, by omega⟩ :=
      modFin_eq_mk hm hmod1 (by omega) _
    have hadj : (fareyDigraph R).Adj (w ⟨r.toNat, by omega⟩) (w ⟨r.toNat + 1, by omega⟩) :=
      w.1.adj' ⟨r.toNat, by omega⟩
    dsimp only [EquivEndWalk.extend]
    rw [hdiv1, hmod1, hmod_idx, hfin1, twistExp_succ_r, zpow_neg]
    exact (units_smul_adj_iff (w.twistUnit ^ twistExp m q r) _ _).mpr hadj
  · have hr_last : r = (m : ℤ) - 1 := by omega
    have hdiv1 : (i + 1) / (m : ℤ) = q + 1 := by
      rw [hi_eq, hr_last, show q * (m : ℤ) + ((m : ℤ) - 1) + 1 = (q + 1) * (m : ℤ) by ring,
        Int.mul_ediv_cancel _ (by omega)]
    have hmod1 : (i + 1) % (m : ℤ) = 0 := by
      rw [hi_eq, hr_last, show q * (m : ℤ) + ((m : ℤ) - 1) + 1 = (q + 1) * (m : ℤ) by ring,
        Int.mul_emod_left]
    have hfin1 : modFin m hm (i + 1) = 0 := modFin_eq_mk hm hmod1 rfl _
    have hadj : (fareyDigraph R).Adj (w ⟨r.toNat, by omega⟩) (w (Fin.last m)) := by
      have hstep := w.1.adj' ⟨m - 1, by omega⟩
      have hcast : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨r.toNat, by omega⟩ :=
        Fin.ext (by simp; omega)
      have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
      simpa [hcast, hsucc] using hstep
    have hwrap_exp : twistExp m (q + 1) 0 = -twistExp m q r + 1 := by
      rw [hr_last]
      linear_combination twistExp_wrap (m := m) q
    dsimp only [EquivEndWalk.extend]
    rw [hdiv1, hmod1, hmod_idx, hfin1, hwrap_exp, zpow_add, zpow_one, zpow_neg,
      mul_smul, w.twistUnit_spec]
    exact (units_smul_adj_iff (w.twistUnit ^ twistExp m q r) _ _).mpr hadj

@[simp]
theorem EquivEndWalk.extend_sl2_smul {m : ℕ} (hm : 1 ≤ m) (A : SL(2, R)) (w : EquivEndWalk R m)
    (i : ℤ) : (A • w).extend hm i = A • w.extend hm i := by
  simp only [EquivEndWalk.extend, EquivEndWalk.twistUnit_sl2_smul, EquivEndWalk.smul_apply]
  rw [FareyVertex.sl2_smul_comm_unit]

end TwistedExtension

/-! ### 4. Frieze–Walk Bijections (`2 ≤ m`) -/

section CorrespondenceMaps

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Skew-symmetric determinant pairing `u.fst * v.snd - u.snd * v.fst` on `FareyVertex R`. -/
@[expose] def vertexPairing (u v : FareyVertex R) : R :=
  u.fst * v.snd - u.snd * v.fst

private lemma vertexPairing_self (v : FareyVertex R) : vertexPairing v v = 0 := by
  simp only [vertexPairing]; ring

private lemma vertexPairing_smul_right (lam : Rˣ) (u v : FareyVertex R) :
    vertexPairing u (lam • v) = (lam : R) * vertexPairing u v := by
  simp only [vertexPairing, FareyVertex.units_smul_fst, FareyVertex.units_smul_snd]; ring

private lemma vertexPairing_eq_one_of_adj {u v : FareyVertex R} (h : (fareyDigraph R).Adj u v) :
    vertexPairing u v = 1 :=
  (fareyDigraph_adj u v).mp h

private lemma vertexPairing_plucker (v₀ v₁ v₂ v₃ : FareyVertex R) :
    vertexPairing v₀ v₂ * vertexPairing v₁ v₃ - vertexPairing v₁ v₂ * vertexPairing v₀ v₃ =
      vertexPairing v₀ v₁ * vertexPairing v₂ v₃ := by
  simp only [vertexPairing]; ring

/-- Raw frieze constructed from `w : EquivEndWalk R m` (`1 ≤ m`) via `vertexPairing`. -/
@[expose] noncomputable def EquivEndWalk.toFrieze (hm : 1 ≤ m) (w : EquivEndWalk R m) :
    Frieze R m where
  entry i r := vertexPairing (w.extend hm i) (w.extend hm (i + (r : ℤ)))
  border_zero_top i := by simp [vertexPairing_self]
  border_zero_bot i := by
    simp only [Fin.val_last, w.extend_add_m hm i]
    split_ifs <;> simp [vertexPairing_smul_right, vertexPairing_self]
  diamond_det_one i r h1 h2 := by
    have hrm1 : i + 1 + ((r - 1 : ℕ) : ℤ) = i + (r : ℤ) := by omega
    have hrp1 : i + ((r + 1 : ℕ) : ℤ) = i + (r : ℤ) + 1 := by omega
    have hir1 : i + 1 + (r : ℤ) = i + (r : ℤ) + 1 := by omega
    dsimp only
    rw [hrm1, hrp1, hir1, vertexPairing_plucker,
      vertexPairing_eq_one_of_adj (w.extend_adj hm i),
      vertexPairing_eq_one_of_adj (w.extend_adj hm (i + (r : ℤ))), mul_one]

/-- Construct a `SemiregularTameFrieze R m` from any `w : EquivEndWalk R m` (`2 ≤ m`) via the
determinant pairing of `w.extend`. -/
@[expose] noncomputable def EquivEndWalk.toSemiregularTameFrieze (hm : 2 ≤ m)
    (w : EquivEndWalk R m) : SemiregularTameFrieze R m where
  toFrieze := w.toFrieze (by omega)
  isTame := fun i r h1 h2 ↦ by
    rw [Frieze.det_block3x3_row0]
    simp only [EquivEndWalk.toFrieze]
    have h01 : i + ((r + 1 : ℕ) : ℤ) = i + (r : ℤ) + 1 := by omega
    have h02 : i + ((r + 2 : ℕ) : ℤ) = i + (r : ℤ) + 2 := by omega
    have h10 : i + 1 + ((r - 1 : ℕ) : ℤ) = i + (r : ℤ) := by omega
    have h11 : i + 1 + (r : ℤ) = i + (r : ℤ) + 1 := by omega
    have h12 : i + 1 + ((r + 1 : ℕ) : ℤ) = i + (r : ℤ) + 2 := by omega
    have h20 : i + 2 + ((r - 2 : ℕ) : ℤ) = i + (r : ℤ) := by omega
    have h21 : i + 2 + ((r - 1 : ℕ) : ℤ) = i + (r : ℤ) + 1 := by omega
    have h22 : i + 2 + (r : ℤ) = i + (r : ℤ) + 2 := by omega
    rw [h01, h02, h10, h11, h12, h20, h21, h22]
    simp only [vertexPairing]
    ring
  isSemiregular := fun _ i ↦ by
    simpa [EquivEndWalk.toFrieze] using vertexPairing_eq_one_of_adj (w.extend_adj (by omega) i)

@[simp, grind =]
theorem EquivEndWalk.toSemiregularTameFrieze_entry (hm : 2 ≤ m) (w : EquivEndWalk R m)
    (i : ℤ) (r : Fin (m + 1)) :
    (w.toSemiregularTameFrieze hm).toFrieze.entry i r =
      (w.extend (by omega) i).fst * (w.extend (by omega) (i + (r : ℤ))).snd -
        (w.extend (by omega) i).snd * (w.extend (by omega) (i + (r : ℤ))).fst := rfl

@[simp]
theorem EquivEndWalk.toSemiregularTameFrieze_sl2_smul (hm : 2 ≤ m) (A : SL(2, R))
    (w : EquivEndWalk R m) : (A • w).toSemiregularTameFrieze hm = w.toSemiregularTameFrieze hm := by
  ext i r
  simp only [EquivEndWalk.toSemiregularTameFrieze_entry, EquivEndWalk.extend_sl2_smul]
  exact pairing_sl2_smul A _ _

/-- First-coordinate helper `M₁(j)` extracting diagonal `1` of a `SemiregularTameFrieze`. -/
@[expose] def semiregularEntryM1 (F : SemiregularTameFrieze R m) (j : Fin (m + 1)) : R :=
  if hj : j.1 = 0 then -1 else F.toFrieze.entry 1 ⟨j.1 - 1, by omega⟩

theorem semiregularEntryM1_zero (F : SemiregularTameFrieze R m) :
    semiregularEntryM1 F 0 = -1 := rfl

theorem semiregularEntryM1_of_pos (F : SemiregularTameFrieze R m) {j : Fin (m + 1)}
    (hj : 0 < j.1) :
    semiregularEntryM1 F j = F.toFrieze.entry 1 ⟨j.1 - 1, by omega⟩ := by
  simp [semiregularEntryM1, Nat.ne_of_gt hj]

theorem semiregularToBase_coprime (hm : 2 ≤ m) (F : SemiregularTameFrieze R m)
    (j : Fin (m + 1)) : IsCoprime (-semiregularEntryM1 F j) (F.toFrieze.entry 0 j) := by
  by_cases hj0 : j.1 = 0
  · have hjz : j = 0 := Fin.ext hj0
    subst hjz
    simp only [semiregularEntryM1_zero, neg_neg, Frieze.border_zero_top]
    exact isCoprime_one_left
  · by_cases hjm : j.1 = m
    · have hjlast : j = Fin.last m := Fin.ext hjm
      subst hjlast
      have hpen := F.toFrieze.row_penultimate_mul_succ hm 0
      rw [zero_add] at hpen
      have hfin : (⟨(Fin.last m).1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [F.toFrieze.border_zero_bot 0, semiregularEntryM1_of_pos F (by simp; omega), hfin]
      exact ⟨-F.toFrieze.entry 0 ⟨m - 1, by omega⟩, 0, by linear_combination hpen⟩
    · have hdia := F.toFrieze.diamond_det_one 0 j.1 (by omega) (by omega)
      rw [zero_add] at hdia
      have hjmk : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
      rw [hjmk] at hdia
      rw [semiregularEntryM1_of_pos F (by omega)]
      refine ⟨F.toFrieze.entry 0 ⟨j.1 + 1, by omega⟩, F.toFrieze.entry 1 j, ?_⟩
      linear_combination hdia

/-- Construct a `BaseEquivWalk R m` from a `SemiregularTameFrieze R m` (`2 ≤ m`). -/
@[expose] def semiregularTameFriezeToBaseEquivWalk (hm : 2 ≤ m) (F : SemiregularTameFrieze R m) :
    BaseEquivWalk R m :=
  ⟨{ toFun := fun j ↦
       FareyVertex.mk (-semiregularEntryM1 F j) (F.toFrieze.entry 0 j)
         (semiregularToBase_coprime hm F j)
     adj' := fun i ↦ by
       rw [fareyDigraph_adj]
       dsimp only
       by_cases hi0 : i.1 = 0
       · have hic : i.castSucc = 0 := Fin.ext hi0
         have his : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
         rw [hic, his, semiregularEntryM1_zero, semiregularEntryM1_of_pos F (by simp)]
         have hz : (⟨(⟨1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 1)) = 0 :=
           Fin.ext (by simp)
         have h01 : F.toFrieze.entry 0 ⟨1, by omega⟩ = 1 := F.isSemiregular (by omega) 0
         rw [hz, F.toFrieze.border_zero_top, F.toFrieze.border_zero_top, h01]
         ring
       · have hdia := F.toFrieze.diamond_det_one 0 i.1 (by omega) (by omega)
         rw [zero_add] at hdia
         have hci : i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
         have hsi : i.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp)
         rw [hci, hsi, semiregularEntryM1_of_pos F (by simp; omega),
           semiregularEntryM1_of_pos F (by simp)]
         have hsub : (⟨(⟨i.1 + 1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 1)) =
             ⟨i.1, by omega⟩ := Fin.ext (by simp)
         have hsub0 : (⟨(⟨i.1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 1)) =
             ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp)
         rw [hsub, hsub0]
         linear_combination hdia },
    by
      refine ⟨?_, ?_, ?_⟩
      · ext <;> simp [semiregularEntryM1_zero]
      · have h1eq : (1 : Fin (m + 1)) = ⟨1, by omega⟩ := fin_one_eq_mk (by omega)
        ext
        · dsimp
          rw [h1eq, semiregularEntryM1_of_pos F (by simp)]
          have hz : (⟨(⟨1, by omega⟩ : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 1)) = 0 :=
            Fin.ext (by simp)
          rw [hz, F.toFrieze.border_zero_top, neg_zero]
        · dsimp
          rw [h1eq]
          exact F.isSemiregular (by omega) 0
      · rw [FareyVertex.equivVertex_e1_iff]
        refine ⟨by simp, ?_⟩
        dsimp
        rw [semiregularEntryM1_of_pos F (by simp; omega)]
        have hfin : (⟨(Fin.last m).1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hfin]
        have hpen := F.toFrieze.row_penultimate_mul_succ hm 0
        rw [zero_add] at hpen
        exact isUnit_iff_exists_inv.mpr ⟨-F.toFrieze.entry 0 ⟨m - 1, by omega⟩,
          by linear_combination hpen⟩⟩

@[simp, grind =]
theorem semiregularTameFriezeToBaseEquivWalk_fst (hm : 2 ≤ m) (F : SemiregularTameFrieze R m)
    (j : Fin (m + 1)) :
    (semiregularTameFriezeToBaseEquivWalk hm F j).fst = -semiregularEntryM1 F j := rfl

@[simp, grind =]
theorem semiregularTameFriezeToBaseEquivWalk_snd (hm : 2 ≤ m) (F : SemiregularTameFrieze R m)
    (j : Fin (m + 1)) :
    (semiregularTameFriezeToBaseEquivWalk hm F j).snd = F.toFrieze.entry 0 j := rfl

/-- For `2 ≤ m`, `BaseEquivWalk R m` is canonically equivalent to `SemiregularTameFrieze R m`. -/
@[expose] noncomputable def baseEquivWalkEquivSemiregularTameFrieze (hm : 2 ≤ m) :
    BaseEquivWalk R m ≃ SemiregularTameFrieze R m where
  toFun w := w.toEquivEndWalk.toSemiregularTameFrieze hm
  invFun F := semiregularTameFriezeToBaseEquivWalk hm F
  left_inv w := by
    apply BaseEquivWalk.ext
    intro j
    have hjle : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    have hjk : (⟨j.1, Nat.lt_succ_of_le hjle⟩ : Fin (m + 1)) = j := Fin.ext rfl
    apply FareyVertex.ext
    · by_cases hj0 : j.1 = 0
      · have hjz : j = 0 := Fin.ext hj0
        subst hjz; rw [w.zero_eq]; simp [semiregularEntryM1_zero]
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        rw [semiregularTameFriezeToBaseEquivWalk_fst, semiregularEntryM1_of_pos _ hjpos,
          EquivEndWalk.toSemiregularTameFrieze_entry, w.toEquivEndWalk.extend_one hm,
          w.toEquivEndWalk_apply, w.one_eq]
        have hadd : (1 : ℤ) + ((⟨j.1 - 1, by omega⟩ : Fin (m + 1)).1 : ℤ) = (j.1 : ℤ) := by
          simp; omega
        rw [hadd, w.toEquivEndWalk.extend_of_le (by omega) hjle, w.toEquivEndWalk_apply, hjk]
        simp [FareyVertex.e2_fst, FareyVertex.e2_snd]
    · rw [semiregularTameFriezeToBaseEquivWalk_snd, EquivEndWalk.toSemiregularTameFrieze_entry,
        zero_add, w.toEquivEndWalk.extend_zero (by omega),
        w.toEquivEndWalk.extend_of_le (by omega) hjle, w.toEquivEndWalk_apply,
        w.toEquivEndWalk_apply, w.zero_eq, hjk]
      simp
  right_inv F := by
    apply SemiregularTameFrieze.toTameFrieze_injective
    apply TameFrieze.ext_zero_one
    · ext r
      let b := semiregularTameFriezeToBaseEquivWalk hm F
      have hrle : r.1 ≤ m := Nat.lt_succ_iff.mp r.2
      have hrk : (⟨r.1, Nat.lt_succ_of_le hrle⟩ : Fin (m + 1)) = r := Fin.ext rfl
      change (b.toEquivEndWalk.toSemiregularTameFrieze hm).toFrieze.entry 0 r =
        F.toFrieze.entry 0 r
      rw [EquivEndWalk.toSemiregularTameFrieze_entry, zero_add,
        b.toEquivEndWalk.extend_zero (by omega), BaseEquivWalk.toEquivEndWalk_apply, b.zero_eq,
        b.toEquivEndWalk.extend_of_le (by omega) hrle, BaseEquivWalk.toEquivEndWalk_apply, hrk]
      simp [b]
    · ext r
      by_cases hr0 : r = 0
      · subst hr0
        change (EquivEndWalk.toSemiregularTameFrieze hm
          (semiregularTameFriezeToBaseEquivWalk hm F).toEquivEndWalk).toFrieze.entry 1 0 =
          F.toFrieze.entry 1 0
        rw [Frieze.border_zero_top, Frieze.border_zero_top]
      · by_cases hrm : r = Fin.last m
        · subst hrm
          change (EquivEndWalk.toSemiregularTameFrieze hm
            (semiregularTameFriezeToBaseEquivWalk hm F).toEquivEndWalk).toFrieze.entry 1
              (Fin.last m) = F.toFrieze.entry 1 (Fin.last m)
          rw [Frieze.border_zero_bot, Frieze.border_zero_bot]
        · have hrlt : r.1 < m :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) fun h ↦ hrm (Fin.ext h)
          have hrle : r.1 + 1 ≤ m := by omega
          have hadd : (1 : ℤ) + (r.1 : ℤ) = ((r.1 + 1 : ℕ) : ℤ) := by push_cast; ring
          let b := semiregularTameFriezeToBaseEquivWalk hm F
          change (b.toEquivEndWalk.toSemiregularTameFrieze hm).toFrieze.entry 1 r =
            F.toFrieze.entry 1 r
          rw [EquivEndWalk.toSemiregularTameFrieze_entry, b.toEquivEndWalk.extend_one hm,
            BaseEquivWalk.toEquivEndWalk_apply, b.one_eq, hadd,
            b.toEquivEndWalk.extend_of_le (by omega) hrle, BaseEquivWalk.toEquivEndWalk_apply,
            semiregularTameFriezeToBaseEquivWalk_fst, semiregularEntryM1_of_pos _ (by simp)]
          have hsub : (⟨(⟨r.1 + 1, Nat.lt_succ_of_le hrle⟩ : Fin (m + 1)).1 - 1, by omega⟩ :
              Fin (m + 1)) = r := Fin.ext (by simp)
          rw [hsub]
          simp

@[simp]
theorem baseEquivWalkEquivSemiregularTameFrieze_apply (hm : 2 ≤ m) (w : BaseEquivWalk R m) :
    baseEquivWalkEquivSemiregularTameFrieze hm w = w.toEquivEndWalk.toSemiregularTameFrieze hm :=
  rfl

@[simp]
theorem baseEquivWalkEquivSemiregularTameFrieze_symm_apply (hm : 2 ≤ m)
    (F : SemiregularTameFrieze R m) :
    (baseEquivWalkEquivSemiregularTameFrieze hm).symm F =
      semiregularTameFriezeToBaseEquivWalk hm F := rfl

/-- For `2 ≤ m`, `SL(2, R)`-orbits of `EquivEndWalk R m` are canonically equivalent to
`SemiregularTameFrieze R m`. -/
@[expose] noncomputable def equivEndWalkQuotientEquivSemiregularTameFrieze (hm : 2 ≤ m) :
    Quotient (MulAction.orbitRel (SL(2, R)) (EquivEndWalk R m)) ≃ SemiregularTameFrieze R m :=
  (equivEndWalkQuotientEquivBaseEquivWalk R (by omega)).trans
    (baseEquivWalkEquivSemiregularTameFrieze hm)

@[simp]
theorem equivEndWalkQuotientEquivSemiregularTameFrieze_mk (hm : 2 ≤ m) (w : EquivEndWalk R m) :
    equivEndWalkQuotientEquivSemiregularTameFrieze hm (Quotient.mk _ w) =
      w.toSemiregularTameFrieze hm := by
  change (baseEquivWalkEquivSemiregularTameFrieze hm)
      (equivEndWalkQuotientEquivBaseEquivWalk R (by omega) (Quotient.mk _ w)) =
    w.toSemiregularTameFrieze hm
  rw [equivEndWalkQuotientEquivBaseEquivWalk_mk, baseEquivWalkEquivSemiregularTameFrieze_apply,
    EquivEndWalk.normalize_toEquivEndWalk, EquivEndWalk.toSemiregularTameFrieze_sl2_smul]

/-- For `2 ≤ m`, `SL(2, R)`-orbits of `EquivEndWalk R m` correspond bijectively to `Rˣ`-orbits of
`TameFrieze R m`. -/
@[expose] noncomputable def equivEndWalkQuotientEquivTameFriezeQuotient (hm : 2 ≤ m) :
    Quotient (MulAction.orbitRel (SL(2, R)) (EquivEndWalk R m)) ≃
      Quotient (MulAction.orbitRel Rˣ (TameFrieze R m)) :=
  (equivEndWalkQuotientEquivSemiregularTameFrieze hm).trans
    (Frieze.quotientUnitEquivSemiregular hm).symm

end CorrespondenceMaps

end fareyDigraph

namespace Frieze

variable {R : Type*} [CommRing R] {m : ℕ}

/-- For `2 ≤ m`, every tame frieze decomposes uniquely as a unit factor in `Rˣ` times a normalized
farey walk `BaseEquivWalk R m`. -/
@[expose] noncomputable def tameFriezeEquivProdBaseEquivWalk (hm : 2 ≤ m) :
    TameFrieze R m ≃ Rˣ × fareyDigraph.BaseEquivWalk R m :=
  (tameFriezeEquivProdSemiregular hm).trans
    (Equiv.prodCongr (Equiv.refl Rˣ)
      (fareyDigraph.baseEquivWalkEquivSemiregularTameFrieze hm).symm)

end Frieze

namespace fareyDigraph

section RegularCorrespondence

variable {R : Type*} [CommRing R] {m : ℕ}

theorem baseEquivWalk_last_eq_neg_e1_iff (hm : 2 ≤ m) (w : BaseEquivWalk R m) :
    w (Fin.last m) = -FareyVertex.e1 ↔
      (baseEquivWalkEquivSemiregularTameFrieze hm w).toFrieze.IsRegular := by
  set F := baseEquivWalkEquivSemiregularTameFrieze hm w
  have hw_eq : (baseEquivWalkEquivSemiregularTameFrieze hm).symm F = w :=
    (baseEquivWalkEquivSemiregularTameFrieze hm).left_inv w
  have hpen := F.toFrieze.row_penultimate_mul_succ hm 0
  rw [zero_add] at hpen
  have hfin : (⟨(Fin.last m).1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by simp)
  have hw_last : (w (Fin.last m)).fst = -F.toFrieze.entry 1 ⟨m - 1, by omega⟩ := by
    have hfst := congrArg (fun x : BaseEquivWalk R m ↦ (x (Fin.last m)).fst) hw_eq.symm
    simpa [semiregularTameFriezeToBaseEquivWalk_fst,
      semiregularEntryM1_of_pos F (j := Fin.last m) (by simp; omega), hfin] using hfst
  have hw_last_snd : (w (Fin.last m)).snd = 0 :=
    ((FareyVertex.equivVertex_e1_iff (w (Fin.last m))).mp w.equiv_last).1
  rw [F.toFrieze.isRegular_iff_entry_zero hm]
  simp only [F.isSemiregular (by omega) 0, true_and]
  constructor
  · intro h
    have hfst := congrArg FareyVertex.fst h
    rw [hw_last, FareyVertex.neg_fst, FareyVertex.e1_fst] at hfst
    have h1 : F.toFrieze.entry 1 ⟨m - 1, by omega⟩ = 1 := by linear_combination -hfst
    simpa [h1] using hpen
  · intro h0
    have h1 : F.toFrieze.entry 1 ⟨m - 1, by omega⟩ = 1 := by simpa [h0] using hpen
    ext
    · rw [hw_last, h1, FareyVertex.neg_fst, FareyVertex.e1_fst]
    · rw [hw_last_snd, FareyVertex.neg_snd, FareyVertex.e1_snd, neg_zero]

/-- For `2 ≤ m`, `BaseRegularWalk R m` is canonically equivalent to `RegularTameFrieze R m`. -/
@[expose] noncomputable def baseRegularWalkEquivRegularTameFrieze (hm : 2 ≤ m) :
    BaseRegularWalk R m ≃ RegularTameFrieze R m where
  toFun w :=
    let F := baseEquivWalkEquivSemiregularTameFrieze hm w.toBaseEquivWalk
    ⟨F.toFrieze, F.isTame, (baseEquivWalk_last_eq_neg_e1_iff hm w.toBaseEquivWalk).mp w.last_eq⟩
  invFun F :=
    let b := (baseEquivWalkEquivSemiregularTameFrieze hm).symm F.toSemiregularTameFrieze
    ⟨b.1, b.zero_eq, b.one_eq, by
      have hreg : (baseEquivWalkEquivSemiregularTameFrieze hm b).toFrieze.IsRegular := by
        dsimp only [b]
        rw [Equiv.apply_symm_apply]
        exact F.isRegular
      exact (baseEquivWalk_last_eq_neg_e1_iff hm b).mpr hreg⟩
  left_inv w := by
    apply BaseRegularWalk.ext
    intro i
    exact congrArg (fun x : BaseEquivWalk R m ↦ x i)
      ((baseEquivWalkEquivSemiregularTameFrieze hm).left_inv w.toBaseEquivWalk)
  right_inv F := by
    ext i r
    exact congrArg (fun x : SemiregularTameFrieze R m ↦ x.toFrieze.entry i r)
      ((baseEquivWalkEquivSemiregularTameFrieze hm).right_inv F.toSemiregularTameFrieze)

@[simp]
theorem baseRegularWalkEquivRegularTameFrieze_apply_entry (hm : 2 ≤ m) (w : BaseRegularWalk R m)
    (i : ℤ) (r : Fin (m + 1)) :
    (baseRegularWalkEquivRegularTameFrieze hm w).toFrieze.entry i r =
      (w.toBaseEquivWalk.toEquivEndWalk.toSemiregularTameFrieze hm).toFrieze.entry i r := rfl

/-- For `2 ≤ m`, `SL(2, R)`-orbits of `SemiclosedWalk R m` are canonically equivalent to
`RegularTameFrieze R m`. -/
@[expose] noncomputable def semiclosedWalkQuotientEquivRegularTameFrieze (hm : 2 ≤ m) :
    Quotient (MulAction.orbitRel (SL(2, R)) (SemiclosedWalk R m)) ≃ RegularTameFrieze R m :=
  (semiclosedWalkQuotientEquivBaseRegularWalk R (by omega)).trans
    (baseRegularWalkEquivRegularTameFrieze hm)

/-- For `2 ≤ m`, `BaseSemiclosedWalk R m` splits as `R × RegularTameFrieze R m`. -/
@[expose] noncomputable def baseSemiclosedWalkEquivProdRegularTameFrieze (hm : 2 ≤ m) :
    BaseSemiclosedWalk R m ≃ R × RegularTameFrieze R m :=
  (baseSemiclosedWalkEquivProdBaseRegularWalk R (by omega)).trans
    (Equiv.prodCongr (Equiv.refl R) (baseRegularWalkEquivRegularTameFrieze hm))

end RegularCorrespondence

end fareyDigraph

/-! ### 5. `ZMod n` Cardinalities and Chinese Remainder Multiplicativity -/

namespace Frieze

/-- Over `ZMod n` (`n ≠ 0`) with `2 ≤ m`,
`|TameFrieze (ZMod n) m| = φ(n) * |BaseEquivWalk (ZMod n) m|`. -/
theorem card_tameFrieze_zmod_eq_totient_mul_baseEquivWalk {n m : ℕ} [NeZero n] (hm : 2 ≤ m) :
    Fintype.card (TameFrieze (ZMod n) m) =
      Nat.totient n * Fintype.card (fareyDigraph.BaseEquivWalk (ZMod n) m) := by
  rw [Fintype.card_congr (tameFriezeEquivProdBaseEquivWalk (R := ZMod n) hm), Fintype.card_prod,
    ZMod.card_units_eq_totient]

end Frieze

namespace fareyDigraph

/-- Over `ZMod n` (`n ≠ 0`) with `2 ≤ m`,
`|BaseSemiclosedWalk (ZMod n) m| = n * |RegularTameFrieze (ZMod n) m|`. -/
theorem card_baseSemiclosedWalk_zmod_eq_mul_regularTameFrieze {n m : ℕ} [NeZero n] (hm : 2 ≤ m) :
    Fintype.card (BaseSemiclosedWalk (ZMod n) m) =
      n * Fintype.card (RegularTameFrieze (ZMod n) m) := by
  rw [Fintype.card_congr (baseSemiclosedWalkEquivProdRegularTameFrieze (R := ZMod n) hm),
    Fintype.card_prod, ZMod.card]

section WalkCRT

section WalkMap

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Push a `BaseEquivWalk R m` forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def BaseEquivWalk.map (φ : R →+* S) (w : BaseEquivWalk R m) : BaseEquivWalk S m :=
  ⟨mapFinWalk φ w.1, ⟨by simp [w.zero_eq], by simp [w.one_eq], by
    obtain ⟨lam, hlam⟩ := w.equiv_last
    refine ⟨Units.map φ.toMonoidHom lam, ?_⟩
    simpa using congrArg (FareyVertex.map φ) hlam⟩⟩

@[simp, grind =] theorem BaseEquivWalk.map_apply (φ : R →+* S) (w : BaseEquivWalk R m)
    (i : Fin (m + 1)) : w.map φ i = (w i).map φ := rfl

/-- Transport `BaseEquivWalk` across a ring isomorphism `e : R ≃+* S`. -/
@[expose] def BaseEquivWalk.ringEquiv (e : R ≃+* S) : BaseEquivWalk R m ≃ BaseEquivWalk S m where
  toFun := BaseEquivWalk.map e.toRingHom
  invFun := BaseEquivWalk.map e.symm.toRingHom
  left_inv w := by ext i <;> simp [BaseEquivWalk.map_apply]
  right_inv w := by ext i <;> simp [BaseEquivWalk.map_apply]

/-- Push a `BaseSemiclosedWalk R m` forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def BaseSemiclosedWalk.map (φ : R →+* S) (w : BaseSemiclosedWalk R m) :
    BaseSemiclosedWalk S m :=
  ⟨mapFinWalk φ w.1, by simp [w.zero_eq, w.last_eq]⟩

@[simp, grind =] theorem BaseSemiclosedWalk.map_apply (φ : R →+* S) (w : BaseSemiclosedWalk R m)
    (i : Fin (m + 1)) : w.map φ i = (w i).map φ := rfl

/-- Transport `BaseSemiclosedWalk` across a ring isomorphism `e : R ≃+* S`. -/
@[expose] def BaseSemiclosedWalk.ringEquiv (e : R ≃+* S) :
    BaseSemiclosedWalk R m ≃ BaseSemiclosedWalk S m where
  toFun := BaseSemiclosedWalk.map e.toRingHom
  invFun := BaseSemiclosedWalk.map e.symm.toRingHom
  left_inv w := by ext i <;> simp [BaseSemiclosedWalk.map_apply]
  right_inv w := by ext i <;> simp [BaseSemiclosedWalk.map_apply]

end WalkMap

/-- Canonical product decomposition
`BaseEquivWalk (R × S) m ≃ BaseEquivWalk R m × BaseEquivWalk S m`. -/
@[expose] def BaseEquivWalk.prodEquiv (R S : Type*) [CommRing R] [CommRing S] (m : ℕ) :
    BaseEquivWalk (R × S) m ≃ BaseEquivWalk R m × BaseEquivWalk S m where
  toFun w := (w.map (RingHom.fst R S), w.map (RingHom.snd R S))
  invFun p :=
    let w : (fareyDigraph (R × S)).FinWalk m :=
      ((fareyDigraphProdIso R S).mapFinWalkEquiv m).symm
        ((Digraph.tensorProdFinWalkEquiv (fareyDigraph R) (fareyDigraph S) m).symm (p.1.1, p.2.1))
    ⟨w, ⟨by ext <;> simp [w, p.1.zero_eq, p.2.zero_eq],
      by ext <;> simp [w, p.1.one_eq, p.2.one_eq], by
        rw [FareyVertex.equivVertex_e1_iff]
        have h1 := (FareyVertex.equivVertex_e1_iff (p.1 (Fin.last m))).mp p.1.equiv_last
        have h2 := (FareyVertex.equivVertex_e1_iff (p.2 (Fin.last m))).mp p.2.equiv_last
        exact ⟨Prod.ext h1.1 h2.1, Prod.isUnit_iff.mpr ⟨h1.2, h2.2⟩⟩⟩⟩
  left_inv w := by ext i <;> rfl
  right_inv p := Prod.ext (by ext i <;> rfl) (by ext i <;> rfl)

/-- Chinese remainder decomposition for `BaseEquivWalk (ZMod (a * b)) m` when `a.Coprime b`. -/
@[expose] def baseEquivWalkZModMulEquiv {a b : ℕ} (h : a.Coprime b) (m : ℕ) :
    BaseEquivWalk (ZMod (a * b)) m ≃ BaseEquivWalk (ZMod a) m × BaseEquivWalk (ZMod b) m :=
  (BaseEquivWalk.ringEquiv (ZMod.chineseRemainder h)).trans
    (BaseEquivWalk.prodEquiv (ZMod a) (ZMod b) m)

/-- Cardinality multiplicativity for `BaseEquivWalk (ZMod (a * b)) m` when `a.Coprime b`. -/
theorem card_baseEquivWalk_zmod_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (m : ℕ) :
    Fintype.card (BaseEquivWalk (ZMod (a * b)) m) =
      Fintype.card (BaseEquivWalk (ZMod a) m) * Fintype.card (BaseEquivWalk (ZMod b) m) := by
  have hab : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [Fintype.card_congr (baseEquivWalkZModMulEquiv h m), Fintype.card_prod]

/-- Canonical product decomposition
`BaseSemiclosedWalk (R × S) m ≃ BaseSemiclosedWalk R m × BaseSemiclosedWalk S m`. -/
@[expose] def BaseSemiclosedWalk.prodEquiv (R S : Type*) [CommRing R] [CommRing S] (m : ℕ) :
    BaseSemiclosedWalk (R × S) m ≃ BaseSemiclosedWalk R m × BaseSemiclosedWalk S m where
  toFun w := (w.map (RingHom.fst R S), w.map (RingHom.snd R S))
  invFun p :=
    let w : (fareyDigraph (R × S)).FinWalk m :=
      ((fareyDigraphProdIso R S).mapFinWalkEquiv m).symm
        ((Digraph.tensorProdFinWalkEquiv (fareyDigraph R) (fareyDigraph S) m).symm (p.1.1, p.2.1))
    ⟨w, ⟨by ext <;> simp [w, p.1.zero_eq, p.2.zero_eq],
      by ext <;> simp [w, p.1.last_eq, p.2.last_eq]⟩⟩
  left_inv w := by ext i <;> rfl
  right_inv p := Prod.ext (by ext i <;> rfl) (by ext i <;> rfl)

/-- Chinese remainder decomposition for `BaseSemiclosedWalk (ZMod (a * b)) m` when
`a.Coprime b`. -/
@[expose] def baseSemiclosedWalkZModMulEquiv {a b : ℕ} (h : a.Coprime b) (m : ℕ) :
    BaseSemiclosedWalk (ZMod (a * b)) m ≃
      BaseSemiclosedWalk (ZMod a) m × BaseSemiclosedWalk (ZMod b) m :=
  (BaseSemiclosedWalk.ringEquiv (ZMod.chineseRemainder h)).trans
    (BaseSemiclosedWalk.prodEquiv (ZMod a) (ZMod b) m)

/-- Cardinality multiplicativity for `BaseSemiclosedWalk (ZMod (a * b)) m` when `a.Coprime b`. -/
theorem card_baseSemiclosedWalk_zmod_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (m : ℕ) :
    Fintype.card (BaseSemiclosedWalk (ZMod (a * b)) m) =
      Fintype.card (BaseSemiclosedWalk (ZMod a) m) *
        Fintype.card (BaseSemiclosedWalk (ZMod b) m) := by
  have hab : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [Fintype.card_congr (baseSemiclosedWalkZModMulEquiv h m), Fintype.card_prod]

end WalkCRT

end fareyDigraph

namespace Frieze

section FriezeCRT

section FriezeMap

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Push a `TameFrieze R m` forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def mapTame (φ : R →+* S) (F : TameFrieze R m) : TameFrieze S m :=
  ⟨F.toFrieze.map φ, F.isTame.map φ⟩

@[simp, grind =] theorem mapTame_entry (φ : R →+* S) (F : TameFrieze R m) (i : ℤ)
    (r : Fin (m + 1)) : (mapTame φ F).toFrieze.entry i r = φ (F.toFrieze.entry i r) := rfl

/-- Transport `TameFrieze` across a ring isomorphism `e : R ≃+* S`. -/
@[expose] def tameFriezeRingEquiv (e : R ≃+* S) : TameFrieze R m ≃ TameFrieze S m where
  toFun := mapTame e.toRingHom
  invFun := mapTame e.symm.toRingHom
  left_inv F := by ext i r; simp
  right_inv F := by ext i r; simp

/-- Componentwise product of two friezes over `R` and `S`. -/
@[expose] def prodFriezePair (F₁ : Frieze R m) (F₂ : Frieze S m) : Frieze (R × S) m where
  entry i r := (F₁.entry i r, F₂.entry i r)
  border_zero_top i := by simp
  border_zero_bot i := by simp
  diamond_det_one i r h1 h2 := Prod.ext (F₁.diamond_det_one i r h1 h2)
    (F₂.diamond_det_one i r h1 h2)

theorem isTame_prodFriezePair {F₁ : Frieze R m} {F₂ : Frieze S m}
    (h1 : F₁.IsTame) (h2 : F₂.IsTame) : (prodFriezePair F₁ F₂).IsTame := by
  intro i r hr1 hr2
  have hfst : ((prodFriezePair F₁ F₂).block3x3 i r hr1 hr2).map (RingHom.fst R S) =
      F₁.block3x3 i r hr1 hr2 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hsnd : ((prodFriezePair F₁ F₂).block3x3 i r hr1 hr2).map (RingHom.snd R S) =
      F₂.block3x3 i r hr1 hr2 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
  apply Prod.ext
  · change (RingHom.fst R S) ((prodFriezePair F₁ F₂).block3x3 i r hr1 hr2).det = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hfst]
    exact h1 i r hr1 hr2
  · change (RingHom.snd R S) ((prodFriezePair F₁ F₂).block3x3 i r hr1 hr2).det = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hsnd]
    exact h2 i r hr1 hr2

/-- Push a `RegularTameFrieze R m` forward along a ring homomorphism `φ : R →+* S`. -/
@[expose] def mapRegular (φ : R →+* S) (F : RegularTameFrieze R m) : RegularTameFrieze S m :=
  ⟨F.toFrieze.map φ, F.isTame.map φ, F.isRegular.map φ⟩

@[simp, grind =] theorem mapRegular_entry (φ : R →+* S) (F : RegularTameFrieze R m) (i : ℤ)
    (r : Fin (m + 1)) : (mapRegular φ F).toFrieze.entry i r = φ (F.toFrieze.entry i r) := rfl

/-- Transport `RegularTameFrieze` across a ring isomorphism `e : R ≃+* S`. -/
@[expose] def regularTameFriezeRingEquiv (e : R ≃+* S) :
    RegularTameFrieze R m ≃ RegularTameFrieze S m where
  toFun := mapRegular e.toRingHom
  invFun := mapRegular e.symm.toRingHom
  left_inv F := by ext i r; simp
  right_inv F := by ext i r; simp

end FriezeMap

/-- Canonical product decomposition `TameFrieze (R × S) m ≃ TameFrieze R m × TameFrieze S m`. -/
@[expose] def tameFriezeProdEquiv (R S : Type*) [CommRing R] [CommRing S] (m : ℕ) :
    TameFrieze (R × S) m ≃ TameFrieze R m × TameFrieze S m where
  toFun F := (mapTame (RingHom.fst R S) F, mapTame (RingHom.snd R S) F)
  invFun p := ⟨prodFriezePair p.1.toFrieze p.2.toFrieze,
    isTame_prodFriezePair p.1.isTame p.2.isTame⟩
  left_inv F := by ext i r <;> rfl
  right_inv p := Prod.ext (by ext i r; rfl) (by ext i r; rfl)

/-- Chinese remainder decomposition for `TameFrieze (ZMod (a * b)) m` when `a.Coprime b`. -/
@[expose] def tameFriezeZModMulEquiv {a b : ℕ} (h : a.Coprime b) (m : ℕ) :
    TameFrieze (ZMod (a * b)) m ≃ TameFrieze (ZMod a) m × TameFrieze (ZMod b) m :=
  (tameFriezeRingEquiv (ZMod.chineseRemainder h)).trans (tameFriezeProdEquiv (ZMod a) (ZMod b) m)

/-- Cardinality multiplicativity for `TameFrieze (ZMod (a * b)) m` when `a.Coprime b`. -/
theorem card_tameFrieze_zmod_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (m : ℕ) :
    Fintype.card (TameFrieze (ZMod (a * b)) m) =
      Fintype.card (TameFrieze (ZMod a) m) * Fintype.card (TameFrieze (ZMod b) m) := by
  have hab : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [Fintype.card_congr (tameFriezeZModMulEquiv h m), Fintype.card_prod]

/-- Canonical product decomposition
`RegularTameFrieze (R × S) m ≃ RegularTameFrieze R m × RegularTameFrieze S m`. -/
@[expose] def regularTameFriezeProdEquiv (R S : Type*) [CommRing R] [CommRing S] (m : ℕ) :
    RegularTameFrieze (R × S) m ≃ RegularTameFrieze R m × RegularTameFrieze S m where
  toFun F := (mapRegular (RingHom.fst R S) F, mapRegular (RingHom.snd R S) F)
  invFun p :=
    ⟨prodFriezePair p.1.toFrieze p.2.toFrieze, isTame_prodFriezePair p.1.isTame p.2.isTame,
      ⟨fun hm i ↦ Prod.ext (p.1.isRegular.entry_one hm i) (p.2.isRegular.entry_one hm i),
       fun hm i ↦ Prod.ext (p.1.isRegular.entry_penultimate hm i)
         (p.2.isRegular.entry_penultimate hm i)⟩⟩
  left_inv F := by ext i r <;> rfl
  right_inv p := Prod.ext (by ext i r; rfl) (by ext i r; rfl)

/-- Chinese remainder decomposition for `RegularTameFrieze (ZMod (a * b)) m` when
`a.Coprime b`. -/
@[expose] def regularTameFriezeZModMulEquiv {a b : ℕ} (h : a.Coprime b) (m : ℕ) :
    RegularTameFrieze (ZMod (a * b)) m ≃
      RegularTameFrieze (ZMod a) m × RegularTameFrieze (ZMod b) m :=
  (regularTameFriezeRingEquiv (ZMod.chineseRemainder h)).trans
    (regularTameFriezeProdEquiv (ZMod a) (ZMod b) m)

/-- Cardinality multiplicativity for `RegularTameFrieze (ZMod (a * b)) m` when `a.Coprime b`. -/
theorem card_regularTameFrieze_zmod_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (m : ℕ) :
    Fintype.card (RegularTameFrieze (ZMod (a * b)) m) =
      Fintype.card (RegularTameFrieze (ZMod a) m) *
        Fintype.card (RegularTameFrieze (ZMod b) m) := by
  have hab : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  rw [Fintype.card_congr (regularTameFriezeZModMulEquiv h m), Fintype.card_prod]

end FriezeCRT

end Frieze

/-! ### 6. Concrete Correspondence Witnesses -/

namespace fareyDigraph

section Witnesses

/-- Under the width-`2` correspondence, `Frieze.antiPeriodicFrieze R` corresponds to the canonical
`3`-vertex normalized regular walk `e1 → e2 → -e1`. -/
private theorem antiPeriodicFrieze_baseWalk_witness (R : Type*) [CommRing R] :
    let w := (baseRegularWalkEquivRegularTameFrieze (R := R) (m := 2) (le_refl 2)).symm
      (Frieze.antiPeriodicFrieze R)
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧ w (Fin.last 2) = -FareyVertex.e1 := by
  intro w
  exact ⟨w.zero_eq, w.one_eq, w.last_eq⟩

/-- Under the width-`6` correspondence over `ZMod 5`, the semiregular non-regular tame frieze
`Frieze.zmodFiveWidthSixFrieze` maps to a `BaseEquivWalk (ZMod 5) 6` with terminal vertex
`(3, 0) = (-2, 0)`, twist unit `3 = -2`, and terminal vertex distinct from `-e1`. -/
private theorem zmodFiveWidthSixFrieze_baseEquivWalk_witness :
    let F : SemiregularTameFrieze (ZMod 5) 6 :=
      ⟨Frieze.zmodFiveWidthSixFrieze.toFrieze, Frieze.zmodFiveWidthSixFrieze.isTame,
        Frieze.zmodFiveWidthSixFrieze_isSemiregular⟩
    let w := (baseEquivWalkEquivSemiregularTameFrieze (R := ZMod 5) (m := 6) (by decide)).symm F
    w 0 = FareyVertex.e1 ∧ w 1 = FareyVertex.e2 ∧
      (w (Fin.last 6)).fst = (3 : ZMod 5) ∧ (w (Fin.last 6)).snd = 0 ∧
        (w.toEquivEndWalk.twistUnit : ZMod 5) = (3 : ZMod 5) ∧
          w (Fin.last 6) ≠ -FareyVertex.e1 := by
  intro F w
  have hlast_fst : (w (Fin.last 6)).fst = -F.toFrieze.entry 1 ⟨5, by omega⟩ := by
    change ((baseEquivWalkEquivSemiregularTameFrieze (R := ZMod 5) (m := 6) (by decide)).symm F
      (Fin.last 6)).fst = -F.toFrieze.entry 1 ⟨5, by omega⟩
    rw [baseEquivWalkEquivSemiregularTameFrieze_symm_apply,
      semiregularTameFriezeToBaseEquivWalk_fst, semiregularEntryM1_of_pos _ (by simp)]
    rfl
  have hlast_snd : (w (Fin.last 6)).snd = 0 := by
    change ((baseEquivWalkEquivSemiregularTameFrieze (R := ZMod 5) (m := 6) (by decide)).symm F
      (Fin.last 6)).snd = 0
    rw [baseEquivWalkEquivSemiregularTameFrieze_symm_apply,
      semiregularTameFriezeToBaseEquivWalk_snd]
    exact F.toFrieze.border_zero_bot 0
  have hval : F.toFrieze.entry 1 ⟨5, by omega⟩ = (2 : ZMod 5) := by decide
  have h3 : (w (Fin.last 6)).fst = (3 : ZMod 5) := by rw [hlast_fst, hval]; decide
  have htw : (w.toEquivEndWalk.twistUnit : ZMod 5) = (3 : ZMod 5) :=
    (w.toEquivEndWalk.val_twistUnit_of_head_eq_e1 w.zero_eq).trans h3
  refine ⟨w.zero_eq, w.one_eq, h3, hlast_snd, htw, ?_⟩
  intro heq
  have hfst := congrArg FareyVertex.fst heq
  rw [hlast_fst, hval, FareyVertex.neg_fst, FareyVertex.e1_fst] at hfst
  exact (by decide : -(2 : ZMod 5) ≠ -1) hfst

end Witnesses

end fareyDigraph

end PaperLib
