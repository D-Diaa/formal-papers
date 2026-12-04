module

public import PaperLib.Combinatorics.BoundedExpansion.Augmentation
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Polynomial $(r + 1, r)$-Augmentations

This module proves the polynomial maximum-indegree bounds for extending an $(r, r - 1)$-augmentation
to an $(r + 1, r)$-augmentation and constructing $(r + 1, r)$-augmentations from scratch via
diagonal induction on `a + b ≤ 2 * r + 1`:

1. **Monotone nonnegative polynomials (`SimpleGraph.MvPolyNonnegMono`,
   `SimpleGraph.MvPoly3NonnegMono`)**: closure under addition, multiplication, powers, and pair
   composition on the nonnegative orthant.
2. **Diagonal augmentation step (`Digraph.IsDiagAug`, `Digraph.exists_isDiagAug_succ`)**: extends
   `IsDiagAug D Λ r k` to `IsDiagAug D Λ' r (k + 1)` by grouping minimal-sum witnesses by start
   colors and combined arc-color word into pairwise disjoint radius-`r` ball families.
3. **Polynomial $(r + 1, r)$-augmentations (`Digraph.exists_poly_extend_abAugmentation`,
   `Digraph.exists_poly_abAugmentation`)**: trivariate polynomial extension of any
   $(r, r - 1)$-augmentation and bivariate polynomial existence from scratch.

## Main declarations

- `SimpleGraph.MvPolyNonnegMono`, `SimpleGraph.MvPolyNonnegMono.compPair`,
  `SimpleGraph.MvPoly3NonnegMono`
- `Digraph.IsDiagAug`, `Digraph.exists_isDiagAug_succ`,
  `Digraph.exists_poly_extend_abAugmentation`, `Digraph.exists_poly_abAugmentation`
-/

@[expose] public section

open Finset Function Relation

namespace SimpleGraph

/-- A bivariate real polynomial `P : MvPolynomial (Fin 2) ℝ` is nonnegative and coordinatewise
nondecreasing on `ℝ_{\ge 0}^2`. -/
def MvPolyNonnegMono (P : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ MvPolynomial.eval ![x, y] P) ∧
    (∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
      MvPolynomial.eval ![x₁, y₁] P ≤ MvPolynomial.eval ![x₂, y₂] P)

/-- Definitional unfolding of `SimpleGraph.MvPolyNonnegMono`. -/
lemma mvPolyNonnegMono_def (P : MvPolynomial (Fin 2) ℝ) :
    MvPolyNonnegMono P =
      ((∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ MvPolynomial.eval ![x, y] P) ∧
        (∀ x₁ x₂ y₁ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
          MvPolynomial.eval ![x₁, y₁] P ≤ MvPolynomial.eval ![x₂, y₂] P)) := rfl

/-- The zero bivariate polynomial satisfies `MvPolyNonnegMono`. -/
theorem mvPolyNonnegMono_zero : MvPolyNonnegMono 0 :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Any nonnegative constant bivariate polynomial satisfies `MvPolyNonnegMono`. -/
theorem mvPolyNonnegMono_C {c : ℝ} (hc : 0 ≤ c) : MvPolyNonnegMono (MvPolynomial.C c) :=
  ⟨fun _ _ _ _ ↦ by simpa using hc, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Each coordinate variable `X i` satisfies `MvPolyNonnegMono`. -/
theorem mvPolyNonnegMono_X (i : Fin 2) : MvPolyNonnegMono (MvPolynomial.X i) := by
  fin_cases i
  · exact ⟨fun x _ hx _ ↦ by simpa using hx, fun _ _ _ _ _ hx _ _ ↦ by simpa using hx⟩
  · exact ⟨fun _ y _ hy ↦ by simpa using hy, fun _ _ _ _ _ _ _ hy ↦ by simpa using hy⟩

/-- Closure of `MvPolyNonnegMono` under addition. -/
theorem MvPolyNonnegMono.add {P Q : MvPolynomial (Fin 2) ℝ} (hP : MvPolyNonnegMono P)
    (hQ : MvPolyNonnegMono Q) : MvPolyNonnegMono (P + Q) :=
  ⟨fun x y hx hy ↦ by simp only [map_add]; exact add_nonneg (hP.1 x y hx hy) (hQ.1 x y hx hy),
    fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ by
      simp only [map_add]
      exact add_le_add (hP.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy) (hQ.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy)⟩

/-- Closure of `MvPolyNonnegMono` under multiplication. -/
theorem MvPolyNonnegMono.mul {P Q : MvPolynomial (Fin 2) ℝ} (hP : MvPolyNonnegMono P)
    (hQ : MvPolyNonnegMono Q) : MvPolyNonnegMono (P * Q) :=
  ⟨fun x y hx hy ↦ by simp only [map_mul]; exact mul_nonneg (hP.1 x y hx hy) (hQ.1 x y hx hy),
    fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ by
      simp only [map_mul]
      exact mul_le_mul (hP.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy) (hQ.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy)
        (hQ.1 x₁ y₁ hx₁ hy₁) (hP.1 x₂ y₂ (hx₁.trans hx) (hy₁.trans hy))⟩

/-- Closure of `MvPolyNonnegMono` under natural powers. -/
theorem MvPolyNonnegMono.pow {P : MvPolynomial (Fin 2) ℝ} (hP : MvPolyNonnegMono P) (n : ℕ) :
    MvPolyNonnegMono (P ^ n) := by
  induction n with
  | zero => simpa using mvPolyNonnegMono_C zero_le_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- Substituting two `MvPolyNonnegMono` polynomials into a `MvPolyNonnegMono` bivariate polynomial
preserves `MvPolyNonnegMono`. -/
theorem MvPolyNonnegMono.compPair {P Q₀ Q₁ : MvPolynomial (Fin 2) ℝ}
    (hP : MvPolyNonnegMono P) (hQ₀ : MvPolyNonnegMono Q₀) (hQ₁ : MvPolyNonnegMono Q₁) :
    MvPolyNonnegMono (MvPolynomial.eval₂ MvPolynomial.C ![Q₀, Q₁] P) := by
  have heval : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] (MvPolynomial.eval₂ MvPolynomial.C ![Q₀, Q₁] P) =
        MvPolynomial.eval ![MvPolynomial.eval ![x, y] Q₀, MvPolynomial.eval ![x, y] Q₁] P := by
    intro x y
    rw [MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval ![x, y]).comp MvPolynomial.C = RingHom.id ℝ := by
      ext c; exact MvPolynomial.eval_C c
    have hfun : (fun i : Fin 2 ↦ MvPolynomial.eval ![x, y] (![Q₀, Q₁] i)) =
        ![MvPolynomial.eval ![x, y] Q₀, MvPolynomial.eval ![x, y] Q₁] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, hfun]
    rfl
  refine ⟨fun x y hx hy ↦ ?_, fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ ?_⟩
  · rw [heval]
    exact hP.1 _ _ (hQ₀.1 x y hx hy) (hQ₁.1 x y hx hy)
  · rw [heval, heval]
    exact hP.2 _ _ _ _ (hQ₀.1 x₁ y₁ hx₁ hy₁) (hQ₀.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy)
      (hQ₁.1 x₁ y₁ hx₁ hy₁) (hQ₁.2 x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy)

/-- A trivariate real polynomial `Ψ : MvPolynomial (Fin 3) ℝ` is nonnegative and coordinatewise
nondecreasing on `ℝ_{\ge 0}^3`. -/
def MvPoly3NonnegMono (Ψ : MvPolynomial (Fin 3) ℝ) : Prop :=
  (∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ MvPolynomial.eval ![x, y, z] Ψ) ∧
    (∀ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z₁ → z₁ ≤ z₂ →
      MvPolynomial.eval ![x₁, y₁, z₁] Ψ ≤ MvPolynomial.eval ![x₂, y₂, z₂] Ψ)

/-- Definitional unfolding of `SimpleGraph.MvPoly3NonnegMono`. -/
lemma mvPoly3NonnegMono_def (Ψ : MvPolynomial (Fin 3) ℝ) :
    MvPoly3NonnegMono Ψ =
      ((∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ MvPolynomial.eval ![x, y, z] Ψ) ∧
        (∀ x₁ x₂ y₁ y₂ z₁ z₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z₁ → z₁ ≤ z₂ →
          MvPolynomial.eval ![x₁, y₁, z₁] Ψ ≤ MvPolynomial.eval ![x₂, y₂, z₂] Ψ)) := rfl

/-- The zero trivariate polynomial satisfies `MvPoly3NonnegMono`. -/
theorem mvPoly3NonnegMono_zero : MvPoly3NonnegMono 0 :=
  ⟨fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Any nonnegative constant trivariate polynomial satisfies `MvPoly3NonnegMono`. -/
theorem mvPoly3NonnegMono_C {c : ℝ} (hc : 0 ≤ c) : MvPoly3NonnegMono (MvPolynomial.C c) :=
  ⟨fun _ _ _ _ _ _ ↦ by simpa using hc, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Each coordinate variable `X i` (`i : Fin 3`) satisfies `MvPoly3NonnegMono`. -/
theorem mvPoly3NonnegMono_X (i : Fin 3) : MvPoly3NonnegMono (MvPolynomial.X i) := by
  fin_cases i
  · exact ⟨fun x _ _ hx _ _ ↦ by simpa using hx, fun _ _ _ _ _ _ _ hx _ _ _ _ ↦ by simpa using hx⟩
  · exact ⟨fun _ y _ _ hy _ ↦ by simpa using hy, fun _ _ _ _ _ _ _ _ _ hy _ _ ↦ by simpa using hy⟩
  · exact ⟨fun _ _ z _ _ hz ↦ by simpa using hz, fun _ _ _ _ _ _ _ _ _ _ _ hz ↦ by simpa using hz⟩

/-- Closure of `MvPoly3NonnegMono` under addition. -/
theorem MvPoly3NonnegMono.add {P Q : MvPolynomial (Fin 3) ℝ} (hP : MvPoly3NonnegMono P)
    (hQ : MvPoly3NonnegMono Q) : MvPoly3NonnegMono (P + Q) :=
  ⟨fun x y z hx hy hz ↦ by
      simp only [map_add]; exact add_nonneg (hP.1 x y z hx hy hz) (hQ.1 x y z hx hy hz),
    fun x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz ↦ by
      simp only [map_add]
      exact add_le_add (hP.2 x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz)
        (hQ.2 x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz)⟩

/-- Closure of `MvPoly3NonnegMono` under multiplication. -/
theorem MvPoly3NonnegMono.mul {P Q : MvPolynomial (Fin 3) ℝ} (hP : MvPoly3NonnegMono P)
    (hQ : MvPoly3NonnegMono Q) : MvPoly3NonnegMono (P * Q) :=
  ⟨fun x y z hx hy hz ↦ by
      simp only [map_mul]; exact mul_nonneg (hP.1 x y z hx hy hz) (hQ.1 x y z hx hy hz),
    fun x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz ↦ by
      simp only [map_mul]
      exact mul_le_mul (hP.2 x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz)
        (hQ.2 x₁ x₂ y₁ y₂ z₁ z₂ hx₁ hx hy₁ hy hz₁ hz)
        (hQ.1 x₁ y₁ z₁ hx₁ hy₁ hz₁)
        (hP.1 x₂ y₂ z₂ (hx₁.trans hx) (hy₁.trans hy) (hz₁.trans hz))⟩

/-- Closure of `MvPoly3NonnegMono` under natural powers. -/
theorem MvPoly3NonnegMono.pow {P : MvPolynomial (Fin 3) ℝ} (hP : MvPoly3NonnegMono P) (n : ℕ) :
    MvPoly3NonnegMono (P ^ n) := by
  induction n with
  | zero => simpa using mvPoly3NonnegMono_C zero_le_one
  | succ n ih => rw [pow_succ]; exact ih.mul hP

end SimpleGraph

namespace Digraph

section DiagonalPolynomialAugmentation

variable {V : Type*}

/-- Diagonal augmentation predicate at rank `r` and sum-bound `k`: `Λ` covers `(a, b)`-reachability
for all `a ≤ r + 1`, `b ≤ r`, and `a + b ≤ k`. -/
def IsDiagAug (D Λ : Digraph V) (r k : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ r + 1 → b ≤ r → a + b ≤ k → D.IsABAugmentation Λ a b

/-- Definitional unfolding of `Digraph.IsDiagAug`. -/
lemma isDiagAug_def (D Λ : Digraph V) (r k : ℕ) :
    D.IsDiagAug Λ r k =
      (∀ a b : ℕ, a ≤ r + 1 → b ≤ r → a + b ≤ k → D.IsABAugmentation Λ a b) := rfl

private lemma isDiagAug_zero (D Λ : Digraph V) (r : ℕ) : D.IsDiagAug Λ r 0 := by
  intro a b _ _ hab
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  exact fun _ _ hxy ↦ (D.not_isABReachable_zero_zero _ _ hxy).elim

private lemma isDiagAug_self_of_isABAugmentation {D Λ : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    (hΛ : D.IsABAugmentation Λ r (r - 1)) : D.IsDiagAug Λ r r := by
  intro a b _ hb hsum
  by_cases hbr : b ≤ r - 1
  · exact hΛ.anti_params (by omega) hbr
  · have ha0 : a = 0 := by omega
    subst ha0
    exact hΛ.symm_params.anti_params (Nat.zero_le _) hb

/-- For any complexity-`1` radius-`r` ball family `P_fam` of `G`, the quotient
`G.ballQuotient P_fam`
satisfies `(G.ballQuotient P_fam).grad 0 ≤ G.grad r`. -/
private lemma ballQuotient_grad_zero_le_grad [Finite V] {G : SimpleGraph V} {r p : ℕ}
    {P_fam : Fin p → Set V} (hP_rc : G.IsRCBallFamily r 1 P_fam) :
    (G.ballQuotient P_fam).grad 0 ≤ G.grad r := by
  classical
  let instFT1 : Fintype V := Fintype.ofFinite _
  let Q := G.ballQuotient P_fam
  have hC_disj : Pairwise fun idx₁ idx₂ : Fin p ↦ Disjoint (P_fam idx₁) (P_fam idx₂) :=
    (SimpleGraph.forall_ncard_mem_le_one_iff_pairwise_disjoint P_fam).mp hP_rc.2.2.2
  rw [Q.grad_zero_eq_sSup_induce_density]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro q_val (rfl | ⟨S, hSne, rfl⟩)
  · exact G.grad_nonneg r
  · cases nonempty_fintype S
    let pS := Fintype.card S
    have hpS1 : 1 ≤ pS := Fintype.card_pos_iff.mpr hSne.to_subtype
    let eS : Fin pS ≃ S := (Fintype.equivFin S).symm
    let P_sub : Fin pS → Set V := fun j_s ↦ P_fam (eS j_s).1
    have hP_sub : G.IsRCBallFamily r 1 P_sub :=
      ⟨hpS1, fun j_s ↦ hP_rc.2.1 (eS j_s).1, fun j_s ↦ hP_rc.2.2.1 (eS j_s).1,
        (SimpleGraph.forall_ncard_mem_le_one_iff_pairwise_disjoint P_sub).mpr
          fun j₁ j₂ hj ↦ hC_disj fun h ↦ hj (eS.injective (Subtype.ext h))⟩
    have hiso_Q : Q.induce S ≃g G.ballQuotient P_sub :=
      { toEquiv := eS.symm
        map_rel_iff' := by
          intro a_s b_s
          simp only [SimpleGraph.ballQuotient_adj, SimpleGraph.induce_adj, P_sub, Q]
          refine ⟨fun ⟨hne, x, hx, y, hy, hor⟩ ↦
            ⟨fun heq ↦ hne (congrArg eS.symm (Subtype.ext heq)),
              x, by simpa [eS] using hx, y, by simpa [eS] using hy, hor⟩,
            fun ⟨hne, x, hx, y, hy, hor⟩ ↦
              ⟨fun heq ↦ hne (congrArg Subtype.val (eS.symm.injective heq)),
                x, by simpa [eS] using hx, y, by simpa [eS] using hy, hor⟩⟩ }
    have hedge_eq : (Q.induce S).edgeSet.ncard = (G.ballQuotient P_sub).edgeSet.ncard := by
      have himg : Sym2.map hiso_Q '' (Q.induce S).edgeSet =
          (G.ballQuotient P_sub).edgeSet := by
        ext z
        induction z using Sym2.ind with
        | _ i j =>
          simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
          refine ⟨?_, fun hij ↦ ⟨s(hiso_Q.symm i, hiso_Q.symm j),
            hiso_Q.symm.map_rel_iff.mpr hij, ?_⟩⟩
          · rintro ⟨z', hz', hz'_eq⟩
            induction z' using Sym2.ind with
            | _ x y =>
              rw [SimpleGraph.mem_edgeSet] at hz'
              have hadj := hiso_Q.map_rel_iff.mpr hz'
              have hmem := (G.ballQuotient P_sub).mem_edgeSet.mpr hadj
              change s(hiso_Q x, hiso_Q y) = s(i, j) at hz'_eq
              exact (G.ballQuotient P_sub).mem_edgeSet.mp (hz'_eq ▸ hmem)
          · change s(hiso_Q (hiso_Q.symm i), hiso_Q (hiso_Q.symm j)) = s(i, j)
            rw [hiso_Q.apply_symm_apply, hiso_Q.apply_symm_apply]
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective hiso_Q.injective)]
    have hS_ncard : S.ncard = pS := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hedge_eq, hS_ncard]
    exact SimpleGraph.le_gradWithComplexity_of_isRCBallFamily hP_sub

/-- Given a complexity-`1` radius-`r` ball family indexed by `eAct : Fin p ≃ Act`, constructs a
digraph `E : Digraph V` on `V` with `(E.maxInDegree : ℝ) ≤ G.grad r + 1` orienting all quotient
adjacencies on `Act`. -/
private lemma exists_orientation_lifting_ballQuotient [Fintype V] {G : SimpleGraph V} {r p : ℕ}
    {Act : Set V} (eAct : Fin p ≃ Act) {P_fam : Fin p → Set V}
    (hP_rc : G.IsRCBallFamily r 1 P_fam) :
    ∃ E : Digraph V, (E.maxInDegree : ℝ) ≤ G.grad r + 1 ∧
      ∀ {u w : V} (hu : u ∈ Act) (hw : w ∈ Act),
        (G.ballQuotient P_fam).Adj (eAct.symm ⟨u, hu⟩) (eAct.symm ⟨w, hw⟩) →
        E.Adj u w ∨ E.Adj w u := by
  classical
  let Q := G.ballQuotient P_fam
  have hQ_grad : Q.grad 0 ≤ G.grad r := ballQuotient_grad_zero_le_grad hP_rc
  obtain ⟨DQ, hDQ_orient, hDQ_deg⟩ :=
    (SimpleGraph.exists_isOrientationOf_maxInDegree_le_iff_grad_zero_le Q ⌈G.grad r⌉₊).mpr
      (hQ_grad.trans (Nat.le_ceil (G.grad r)))
  let E : Digraph V :=
    ⟨fun u w ↦ ∃ (hu : u ∈ Act) (hw : w ∈ Act),
      DQ.Adj (eAct.symm ⟨u, hu⟩) (eAct.symm ⟨w, hw⟩)⟩
  have hE_deg : (E.maxInDegree : ℝ) ≤ G.grad r + 1 := by
    have hnat : E.maxInDegree ≤ ⌈G.grad r⌉₊ := by
      rw [maxInDegree_le_iff]
      intro w
      by_cases hw : w ∈ Act
      · rw [E.inDegree_eq_ncard]
        let idx_w := eAct.symm ⟨w, hw⟩
        have hinj_in : ∃ g : E.inNeighborSet w → DQ.inNeighborSet idx_w,
            Function.Injective g := by
          refine ⟨fun u ↦ ⟨eAct.symm ⟨u.1, u.2.choose⟩, ?_⟩, fun u₁ u₂ hg ↦ ?_⟩
          · obtain ⟨_, _, hadj⟩ := u.2
            exact mem_inNeighborSet_iff.mpr hadj
          · have hval := congrArg Subtype.val hg
            have heq_sub := eAct.symm.injective hval
            have heq_val : u₁.1 = u₂.1 := congrArg (fun x : Act ↦ x.1) heq_sub
            exact Subtype.ext heq_val
        obtain ⟨g, hginj⟩ := hinj_in
        let instFT3 : Fintype (E.inNeighborSet w) := Fintype.ofFinite _
        let instFT4 : Fintype (DQ.inNeighborSet idx_w) := Fintype.ofFinite _
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        calc Fintype.card (E.inNeighborSet w)
            ≤ Fintype.card (DQ.inNeighborSet idx_w) := Fintype.card_le_of_injective g hginj
          _ = DQ.inDegree idx_w := by
              rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, DQ.inDegree_eq_ncard]
          _ ≤ DQ.maxInDegree := DQ.inDegree_le_maxInDegree idx_w
          _ ≤ ⌈G.grad r⌉₊ := hDQ_deg
      · rw [E.inDegree_eq_ncard]
        have hempty : E.inNeighborSet w = ∅ := by
          ext u; simp only [mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hw', _⟩; exact hw hw'
        rw [hempty, Set.ncard_empty]
        exact Nat.zero_le _
    exact (Nat.cast_le.mpr hnat).trans (Nat.ceil_lt_add_one (G.grad_nonneg r)).le
  refine ⟨E, hE_deg, fun hu hw hadj ↦ ?_⟩
  rcases hDQ_orient.adj_or_adj_of_adj hadj with hxy | hyx
  · exact .inl ⟨hu, hw, hxy⟩
  · exact .inr ⟨hw, hu, hyx⟩

/-- Signature predicate for fixed-length converging pairs `(P₁, P₂)` of lengths `(s + 1, q)` with
prescribed start colors `(c₁, c₂)` and arc-color words `(α, βw)`. -/
private def IsDiagSig {D : Digraph V} {B M s q : ℕ} (β : V → Fin B) (γ : D.arcSet → Fin M)
    (c₁ c₂ : Fin B) (α : Fin (s + 1) → Fin M) (βw : Fin q → Fin M)
    (P₁ : Fin (s + 2) → V) (P₂ : Fin (q + 1) → V) : Prop :=
  ∃ hconv : D.IsConvergingPair P₁ P₂,
    P₁ 0 ≠ P₂ 0 ∧ β (P₁ 0) = c₁ ∧ β (P₂ 0) = c₂ ∧
    (∀ i : Fin (s + 1), γ ⟨(P₁ i.castSucc, P₁ i.succ), hconv.1.2 i⟩ = α i) ∧
    (∀ j : Fin q, γ ⟨(P₂ j.castSucc, P₂ j.succ), hconv.2.1.2 j⟩ = βw j)

private def diagBallSet {D : Digraph V} {B M s q : ℕ} (β : V → Fin B) (γ : D.arcSet → Fin M)
    (c₁ c₂ : Fin B) (α : Fin (s + 1) → Fin M) (βw : Fin q → Fin M) (u : V) : Set V :=
  {v | ∃ (P₁ : Fin (s + 2) → V) (P₂ : Fin (q + 1) → V),
      IsDiagSig β γ c₁ c₂ α βw P₁ P₂ ∧ P₁ 0 = u ∧ ∃ i : Fin (s + 1), P₁ i.castSucc = v} ∪
    {v | ∃ (P₁ : Fin (s + 2) → V) (P₂ : Fin (q + 1) → V),
      IsDiagSig β γ c₁ c₂ α βw P₁ P₂ ∧ P₂ 0 = u ∧ ∃ j : Fin (q + 1), P₂ j = v}

/-- Pairwise disjointness of `diagBallSet` across distinct centers `u₁ ≠ u₂`. -/
private lemma diagBallSet_eq_of_mem {D : Digraph V} {B K r k s q : ℕ}
    (hs_le_r : s ≤ r) (hq_le_r : q ≤ r) (hsq_sum : s + q = k)
    {β : V → Fin B} {γ : D.arcSet → Fin (B * K)}
    (hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂)
    (hfst_γ : ∀ (e : D.arcSet), (finProdFinEquiv.symm (γ e)).1 = β e.1.2)
    (hβ_diag : ∀ {a' b' : ℕ} {x y : V}, a' ≤ r + 1 → b' ≤ r → a' + b' ≤ k →
      D.IsABReachable a' b' x y → β x ≠ β y)
    {c₁ c₂ : Fin B} {α : Fin (s + 1) → Fin (B * K)} {βw : Fin q → Fin (B * K)}
    {u₁ u₂ v : V}
    (hv₁ : v ∈ diagBallSet β γ c₁ c₂ α βw u₁)
    (hv₂ : v ∈ diagBallSet β γ c₁ c₂ α βw u₂) : u₁ = u₂ := by
  have hβ_P₁ : ∀ {P₁ : Fin (s + 2) → V} {P₂ : Fin (q + 1) → V},
      IsDiagSig β γ c₁ c₂ α βw P₁ P₂ → ∀ i : Fin (s + 1),
        β (P₁ i.castSucc) =
          if hi : i.1 = 0 then c₁
          else (finProdFinEquiv.symm (α ⟨i.1 - 1, by omega⟩)).1 := by
    rintro P₁ P₂ ⟨_, -, hc₁, -, hα, -⟩ i
    split_ifs with hi
    · have hi0 : i.castSucc = 0 := Fin.ext hi
      rw [hi0, hc₁]
    · let m : Fin (s + 1) := ⟨i.1 - 1, by omega⟩
      have hm_succ : m.succ = i.castSucc := Fin.ext (by dsimp [m]; omega)
      rw [← hm_succ, ← hα m, hfst_γ]
  have hβ_P₂ : ∀ {P₁ : Fin (s + 2) → V} {P₂ : Fin (q + 1) → V},
      IsDiagSig β γ c₁ c₂ α βw P₁ P₂ → ∀ j : Fin (q + 1),
        β (P₂ j) =
          if hj : j.1 = 0 then c₂
          else (finProdFinEquiv.symm (βw ⟨j.1 - 1, by omega⟩)).1 := by
    rintro P₁ P₂ ⟨_, -, -, hc₂, -, hβw⟩ j
    split_ifs with hj
    · have hj0 : j = 0 := Fin.ext hj
      rw [hj0, hc₂]
    · let m : Fin q := ⟨j.1 - 1, by omega⟩
      have hm_succ : m.succ = j := Fin.ext (by dsimp [m]; omega)
      calc β (P₂ j)
          = β (P₂ m.succ) := congrArg (fun idx ↦ β (P₂ idx)) hm_succ.symm
        _ = (finProdFinEquiv.symm (βw m)).1 := by rw [← hβw m, hfst_γ]
  have hAB_disj : ∀ {a₁ a₂ : V},
      (∃ P₁ P₂, IsDiagSig β γ c₁ c₂ α βw P₁ P₂ ∧ P₁ 0 = a₁ ∧ ∃ i : Fin (s + 1), P₁ i.castSucc = v) →
      (∃ Q₁ Q₂, IsDiagSig β γ c₁ c₂ α βw Q₁ Q₂ ∧ Q₂ 0 = a₂ ∧ ∃ j : Fin (q + 1), Q₂ j = v) →
      a₁ = a₂ := by
    rintro a₁ a₂ ⟨P₁, P₂, hsig₁, rfl, i, rfl⟩ ⟨Q₁, Q₂, hsig₂, rfl, j, heq_v⟩
    by_cases hij0 : i.1 = 0 ∧ j.1 = 0
    · have hi0 : i.castSucc = 0 := Fin.ext hij0.1
      have hj0 : j = 0 := Fin.ext hij0.2
      rw [← hi0, ← heq_v, hj0]
    · exfalso
      have hβ_eq : β (P₁ i.castSucc) = β (P₂ j) :=
        (congrArg β heq_v.symm).trans ((hβ_P₂ hsig₂ j).trans (hβ_P₂ hsig₁ j).symm)
      obtain ⟨hconv₁, hne0₁, -⟩ := hsig₁
      have hij_ne : P₁ i.castSucc ≠ P₂ j := by
        intro h_inter
        have hv := congrArg Fin.val (hconv₁.eq_last_of_ne_start hne0₁ h_inter).1
        have := i.isLt
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hreach := hconv₁.isABReachable_suffix hne0₁ hij_ne
      have := i.isLt; have := j.isLt
      exact hβ_diag (by simp only [Fin.val_castSucc]; omega) (by omega)
        (by simp only [Fin.val_castSucc]; omega) hreach hβ_eq
  rcases hv₁ with hA₁ | hB₁ <;> rcases hv₂ with hA₂ | hB₂
  · rcases hA₁ with ⟨P₁, P₂, hsig₁, rfl, i₁, rfl⟩
    rcases hA₂ with ⟨Q₁, Q₂, hsig₂, rfl, i₂, heq_v⟩
    have hβ_eq : β (P₁ i₁.castSucc) = β (P₁ i₂.castSucc) :=
      (congrArg β heq_v.symm).trans ((hβ_P₁ hsig₂ i₂).trans (hβ_P₁ hsig₁ i₂).symm)
    obtain ⟨hconv₁, -, -, -, hα₁, -⟩ := hsig₁
    obtain ⟨hconv₂, -, -, -, hα₂, -⟩ := hsig₂
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hreach := hconv₁.1.isABReachable_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hlt)
        exact hβ_diag (by have := i₂.isLt; dsimp; omega) (Nat.zero_le r)
          (by have := i₂.isLt; dsimp; omega) hreach hβ_eq
      · rfl
      · exfalso
        have hreach := hconv₁.1.isABReachable_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt)
        exact hβ_diag (by have := i₁.isLt; dsimp; omega) (Nat.zero_le r)
          (by have := i₁.isLt; dsimp; omega) hreach hβ_eq.symm
    subst hi_eq
    have hback : ∀ (m : ℕ) (hm : m ≤ s),
        P₁ ⟨m, by omega⟩ = Q₁ ⟨m, by omega⟩ → P₁ 0 = Q₁ 0 := by
      intro m
      induction m with
      | zero => exact fun _ h0 ↦ h0
      | succ m ih =>
        intro hm hsucc
        refine ih (by omega) ?_
        let idx_m : Fin (s + 1) := ⟨m, by omega⟩
        have hadj₁ : D.Adj (P₁ idx_m.castSucc) (P₁ idx_m.succ) := hconv₁.1.2 idx_m
        have hadj₂ : D.Adj (Q₁ idx_m.castSucc) (P₁ idx_m.succ) :=
          (hsucc.symm : Q₁ idx_m.succ = P₁ idx_m.succ) ▸ hconv₂.1.2 idx_m
        have hγ_eq : γ ⟨(P₁ idx_m.castSucc, P₁ idx_m.succ), hadj₁⟩ =
            γ ⟨(Q₁ idx_m.castSucc, P₁ idx_m.succ), hadj₂⟩ := by
          refine (hα₁ idx_m).trans ((hα₂ idx_m).symm.trans ?_)
          congr 1; apply Subtype.ext; exact Prod.ext rfl hsucc.symm
        exact hsame_head _ _ _ hadj₁ hadj₂ hγ_eq
    exact hback i₁.1 (Nat.le_of_lt_succ i₁.isLt) heq_v.symm
  · exact hAB_disj hA₁ hB₂
  · exact (hAB_disj hA₂ hB₁).symm
  · rcases hB₁ with ⟨P₁, P₂, hsig₁, rfl, j₁, rfl⟩
    rcases hB₂ with ⟨Q₁, Q₂, hsig₂, rfl, j₂, heq_v⟩
    have hβ_eq : β (P₂ j₁) = β (P₂ j₂) :=
      (congrArg β heq_v.symm).trans ((hβ_P₂ hsig₂ j₂).trans (hβ_P₂ hsig₁ j₂).symm)
    obtain ⟨hconv₁, -, -, -, -, hβw₁⟩ := hsig₁
    obtain ⟨hconv₂, -, -, -, -, hβw₂⟩ := hsig₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have hreach := hconv₁.2.1.isABReachable_of_lt hlt
        exact hβ_diag (by have := j₂.isLt; omega) (Nat.zero_le r)
          (by have := j₂.isLt; omega) hreach hβ_eq
      · rfl
      · exfalso
        have hreach := hconv₁.2.1.isABReachable_of_lt hgt
        exact hβ_diag (by have := j₁.isLt; omega) (Nat.zero_le r)
          (by have := j₁.isLt; omega) hreach hβ_eq.symm
    subst hj_eq
    have hback : ∀ (m : ℕ) (hm : m ≤ q),
        P₂ ⟨m, by omega⟩ = Q₂ ⟨m, by omega⟩ → P₂ 0 = Q₂ 0 := by
      intro m
      induction m with
      | zero => exact fun _ h0 ↦ h0
      | succ m ih =>
        intro hm hsucc
        refine ih (by omega) ?_
        let idx_m : Fin q := ⟨m, by omega⟩
        have hadj₁ : D.Adj (P₂ idx_m.castSucc) (P₂ idx_m.succ) := hconv₁.2.1.2 idx_m
        have hadj₂ : D.Adj (Q₂ idx_m.castSucc) (P₂ idx_m.succ) :=
          (hsucc.symm : Q₂ idx_m.succ = P₂ idx_m.succ) ▸ hconv₂.2.1.2 idx_m
        have hγ_eq : γ ⟨(P₂ idx_m.castSucc, P₂ idx_m.succ), hadj₁⟩ =
            γ ⟨(Q₂ idx_m.castSucc, P₂ idx_m.succ), hadj₂⟩ := by
          refine (hβw₁ idx_m).trans ((hβw₂ idx_m).symm.trans ?_)
          congr 1; apply Subtype.ext; exact Prod.ext rfl hsucc.symm
        exact hsame_head _ _ _ hadj₁ hadj₂ hγ_eq
    exact hback j₁.1 (Nat.le_of_lt_succ j₁.isLt) heq_v.symm

/-- Single-signature orientation lemma: for a fixed `(s, q, c₁, c₂, α, βw)` with `s ≤ r`, `q ≤ r`,
and `s + q = k`, produces `E : Digraph V` with `(E.maxInDegree : ℝ) ≤ G.grad r + 1` covering all
converging pairs matching that signature. -/
private lemma exists_sig_orientation [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {B K r k s q : ℕ} (hs_le_r : s ≤ r) (hq_le_r : q ≤ r) (hsq_sum : s + q = k)
    (β : V → Fin B) (γ : D.arcSet → Fin (B * K))
    (hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂)
    (hfst_γ : ∀ (e : D.arcSet), (finProdFinEquiv.symm (γ e)).1 = β e.1.2)
    (hβ_diag : ∀ {a' b' : ℕ} {x y : V}, a' ≤ r + 1 → b' ≤ r → a' + b' ≤ k →
      D.IsABReachable a' b' x y → β x ≠ β y)
    (c₁ c₂ : Fin B) (α : Fin (s + 1) → Fin (B * K)) (βw : Fin q → Fin (B * K)) :
    ∃ E : Digraph V, (E.maxInDegree : ℝ) ≤ D.toSimpleGraphInclusive.grad r + 1 ∧
      ∀ (P₁ : Fin (s + 2) → V) (P₂ : Fin (q + 1) → V),
        IsDiagSig β γ c₁ c₂ α βw P₁ P₂ → E.Adj (P₁ 0) (P₂ 0) ∨ E.Adj (P₂ 0) (P₁ 0) := by
  classical
  let G := D.toSimpleGraphInclusive
  let CSet (u : V) : Set V := diagBallSet β γ c₁ c₂ α βw u
  let Act : Set V := {u | (CSet u).Nonempty}
  by_cases hAct : Act.Nonempty
  · cases nonempty_fintype Act
    let p := Fintype.card Act
    have hp1 : 1 ≤ p := Fintype.card_pos_iff.mpr hAct.to_subtype
    let eAct : Fin p ≃ Act := (Fintype.equivFin Act).symm
    let P_fam : Fin p → Set V := fun idx_p ↦ CSet (eAct idx_p).1
    have hu_mem : ∀ u : Act, u.1 ∈ CSet u.1 := by
      rintro ⟨u, v, hv⟩
      rcases hv with ⟨P₁, P₂, hsig, rfl, _⟩ | ⟨P₁, P₂, hsig, rfl, _⟩
      · exact .inl ⟨P₁, P₂, hsig, rfl, 0, rfl⟩
      · exact .inr ⟨P₁, P₂, hsig, rfl, 0, rfl⟩
    have hwalk_C : ∀ (u : Act) (v : CSet u.1),
        ∃ w : (G.induce (CSet u.1)).Walk ⟨u.1, hu_mem u⟩ v, w.length ≤ r := by
      rintro ⟨u_val, hu_act⟩ ⟨v, hv⟩
      dsimp only at hv ⊢
      obtain ⟨P₁, P₂, ⟨hconv, hrest⟩, hu_eq, i, hv_eq⟩ |
          ⟨P₁, P₂, ⟨hconv, hrest⟩, hu_eq, j, hv_eq⟩ := hv
      · subst hu_eq hv_eq
        have hchain : ∀ (m : ℕ) (hm : m ≤ s),
            ∃ w : (G.induce (CSet (P₁ 0))).Walk ⟨P₁ 0, hu_mem ⟨P₁ 0, hu_act⟩⟩
              ⟨P₁ ⟨m, by omega⟩, .inl ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m, by omega⟩, rfl⟩⟩,
              w.length = m := by
          intro m
          induction m with
          | zero => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
          | succ m ih =>
            intro hm
            obtain ⟨w₀, hw₀⟩ := ih (by omega)
            have hadjD : D.Adj (P₁ ⟨m, by omega⟩) (P₁ ⟨m + 1, by omega⟩) :=
              hconv.1.2 ⟨m, by omega⟩
            have hadjG : G.Adj (P₁ ⟨m, by omega⟩) (P₁ ⟨m + 1, by omega⟩) := by
              simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hD.ne_of_adj hadjD, hadjD]
            let v_cur : CSet (P₁ 0) :=
              ⟨P₁ ⟨m, by omega⟩, .inl ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m, by omega⟩, rfl⟩⟩
            let v_next : CSet (P₁ 0) :=
              ⟨P₁ ⟨m + 1, by omega⟩, .inl ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m + 1, by omega⟩, rfl⟩⟩
            exact ⟨w₀.append (SimpleGraph.Walk.cons (SimpleGraph.induce_adj.mpr hadjG) .nil),
              by simp [hw₀]⟩
        obtain ⟨w, hw⟩ := hchain i.1 (Nat.le_of_lt_succ i.isLt)
        exact ⟨w, hw.trans_le ((Nat.le_of_lt_succ i.isLt).trans hs_le_r)⟩
      · subst hu_eq hv_eq
        have hchain : ∀ (m : ℕ) (hm : m ≤ q),
            ∃ w : (G.induce (CSet (P₂ 0))).Walk ⟨P₂ 0, hu_mem ⟨P₂ 0, hu_act⟩⟩
              ⟨P₂ ⟨m, by omega⟩, .inr ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m, by omega⟩, rfl⟩⟩,
              w.length = m := by
          intro m
          induction m with
          | zero => intro _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
          | succ m ih =>
            intro hm
            obtain ⟨w₀, hw₀⟩ := ih (by omega)
            have hadjD : D.Adj (P₂ ⟨m, by omega⟩) (P₂ ⟨m + 1, by omega⟩) :=
              hconv.2.1.2 ⟨m, by omega⟩
            have hadjG : G.Adj (P₂ ⟨m, by omega⟩) (P₂ ⟨m + 1, by omega⟩) := by
              simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hD.ne_of_adj hadjD, hadjD]
            let v_cur : CSet (P₂ 0) :=
              ⟨P₂ ⟨m, by omega⟩, .inr ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m, by omega⟩, rfl⟩⟩
            let v_next : CSet (P₂ 0) :=
              ⟨P₂ ⟨m + 1, by omega⟩, .inr ⟨P₁, P₂, ⟨hconv, hrest⟩, rfl, ⟨m + 1, by omega⟩, rfl⟩⟩
            exact ⟨w₀.append (SimpleGraph.Walk.cons (SimpleGraph.induce_adj.mpr hadjG) .nil),
              by simp [hw₀]⟩
        obtain ⟨w, hw⟩ := hchain j.1 (Nat.le_of_lt_succ j.isLt)
        exact ⟨w, hw.trans_le ((Nat.le_of_lt_succ j.isLt).trans hq_le_r)⟩
    have hC_disj : Pairwise fun idx₁ idx₂ : Fin p ↦ Disjoint (P_fam idx₁) (P_fam idx₂) := by
      intro idx₁ idx₂ hne_idx
      refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne_idx (eAct.injective (Subtype.ext ?_))
      exact diagBallSet_eq_of_mem hs_le_r hq_le_r hsq_sum hsame_head hfst_γ hβ_diag hv₁ hv₂
    have hP_rc : G.IsRCBallFamily r 1 P_fam := by
      refine ⟨hp1, fun idx_p ↦ ?_, fun idx_p ↦ ?_,
        (SimpleGraph.forall_ncard_mem_le_one_iff_pairwise_disjoint P_fam).mpr hC_disj⟩
      · refine (G.induce (P_fam idx_p)).connected_iff_exists_forall_reachable.mpr
          ⟨⟨(eAct idx_p).1, hu_mem (eAct idx_p)⟩, fun v ↦ ?_⟩
        obtain ⟨w, _⟩ := hwalk_C (eAct idx_p) v
        exact ⟨w⟩
      · calc (G.induce (P_fam idx_p)).radius
            ≤ (G.induce (P_fam idx_p)).eccent ⟨(eAct idx_p).1, hu_mem (eAct idx_p)⟩ :=
              SimpleGraph.radius_le_eccent
          _ ≤ (r : ℕ∞) := by
              rw [SimpleGraph.eccent_le_iff]
              intro v
              obtain ⟨w, hw⟩ := hwalk_C (eAct idx_p) v
              exact ((G.induce (P_fam idx_p)).edist_le w).trans (Nat.cast_le.mpr hw)
    obtain ⟨E, hE_deg, hE_adj⟩ := exists_orientation_lifting_ballQuotient eAct hP_rc
    refine ⟨E, hE_deg, fun P₁ P₂ hsig ↦ ?_⟩
    have hx_Act : P₁ 0 ∈ Act := ⟨P₁ 0, .inl ⟨P₁, P₂, hsig, rfl, 0, rfl⟩⟩
    have hy_Act : P₂ 0 ∈ Act := ⟨P₂ 0, .inr ⟨P₁, P₂, hsig, rfl, 0, rfl⟩⟩
    let ix := eAct.symm ⟨P₁ 0, hx_Act⟩
    let iy := eAct.symm ⟨P₂ 0, hy_Act⟩
    have hix_ne : ix ≠ iy := fun heq ↦
      hsig.2.1 (congrArg Subtype.val (eAct.symm.injective heq))
    have hadj_Q : (G.ballQuotient P_fam).Adj ix iy := by
      simp only [SimpleGraph.ballQuotient_adj, P_fam]
      have heAct_x : (eAct ix).1 = P₁ 0 := congrArg Subtype.val (eAct.apply_symm_apply _)
      have heAct_y : (eAct iy).1 = P₂ 0 := congrArg Subtype.val (eAct.apply_symm_apply _)
      rw [heAct_x, heAct_y]
      let s_last : Fin (s + 1) := Fin.last s
      have hu_in_A : P₁ s_last.castSucc ∈ CSet (P₁ 0) :=
        .inl ⟨P₁, P₂, hsig, rfl, s_last, rfl⟩
      have hz_in_B : P₁ s_last.succ ∈ CSet (P₂ 0) := by
        have hsucc_last : s_last.succ = Fin.last (s + 1) := rfl
        rw [hsucc_last, hsig.1.2.2.1]
        exact .inr ⟨P₁, P₂, hsig, rfl, Fin.last q, rfl⟩
      have hadjD : D.Adj (P₁ s_last.castSucc) (P₁ s_last.succ) := hsig.1.1.2 s_last
      have hadjG : G.Adj (P₁ s_last.castSucc) (P₁ s_last.succ) := by
        simp [G, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hD.ne_of_adj hadjD, hadjD]
      exact ⟨hix_ne, P₁ s_last.castSucc, hu_in_A, P₁ s_last.succ, hz_in_B, .inr hadjG⟩
    exact hE_adj hx_Act hy_Act hadj_Q
  · have hbot_deg : ((⊥ : Digraph V).maxInDegree : ℝ) ≤ G.grad r + 1 := by
      have h0 : (⊥ : Digraph V).maxInDegree = 0 :=
        Nat.eq_zero_of_le_zero (maxInDegree_le_iff.mpr fun v ↦ by simp [inDegree_eq_ncard])
      rw [h0, Nat.cast_zero]
      linarith [G.grad_nonneg r]
    refine ⟨⊥, hbot_deg, fun P₁ P₂ hsig ↦ ?_⟩
    exact (hAct ⟨P₁ 0, P₁ 0, .inl ⟨P₁, P₂, hsig, rfl, 0, rfl⟩⟩).elim

/-- Core diagonal step `k → k + 1`: extends `Λ` satisfying `IsDiagAug D Λ r k` to `Λ'` satisfying
`IsDiagAug D Λ' r (k + 1)` with explicit polynomial maximum-indegree increment. -/
theorem exists_isDiagAug_succ [Fintype V] {D Λ : Digraph V} (hD : D.IsLoopless)
    {r k : ℕ} (hΛ : D.IsDiagAug Λ r k) :
    ∃ Λ' : Digraph V, Λ ≤ Λ' ∧ D.IsDiagAug Λ' r (k + 1) ∧
      (Λ'.maxInDegree : ℝ) ≤ (Λ.maxInDegree : ℝ) +
        ((r + 1 : ℕ) : ℝ) * ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ^ 2 *
          (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ^ (k + 1) *
            (D.toSimpleGraphInclusive.grad r + 1) := by
  classical
  let G := D.toSimpleGraphInclusive
  let B := 2 * Λ.maxInDegree + 1
  let K := D.maxInDegree + 1
  let M := B * K
  obtain ⟨β, hβ⟩ := exists_proper_coloring_two_mul_maxInDegree_add_one Λ
  obtain ⟨c₀_raw, -⟩ := exists_inNeighbor_embeddings D
  let c₀ : ∀ v : V, D.inNeighborSet v ↪ Fin K :=
    fun v ↦ (c₀_raw v).trans (Fin.castLEEmb (Nat.le_succ _))
  let γ : D.arcSet → Fin M := headIndexedArcColoring D β c₀
  have hsame_head : ∀ (u₁ u₂ v : V) (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v),
      γ ⟨(u₁, v), h₁⟩ = γ ⟨(u₂, v), h₂⟩ → u₁ = u₂ := fun _ _ v _ _ heq ↦
    congrArg Subtype.val ((c₀ v).injective (congrArg Prod.snd (finProdFinEquiv.injective heq)))
  have hfst_γ : ∀ (e : D.arcSet), (finProdFinEquiv.symm (γ e)).1 = β e.1.2 :=
    fun _ ↦ congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  have hβ_diag : ∀ {a' b' : ℕ} {x y : V}, a' ≤ r + 1 → b' ≤ r → a' + b' ≤ k →
      D.IsABReachable a' b' x y → β x ≠ β y :=
    fun ha' hb' hsum hxy ↦ hβ hxy.1 (hΛ _ _ ha' hb' hsum hxy)
  let SigIdx := Fin (r + 1) × Fin B × Fin B × (Fin (k + 1) → Fin M)
  have hbot_deg : ((⊥ : Digraph V).maxInDegree : ℝ) ≤ G.grad r + 1 := by
    have h0 : (⊥ : Digraph V).maxInDegree = 0 :=
      Nat.eq_zero_of_le_zero (maxInDegree_le_iff.mpr fun v ↦ by simp [inDegree_eq_ncard])
    rw [h0, Nat.cast_zero]; linarith [G.grad_nonneg r]
  have hstep_orient : ∀ idx : SigIdx,
      ∃ E : Digraph V, (E.maxInDegree : ℝ) ≤ G.grad r + 1 ∧
        (∀ (hsk : idx.1.1 ≤ k), k - idx.1.1 ≤ r →
          ∀ (P₁ : Fin (idx.1.1 + 2) → V) (P₂ : Fin (k - idx.1.1 + 1) → V),
            IsDiagSig β γ idx.2.1 idx.2.2.1
              (fun i ↦ idx.2.2.2 ⟨i.1, by omega⟩)
              (fun j ↦ idx.2.2.2 ⟨idx.1.1 + 1 + j.1, by omega⟩) P₁ P₂ →
            E.Adj (P₁ 0) (P₂ 0) ∨ E.Adj (P₂ 0) (P₁ 0)) := by
    intro ⟨s_fin, c₁, c₂, w_word⟩
    by_cases hsq : s_fin.1 ≤ k ∧ k - s_fin.1 ≤ r
    · obtain ⟨E, hE_deg, hE_sig⟩ := exists_sig_orientation hD
        (Nat.le_of_lt_succ s_fin.isLt) hsq.2 (by omega) β γ hsame_head hfst_γ hβ_diag
        c₁ c₂ (fun i ↦ w_word ⟨i.1, by omega⟩) (fun j ↦ w_word ⟨s_fin.1 + 1 + j.1, by omega⟩)
      exact ⟨E, hE_deg, fun _ _ P₁ P₂ hsig ↦ hE_sig P₁ P₂ hsig⟩
    · exact ⟨⊥, hbot_deg, fun hsk hqr ↦ (hsq ⟨hsk, hqr⟩).elim⟩
  let E_fam : SigIdx → Digraph V := fun idx ↦ Classical.choose (hstep_orient idx)
  have hE_spec := fun idx : SigIdx ↦ Classical.choose_spec (hstep_orient idx)
  let Λ' : Digraph V := ⟨fun u v ↦ Λ.Adj u v ∨ ∃ idx : SigIdx, (E_fam idx).Adj u v⟩
  have happly_arm : ∀ {m₁ m₂ : ℕ} (Q₁ : Fin (m₁ + 1) → V) (Q₂ : Fin (m₂ + 1) → V),
      D.IsConvergingPair Q₁ Q₂ → Q₁ 0 ≠ Q₂ 0 → 1 ≤ m₁ → m₁ ≤ r + 1 → m₂ ≤ r →
      m₁ + m₂ = k + 1 → Λ'.Adj (Q₁ 0) (Q₂ 0) ∨ Λ'.Adj (Q₂ 0) (Q₁ 0) := by
    intro m₁ m₂ Q₁ Q₂ hconv hne0 hm₁_pos hm₁_le hm₂_le hsum_eq
    obtain ⟨s, rfl⟩ : ∃ s, m₁ = s + 1 := ⟨m₁ - 1, by omega⟩
    have hm₂_eq : m₂ = k - s := by omega
    subst hm₂_eq
    let s_fin : Fin (r + 1) := ⟨s, by omega⟩
    let w_word : Fin (k + 1) → Fin M := fun m ↦
      if hm : m.1 < s + 1 then γ ⟨(Q₁ ⟨m.1, by omega⟩, Q₁ ⟨m.1 + 1, by omega⟩), hconv.1.2 ⟨m.1, hm⟩⟩
      else
        let j : Fin (k - s) := ⟨m.1 - (s + 1), by omega⟩
        γ ⟨(Q₂ j.castSucc, Q₂ j.succ), hconv.2.1.2 j⟩
    let idx : SigIdx := (s_fin, β (Q₁ 0), β (Q₂ 0), w_word)
    have hor := (hE_spec idx).2 (by dsimp [idx, s_fin]; omega) (by dsimp [idx, s_fin]; exact hm₂_le)
      Q₁ Q₂ ⟨hconv, hne0, rfl, rfl,
        fun i ↦ by
          have hi_lt : i.1 < s + 1 := i.isLt
          dsimp only [idx, s_fin, w_word]
          simp only [hi_lt, ↓reduceDIte]
          rfl,
        fun j ↦ by
          have hj_lt : j.1 < k - s := j.isLt
          have hlt : ¬ (s + 1 + j.1 < s + 1) := by omega
          dsimp only [idx, s_fin, w_word]
          simp only [hlt, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          exact Prod.ext (congrArg Q₂ (Fin.ext (by dsimp; omega)))
            (congrArg Q₂ (Fin.ext (by dsimp; omega)))⟩
    exact hor.imp (fun h ↦ .inr ⟨idx, h⟩) (fun h ↦ .inr ⟨idx, h⟩)
  refine ⟨Λ', fun _ _ h ↦ .inl h, fun a b ha hb hab x y hxy ↦ ?_, ?_⟩
  · obtain ⟨hne, ℓ₁, ℓ₂, P₁, P₂, hℓ₁, hℓ₂, rfl, rfl, hconv⟩ := hxy
    by_cases hsum : ℓ₁ + ℓ₂ ≤ k
    · have hreach : D.IsABReachable ℓ₁ ℓ₂ (P₁ 0) (P₂ 0) :=
        ⟨hne, ℓ₁, ℓ₂, P₁, P₂, le_rfl, le_rfl, rfl, rfl, hconv⟩
      exact (hΛ ℓ₁ ℓ₂ (hℓ₁.trans ha) (hℓ₂.trans hb) hsum hreach).imp Or.inl Or.inl
    · have hsum_eq : ℓ₁ + ℓ₂ = k + 1 := by omega
      by_cases hℓ₁_pos : 1 ≤ ℓ₁
      · exact happly_arm P₁ P₂ hconv hne hℓ₁_pos (hℓ₁.trans ha) (hℓ₂.trans hb) hsum_eq
      · exact (happly_arm P₂ P₁ hconv.symm hne.symm (by omega)
          ((hℓ₂.trans hb).trans (Nat.le_succ r)) (by omega) (by omega)).symm
  · have hdeg_nat : Λ'.maxInDegree ≤ Λ.maxInDegree + ∑ idx : SigIdx, (E_fam idx).maxInDegree := by
      rw [maxInDegree_le_iff]
      intro v
      let inFin (H : Digraph V) : Finset V := Finset.univ.filter fun u ↦ H.Adj u v
      have hset : ∀ H : Digraph V, (inFin H : Set V) = H.inNeighborSet v := fun H ↦ by
        ext u; simp [inFin, mem_inNeighborSet_iff]
      have hcard_eq : ∀ H : Digraph V, H.inDegree v = (inFin H).card := fun H ↦ by
        rw [H.inDegree_eq_ncard, ← hset H, Set.ncard_coe_finset]
      have hsub : inFin Λ' ⊆
          inFin Λ ∪ Finset.univ.biUnion fun idx : SigIdx ↦ inFin (E_fam idx) := by
        rw [← Finset.coe_subset, Finset.coe_union, Finset.coe_biUnion, hset Λ', hset Λ]
        intro u hu
        rcases hu with h | ⟨idx, h⟩
        · exact .inl h
        · refine .inr (Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_coe.mpr (Finset.mem_univ idx), ?_⟩)
          rw [hset (E_fam idx)]
          exact h
      rw [hcard_eq Λ']
      calc (inFin Λ').card
          ≤ (inFin Λ ∪ Finset.univ.biUnion fun idx : SigIdx ↦ inFin (E_fam idx)).card :=
            Finset.card_le_card hsub
        _ ≤ (inFin Λ).card + (Finset.univ.biUnion fun idx : SigIdx ↦ inFin (E_fam idx)).card :=
            Finset.card_union_le _ _
        _ ≤ Λ.maxInDegree + ∑ idx : SigIdx, (inFin (E_fam idx)).card :=
            Nat.add_le_add (by rw [← hcard_eq Λ]; exact Λ.inDegree_le_maxInDegree v)
              Finset.card_biUnion_le
        _ ≤ Λ.maxInDegree + ∑ idx : SigIdx, (E_fam idx).maxInDegree :=
            Nat.add_le_add_left (Finset.sum_le_sum fun idx _ ↦ by
              rw [← hcard_eq (E_fam idx)]; exact (E_fam idx).inDegree_le_maxInDegree v) _
    have hcard_sig : (Fintype.card SigIdx : ℝ) =
        ((r + 1 : ℕ) : ℝ) * ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ^ 2 *
          (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ^ (k + 1) := by
      simp only [SigIdx, B, K, M, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
      push_cast; ring
    calc (Λ'.maxInDegree : ℝ)
        ≤ (Λ.maxInDegree : ℝ) + ∑ idx : SigIdx, ((E_fam idx).maxInDegree : ℝ) := by
          exact_mod_cast hdeg_nat
      _ ≤ (Λ.maxInDegree : ℝ) + ∑ _idx : SigIdx, (G.grad r + 1) :=
          add_le_add le_rfl (Finset.sum_le_sum fun idx _ ↦ (hE_spec idx).1)
      _ = (Λ.maxInDegree : ℝ) + (Fintype.card SigIdx : ℝ) * (G.grad r + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by rw [hcard_sig]

/-- Iterating `exists_isDiagAug_succ` `d` times from sum-bound `k` to `k + d` produces a trivariate
polynomial `Ψ` nonnegative and monotone on `ℝ_{\ge 0}^3` bounding the maximum-indegree increment. -/
private lemma exists_poly3_extend_isDiagAug (r k d : ℕ) :
    ∃ Ψ : MvPolynomial (Fin 3) ℝ,
      SimpleGraph.MvPoly3NonnegMono Ψ ∧
      ∀ {V : Type*} [Fintype V] (D Λ : Digraph V), D.IsLoopless → D.IsDiagAug Λ r k →
        ∃ Λ' : Digraph V, Λ ≤ Λ' ∧ D.IsDiagAug Λ' r (k + d) ∧
          (Λ'.maxInDegree : ℝ) ≤ (Λ.maxInDegree : ℝ) +
            MvPolynomial.eval
              ![(Λ.maxInDegree : ℝ), (D.maxInDegree : ℝ),
                D.toSimpleGraphInclusive.grad r] Ψ := by
  induction d with
  | zero =>
    refine ⟨0, SimpleGraph.mvPoly3NonnegMono_zero, fun {V} _ D Λ _ hΛ ↦
      ⟨Λ, le_rfl, by simpa using hΛ, by simp⟩⟩
  | succ d ih =>
    obtain ⟨Ψ_d, hΨ_mono, hΨ_spec⟩ := ih
    let X0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let X1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
    let X2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let Bd : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C 2 * (X0 + Ψ_d) + MvPolynomial.C 1
    let Ψ_next : MvPolynomial (Fin 3) ℝ :=
      Ψ_d + MvPolynomial.C ((r + 1 : ℕ) : ℝ) * Bd ^ 2 *
        (Bd * (X1 + MvPolynomial.C 1)) ^ (k + d + 1) * (X2 + MvPolynomial.C 1)
    have hBd_mono : SimpleGraph.MvPoly3NonnegMono Bd :=
      ((SimpleGraph.mvPoly3NonnegMono_C (by norm_num)).mul
        ((SimpleGraph.mvPoly3NonnegMono_X 0).add hΨ_mono)).add
        (SimpleGraph.mvPoly3NonnegMono_C zero_le_one)
    have hnext_mono : SimpleGraph.MvPoly3NonnegMono Ψ_next :=
      hΨ_mono.add (((((SimpleGraph.mvPoly3NonnegMono_C (Nat.cast_nonneg _)).mul
        (hBd_mono.pow 2)).mul
        ((hBd_mono.mul ((SimpleGraph.mvPoly3NonnegMono_X 1).add
          (SimpleGraph.mvPoly3NonnegMono_C zero_le_one))).pow (k + d + 1))).mul
        ((SimpleGraph.mvPoly3NonnegMono_X 2).add
          (SimpleGraph.mvPoly3NonnegMono_C zero_le_one))))
    refine ⟨Ψ_next, hnext_mono, fun {V} _ D Λ₀ hD hΛ₀ ↦ ?_⟩
    obtain ⟨Λ, hΛ₀_le, hΛ_diag, hΛ_deg⟩ := hΨ_spec D Λ₀ hD hΛ₀
    obtain ⟨Λ', hΛ_le', hΛ'_diag, hΛ'_deg⟩ := exists_isDiagAug_succ hD hΛ_diag
    refine ⟨Λ', hΛ₀_le.trans hΛ_le', by simpa [Nat.add_assoc] using hΛ'_diag, hΛ'_deg.trans ?_⟩
    let l0 : ℝ := (Λ₀.maxInDegree : ℝ)
    let dm : ℝ := (D.maxInDegree : ℝ)
    let g : ℝ := D.toSimpleGraphInclusive.grad r
    have hl0 : 0 ≤ l0 := Nat.cast_nonneg _
    have hdm0 : 0 ≤ dm := Nat.cast_nonneg _
    have hg0 : 0 ≤ g := D.toSimpleGraphInclusive.grad_nonneg r
    have hBd_le : ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ≤ MvPolynomial.eval ![l0, dm, g] Bd := by
      simp only [Bd, X0, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero]
      push_cast; linarith
    have hBM_le : (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ≤
        MvPolynomial.eval ![l0, dm, g] (Bd * (X1 + MvPolynomial.C 1)) := by
      simp only [X1, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) =
          ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) * (dm + 1) := by dsimp [dm]; push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hBd_le (by linarith)
    have hpow1 : ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ^ 2 ≤
        (MvPolynomial.eval ![l0, dm, g] Bd) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hBd_le 2
    have hpow2 : (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ^ (k + d + 1) ≤
        (MvPolynomial.eval ![l0, dm, g] (Bd * (X1 + MvPolynomial.C 1))) ^ (k + d + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hBM_le (k + d + 1)
    have hterm1 : ((r + 1 : ℕ) : ℝ) * ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ^ 2 *
          (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ^ (k + d + 1) ≤
        ((r + 1 : ℕ) : ℝ) * (MvPolynomial.eval ![l0, dm, g] Bd) ^ 2 *
          (MvPolynomial.eval ![l0, dm, g] (Bd * (X1 + MvPolynomial.C 1))) ^ (k + d + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)) hpow2
        (pow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hBd_mono.1 l0 dm g hl0 hdm0 hg0) 2))
    have hterm2 : ((r + 1 : ℕ) : ℝ) * ((2 * Λ.maxInDegree + 1 : ℕ) : ℝ) ^ 2 *
          (((2 * Λ.maxInDegree + 1) * (D.maxInDegree + 1) : ℕ) : ℝ) ^ (k + d + 1) * (g + 1) ≤
        MvPolynomial.eval ![l0, dm, g]
          (MvPolynomial.C ((r + 1 : ℕ) : ℝ) * Bd ^ 2 *
            (Bd * (X1 + MvPolynomial.C 1)) ^ (k + d + 1) * (X2 + MvPolynomial.C 1)) := by
      have heval_X2 : MvPolynomial.eval ![l0, dm, g] (X2 + MvPolynomial.C 1) = g + 1 := by
        simp [X2]
      rw [map_mul, heval_X2, map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval_C]
      exact mul_le_mul_of_nonneg_right hterm1 (by linarith)
    change _ ≤ l0 + MvPolynomial.eval ![l0, dm, g] Ψ_next
    simp only [Ψ_next, map_add]
    linarith

/-- For every `r : ℕ`, there exists a trivariate polynomial `Ψ : MvPolynomial (Fin 3) ℝ`
nonnegative and monotone on `ℝ_{\ge 0}^3` such that for every finite loopless digraph `D` and
every `(r, r - 1)`-augmentation `Λ` of `D` (with vacuous hypothesis when `r = 0`), `Λ` extends to
an `(r + 1, r)`-augmentation `Λ' ≥ Λ` satisfying
`(Λ'.maxInDegree : ℝ) ≤ Λ.maxInDegree + Ψ(Λ.maxInDegree, D.maxInDegree, G.grad r)`. -/
theorem exists_poly_extend_abAugmentation (r : ℕ) :
    ∃ Ψ : MvPolynomial (Fin 3) ℝ,
      SimpleGraph.MvPoly3NonnegMono Ψ ∧
      ∀ {V : Type*} [Fintype V] (D Λ : Digraph V),
        D.IsLoopless → (1 ≤ r → D.IsABAugmentation Λ r (r - 1)) →
        ∃ Λ' : Digraph V, Λ ≤ Λ' ∧ D.IsABAugmentation Λ' (r + 1) r ∧
          (Λ'.maxInDegree : ℝ) ≤ (Λ.maxInDegree : ℝ) +
            MvPolynomial.eval
              ![(Λ.maxInDegree : ℝ), (D.maxInDegree : ℝ),
                D.toSimpleGraphInclusive.grad r] Ψ := by
  by_cases hr : 1 ≤ r
  · obtain ⟨Ψ, hΨ_mono, hΨ_spec⟩ := exists_poly3_extend_isDiagAug r r (r + 1)
    refine ⟨Ψ, hΨ_mono, fun {V} _ D Λ hD hΛ ↦ ?_⟩
    obtain ⟨Λ', hle, hdiag, hdeg⟩ :=
      hΨ_spec D Λ hD (isDiagAug_self_of_isABAugmentation hr (hΛ hr))
    exact ⟨Λ', hle, hdiag (r + 1) r le_rfl le_rfl (by omega), hdeg⟩
  · have hr0 : r = 0 := by omega
    subst hr0
    obtain ⟨Ψ, hΨ_mono, hΨ_spec⟩ := exists_poly3_extend_isDiagAug 0 0 1
    refine ⟨Ψ, hΨ_mono, fun {V} _ D Λ hD _ ↦ ?_⟩
    obtain ⟨Λ', hle, hdiag, hdeg⟩ := hΨ_spec D Λ hD (isDiagAug_zero D Λ 0)
    exact ⟨Λ', hle, hdiag 1 0 le_rfl le_rfl (by omega), hdeg⟩

/-- For every `r : ℕ`, there exists a bivariate polynomial `Φ : MvPolynomial (Fin 2) ℝ`
nonnegative and monotone on `ℝ_{\ge 0}^2` such that every finite loopless digraph `D` admits an
`(r + 1, r)`-augmentation `Λ` satisfying
`(Λ.maxInDegree : ℝ) ≤ Φ(D.maxInDegree, D.toSimpleGraphInclusive.grad r)`. -/
theorem exists_poly_abAugmentation (r : ℕ) :
    ∃ Φ : MvPolynomial (Fin 2) ℝ,
      SimpleGraph.MvPolyNonnegMono Φ ∧
      ∀ {V : Type*} [Fintype V] (D : Digraph V), D.IsLoopless →
        ∃ Λ : Digraph V, D.IsABAugmentation Λ (r + 1) r ∧
          (Λ.maxInDegree : ℝ) ≤
            MvPolynomial.eval ![(D.maxInDegree : ℝ), D.toSimpleGraphInclusive.grad r] Φ := by
  obtain ⟨Ψ, hΨ_mono, hΨ_spec⟩ := exists_poly3_extend_isDiagAug r 0 (2 * r + 1)
  let Φ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1] Ψ
  have heval_Φ : ∀ x y : ℝ,
      MvPolynomial.eval ![x, y] Φ = MvPolynomial.eval ![0, x, y] Ψ := by
    intro x y
    rw [MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval ![x, y]).comp MvPolynomial.C = RingHom.id ℝ := by
      ext c; exact MvPolynomial.eval_C c
    have hfun : (fun i : Fin 3 ↦
        MvPolynomial.eval ![x, y] (![0, MvPolynomial.X 0, MvPolynomial.X 1] i)) =
        ![0, x, y] := by
      ext i; fin_cases i <;> simp
    rw [hcomp, hfun]; rfl
  have hΦ_mono : SimpleGraph.MvPolyNonnegMono Φ :=
    ⟨fun x y hx hy ↦ by rw [heval_Φ]; exact hΨ_mono.1 0 x y le_rfl hx hy,
      fun x₁ x₂ y₁ y₂ hx₁ hx hy₁ hy ↦ by
        rw [heval_Φ, heval_Φ]; exact hΨ_mono.2 0 0 x₁ x₂ y₁ y₂ le_rfl le_rfl hx₁ hx hy₁ hy⟩
  refine ⟨Φ, hΦ_mono, fun {V} _ D hD ↦ ?_⟩
  obtain ⟨Λ', -, hdiag, hdeg⟩ := hΨ_spec D ⊥ hD (isDiagAug_zero D ⊥ r)
  have hbot0 : (⊥ : Digraph V).maxInDegree = 0 :=
    Nat.eq_zero_of_le_zero (maxInDegree_le_iff.mpr fun v ↦ by simp [inDegree_eq_ncard])
  refine ⟨Λ', hdiag (r + 1) r le_rfl le_rfl (by omega), ?_⟩
  rw [heval_Φ]
  rw [hbot0, Nat.cast_zero, zero_add] at hdeg
  exact hdeg

end DiagonalPolynomialAugmentation

end Digraph
