module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Isoradial Graphs, Critical Kasteleyn Operator, and Discrete Exponentials

Geometry and discrete complex analysis for critical bipartite dimer models on isoradial graphs:

* **Isoradial embeddings** (`RhombusVertex`, `BipartiteIsoradialGraph`): black vertices $B$, white
  vertices $W$, and dual faces $F$ embedded in $\mathbb{C}$ so each edge $b \sim w$ is the diagonal
  of a unit rhombus $(w, f_R, b, f_L)$ with directions $e^{i\vartheta}, e^{i\varphi}$
  ($\vartheta - \pi < \varphi < \vartheta$).
* **Critical weights and Kasteleyn operator** (`criticalWeight`, `kasteleynBW`, `kasteleynWB`,
  `kasteleynFull`): positive weights $2\sin((\vartheta - \varphi)/2)$ and the skew-symmetric
  operator $\overline{\partial}_{b,w} = i(e^{i\vartheta} - e^{i\varphi}) =
  -e^{i(\vartheta+\varphi)/2} \cdot 2\sin((\vartheta - \varphi)/2)$.
* **Rhombus graph and discrete exponentials** (`RhombusStep`, `rhombusGraph`,
  `discreteExpEdgeFactor`, `discreteExpWalk`, `DiscreteExponential`): walk factors
  $(z - e^{i\alpha})^{\pm 1}$, rhombus path-independence, and discrete exponential families.
* **Discrete holomorphicity** (`sum_kasteleynBW_mul_discreteExp_source_eq_zero`,
  `sum_kasteleynWB_mul_discreteExp_target_eq_zero`): telescoping vanishing around cyclic stars.
* **Ray integral and angular regularity** (`invKasteleynRayIntegral`, `IsoradialAngleRegularity`).
* **Concrete realization** (`squareIsoradialGraph`, `squareDiscreteExponential`,
  `squareIsoradialGraph_kasteleynBW_stencil`, `squareIsoradialGraph_kasteleynWB_stencil`).

All results are proved under standard Lean axioms.
-/

namespace ProbabilityTheory

public section

open Complex MeasureTheory

/-! ### Bipartite isoradial graphs and rhombus geometry -/

/-- Vertices of the rhombus graph: primal black vertices, primal white vertices, and dual faces. -/
inductive RhombusVertex (B W F : Type*) where
  /-- A primal black vertex. -/
  | black : B → RhombusVertex B W F
  /-- A primal white vertex. -/
  | white : W → RhombusVertex B W F
  /-- A dual face vertex. -/
  | face : F → RhombusVertex B W F
  deriving DecidableEq

/-- A bipartite isoradial graph embedded in `ℂ`. Each primal edge `h : adj b w` is the diagonal of
a unit rhombus `(w, rightFace h, b, leftFace h)` with unit side directions `exp (I * theta h)` and
`exp (I * phi h)` from `w` satisfying `theta h - π < phi h < theta h`. -/
structure BipartiteIsoradialGraph (B W F : Type*) where
  /-- Bipartite adjacency between black and white vertices. -/
  adj : B → W → Prop
  /-- Complex coordinates of black vertices. -/
  posB : B → ℂ
  /-- Complex coordinates of white vertices. -/
  posW : W → ℂ
  /-- Complex coordinates of dual face centers. -/
  posF : F → ℂ
  /-- Face on the left of the directed edge `w → b`. -/
  leftFace : ∀ ⦃b w⦄, adj b w → F
  /-- Face on the right of the directed edge `w → b`. -/
  rightFace : ∀ ⦃b w⦄, adj b w → F
  /-- Left rhombus angle `ϑ` of `w → b`. -/
  theta : ∀ ⦃b w⦄, adj b w → ℝ
  /-- Right rhombus angle `φ` of `w → b`. -/
  phi : ∀ ⦃b w⦄, adj b w → ℝ
  /-- Strict non-degeneracy of every rhombus: `0 < ϑ - φ < π`. -/
  angle_bounds : ∀ ⦃b w⦄ (h : adj b w), theta h - Real.pi < phi h ∧ phi h < theta h
  /-- Left unit vector from `w` to `leftFace h`. -/
  pos_leftFace :
    ∀ ⦃b w⦄ (h : adj b w), posF (leftFace h) - posW w = Complex.exp (Complex.I * theta h)
  /-- Unit vector from `leftFace h` to `b`. -/
  pos_black_sub_leftFace :
    ∀ ⦃b w⦄ (h : adj b w), posB b - posF (leftFace h) = Complex.exp (Complex.I * phi h)
  /-- Right unit vector from `w` to `rightFace h`. -/
  pos_rightFace :
    ∀ ⦃b w⦄ (h : adj b w), posF (rightFace h) - posW w = Complex.exp (Complex.I * phi h)
  /-- Unit vector from `rightFace h` to `b`. -/
  pos_black_sub_rightFace :
    ∀ ⦃b w⦄ (h : adj b w), posB b - posF (rightFace h) = Complex.exp (Complex.I * theta h)

namespace BipartiteIsoradialGraph

variable {B W F : Type*} (G : BipartiteIsoradialGraph B W F)

/-- Complex embedding position of any vertex of the rhombus graph. -/
def pos : RhombusVertex B W F → ℂ
  | .black b => G.posB b | .white w => G.posW w | .face f => G.posF f

/-- Definitional unfolding of `BipartiteIsoradialGraph.pos`. -/
theorem pos_def : G.pos = fun v => match v with
    | .black b => G.posB b | .white w => G.posW w | .face f => G.posF f := by rfl

/-- Evaluation of `pos` on a black vertex. -/
@[simp] theorem pos_black (b : B) : G.pos (.black b) = G.posB b := by rfl

/-- Evaluation of `pos` on a white vertex. -/
@[simp] theorem pos_white (w : W) : G.pos (.white w) = G.posW w := by rfl

/-- Evaluation of `pos` on a face vertex. -/
@[simp] theorem pos_face (f : F) : G.pos (.face f) = G.posF f := by rfl

/-- Primal edge vector `b - w` as the sum of the two unit rhombus side vectors. -/
theorem posB_sub_posW {b : B} {w : W} (h : G.adj b w) :
    G.posB b - G.posW w =
      Complex.exp (Complex.I * G.theta h) + Complex.exp (Complex.I * G.phi h) := by
  rw [← G.pos_leftFace h, ← G.pos_black_sub_leftFace h]; ring

/-- Unit side-length from `w` to `leftFace h`. -/
theorem norm_posF_leftFace_sub_posW {b : B} {w : W} (h : G.adj b w) :
    ‖G.posF (G.leftFace h) - G.posW w‖ = 1 := by
  rw [G.pos_leftFace h, Complex.norm_exp_I_mul_ofReal]

/-- Unit side-length from `leftFace h` to `b`. -/
theorem norm_posB_sub_posF_leftFace {b : B} {w : W} (h : G.adj b w) :
    ‖G.posB b - G.posF (G.leftFace h)‖ = 1 := by
  rw [G.pos_black_sub_leftFace h, Complex.norm_exp_I_mul_ofReal]

/-- Unit side-length from `w` to `rightFace h`. -/
theorem norm_posF_rightFace_sub_posW {b : B} {w : W} (h : G.adj b w) :
    ‖G.posF (G.rightFace h) - G.posW w‖ = 1 := by
  rw [G.pos_rightFace h, Complex.norm_exp_I_mul_ofReal]

/-- Unit side-length from `rightFace h` to `b`. -/
theorem norm_posB_sub_posF_rightFace {b : B} {w : W} (h : G.adj b w) :
    ‖G.posB b - G.posF (G.rightFace h)‖ = 1 := by
  rw [G.pos_black_sub_rightFace h, Complex.norm_exp_I_mul_ofReal]

/-- Dual edge vector `leftFace h - rightFace h` as the difference of the unit rhombus vectors. -/
theorem leftFace_sub_rightFace {b : B} {w : W} (h : G.adj b w) :
    G.posF (G.leftFace h) - G.posF (G.rightFace h) =
      Complex.exp (Complex.I * G.theta h) - Complex.exp (Complex.I * G.phi h) := by
  rw [← G.pos_leftFace h, ← G.pos_rightFace h]; ring

/-! ### Critical edge weights and Kasteleyn operator -/

/-- Critical dimer edge weight `2 sin((ϑ - φ) / 2)` attached to a primal edge `h : adj b w`. -/
noncomputable def criticalWeight {b : B} {w : W} (h : G.adj b w) : ℝ :=
  2 * Real.sin ((G.theta h - G.phi h) / 2)

/-- Definitional unfolding of `BipartiteIsoradialGraph.criticalWeight`. -/
theorem criticalWeight_def {b : B} {w : W} (h : G.adj b w) :
    G.criticalWeight h = 2 * Real.sin ((G.theta h - G.phi h) / 2) := by rfl

/-- Every critical edge weight is strictly positive. -/
theorem criticalWeight_pos {b : B} {w : W} (h : G.adj b w) : 0 < G.criticalWeight h := by
  rw [criticalWeight_def]; have ⟨h1, h2⟩ := G.angle_bounds h
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))

/-- Black-to-white block of the critical Kasteleyn operator. -/
noncomputable def kasteleynBW (b : B) (w : W) : ℂ :=
  by classical exact if h : G.adj b w then
    Complex.I * (Complex.exp (Complex.I * G.theta h) - Complex.exp (Complex.I * G.phi h))
  else 0

/-- Definitional unfolding of `BipartiteIsoradialGraph.kasteleynBW`. -/
theorem kasteleynBW_def :
    G.kasteleynBW = fun b w => by classical exact if h : G.adj b w then
      Complex.I * (Complex.exp (Complex.I * G.theta h) - Complex.exp (Complex.I * G.phi h))
    else 0 := by rfl

/-- Value of `kasteleynBW` on an adjacent black-white pair. -/
@[simp] theorem kasteleynBW_of_adj {b : B} {w : W} (h : G.adj b w) :
    G.kasteleynBW b w =
      Complex.I * (Complex.exp (Complex.I * G.theta h) - Complex.exp (Complex.I * G.phi h)) := by
  rw [kasteleynBW_def]; exact dite_eq_left h

/-- `kasteleynBW` vanishes on non-adjacent black-white pairs. -/
@[simp] theorem kasteleynBW_of_not_adj {b : B} {w : W} (h : ¬ G.adj b w) :
    G.kasteleynBW b w = 0 := by
  rw [kasteleynBW_def]; exact dite_eq_right h

/-- White-to-black block of the critical Kasteleyn operator, skew-opposite to `kasteleynBW`. -/
noncomputable def kasteleynWB (w : W) (b : B) : ℂ := -G.kasteleynBW b w

/-- Definitional unfolding of `BipartiteIsoradialGraph.kasteleynWB`. -/
theorem kasteleynWB_def :
    G.kasteleynWB = fun w b => -G.kasteleynBW b w := by rfl

/-- Evaluation of `kasteleynWB`. -/
@[simp] theorem kasteleynWB_apply (w : W) (b : B) :
    G.kasteleynWB w b = -G.kasteleynBW b w := by rfl

/-- Full block off-diagonal skew-symmetric Kasteleyn operator on `B ⊕ W`. -/
noncomputable def kasteleynFull : (B ⊕ W) → (B ⊕ W) → ℂ
  | .inl b, .inr w => G.kasteleynBW b w | .inr w, .inl b => G.kasteleynWB w b | _, _ => 0

/-- Definitional unfolding of `BipartiteIsoradialGraph.kasteleynFull`. -/
theorem kasteleynFull_def :
    G.kasteleynFull = fun x y => match x, y with
      | .inl b, .inr w => G.kasteleynBW b w | .inr w, .inl b => G.kasteleynWB w b | _, _ => 0 := by
  rfl

/-- Evaluation of `kasteleynFull` on `(inl b, inr w)`. -/
@[simp] theorem kasteleynFull_inl_inr (b : B) (w : W) :
    G.kasteleynFull (.inl b) (.inr w) = G.kasteleynBW b w := by rfl

/-- Evaluation of `kasteleynFull` on `(inr w, inl b)`. -/
@[simp] theorem kasteleynFull_inr_inl (w : W) (b : B) :
    G.kasteleynFull (.inr w) (.inl b) = G.kasteleynWB w b := by rfl

/-- Evaluation of `kasteleynFull` on `(inl b₁, inl b₂)`. -/
@[simp] theorem kasteleynFull_inl_inl (b₁ b₂ : B) :
    G.kasteleynFull (.inl b₁) (.inl b₂) = 0 := by rfl

/-- Evaluation of `kasteleynFull` on `(inr w₁, inr w₂)`. -/
@[simp] theorem kasteleynFull_inr_inr (w₁ w₂ : W) :
    G.kasteleynFull (.inr w₁) (.inr w₂) = 0 := by rfl

/-- Skew-symmetry of the full Kasteleyn operator `kasteleynFull`. -/
theorem kasteleynFull_skew (x y : B ⊕ W) :
    G.kasteleynFull x y = -G.kasteleynFull y x := by cases x <;> cases y <;> simp

/-- Polar factorization of `kasteleynBW`: phase `-exp (I * (ϑ + φ) / 2)` times the positive
critical weight `2 sin((ϑ - φ) / 2)`. -/
theorem kasteleynBW_eq_neg_exp_mul_criticalWeight {b : B} {w : W}
    (h : G.adj b w) :
    G.kasteleynBW b w =
      -Complex.exp (Complex.I * (((G.theta h + G.phi h) / 2 : ℝ) : ℂ)) *
        (G.criticalWeight h : ℂ) := by
  rw [G.kasteleynBW_of_adj h, G.criticalWeight_def h]
  set m : ℂ := (((G.theta h + G.phi h) / 2 : ℝ) : ℂ)
  set d : ℂ := (((G.theta h - G.phi h) / 2 : ℝ) : ℂ)
  have hθ : Complex.I * (G.theta h : ℂ) = Complex.I * m + d * Complex.I := by
    simp only [m, d]; push_cast; ring
  have hφ : Complex.I * (G.phi h : ℂ) = Complex.I * m + -(d * Complex.I) := by
    simp only [m, d]; push_cast; ring
  have hsin : ((2 * Real.sin ((G.theta h - G.phi h) / 2) : ℝ) : ℂ) =
      (Complex.exp (-(d * Complex.I)) - Complex.exp (d * Complex.I)) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    have hd : (((G.theta h - G.phi h) / 2 : ℝ) : ℂ) = d := rfl
    rw [hd, neg_mul]; ring
  rw [hθ, hφ, Complex.exp_add, Complex.exp_add, hsin]; ring

/-- Geometric representation of `kasteleynBW` as `i` times `leftFace h - rightFace h`. -/
theorem kasteleynBW_eq_I_mul_face_diff {b : B} {w : W} (h : G.adj b w) :
    G.kasteleynBW b w = Complex.I * (G.posF (G.leftFace h) - G.posF (G.rightFace h)) := by
  rw [G.kasteleynBW_of_adj h, G.leftFace_sub_rightFace h]

/-- The modulus of `kasteleynBW b w` equals the critical edge weight. -/
theorem norm_kasteleynBW_eq_criticalWeight {b : B} {w : W} (h : G.adj b w) :
    ‖G.kasteleynBW b w‖ = G.criticalWeight h := by
  rw [G.kasteleynBW_eq_neg_exp_mul_criticalWeight h, norm_mul, norm_neg,
    Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (G.criticalWeight_pos h))]

/-! ### Rhombus graph and discrete exponential functions -/

/-- Canonical forward directed edges of the rhombus graph: white-to-face or face-to-black. -/
def RhombusStep (u v : RhombusVertex B W F) : Prop :=
  match u, v with
  | .white w, .face f => ∃ b, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h
  | .face f, .black b => ∃ w, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h
  | _, _ => False

/-- Definitional unfolding of `BipartiteIsoradialGraph.RhombusStep`. -/
theorem rhombusStep_def :
    G.RhombusStep = fun u v => match u, v with
      | .white w, .face f => ∃ b, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h
      | .face f, .black b => ∃ w, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h
      | _, _ => False := by rfl

/-- Characterization of `RhombusStep` from a white vertex to a face. -/
@[simp] theorem rhombusStep_white_face_iff (w : W) (f : F) :
    G.RhombusStep (.white w) (.face f) ↔
      ∃ b, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h := by rfl

/-- Characterization of `RhombusStep` from a face to a black vertex. -/
@[simp] theorem rhombusStep_face_black_iff (f : F) (b : B) :
    G.RhombusStep (.face f) (.black b) ↔
      ∃ w, ∃ h : G.adj b w, f = G.leftFace h ∨ f = G.rightFace h := by rfl

/-- Every forward rhombus step has unit Euclidean length in `ℂ`. -/
theorem rhombusStep_norm_eq_one {u v : RhombusVertex B W F} (hstep : G.RhombusStep u v) :
    ‖G.pos v - G.pos u‖ = 1 := by
  cases u <;> cases v <;> simp only [rhombusStep_def] at hstep
  · obtain ⟨b, h, rfl | rfl⟩ := hstep
    · exact G.norm_posF_leftFace_sub_posW h
    · exact G.norm_posF_rightFace_sub_posW h
  · obtain ⟨w, h, rfl | rfl⟩ := hstep
    · exact G.norm_posB_sub_posF_leftFace h
    · exact G.norm_posB_sub_posF_rightFace h

/-- Undirected rhombus graph on `RhombusVertex B W F`. -/
def rhombusGraph : SimpleGraph (RhombusVertex B W F) where
  Adj u v := G.RhombusStep u v ∨ G.RhombusStep v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u hu => by
    have h1 : ‖G.pos u - G.pos u‖ = 1 := by
      rcases hu with h | h <;> exact G.rhombusStep_norm_eq_one h
    simp at h1⟩

/-- Definitional unfolding of `BipartiteIsoradialGraph.rhombusGraph` adjacency. -/
theorem rhombusGraph_adj_def :
    G.rhombusGraph.Adj = fun u v => G.RhombusStep u v ∨ G.RhombusStep v u := by rfl

/-- Adjacency characterization for `rhombusGraph`. -/
@[simp] theorem rhombusGraph_adj_iff (u v : RhombusVertex B W F) :
    G.rhombusGraph.Adj u v ↔ G.RhombusStep u v ∨ G.RhombusStep v u := by rfl

/-- Single-step multiplicative factor of the discrete exponential along `u → v`. -/
noncomputable def discreteExpEdgeFactor (u v : RhombusVertex B W F) (z : ℂ) : ℂ :=
  match u, v with
  | .white w, .face f => (z - (G.posF f - G.posW w))⁻¹
  | .face f, .black b => (z - (G.posB b - G.posF f))⁻¹
  | .face f, .white w => z - (G.posF f - G.posW w)
  | .black b, .face f => z - (G.posB b - G.posF f)
  | _, _ => 1

/-- Definitional unfolding of `BipartiteIsoradialGraph.discreteExpEdgeFactor`. -/
theorem discreteExpEdgeFactor_def :
    G.discreteExpEdgeFactor = fun u v z => match u, v with
      | .white w, .face f => (z - (G.posF f - G.posW w))⁻¹
      | .face f, .black b => (z - (G.posB b - G.posF f))⁻¹
      | .face f, .white w => z - (G.posF f - G.posW w)
      | .black b, .face f => z - (G.posB b - G.posF f)
      | _, _ => 1 := by rfl

/-- Evaluation of `discreteExpEdgeFactor` on a forward white-to-face step. -/
@[simp] theorem discreteExpEdgeFactor_white_face (w : W) (f : F) (z : ℂ) :
    G.discreteExpEdgeFactor (.white w) (.face f) z = (z - (G.posF f - G.posW w))⁻¹ := by rfl

/-- Evaluation of `discreteExpEdgeFactor` on a forward face-to-black step. -/
@[simp] theorem discreteExpEdgeFactor_face_black (f : F) (b : B) (z : ℂ) :
    G.discreteExpEdgeFactor (.face f) (.black b) z = (z - (G.posB b - G.posF f))⁻¹ := by rfl

/-- Evaluation of `discreteExpEdgeFactor` on a backward face-to-white step. -/
@[simp] theorem discreteExpEdgeFactor_face_white (f : F) (w : W) (z : ℂ) :
    G.discreteExpEdgeFactor (.face f) (.white w) z = z - (G.posF f - G.posW w) := by rfl

/-- Evaluation of `discreteExpEdgeFactor` on a backward black-to-face step. -/
@[simp] theorem discreteExpEdgeFactor_black_face (b : B) (f : F) (z : ℂ) :
    G.discreteExpEdgeFactor (.black b) (.face f) z = z - (G.posB b - G.posF f) := by rfl

/-- Reversing an oriented edge inverts its discrete exponential step factor. -/
theorem discreteExpEdgeFactor_swap (u v : RhombusVertex B W F) (z : ℂ) :
    G.discreteExpEdgeFactor v u z = (G.discreteExpEdgeFactor u v z)⁻¹ := by
  cases u <;> cases v <;> simp [discreteExpEdgeFactor]

/-- Multiplicative discrete exponential accumulated along a walk in `G.rhombusGraph`. -/
noncomputable def discreteExpWalk :
    ∀ ⦃u v : RhombusVertex B W F⦄, G.rhombusGraph.Walk u v → ℂ → ℂ
  | _, _, .nil, _ => 1
  | u, _, .cons (v := v) _ p, z => G.discreteExpEdgeFactor u v z * discreteExpWalk p z

/-- Definitional unfolding of `discreteExpWalk` on an empty walk. -/
@[simp] theorem discreteExpWalk_nil (u : RhombusVertex B W F) (z : ℂ) :
    G.discreteExpWalk (.nil : G.rhombusGraph.Walk u u) z = 1 := by rfl

/-- Definitional unfolding of `discreteExpWalk` on a cons walk. -/
@[simp] theorem discreteExpWalk_cons {u v w : RhombusVertex B W F}
    (h : G.rhombusGraph.Adj u v) (p : G.rhombusGraph.Walk v w) (z : ℂ) :
    G.discreteExpWalk (.cons h p) z = G.discreteExpEdgeFactor u v z * G.discreteExpWalk p z := by
  rfl

/-- Multiplicativity of `discreteExpWalk` under walk concatenation. -/
theorem discreteExpWalk_append {u v w : RhombusVertex B W F}
    (p : G.rhombusGraph.Walk u v) (q : G.rhombusGraph.Walk v w) (z : ℂ) :
    G.discreteExpWalk (p.append q) z = G.discreteExpWalk p z * G.discreteExpWalk q z := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [SimpleGraph.Walk.cons_append, discreteExpWalk_cons, ih, mul_assoc]

/-- Reversing a walk inverts its discrete exponential. -/
theorem discreteExpWalk_reverse {u v : RhombusVertex B W F}
    (p : G.rhombusGraph.Walk u v) (z : ℂ) :
    G.discreteExpWalk p.reverse z = (G.discreteExpWalk p z)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, G.discreteExpWalk_append, ih, discreteExpWalk_cons,
      discreteExpWalk_nil, mul_one, G.discreteExpEdgeFactor_swap, discreteExpWalk_cons,
      mul_inv, mul_comm]

/-- Two-step walk `white w → leftFace h → black b` across the upper-left side of a rhombus. -/
def leftRhombusWalk {b : B} {w : W} (h : G.adj b w) :
    G.rhombusGraph.Walk (.white w) (.black b) :=
  .cons (show G.rhombusGraph.Adj (.white w) (.face (G.leftFace h)) from Or.inl ⟨b, h, Or.inl rfl⟩)
    (.cons (show G.rhombusGraph.Adj (.face (G.leftFace h)) (.black b) from
      Or.inl ⟨w, h, Or.inl rfl⟩) .nil)

/-- Definitional unfolding of `BipartiteIsoradialGraph.leftRhombusWalk`. -/
theorem leftRhombusWalk_def {b : B} {w : W} (h : G.adj b w) :
    G.leftRhombusWalk h =
      .cons ((G.rhombusGraph_adj_iff _ _).mpr
          (Or.inl ((G.rhombusStep_white_face_iff _ _).mpr ⟨b, h, Or.inl rfl⟩)))
        (.cons ((G.rhombusGraph_adj_iff _ _).mpr
          (Or.inl ((G.rhombusStep_face_black_iff _ _).mpr ⟨w, h, Or.inl rfl⟩))) .nil) := by rfl

/-- Two-step walk `white w → rightFace h → black b` across the lower-right side of a rhombus. -/
def rightRhombusWalk {b : B} {w : W} (h : G.adj b w) :
    G.rhombusGraph.Walk (.white w) (.black b) :=
  .cons (show G.rhombusGraph.Adj (.white w) (.face (G.rightFace h)) from Or.inl ⟨b, h, Or.inr rfl⟩)
    (.cons (show G.rhombusGraph.Adj (.face (G.rightFace h)) (.black b) from
      Or.inl ⟨w, h, Or.inr rfl⟩) .nil)

/-- Definitional unfolding of `BipartiteIsoradialGraph.rightRhombusWalk`. -/
theorem rightRhombusWalk_def {b : B} {w : W} (h : G.adj b w) :
    G.rightRhombusWalk h =
      .cons ((G.rhombusGraph_adj_iff _ _).mpr
          (Or.inl ((G.rhombusStep_white_face_iff _ _).mpr ⟨b, h, Or.inr rfl⟩)))
        (.cons ((G.rhombusGraph_adj_iff _ _).mpr
          (Or.inl ((G.rhombusStep_face_black_iff _ _).mpr ⟨w, h, Or.inr rfl⟩))) .nil) := by rfl

/-- Explicit value of `discreteExpWalk` along `leftRhombusWalk`. -/
theorem discreteExpWalk_leftRhombusWalk {b : B} {w : W} (h : G.adj b w) (z : ℂ) :
    G.discreteExpWalk (G.leftRhombusWalk h) z =
      ((z - Complex.exp (Complex.I * G.theta h)) *
        (z - Complex.exp (Complex.I * G.phi h)))⁻¹ := by
  rw [leftRhombusWalk, discreteExpWalk_cons, discreteExpWalk_cons, discreteExpWalk_nil, mul_one,
    discreteExpEdgeFactor_white_face, discreteExpEdgeFactor_face_black, G.pos_leftFace h,
    G.pos_black_sub_leftFace h, mul_inv]

/-- Explicit value of `discreteExpWalk` along `rightRhombusWalk`. -/
theorem discreteExpWalk_rightRhombusWalk {b : B} {w : W} (h : G.adj b w) (z : ℂ) :
    G.discreteExpWalk (G.rightRhombusWalk h) z =
      ((z - Complex.exp (Complex.I * G.theta h)) *
        (z - Complex.exp (Complex.I * G.phi h)))⁻¹ := by
  rw [rightRhombusWalk, discreteExpWalk_cons, discreteExpWalk_cons, discreteExpWalk_nil, mul_one,
    discreteExpEdgeFactor_white_face, discreteExpEdgeFactor_face_black, G.pos_rightFace h,
    G.pos_black_sub_rightFace h, mul_inv, mul_comm]

/-- Rhombus path-independence: the two two-step walks around any rhombus have identical discrete
exponential values. -/
theorem discreteExpWalk_leftRhombusWalk_eq_rightRhombusWalk {b : B} {w : W} (h : G.adj b w)
    (z : ℂ) :
    G.discreteExpWalk (G.leftRhombusWalk h) z = G.discreteExpWalk (G.rightRhombusWalk h) z := by
  rw [G.discreteExpWalk_leftRhombusWalk h z, G.discreteExpWalk_rightRhombusWalk h z]

end BipartiteIsoradialGraph

/-- A path-independent discrete exponential family `g_{u → v}(z)` on a bipartite isoradial graph,
satisfying diagonal normalization, cocycle multiplicativity away from rhombus step directions, and
the four single-step recurrences at both endpoints. -/
structure DiscreteExponential {B W F : Type*} (G : BipartiteIsoradialGraph B W F) where
  /-- Discrete exponential `g u v z = g_{u → v}(z)`. -/
  g : RhombusVertex B W F → RhombusVertex B W F → ℂ → ℂ
  /-- Normalization on the diagonal: `g_{v → v}(z) = 1`. -/
  g_self : ∀ v z, g v v z = 1
  /-- Cocycle multiplicativity away from all rhombus step vectors. -/
  g_mul : ∀ u v w z,
    (∀ x y, G.RhombusStep x y → z ≠ G.pos y - G.pos x) → g u v z * g v w z = g u w z
  /-- Target recurrence along a forward white-to-face step. -/
  g_target_white_face : ∀ u w f z,
    G.RhombusStep (.white w) (.face f) → z ≠ G.posF f - G.posW w →
    g u (.face f) z = g u (.white w) z * (z - (G.posF f - G.posW w))⁻¹
  /-- Target recurrence along a forward face-to-black step. -/
  g_target_face_black : ∀ u f b z,
    G.RhombusStep (.face f) (.black b) → z ≠ G.posB b - G.posF f →
    g u (.black b) z = g u (.face f) z * (z - (G.posB b - G.posF f))⁻¹
  /-- Source recurrence along a forward white-to-face step. -/
  g_source_white_face : ∀ w f v z,
    G.RhombusStep (.white w) (.face f) → z ≠ G.posF f - G.posW w →
    g (.white w) v z = (z - (G.posF f - G.posW w))⁻¹ * g (.face f) v z
  /-- Source recurrence along a forward face-to-black step. -/
  g_source_face_black : ∀ f b v z,
    G.RhombusStep (.face f) (.black b) → z ≠ G.posB b - G.posF f →
    g (.face f) v z = (z - (G.posB b - G.posF f))⁻¹ * g (.black b) v z

/-! ### Discrete holomorphicity around interior vertices -/

section DiscreteHolomorphicity

variable {B W F : Type*} {G : BipartiteIsoradialGraph B W F}

/-- Local telescoping identity on a single primal edge: `kasteleynBW b w * g_{w → v}(z)` equals
`i` times the difference of `g` from the right and left faces of `w → b`. -/
theorem kasteleynBW_mul_discreteExp_source
    (dg : DiscreteExponential G) {b : B} {w : W} (h : G.adj b w) (v : RhombusVertex B W F) (z : ℂ)
    (hθ : z ≠ Complex.exp (Complex.I * G.theta h)) (hφ : z ≠ Complex.exp (Complex.I * G.phi h)) :
    G.kasteleynBW b w * dg.g (.white w) v z =
      Complex.I * (dg.g (.face (G.rightFace h)) v z - dg.g (.face (G.leftFace h)) v z) := by
  have hL := dg.g_source_white_face w (G.leftFace h) v z ⟨b, h, Or.inl rfl⟩
    (by rwa [G.pos_leftFace h])
  have hR := dg.g_source_white_face w (G.rightFace h) v z ⟨b, h, Or.inr rfl⟩
    (by rwa [G.pos_rightFace h])
  rw [G.pos_leftFace h] at hL; rw [G.pos_rightFace h] at hR
  have hL' : dg.g (.face (G.leftFace h)) v z =
      (z - Complex.exp (Complex.I * G.theta h)) * dg.g (.white w) v z := by
    rw [hL, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hθ), one_mul]
  have hR' : dg.g (.face (G.rightFace h)) v z =
      (z - Complex.exp (Complex.I * G.phi h)) * dg.g (.white w) v z := by
    rw [hR, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hφ), one_mul]
  rw [G.kasteleynBW_of_adj h, hL', hR']; ring

/-- Discrete holomorphicity at an interior black vertex `b`: for any cyclic star of white neighbors
`w : Fin d → W` with `rightFace (hadj k) = leftFace (hadj (k + 1))`, the Kasteleyn operator
annihilates `w' ↦ g_{w' → v}(z)` away from the star's rhombus directions. -/
theorem sum_kasteleynBW_mul_discreteExp_source_eq_zero
    (dg : DiscreteExponential G) {b : B} {d : ℕ} [NeZero d]
    (w : Fin d → W) (hadj : ∀ k, G.adj b (w k))
    (hmatch : ∀ k, G.rightFace (hadj k) = G.leftFace (hadj (k + 1)))
    (v : RhombusVertex B W F) (z : ℂ)
    (hθ : ∀ k, z ≠ Complex.exp (Complex.I * G.theta (hadj k)))
    (hφ : ∀ k, z ≠ Complex.exp (Complex.I * G.phi (hadj k))) :
    ∑ k : Fin d, G.kasteleynBW b (w k) * dg.g (.white (w k)) v z = 0 := by
  have hterm : ∀ k : Fin d, G.kasteleynBW b (w k) * dg.g (.white (w k)) v z =
      Complex.I * (dg.g (.face (G.leftFace (hadj (k + 1)))) v z -
        dg.g (.face (G.leftFace (hadj k))) v z) := fun k => by
    rw [kasteleynBW_mul_discreteExp_source dg (hadj k) v z (hθ k) (hφ k), hmatch k]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin d))
    (fun k => dg.g (.face (G.leftFace (hadj k))) v z)
  simp only [Equiv.coe_addRight] at hshift; rw [hshift, sub_self, mul_zero]

/-- Local telescoping identity on a single primal edge in the target variable:
`kasteleynWB w b * g_{v → b}(z)` equals `i` times the difference of `g` at the right and left
faces of `w → b`. -/
theorem kasteleynWB_mul_discreteExp_target
    (dg : DiscreteExponential G) {b : B} {w : W} (h : G.adj b w) (v : RhombusVertex B W F) (z : ℂ)
    (hθ : z ≠ Complex.exp (Complex.I * G.theta h)) (hφ : z ≠ Complex.exp (Complex.I * G.phi h)) :
    G.kasteleynWB w b * dg.g v (.black b) z =
      Complex.I * (dg.g v (.face (G.rightFace h)) z - dg.g v (.face (G.leftFace h)) z) := by
  have hL := dg.g_target_face_black v (G.leftFace h) b z ⟨w, h, Or.inl rfl⟩
    (by rwa [G.pos_black_sub_leftFace h])
  have hR := dg.g_target_face_black v (G.rightFace h) b z ⟨w, h, Or.inr rfl⟩
    (by rwa [G.pos_black_sub_rightFace h])
  rw [G.pos_black_sub_leftFace h] at hL; rw [G.pos_black_sub_rightFace h] at hR
  have hL' : dg.g v (.face (G.leftFace h)) z =
      dg.g v (.black b) z * (z - Complex.exp (Complex.I * G.phi h)) := by
    rw [hL, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hφ), mul_one]
  have hR' : dg.g v (.face (G.rightFace h)) z =
      dg.g v (.black b) z * (z - Complex.exp (Complex.I * G.theta h)) := by
    rw [hR, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hθ), mul_one]
  rw [G.kasteleynWB_apply, G.kasteleynBW_of_adj h, hL', hR']; ring

/-- Discrete holomorphicity at an interior white vertex `w`: for any cyclic star of black neighbors
`b : Fin d → B` with `leftFace (hadj k) = rightFace (hadj (k + 1))`, the Kasteleyn operator
annihilates `b' ↦ g_{v → b'}(z)` away from the star's rhombus directions. -/
theorem sum_kasteleynWB_mul_discreteExp_target_eq_zero
    (dg : DiscreteExponential G) {w : W} {d : ℕ} [NeZero d]
    (b : Fin d → B) (hadj : ∀ k, G.adj (b k) w)
    (hmatch : ∀ k, G.leftFace (hadj k) = G.rightFace (hadj (k + 1)))
    (v : RhombusVertex B W F) (z : ℂ)
    (hθ : ∀ k, z ≠ Complex.exp (Complex.I * G.theta (hadj k)))
    (hφ : ∀ k, z ≠ Complex.exp (Complex.I * G.phi (hadj k))) :
    ∑ k : Fin d, G.kasteleynWB w (b k) * dg.g v (.black (b k)) z = 0 := by
  have hterm : ∀ k : Fin d, G.kasteleynWB w (b k) * dg.g v (.black (b k)) z =
      Complex.I * (dg.g v (.face (G.rightFace (hadj k))) z -
        dg.g v (.face (G.rightFace (hadj (k + 1)))) z) := fun k => by
    rw [kasteleynWB_mul_discreteExp_target dg (hadj k) v z (hθ k) (hφ k), hmatch k]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin d))
    (fun k => dg.g v (.face (G.rightFace (hadj k))) z)
  simp only [Equiv.coe_addRight] at hshift; rw [hshift, sub_self, mul_zero]

end DiscreteHolomorphicity

/-! ### Inverse Kasteleyn ray integral and angular regularity -/

/-- Inverse Kasteleyn ray integral along the straight ray `t ↦ -t * exp (I * φ)` for `t > 0`,
normalized by `1 / (2 * π)`. -/
noncomputable def invKasteleynRayIntegral (g : ℂ → ℂ) (φ : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in Set.Ioi (0 : ℝ),
      (-Complex.exp (Complex.I * φ)) * g (-(t : ℂ) * Complex.exp (Complex.I * φ))

/-- Definitional unfolding of `invKasteleynRayIntegral`. -/
theorem invKasteleynRayIntegral_def (g : ℂ → ℂ) (φ : ℝ) :
    invKasteleynRayIntegral g φ =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          (-Complex.exp (Complex.I * φ)) * g (-(t : ℂ) * Complex.exp (Complex.I * φ)) := by rfl

/-- The ray integral of the zero function is zero. -/
@[simp] theorem invKasteleynRayIntegral_zero (φ : ℝ) :
    invKasteleynRayIntegral (fun _ => 0) φ = 0 := by simp [invKasteleynRayIntegral_def]

/-- Scaling the integrand by a constant scales `invKasteleynRayIntegral`. -/
theorem invKasteleynRayIntegral_const_mul (c : ℂ) (g : ℂ → ℂ) (φ : ℝ) :
    invKasteleynRayIntegral (fun z => c * g z) φ = c * invKasteleynRayIntegral g φ := by
  simp only [invKasteleynRayIntegral_def]
  have hfun : (fun t : ℝ => (-Complex.exp (Complex.I * φ)) *
      (c * g (-(t : ℂ) * Complex.exp (Complex.I * φ)))) =
      fun t : ℝ => c * ((-Complex.exp (Complex.I * φ)) *
        g (-(t : ℂ) * Complex.exp (Complex.I * φ))) := funext fun _ => by ring
  rw [hfun, integral_const_mul]; ring

/-- Uniform angular separation predicate for rhombus angles relative to a ray direction `φ₀`:
angles in `β` lie in `(-π/2 + ε, π/2 - ε)` around `φ₀`, and angles in `α` lie in
`(π/2 + ε, 3π/2 - ε)` around `φ₀`. -/
def IsoradialAngleRegularity (ε φ₀ : ℝ) (α β : List ℝ) : Prop :=
  0 < ε ∧
    (∀ b ∈ β, -Real.pi / 2 + ε < b - φ₀ ∧ b - φ₀ < Real.pi / 2 - ε) ∧
    (∀ a ∈ α, Real.pi / 2 + ε < a - φ₀ ∧ a - φ₀ < 3 * Real.pi / 2 - ε)

/-- Definitional unfolding of `IsoradialAngleRegularity`. -/
theorem isoradialAngleRegularity_def (ε φ₀ : ℝ) (α β : List ℝ) :
    IsoradialAngleRegularity ε φ₀ α β =
      (0 < ε ∧
        (∀ b ∈ β, -Real.pi / 2 + ε < b - φ₀ ∧ b - φ₀ < Real.pi / 2 - ε) ∧
        (∀ a ∈ α, Real.pi / 2 + ε < a - φ₀ ∧ a - φ₀ < 3 * Real.pi / 2 - ε)) := by rfl

/-- Characterization of `IsoradialAngleRegularity`. -/
@[simp] theorem isoradialAngleRegularity_iff (ε φ₀ : ℝ) (α β : List ℝ) :
    IsoradialAngleRegularity ε φ₀ α β ↔
      0 < ε ∧
        (∀ b ∈ β, -Real.pi / 2 + ε < b - φ₀ ∧ b - φ₀ < Real.pi / 2 - ε) ∧
        (∀ a ∈ α, Real.pi / 2 + ε < a - φ₀ ∧ a - φ₀ < 3 * Real.pi / 2 - ε) := by rfl

/-- Concrete non-vacuity of `IsoradialAngleRegularity` with `φ₀ = 0` and `ε = π / 4`. -/
theorem isoradialAngleRegularity_example :
    IsoradialAngleRegularity (Real.pi / 4) 0 [Real.pi] [0] := by
  simp only [isoradialAngleRegularity_iff, List.mem_singleton, forall_eq]
  exact ⟨by linarith [Real.pi_pos], ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-! ### Concrete realizations: square lattice and honeycomb star -/

private lemma exp_I_pi4 : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
    (Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) + Complex.I * (1 / 2 : ℂ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring

private lemma exp_I_3pi4 : Complex.exp (Complex.I * (3 * Real.pi / 4 : ℝ)) =
    (Real.sqrt 2 : ℂ) * (-(1 / 2 : ℂ) + Complex.I * (1 / 2 : ℂ)) := by
  rw [show Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
    Complex.I * (Real.pi / 4 : ℝ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, exp_I_pi4, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring_nf; simp [Complex.I_sq]; ring

private lemma exp_I_5pi4 : Complex.exp (Complex.I * (5 * Real.pi / 4 : ℝ)) =
    (Real.sqrt 2 : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ)) := by
  rw [show Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ) =
    Complex.I * (Real.pi / 4 : ℝ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, exp_I_pi4, Complex.exp_pi_mul_I]; ring

private lemma exp_I_npi4 : Complex.exp (Complex.I * (-(Real.pi / 4) : ℝ)) =
    (Real.sqrt 2 : ℂ) * ((1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring

private lemma exp_I_n3pi4 : Complex.exp (Complex.I * (-(3 * Real.pi / 4) : ℝ)) =
    (Real.sqrt 2 : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (1 / 2 : ℂ)) := by
  rw [show Complex.I * ((-(3 * Real.pi / 4) : ℝ) : ℂ) =
    Complex.I * (5 * Real.pi / 4 : ℝ) - 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_sub, exp_I_5pi4, Complex.exp_two_pi_mul_I, div_one]

/-- The bipartite square lattice `(√2 ℤ)²` realized as a unit-rhombus `BipartiteIsoradialGraph`,
with black vertices at even parity `(m, n)`, white vertices at odd parity `(m, n)`, and dual faces
at `(m + 1/2, n + 1/2)`. -/
noncomputable def squareIsoradialGraph :
    BipartiteIsoradialGraph
      {p : ℤ × ℤ // Even (p.1 + p.2)} {p : ℤ × ℤ // Odd (p.1 + p.2)} (ℤ × ℤ) where
  adj b w := (w.1.1 = b.1.1 + 1 ∧ w.1.2 = b.1.2) ∨ (w.1.1 = b.1.1 - 1 ∧ w.1.2 = b.1.2) ∨
    (w.1.1 = b.1.1 ∧ w.1.2 = b.1.2 + 1) ∨ (w.1.1 = b.1.1 ∧ w.1.2 = b.1.2 - 1)
  posB b := (Real.sqrt 2 : ℂ) * ((b.1.1 : ℂ) + Complex.I * (b.1.2 : ℂ))
  posW w := (Real.sqrt 2 : ℂ) * ((w.1.1 : ℂ) + Complex.I * (w.1.2 : ℂ))
  posF f := (Real.sqrt 2 : ℂ) * (((f.1 : ℂ) + 1 / 2) + Complex.I * ((f.2 : ℂ) + 1 / 2))
  leftFace {b w} _ :=
    if w.1.1 = b.1.1 + 1 then (b.1.1, b.1.2 - 1) else if w.1.1 = b.1.1 - 1 then (b.1.1 - 1, b.1.2)
    else if w.1.2 = b.1.2 + 1 then (b.1.1, b.1.2) else (b.1.1 - 1, b.1.2 - 1)
  rightFace {b w} _ :=
    if w.1.1 = b.1.1 + 1 then (b.1.1, b.1.2) else if w.1.1 = b.1.1 - 1 then (b.1.1 - 1, b.1.2 - 1)
    else if w.1.2 = b.1.2 + 1 then (b.1.1 - 1, b.1.2) else (b.1.1, b.1.2 - 1)
  theta {b w} _ :=
    if w.1.1 = b.1.1 + 1 then 5 * Real.pi / 4 else if w.1.1 = b.1.1 - 1 then Real.pi / 4
    else if w.1.2 = b.1.2 + 1 then -(Real.pi / 4) else 3 * Real.pi / 4
  phi {b w} _ :=
    if w.1.1 = b.1.1 + 1 then 3 * Real.pi / 4 else if w.1.1 = b.1.1 - 1 then -(Real.pi / 4)
    else if w.1.2 = b.1.2 + 1 then -(3 * Real.pi / 4) else Real.pi / 4
  angle_bounds {b w} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      split_ifs <;> first | omega | (constructor <;> linarith [Real.pi_pos])
  pos_leftFace {b w} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> try omega
    all_goals rw [h1, h2]; first
      | (rw [exp_I_5pi4]; push_cast; ring) | (rw [exp_I_pi4]; push_cast; ring)
      | (rw [exp_I_npi4]; push_cast; ring) | (rw [exp_I_3pi4]; push_cast; ring)
  pos_black_sub_leftFace {b w} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> try omega
    all_goals first
      | (rw [exp_I_3pi4]; push_cast; ring) | (rw [exp_I_npi4]; push_cast; ring)
      | (rw [exp_I_n3pi4]; ring) | (rw [exp_I_pi4]; push_cast; ring)
  pos_rightFace {b w} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> try omega
    all_goals rw [h1, h2]; first
      | (rw [exp_I_3pi4]; push_cast; ring) | (rw [exp_I_npi4]; push_cast; ring)
      | (rw [exp_I_n3pi4]; push_cast; ring) | (rw [exp_I_pi4]; push_cast; ring)
  pos_black_sub_rightFace {b w} h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> try omega
    all_goals first
      | (rw [exp_I_5pi4]; ring) | (rw [exp_I_pi4]; push_cast; ring)
      | (rw [exp_I_npi4]; push_cast; ring) | (rw [exp_I_3pi4]; push_cast; ring)

/-- Adjacency characterization on `squareIsoradialGraph`. -/
@[simp] theorem squareIsoradialGraph_adj_iff
    (b : {p : ℤ × ℤ // Even (p.1 + p.2)}) (w : {p : ℤ × ℤ // Odd (p.1 + p.2)}) :
    squareIsoradialGraph.adj b w ↔
      (w.1.1 = b.1.1 + 1 ∧ w.1.2 = b.1.2) ∨ (w.1.1 = b.1.1 - 1 ∧ w.1.2 = b.1.2) ∨
      (w.1.1 = b.1.1 ∧ w.1.2 = b.1.2 + 1) ∨ (w.1.1 = b.1.1 ∧ w.1.2 = b.1.2 - 1) := by rfl

/-- Black vertex embedding of `squareIsoradialGraph`. -/
@[simp] theorem squareIsoradialGraph_posB (b : {p : ℤ × ℤ // Even (p.1 + p.2)}) :
    squareIsoradialGraph.posB b =
      (Real.sqrt 2 : ℂ) * ((b.1.1 : ℂ) + Complex.I * (b.1.2 : ℂ)) := by rfl

/-- White vertex embedding of `squareIsoradialGraph`. -/
@[simp] theorem squareIsoradialGraph_posW (w : {p : ℤ × ℤ // Odd (p.1 + p.2)}) :
    squareIsoradialGraph.posW w =
      (Real.sqrt 2 : ℂ) * ((w.1.1 : ℂ) + Complex.I * (w.1.2 : ℂ)) := by rfl

/-- Dual face embedding of `squareIsoradialGraph`. -/
@[simp] theorem squareIsoradialGraph_posF (f : ℤ × ℤ) :
    squareIsoradialGraph.posF f =
      (Real.sqrt 2 : ℂ) * (((f.1 : ℂ) + 1 / 2) + Complex.I * ((f.2 : ℂ) + 1 / 2)) := by rfl

/-- Left dual face of an edge in `squareIsoradialGraph`. -/
theorem squareIsoradialGraph_leftFace {b : {p : ℤ × ℤ // Even (p.1 + p.2)}}
    {w : {p : ℤ × ℤ // Odd (p.1 + p.2)}} (h : squareIsoradialGraph.adj b w) :
    squareIsoradialGraph.leftFace h =
      if w.1.1 = b.1.1 + 1 then (b.1.1, b.1.2 - 1)
      else if w.1.1 = b.1.1 - 1 then (b.1.1 - 1, b.1.2)
      else if w.1.2 = b.1.2 + 1 then (b.1.1, b.1.2) else (b.1.1 - 1, b.1.2 - 1) := by rfl

/-- Right dual face of an edge in `squareIsoradialGraph`. -/
theorem squareIsoradialGraph_rightFace {b : {p : ℤ × ℤ // Even (p.1 + p.2)}}
    {w : {p : ℤ × ℤ // Odd (p.1 + p.2)}} (h : squareIsoradialGraph.adj b w) :
    squareIsoradialGraph.rightFace h =
      if w.1.1 = b.1.1 + 1 then (b.1.1, b.1.2)
      else if w.1.1 = b.1.1 - 1 then (b.1.1 - 1, b.1.2 - 1)
      else if w.1.2 = b.1.2 + 1 then (b.1.1 - 1, b.1.2) else (b.1.1, b.1.2 - 1) := by rfl

/-- Left rhombus angle of an edge in `squareIsoradialGraph`. -/
theorem squareIsoradialGraph_theta {b : {p : ℤ × ℤ // Even (p.1 + p.2)}}
    {w : {p : ℤ × ℤ // Odd (p.1 + p.2)}} (h : squareIsoradialGraph.adj b w) :
    squareIsoradialGraph.theta h =
      if w.1.1 = b.1.1 + 1 then 5 * Real.pi / 4
      else if w.1.1 = b.1.1 - 1 then Real.pi / 4
      else if w.1.2 = b.1.2 + 1 then -(Real.pi / 4) else 3 * Real.pi / 4 := by rfl

/-- Right rhombus angle of an edge in `squareIsoradialGraph`. -/
theorem squareIsoradialGraph_phi {b : {p : ℤ × ℤ // Even (p.1 + p.2)}}
    {w : {p : ℤ × ℤ // Odd (p.1 + p.2)}} (h : squareIsoradialGraph.adj b w) :
    squareIsoradialGraph.phi h =
      if w.1.1 = b.1.1 + 1 then 3 * Real.pi / 4
      else if w.1.1 = b.1.1 - 1 then -(Real.pi / 4)
      else if w.1.2 = b.1.2 + 1 then -(3 * Real.pi / 4) else Real.pi / 4 := by rfl

/-- Exact square-lattice Kasteleyn weights on the four neighbors `(m+1, n)`, `(m-1, n)`,
`(m, n+1)`, `(m, n-1)` of any black vertex `b = (m, n)`. -/
theorem squareIsoradialGraph_kasteleynBW_stencil
    (b : {p : ℤ × ℤ // Even (p.1 + p.2)})
    (hE : Odd ((b.1.1 + 1) + b.1.2)) (hW : Odd ((b.1.1 - 1) + b.1.2))
    (hN : Odd (b.1.1 + (b.1.2 + 1))) (hS : Odd (b.1.1 + (b.1.2 - 1))) :
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1 + 1, b.1.2), hE⟩ = (Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1 - 1, b.1.2), hW⟩ = -(Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1, b.1.2 + 1), hN⟩ = Complex.I * (Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1, b.1.2 - 1), hS⟩ =
      -Complex.I * (Real.sqrt 2 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squareIsoradialGraph.kasteleynBW_of_adj (Or.inl ⟨rfl, rfl⟩)]
    simp only [squareIsoradialGraph, ↓reduceIte, exp_I_5pi4, exp_I_3pi4]
    ring_nf; simp [Complex.I_sq]
  · rw [squareIsoradialGraph.kasteleynBW_of_adj (Or.inr (Or.inl ⟨rfl, rfl⟩))]
    simp only [squareIsoradialGraph, show b.1.1 - 1 ≠ b.1.1 + 1 by omega, ↓reduceIte,
      exp_I_pi4, exp_I_npi4]; ring_nf; simp [Complex.I_sq]
  · rw [squareIsoradialGraph.kasteleynBW_of_adj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    simp only [squareIsoradialGraph, show b.1.1 ≠ b.1.1 + 1 by omega,
      show b.1.1 ≠ b.1.1 - 1 by omega, ↓reduceIte, exp_I_npi4, exp_I_n3pi4]; ring
  · rw [squareIsoradialGraph.kasteleynBW_of_adj (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    simp only [squareIsoradialGraph, show b.1.1 ≠ b.1.1 + 1 by omega,
      show b.1.1 ≠ b.1.1 - 1 by omega, show b.1.2 - 1 ≠ b.1.2 + 1 by omega, ↓reduceIte,
      exp_I_3pi4, exp_I_pi4]; ring

/-- Explicit four-point discrete Cauchy-Riemann stencil for `squareIsoradialGraph` applied to any
function `f` on white vertices. -/
theorem squareIsoradialGraph_kasteleynBW_stencil_sum
    (b : {p : ℤ × ℤ // Even (p.1 + p.2)}) (f : {p : ℤ × ℤ // Odd (p.1 + p.2)} → ℂ)
    (hE : Odd ((b.1.1 + 1) + b.1.2)) (hW : Odd ((b.1.1 - 1) + b.1.2))
    (hN : Odd (b.1.1 + (b.1.2 + 1))) (hS : Odd (b.1.1 + (b.1.2 - 1))) :
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1 + 1, b.1.2), hE⟩ * f ⟨(b.1.1 + 1, b.1.2), hE⟩ +
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1 - 1, b.1.2), hW⟩ * f ⟨(b.1.1 - 1, b.1.2), hW⟩ +
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1, b.1.2 + 1), hN⟩ * f ⟨(b.1.1, b.1.2 + 1), hN⟩ +
    squareIsoradialGraph.kasteleynBW b ⟨(b.1.1, b.1.2 - 1), hS⟩ * f ⟨(b.1.1, b.1.2 - 1), hS⟩ =
      (Real.sqrt 2 : ℂ) * f ⟨(b.1.1 + 1, b.1.2), hE⟩ -
      (Real.sqrt 2 : ℂ) * f ⟨(b.1.1 - 1, b.1.2), hW⟩ +
      Complex.I * (Real.sqrt 2 : ℂ) * f ⟨(b.1.1, b.1.2 + 1), hN⟩ -
      Complex.I * (Real.sqrt 2 : ℂ) * f ⟨(b.1.1, b.1.2 - 1), hS⟩ := by
  have ⟨h1, h2, h3, h4⟩ := squareIsoradialGraph_kasteleynBW_stencil b hE hW hN hS
  rw [h1, h2, h3, h4]; ring

/-- Exact square-lattice Kasteleyn weights on the four neighbors `(m+1, n)`, `(m-1, n)`,
`(m, n+1)`, `(m, n-1)` of any white vertex `w = (m, n)`. -/
theorem squareIsoradialGraph_kasteleynWB_stencil
    (w : {p : ℤ × ℤ // Odd (p.1 + p.2)})
    (hE : Even ((w.1.1 + 1) + w.1.2)) (hW : Even ((w.1.1 - 1) + w.1.2))
    (hN : Even (w.1.1 + (w.1.2 + 1))) (hS : Even (w.1.1 + (w.1.2 - 1))) :
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1 + 1, w.1.2), hE⟩ = (Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1 - 1, w.1.2), hW⟩ = -(Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1, w.1.2 + 1), hN⟩ = Complex.I * (Real.sqrt 2 : ℂ) ∧
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1, w.1.2 - 1), hS⟩ =
      -Complex.I * (Real.sqrt 2 : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : Odd ((w.1.1 + 1 - 1) + w.1.2) := by simpa using w.2
    have h1 := (squareIsoradialGraph_kasteleynBW_stencil ⟨(w.1.1 + 1, w.1.2), hE⟩
      (by obtain ⟨k, hk⟩ := hE; exact ⟨k, by dsimp only; omega⟩) hb
      (by obtain ⟨k, hk⟩ := hE; exact ⟨k, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hE; exact ⟨k - 1, by dsimp only; omega⟩)).2.1
    have hw : (⟨(w.1.1 + 1 - 1, w.1.2), hb⟩ : {p : ℤ × ℤ // Odd (p.1 + p.2)}) = w :=
      Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
    rw [hw] at h1
    rw [BipartiteIsoradialGraph.kasteleynWB_apply, h1, neg_neg]
  · have hb : Odd ((w.1.1 - 1 + 1) + w.1.2) := by simpa using w.2
    have h1 := (squareIsoradialGraph_kasteleynBW_stencil ⟨(w.1.1 - 1, w.1.2), hW⟩
      hb (by obtain ⟨k, hk⟩ := hW; exact ⟨k - 1, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hW; exact ⟨k, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hW; exact ⟨k - 1, by dsimp only; omega⟩)).1
    have hw : (⟨(w.1.1 - 1 + 1, w.1.2), hb⟩ : {p : ℤ × ℤ // Odd (p.1 + p.2)}) = w :=
      Subtype.ext (Prod.ext (by dsimp only; omega) rfl)
    rw [hw] at h1
    rw [BipartiteIsoradialGraph.kasteleynWB_apply, h1]
  · have hb : Odd (w.1.1 + (w.1.2 + 1 - 1)) := by simpa using w.2
    have h1 := (squareIsoradialGraph_kasteleynBW_stencil ⟨(w.1.1, w.1.2 + 1), hN⟩
      (by obtain ⟨k, hk⟩ := hN; exact ⟨k, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hN; exact ⟨k - 1, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hN; exact ⟨k, by dsimp only; omega⟩) hb).2.2.2
    have hw : (⟨(w.1.1, w.1.2 + 1 - 1), hb⟩ : {p : ℤ × ℤ // Odd (p.1 + p.2)}) = w :=
      Subtype.ext (Prod.ext rfl (by dsimp only; omega))
    rw [hw] at h1
    rw [BipartiteIsoradialGraph.kasteleynWB_apply, h1]; ring
  · have hb : Odd (w.1.1 + (w.1.2 - 1 + 1)) := by simpa using w.2
    have h1 := (squareIsoradialGraph_kasteleynBW_stencil ⟨(w.1.1, w.1.2 - 1), hS⟩
      (by obtain ⟨k, hk⟩ := hS; exact ⟨k, by dsimp only; omega⟩)
      (by obtain ⟨k, hk⟩ := hS; exact ⟨k - 1, by dsimp only; omega⟩)
      hb (by obtain ⟨k, hk⟩ := hS; exact ⟨k - 1, by dsimp only; omega⟩)).2.2.1
    have hw : (⟨(w.1.1, w.1.2 - 1 + 1), hb⟩ : {p : ℤ × ℤ // Odd (p.1 + p.2)}) = w :=
      Subtype.ext (Prod.ext rfl (by dsimp only; omega))
    rw [hw] at h1
    rw [BipartiteIsoradialGraph.kasteleynWB_apply, h1]; ring

/-- Explicit four-point discrete Cauchy-Riemann stencil for `squareIsoradialGraph` applied to any
function `f` on black vertices. -/
theorem squareIsoradialGraph_kasteleynWB_stencil_sum
    (w : {p : ℤ × ℤ // Odd (p.1 + p.2)}) (f : {p : ℤ × ℤ // Even (p.1 + p.2)} → ℂ)
    (hE : Even ((w.1.1 + 1) + w.1.2)) (hW : Even ((w.1.1 - 1) + w.1.2))
    (hN : Even (w.1.1 + (w.1.2 + 1))) (hS : Even (w.1.1 + (w.1.2 - 1))) :
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1 + 1, w.1.2), hE⟩ * f ⟨(w.1.1 + 1, w.1.2), hE⟩ +
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1 - 1, w.1.2), hW⟩ * f ⟨(w.1.1 - 1, w.1.2), hW⟩ +
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1, w.1.2 + 1), hN⟩ * f ⟨(w.1.1, w.1.2 + 1), hN⟩ +
    squareIsoradialGraph.kasteleynWB w ⟨(w.1.1, w.1.2 - 1), hS⟩ * f ⟨(w.1.1, w.1.2 - 1), hS⟩ =
      (Real.sqrt 2 : ℂ) * f ⟨(w.1.1 + 1, w.1.2), hE⟩ -
      (Real.sqrt 2 : ℂ) * f ⟨(w.1.1 - 1, w.1.2), hW⟩ +
      Complex.I * (Real.sqrt 2 : ℂ) * f ⟨(w.1.1, w.1.2 + 1), hN⟩ -
      Complex.I * (Real.sqrt 2 : ℂ) * f ⟨(w.1.1, w.1.2 - 1), hS⟩ := by
  have ⟨h1, h2, h3, h4⟩ := squareIsoradialGraph_kasteleynWB_stencil w hE hW hN hS
  rw [h1, h2, h3, h4]; ring

/-- First diagonal coordinate `d₁` on the rhombus graph of `squareIsoradialGraph`. -/
def squareDiagCoord₁ :
    RhombusVertex {p : ℤ × ℤ // Even (p.1 + p.2)} {p : ℤ × ℤ // Odd (p.1 + p.2)} (ℤ × ℤ) → ℤ
  | .black b => b.1.1 + b.1.2
  | .white w => w.1.1 + w.1.2
  | .face f => f.1 + f.2 + 1

/-- Definitional unfolding of `squareDiagCoord₁`. -/
theorem squareDiagCoord₁_def :
    squareDiagCoord₁ = fun v => match v with
      | .black b => b.1.1 + b.1.2
      | .white w => w.1.1 + w.1.2
      | .face f => f.1 + f.2 + 1 := by rfl

/-- Evaluation of `squareDiagCoord₁` at a black vertex. -/
@[simp] theorem squareDiagCoord₁_black (b : {p : ℤ × ℤ // Even (p.1 + p.2)}) :
    squareDiagCoord₁ (.black b) = b.1.1 + b.1.2 := by rfl

/-- Evaluation of `squareDiagCoord₁` at a white vertex. -/
@[simp] theorem squareDiagCoord₁_white (w : {p : ℤ × ℤ // Odd (p.1 + p.2)}) :
    squareDiagCoord₁ (.white w) = w.1.1 + w.1.2 := by rfl

/-- Evaluation of `squareDiagCoord₁` at a dual face. -/
@[simp] theorem squareDiagCoord₁_face (f : ℤ × ℤ) :
    squareDiagCoord₁ (.face f) = f.1 + f.2 + 1 := by rfl

/-- Second diagonal coordinate `d₂` on the rhombus graph of `squareIsoradialGraph`. -/
def squareDiagCoord₂ :
    RhombusVertex {p : ℤ × ℤ // Even (p.1 + p.2)} {p : ℤ × ℤ // Odd (p.1 + p.2)} (ℤ × ℤ) → ℤ
  | .black b => b.1.2 - b.1.1
  | .white w => w.1.2 - w.1.1
  | .face f => f.2 - f.1

/-- Definitional unfolding of `squareDiagCoord₂`. -/
theorem squareDiagCoord₂_def :
    squareDiagCoord₂ = fun v => match v with
      | .black b => b.1.2 - b.1.1
      | .white w => w.1.2 - w.1.1
      | .face f => f.2 - f.1 := by rfl

/-- Evaluation of `squareDiagCoord₂` at a black vertex. -/
@[simp] theorem squareDiagCoord₂_black (b : {p : ℤ × ℤ // Even (p.1 + p.2)}) :
    squareDiagCoord₂ (.black b) = b.1.2 - b.1.1 := by rfl

/-- Evaluation of `squareDiagCoord₂` at a white vertex. -/
@[simp] theorem squareDiagCoord₂_white (w : {p : ℤ × ℤ // Odd (p.1 + p.2)}) :
    squareDiagCoord₂ (.white w) = w.1.2 - w.1.1 := by rfl

/-- Evaluation of `squareDiagCoord₂` at a dual face. -/
@[simp] theorem squareDiagCoord₂_face (f : ℤ × ℤ) :
    squareDiagCoord₂ (.face f) = f.2 - f.1 := by rfl

private abbrev SqV :=
  RhombusVertex {p : ℤ × ℤ // Even (p.1 + p.2)} {p : ℤ × ℤ // Odd (p.1 + p.2)} (ℤ × ℤ)

private noncomputable def sqA : ℂ := Complex.exp (Complex.I * (Real.pi / 4 : ℝ))

private noncomputable def sqB : ℂ := Complex.exp (Complex.I * (3 * Real.pi / 4 : ℝ))

private noncomputable def sqExp (u v : SqV) (z : ℂ) : ℂ :=
  (z + sqA) ^ ((squareDiagCoord₁ v + 1) / 2 - (squareDiagCoord₁ u + 1) / 2) *
  (z - sqA) ^ (squareDiagCoord₁ u / 2 - squareDiagCoord₁ v / 2) *
  (z + sqB) ^ ((squareDiagCoord₂ v + 1) / 2 - (squareDiagCoord₂ u + 1) / 2) *
  (z - sqB) ^ (squareDiagCoord₂ u / 2 - squareDiagCoord₂ v / 2)

private lemma sqExp_target_step {u x y : SqV} {z : ℂ}
    (hstep : squareIsoradialGraph.RhombusStep x y)
    (hne : z ≠ squareIsoradialGraph.pos y - squareIsoradialGraph.pos x) :
    sqExp u y z =
      sqExp u x z * (z - (squareIsoradialGraph.pos y - squareIsoradialGraph.pos x))⁻¹ := by
  have hc : (Odd (squareDiagCoord₁ x) ∧ squareDiagCoord₁ y = squareDiagCoord₁ x + 1 ∧
      squareDiagCoord₂ y = squareDiagCoord₂ x ∧
      squareIsoradialGraph.pos y - squareIsoradialGraph.pos x = sqA) ∨
    (Odd (squareDiagCoord₁ x) ∧ squareDiagCoord₁ y = squareDiagCoord₁ x - 1 ∧
      squareDiagCoord₂ y = squareDiagCoord₂ x ∧
      squareIsoradialGraph.pos y - squareIsoradialGraph.pos x = -sqA) ∨
    (Odd (squareDiagCoord₂ x) ∧ squareDiagCoord₁ y = squareDiagCoord₁ x ∧
      squareDiagCoord₂ y = squareDiagCoord₂ x + 1 ∧
      squareIsoradialGraph.pos y - squareIsoradialGraph.pos x = sqB) ∨
    (Odd (squareDiagCoord₂ x) ∧ squareDiagCoord₁ y = squareDiagCoord₁ x ∧
      squareDiagCoord₂ y = squareDiagCoord₂ x - 1 ∧
      squareIsoradialGraph.pos y - squareIsoradialGraph.pos x = -sqB) := by
    cases x <;> cases y <;> simp only [BipartiteIsoradialGraph.rhombusStep_def] at hstep
    · rename_i w f
      have hd : (f.1 = w.1.1 ∨ f.1 = w.1.1 - 1) ∧ (f.2 = w.1.2 ∨ f.2 = w.1.2 - 1) := by
        rcases hstep with ⟨b, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl | rfl⟩ <;>
          simp only [squareIsoradialGraph] <;> split_ifs <;> omega
      obtain ⟨k, hk⟩ := w.2; rcases hd with ⟨hf1 | hf1, hf2 | hf2⟩
      · exact Or.inl ⟨⟨k, hk⟩, by simp; omega, by simp; omega, by
          rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩
      · exact Or.inr (Or.inr (Or.inr ⟨⟨k - w.1.1, by simp; omega⟩, by simp; omega,
          by simp; omega, by
            rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨⟨k - w.1.1, by simp; omega⟩, by simp; omega,
          by simp; omega, by
            rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩))
      · exact Or.inr (Or.inl ⟨⟨k, hk⟩, by simp; omega, by simp; omega, by
          rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩)
    · rename_i f b
      have hd : (f.1 = b.1.1 ∨ f.1 = b.1.1 - 1) ∧ (f.2 = b.1.2 ∨ f.2 = b.1.2 - 1) := by
        rcases hstep with ⟨w, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, rfl | rfl⟩ <;>
          simp only [squareIsoradialGraph] <;> split_ifs <;> omega
      obtain ⟨k, hk⟩ := b.2; rcases hd with ⟨hf1 | hf1, hf2 | hf2⟩
      · exact Or.inr (Or.inl ⟨⟨k, by simp; omega⟩, by simp; omega,
          by simp; omega, by
            rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨k - b.1.1 - 1, by simp; omega⟩, by simp; omega,
          by simp; omega, by
            rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨k - b.1.1, by simp; omega⟩, by simp; omega,
          by simp; omega, by
            rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩))
      · exact Or.inl ⟨⟨k - 1, by simp; omega⟩, by simp; omega, by simp; omega,
          by rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph, hf1, hf2]; ring⟩
  rcases hc with ⟨⟨k, hk⟩, h1, h2, hp⟩ | ⟨⟨k, hk⟩, h1, h2, hp⟩ |
    ⟨⟨k, hk⟩, h1, h2, hp⟩ | ⟨⟨k, hk⟩, h1, h2, hp⟩ <;> rw [hp] at hne ⊢ <;> simp only [sqExp, h1, h2]
  · rw [show (squareDiagCoord₁ x + 1 + 1) / 2 = (squareDiagCoord₁ x + 1) / 2 by omega,
      show squareDiagCoord₁ u / 2 - (squareDiagCoord₁ x + 1) / 2 =
        (squareDiagCoord₁ u / 2 - squareDiagCoord₁ x / 2) - 1 by omega,
      zpow_sub_one₀ (sub_ne_zero.mpr hne)]; ring
  · rw [show (squareDiagCoord₁ x - 1) / 2 = squareDiagCoord₁ x / 2 by omega, sub_neg_eq_add,
      show (squareDiagCoord₁ x - 1 + 1) / 2 - (squareDiagCoord₁ u + 1) / 2 =
        ((squareDiagCoord₁ x + 1) / 2 - (squareDiagCoord₁ u + 1) / 2) - 1 by omega,
      zpow_sub_one₀ (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hne)]; ring
  · rw [show (squareDiagCoord₂ x + 1 + 1) / 2 = (squareDiagCoord₂ x + 1) / 2 by omega,
      show squareDiagCoord₂ u / 2 - (squareDiagCoord₂ x + 1) / 2 =
        (squareDiagCoord₂ u / 2 - squareDiagCoord₂ x / 2) - 1 by omega,
      zpow_sub_one₀ (sub_ne_zero.mpr hne)]; ring
  · rw [show (squareDiagCoord₂ x - 1) / 2 = squareDiagCoord₂ x / 2 by omega, sub_neg_eq_add,
      show (squareDiagCoord₂ x - 1 + 1) / 2 - (squareDiagCoord₂ u + 1) / 2 =
        ((squareDiagCoord₂ x + 1) / 2 - (squareDiagCoord₂ u + 1) / 2) - 1 by omega,
      zpow_sub_one₀ (by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hne)]; ring

private lemma sqExp_source_step {x y v : SqV} {z : ℂ}
    (hstep : squareIsoradialGraph.RhombusStep x y)
    (hne : z ≠ squareIsoradialGraph.pos y - squareIsoradialGraph.pos x) :
    sqExp x v z =
      (z - (squareIsoradialGraph.pos y - squareIsoradialGraph.pos x))⁻¹ * sqExp y v z := by
  have hswap : ∀ a b, sqExp a b z = (sqExp b a z)⁻¹ := fun a b => by
    simp only [sqExp, mul_inv, ← zpow_neg, neg_sub]
  rw [hswap x v, hswap y v, sqExp_target_step hstep hne, mul_inv, inv_inv,
    mul_left_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hne), mul_one]

/-- Explicit path-independent discrete exponential family on `squareIsoradialGraph`, witnessing
non-vacuity of `DiscreteExponential` on an infinite planar isoradial graph. -/
noncomputable def squareDiscreteExponential : DiscreteExponential squareIsoradialGraph where
  g := sqExp
  g_self v z := by simp [sqExp]
  g_mul u v w z hne := by
    have h2 : z - sqA ≠ 0 := by
      have hd := sub_ne_zero.mpr (hne (.white ⟨(1, 0), by decide⟩) (.face (1, 0))
        ⟨⟨(2, 0), by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl⟩)
      rwa [show squareIsoradialGraph.pos (.face (1, 0)) -
        squareIsoradialGraph.pos (.white ⟨(1, 0), by decide⟩) = sqA by
        rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph]; ring] at hd
    have h1 : z + sqA ≠ 0 := by
      have hd := sub_ne_zero.mpr (hne (.white ⟨(1, 0), by decide⟩) (.face (0, -1))
        ⟨⟨(0, 0), by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩)
      rwa [show squareIsoradialGraph.pos (.face (0, -1)) -
        squareIsoradialGraph.pos (.white ⟨(1, 0), by decide⟩) = -sqA by
        rw [sqA, exp_I_pi4]; simp [squareIsoradialGraph]; ring, sub_neg_eq_add] at hd
    have h4 : z - sqB ≠ 0 := by
      have hd := sub_ne_zero.mpr (hne (.white ⟨(1, 0), by decide⟩) (.face (0, 0))
        ⟨⟨(0, 0), by decide⟩, Or.inl ⟨rfl, rfl⟩, Or.inr rfl⟩)
      rwa [show squareIsoradialGraph.pos (.face (0, 0)) -
        squareIsoradialGraph.pos (.white ⟨(1, 0), by decide⟩) = sqB by
        rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph]; ring] at hd
    have h3 : z + sqB ≠ 0 := by
      have hd := sub_ne_zero.mpr (hne (.white ⟨(1, 0), by decide⟩) (.face (1, -1))
        ⟨⟨(2, 0), by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr rfl⟩)
      rwa [show squareIsoradialGraph.pos (.face (1, -1)) -
        squareIsoradialGraph.pos (.white ⟨(1, 0), by decide⟩) = -sqB by
        rw [sqB, exp_I_3pi4]; simp [squareIsoradialGraph]; ring, sub_neg_eq_add] at hd
    simp only [sqExp]
    have e1 : ∀ a b c : ℤ, (b - a) + (c - b) = c - a := fun _ _ _ => by ring
    have hreg : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℂ,
        a₁ * b₁ * c₁ * d₁ * (a₂ * b₂ * c₂ * d₂) =
          (a₁ * a₂) * (b₁ * b₂) * (c₁ * c₂) * (d₁ * d₂) := fun _ _ _ _ _ _ _ _ => by ring
    rw [hreg, ← zpow_add₀ h1, ← zpow_add₀ h2, ← zpow_add₀ h3, ← zpow_add₀ h4,
      e1, sub_add_sub_cancel, e1, sub_add_sub_cancel]
  g_target_white_face _ _ _ _ hstep hne := sqExp_target_step hstep hne
  g_target_face_black _ _ _ _ hstep hne := sqExp_target_step hstep hne
  g_source_white_face _ _ _ _ hstep hne := sqExp_source_step hstep hne
  g_source_face_black _ _ _ _ hstep hne := sqExp_source_step hstep hne

/-- Explicit closed-form evaluation of `squareDiscreteExponential.g` in terms of the diagonal
coordinates `squareDiagCoord₁` and `squareDiagCoord₂`. -/
@[simp] theorem squareDiscreteExponential_g
    (u v : RhombusVertex {p : ℤ × ℤ // Even (p.1 + p.2)} {p : ℤ × ℤ // Odd (p.1 + p.2)} (ℤ × ℤ))
    (z : ℂ) :
    squareDiscreteExponential.g u v z =
      (z + Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) ^
          ((squareDiagCoord₁ v + 1) / 2 - (squareDiagCoord₁ u + 1) / 2) *
      (z - Complex.exp (Complex.I * (Real.pi / 4 : ℝ))) ^
          (squareDiagCoord₁ u / 2 - squareDiagCoord₁ v / 2) *
      (z + Complex.exp (Complex.I * (3 * Real.pi / 4 : ℝ))) ^
          ((squareDiagCoord₂ v + 1) / 2 - (squareDiagCoord₂ u + 1) / 2) *
      (z - Complex.exp (Complex.I * (3 * Real.pi / 4 : ℝ))) ^
          (squareDiagCoord₂ u / 2 - squareDiagCoord₂ v / 2) := by rfl

/-- Degree-3 honeycomb star identity: for the three symmetric rhombi
`(φ_k, ϑ_k) = (2π k / 3, 2π (k + 1) / 3)` around a black vertex, the polynomial Kasteleyn sum
equals the nonzero constant `3 √3` for every `z ∈ ℂ`. -/
theorem honeycombStar_poly_sum_eq (z : ℂ) :
    ∑ k : Fin 3,
      Complex.I *
        (Complex.exp (Complex.I * (2 * Real.pi * ((k : ℕ) + 1 : ℝ) / 3 : ℝ)) -
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℕ) / 3 : ℝ))) *
        (z - Complex.exp (Complex.I * (2 * Real.pi * (k : ℕ) / 3 : ℝ))) *
        (z - Complex.exp (Complex.I * (2 * Real.pi * ((k : ℕ) + 1 : ℝ) / 3 : ℝ))) =
      3 * (Real.sqrt 3 : ℂ) := by
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul,
      show ((3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
  have hω4 : ω ^ 4 = ω := by rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, hω3, one_mul]
  have hω : ω = -(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    dsimp only [ω]; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hω2 : ω ^ 2 = -(1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hω]; ring_nf; rw [hsq, Complex.I_sq]; ring
  have hpow : ∀ n : ℕ, Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / 3 : ℝ) : ℂ)) = ω ^ n :=
    fun n => by dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpow1 : ∀ n : ℕ,
      Complex.exp (Complex.I * ((2 * Real.pi * ((n : ℝ) + 1) / 3 : ℝ) : ℂ)) = ω ^ (n + 1) :=
    fun n => by dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow, hpow1]; rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.reduceAdd, pow_zero, pow_one]
  have hred : Complex.I * (ω - 1) * (z - 1) * (z - ω) +
      Complex.I * (ω ^ 2 - ω) * (z - ω) * (z - ω ^ 2) +
      Complex.I * (ω ^ 3 - ω ^ 2) * (z - ω ^ 2) * (z - ω ^ 3) = 3 * Complex.I * (ω ^ 2 - ω) := by
    rw [hω3]
    calc _ = Complex.I * (ω ^ 2 - ω + ω ^ 3 * (ω ^ 2 - ω) + ω ^ 2 - ω ^ 4) := by ring
      _ = 3 * Complex.I * (ω ^ 2 - ω) := by rw [hω3, hω4]; ring
  rw [hred, hω2, hω]; ring_nf; simp [Complex.I_sq]

/-- The degree-3 honeycomb star polynomial sum is strictly nonzero for every `z ∈ ℂ`. -/
theorem honeycombStar_poly_sum_ne_zero (z : ℂ) :
    ∑ k : Fin 3,
      Complex.I *
        (Complex.exp (Complex.I * (2 * Real.pi * ((k : ℕ) + 1 : ℝ) / 3 : ℝ)) -
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℕ) / 3 : ℝ))) *
        (z - Complex.exp (Complex.I * (2 * Real.pi * (k : ℕ) / 3 : ℝ))) *
        (z - Complex.exp (Complex.I * (2 * Real.pi * ((k : ℕ) + 1 : ℝ) / 3 : ℝ))) ≠ 0 := by
  rw [honeycombStar_poly_sum_eq]
  exact mul_ne_zero (by norm_num) (by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')

end

end ProbabilityTheory
