/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.KanCubicalSet

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kan Cubical Sets, Kan Fibrations, Combinatorial Homotopy, and Homotopy Fibers

This module develops the combinatorial homotopy theory of cubical sets without connections on top
of `PaperLib.AlgebraicTopology.Homotopy.KanCubicalSet`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Elementwise homotopy, horns, spheres, Kan sets, and Kan fibrations**: elementwise cube
   homotopy `CubeHomotopic`, compatible horn families `IsHornFamily`, compatible sphere families
   `IsSphereFamily`, `IsKanSet`, `IsKanFibration`, `IsCombinatoriallyContractible`, equivalence of
   `CubeHomotopic` in every degree of a Kan set, and formal Kan transfer to total spaces and
   fibers.
2. **Combinatorial homotopy sets, weak equivalences, zig-zag maps, and homotopy fibers**:
   combinatorial path components `combPiZero`, iterated loop spaces `combLoop` and higher homotopy
   sets `combPi`, combinatorial weak equivalences `IsCubicalWeakEquiv` (including the 2-out-of-3
   property), cubical zig-zag morphisms `ZigZagHom` (`X ← A → Y` with `A ↪ X` a weak equivalence),
   shifted path spaces `shiftedPathCubicalSet`, relative cubical map homotopies
   `CubicalHomotopyRel` / `CubicalMapHomotopicRel` / `CubicalMapHomotopic`, mapping path spaces
   `cubicalMappingPathSpace`, and cubical homotopy fibers `cubicalHomotopyFiber`.
3. **Concrete positive and hypothesis-sharpness witnesses**: combinatorial contractibility of
   `terminalCubicalSet` and `singularCubicalSet PUnit`, together with the non-Kan affine-function
   cubical set `affineSumCubicalSet` (`not_isKanSet_affineSumCubicalSet`).

## Main definitions

* `AlgebraicTopology.KanCubicalSet.CubeHomotopic`,
  `AlgebraicTopology.KanCubicalSet.IsHornFamily`,
  `AlgebraicTopology.KanCubicalSet.IsSphereFamily`,
  `AlgebraicTopology.KanCubicalSet.IsKanSet`,
  `AlgebraicTopology.KanCubicalSet.IsKanFibration`,
  `AlgebraicTopology.KanCubicalSet.IsCombinatoriallyContractible`.
* `AlgebraicTopology.KanCubicalSet.EdgeRel`,
  `AlgebraicTopology.KanCubicalSet.combPiZero`,
  `AlgebraicTopology.KanCubicalSet.toCombPiZero`,
  `AlgebraicTopology.KanCubicalSet.combPiZeroMap`,
  `AlgebraicTopology.KanCubicalSet.combLoop`,
  `AlgebraicTopology.KanCubicalSet.combLoopBase`,
  `AlgebraicTopology.KanCubicalSet.combPi`,
  `AlgebraicTopology.KanCubicalSet.combPiMap`,
  `AlgebraicTopology.KanCubicalSet.IsCubicalWeakEquiv`,
  `AlgebraicTopology.KanCubicalSet.ZigZagHom`.
* `AlgebraicTopology.KanCubicalSet.shiftedPathCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.pathEvalHom`,
  `AlgebraicTopology.KanCubicalSet.constPathHom`,
  `AlgebraicTopology.KanCubicalSet.CubicalHomotopyRel`,
  `AlgebraicTopology.KanCubicalSet.CubicalMapHomotopicRel`,
  `AlgebraicTopology.KanCubicalSet.CubicalMapHomotopic`,
  `AlgebraicTopology.KanCubicalSet.cubicalMappingPathSpace`,
  `AlgebraicTopology.KanCubicalSet.mappingPathTarget`,
  `AlgebraicTopology.KanCubicalSet.cubicalHomotopyFiber`,
  `AlgebraicTopology.KanCubicalSet.affineSumCubicalSet`.

## Main results

* `AlgebraicTopology.KanCubicalSet.cubeHomotopic_refl`,
  `AlgebraicTopology.KanCubicalSet.isKanSet_iff_isKanFibration_toTerminal`,
  `AlgebraicTopology.KanCubicalSet.IsCombinatoriallyContractible.isKanSet`,
  `AlgebraicTopology.KanCubicalSet.IsKanFibration.domain_isKanSet`,
  `AlgebraicTopology.KanCubicalSet.IsKanFibration.fiber_isKanSet`,
  `AlgebraicTopology.KanCubicalSet.IsKanSet.equivalence_cubeHomotopic`.
* `AlgebraicTopology.KanCubicalSet.IsKanSet.toCombPiZero_eq_iff`,
  `AlgebraicTopology.KanCubicalSet.IsCubicalWeakEquiv.id`,
  `AlgebraicTopology.KanCubicalSet.IsCubicalWeakEquiv.comp`,
  `AlgebraicTopology.KanCubicalSet.IsCubicalWeakEquiv.of_comp_left_surj`,
  `AlgebraicTopology.KanCubicalSet.IsCubicalWeakEquiv.of_comp_right`,
  `AlgebraicTopology.KanCubicalSet.ZigZagHom.injective_piZeroMap_iff`,
  `AlgebraicTopology.KanCubicalSet.ZigZagHom.bijective_piZeroMap_iff`,
  `AlgebraicTopology.KanCubicalSet.CubicalMapHomotopic.combPiZeroMap_eq`.
* `AlgebraicTopology.KanCubicalSet.isCombinatoriallyContractible_terminalCubicalSet`,
  `AlgebraicTopology.KanCubicalSet.isCombinatoriallyContractible_singularPUnit`,
  `AlgebraicTopology.KanCubicalSet.not_isKanSet_affineSumCubicalSet`.

## References

* D. M. Kan, *Abstract homotopy*, Proc. Nat. Acad. Sci. U.S.A. **41** (1955), 1092–1096,
  doi:10.1073/pnas.41.12.1092.
* D. M. Kan, *Abstract homotopy. II*, Proc. Nat. Acad. Sci. U.S.A. **42** (1956), 255–258,
  doi:10.1073/pnas.42.5.255.
* M. Grandis and L. Mauri, *Cubical sets and their site*, Theory Appl. Categ. **11** (2003),
  185–211, doi:10.70930/tac/5mr9vkmm.
* J. F. Jardine, *Categorical homotopy theory*, Homology Homotopy Appl. **8** (2006), 71–144.
* D. G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics **43**, Springer-Verlag,
  Berlin, 1967, doi:10.1007/bfb0097438.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, Basel, 2009,
  ISBN 978-3-0346-0188-7, doi:10.1007/978-3-0346-0189-4.
* B. A. Munson and I. Volić, *Cubical Homotopy Theory*, Cambridge University Press, 2015,
  doi:10.1017/cbo9781139343329.
-/

public section

noncomputable section

open CategoryTheory Function Set

namespace AlgebraicTopology

namespace KanCubicalSet

universe u v w

/-! ### 1. Elementwise Homotopy, Horns, Spheres, Kan Sets, and Kan Fibrations -/

/-- Elementwise homotopy of two $n$-cubes `x₀` and `x₁` in $X_\bullet$: in degree $0$ they are
joined by a $1$-cube $h \in X_1$ with $\partial_0^- h = x_0$ and $\partial_0^+ h = x_1$; in degree
$m + 1$ they share all faces and are connected by $h \in X_{m+2}$ with $\partial_0^- h = x_0$,
$\partial_0^+ h = x_1$, and stationary side faces $\partial_{j+1}^\varepsilon h =
\sigma_0 \partial_j^\varepsilon x_0$. -/
def CubeHomotopic {X : KanCubicalSet.{u}} : ∀ {n : ℕ}, X.obj n → X.obj n → Prop
  | 0, x₀, x₁ => ∃ h : X.obj 1, X.face 0 .neg h = x₀ ∧ X.face 0 .pos h = x₁
  | m + 1, x₀, x₁ =>
    (∀ (i : Fin (m + 1)) (ε : CubeSign), X.face i ε x₀ = X.face i ε x₁) ∧
      ∃ h : X.obj (m + 2),
        X.face 0 .neg h = x₀ ∧
        X.face 0 .pos h = x₁ ∧
        ∀ (j : Fin (m + 1)) (ε : CubeSign), X.face j.succ ε h = X.degen 0 (X.face j ε x₀)

@[simp, grind =]
theorem cubeHomotopic_zero_iff {X : KanCubicalSet.{u}} {x₀ x₁ : X.obj 0} :
    CubeHomotopic x₀ x₁ ↔ ∃ h : X.obj 1, X.face 0 .neg h = x₀ ∧ X.face 0 .pos h = x₁ :=
  Iff.rfl

@[simp, grind =]
theorem cubeHomotopic_succ_iff {X : KanCubicalSet.{u}} {m : ℕ} {x₀ x₁ : X.obj (m + 1)} :
    CubeHomotopic x₀ x₁ ↔
      (∀ (i : Fin (m + 1)) (ε : CubeSign), X.face i ε x₀ = X.face i ε x₁) ∧
        ∃ h : X.obj (m + 2),
          X.face 0 .neg h = x₀ ∧
          X.face 0 .pos h = x₁ ∧
          ∀ (j : Fin (m + 1)) (ε : CubeSign), X.face j.succ ε h = X.degen 0 (X.face j ε x₀) :=
  Iff.rfl

/-- Reflexivity of `CubeHomotopic` in every cubical set, witnessed by $\sigma_0 x$. -/
theorem cubeHomotopic_refl {X : KanCubicalSet.{u}} : ∀ {n : ℕ} (x : X.obj n), CubeHomotopic x x
  | 0, x => ⟨X.degen 0 x, X.face_degen_self 0 .neg x, X.face_degen_self 0 .pos x⟩
  | _ + 1, x =>
    ⟨fun _ _ ↦ rfl, X.degen 0 x, X.face_degen_self 0 .neg x, X.face_degen_self 0 .pos x,
      fun j ε ↦ by simpa using X.face_degen_gt (i := j) (j := 0) (Fin.zero_le j) ε x⟩

/-- Cubical maps preserve elementwise cube homotopies. -/
theorem Hom.map_cubeHomotopic {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y) :
    ∀ {n : ℕ} {x₀ x₁ : X.obj n}, CubeHomotopic x₀ x₁ → CubeHomotopic (f.app n x₀) (f.app n x₁)
  | 0, _, _, ⟨w, hw0, hw1⟩ =>
    ⟨f.app 1 w, by rw [← f.map_face, hw0], by rw [← f.map_face, hw1]⟩
  | m + 1, _, _, ⟨hfaces, w, hw0, hw1, hwside⟩ =>
    ⟨fun i ε ↦ by rw [← f.map_face, hfaces i ε, f.map_face],
      f.app (m + 2) w,
      by rw [← f.map_face, hw0],
      by rw [← f.map_face, hw1],
      fun j ε ↦ by rw [← f.map_face, hwside j ε, f.map_degen, f.map_face]⟩

/-- Compatibility condition defining an $(n + 1)$-horn $\sqcap^{n+1}_{(i_0, \varepsilon_0)} \to
X_\bullet$ in elementwise form. -/
def IsHornFamily (X : KanCubicalSet.{u}) :
    ∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign),
      ({p : Fin (n + 1) × CubeSign // p ≠ (i₀, ε₀)} → X.obj n) → Prop
  | 0, _, _, _ => True
  | m + 1, i₀, ε₀, y =>
    ∀ {j k : Fin (m + 1)} (_ : j ≤ k) (ε₁ ε₂ : CubeSign)
      (hj : (j.castSucc, ε₁) ≠ (i₀, ε₀)) (hk : (k.succ, ε₂) ≠ (i₀, ε₀)),
      X.face j ε₁ (y ⟨(k.succ, ε₂), hk⟩) = X.face k ε₂ (y ⟨(j.castSucc, ε₁), hj⟩)

@[simp, grind =]
theorem isHornFamily_zero (X : KanCubicalSet.{u}) (i₀ : Fin 1) (ε₀ : CubeSign)
    (y : {p : Fin 1 × CubeSign // p ≠ (i₀, ε₀)} → X.obj 0) :
    IsHornFamily X i₀ ε₀ y ↔ True := by rfl

theorem isHornFamily_succ_iff (X : KanCubicalSet.{u}) {m : ℕ} (i₀ : Fin (m + 2)) (ε₀ : CubeSign)
    (y : {p : Fin (m + 2) × CubeSign // p ≠ (i₀, ε₀)} → X.obj (m + 1)) :
    IsHornFamily X i₀ ε₀ y ↔
      ∀ {j k : Fin (m + 1)} (_ : j ≤ k) (ε₁ ε₂ : CubeSign)
        (hj : (j.castSucc, ε₁) ≠ (i₀, ε₀)) (hk : (k.succ, ε₂) ≠ (i₀, ε₀)),
        X.face j ε₁ (y ⟨(k.succ, ε₂), hk⟩) = X.face k ε₂ (y ⟨(j.castSucc, ε₁), hj⟩) := by rfl

/-- Every $(n + 1)$-cube $x \in X_{n+1}$ restricts away from $(i_0, \varepsilon_0)$ to a
compatible horn family. -/
theorem isHornFamily_of_cube (X : KanCubicalSet.{u}) {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (x : X.obj (n + 1)) :
    IsHornFamily X i₀ ε₀ (fun q ↦ X.face q.1.1 q.1.2 x) := by
  cases n with
  | zero => trivial
  | succ _ => exact fun hjk ε₁ ε₂ _ _ ↦ X.face_face_le hjk ε₁ ε₂ x

/-- Compatibility condition defining a cubical sphere $\partial \Box[n + 1] \to X_\bullet$ in
elementwise form. -/
def IsSphereFamily (X : KanCubicalSet.{u}) :
    ∀ {n : ℕ}, (Fin (n + 1) × CubeSign → X.obj n) → Prop
  | 0, _ => True
  | m + 1, y =>
    ∀ {j k : Fin (m + 1)} (_ : j ≤ k) (ε₁ ε₂ : CubeSign),
      X.face j ε₁ (y (k.succ, ε₂)) = X.face k ε₂ (y (j.castSucc, ε₁))

@[simp, grind =]
theorem isSphereFamily_zero (X : KanCubicalSet.{u}) (y : Fin 1 × CubeSign → X.obj 0) :
    IsSphereFamily X y ↔ True := by rfl

theorem isSphereFamily_succ_iff (X : KanCubicalSet.{u}) {m : ℕ}
    (y : Fin (m + 2) × CubeSign → X.obj (m + 1)) :
    IsSphereFamily X y ↔
      ∀ {j k : Fin (m + 1)} (_ : j ≤ k) (ε₁ ε₂ : CubeSign),
        X.face j ε₁ (y (k.succ, ε₂)) = X.face k ε₂ (y (j.castSucc, ε₁)) := by rfl

/-- A cubical set $K_\bullet$ is a **Kan set** if every compatible cubical horn admits a filler. -/
def IsKanSet (K : KanCubicalSet.{u}) : Prop :=
  ∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (y : {p : Fin (n + 1) × CubeSign // p ≠ (i₀, ε₀)} → K.obj n),
    IsHornFamily K i₀ ε₀ y →
      ∃ x : K.obj (n + 1), ∀ q, K.face q.1.1 q.1.2 x = y q

/-- Definitional unfolding of `KanCubicalSet.IsKanSet`. -/
theorem isKanSet_def (K : KanCubicalSet.{u}) :
    K.IsKanSet =
      (∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
        (y : {p : Fin (n + 1) × CubeSign // p ≠ (i₀, ε₀)} → K.obj n),
        IsHornFamily K i₀ ε₀ y →
          ∃ x : K.obj (n + 1), ∀ q, K.face q.1.1 q.1.2 x = y q) := by rfl

/-- A cubical map $p_\bullet : E_\bullet \to B_\bullet$ is a **Kan fibration** if every compatible
cubical horn in $E_\bullet$ lifting the faces of a base cube $b \in B_{n+1}$ lifts to a filler
$e \in E_{n+1}$ over $b$. -/
def IsKanFibration {E B : KanCubicalSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
    (eFaces : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → E.obj n)
    (b : B.obj (n + 1)),
    IsHornFamily E i₀ ε₀ eFaces →
    (∀ q, p.app n (eFaces q) = B.face q.1.1 q.1.2 b) →
      ∃ e : E.obj (n + 1), (∀ q, E.face q.1.1 q.1.2 e = eFaces q) ∧ p.app (n + 1) e = b

/-- Definitional unfolding of `KanCubicalSet.IsKanFibration`. -/
theorem isKanFibration_def {E B : KanCubicalSet.{u}} (p : E ⟶ B) :
    IsKanFibration p =
      (∀ {n : ℕ} (i₀ : Fin (n + 1)) (ε₀ : CubeSign)
        (eFaces : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → E.obj n)
        (b : B.obj (n + 1)),
        IsHornFamily E i₀ ε₀ eFaces →
        (∀ q, p.app n (eFaces q) = B.face q.1.1 q.1.2 b) →
          ∃ e : E.obj (n + 1), (∀ q, E.face q.1.1 q.1.2 e = eFaces q) ∧ p.app (n + 1) e = b) := by
  rfl

/-- A cubical set $X_\bullet$ is **combinatorially contractible** if $X_0$ is nonempty and every
compatible cubical sphere admits a filler. -/
def IsCombinatoriallyContractible (X : KanCubicalSet.{u}) : Prop :=
  Nonempty (X.obj 0) ∧
    ∀ {n : ℕ} (y : Fin (n + 1) × CubeSign → X.obj n),
      IsSphereFamily X y →
        ∃ x : X.obj (n + 1), ∀ q, X.face q.1 q.2 x = y q

/-- Definitional unfolding of `KanCubicalSet.IsCombinatoriallyContractible`. -/
theorem isCombinatoriallyContractible_def (X : KanCubicalSet.{u}) :
    X.IsCombinatoriallyContractible =
      (Nonempty (X.obj 0) ∧
        ∀ {n : ℕ} (y : Fin (n + 1) × CubeSign → X.obj n),
          IsSphereFamily X y →
            ∃ x : X.obj (n + 1), ∀ q, X.face q.1 q.2 x = y q) := by rfl

/-- A cubical set is a Kan set if and only if its unique map to `terminalCubicalSet` is a Kan
fibration. -/
theorem isKanSet_iff_isKanFibration_toTerminal (K : KanCubicalSet.{u}) :
    K.IsKanSet ↔ IsKanFibration (toTerminal K) := by
  constructor
  · intro hK _ i₀ ε₀ y _ hy _
    obtain ⟨x, hx⟩ := hK i₀ ε₀ y hy
    exact ⟨x, hx, PUnit.ext _ _⟩
  · intro hp _ i₀ ε₀ y hy
    obtain ⟨x, hx, _⟩ := hp i₀ ε₀ y PUnit.unit hy (fun _ ↦ rfl)
    exact ⟨x, hx⟩

private lemma horn_congrArg_index {X : KanCubicalSet.{u}} {n : ℕ}
    {i₀ : Fin (n + 1)} {ε₀ : CubeSign}
    (y : {p : Fin (n + 1) × CubeSign // p ≠ (i₀, ε₀)} → X.obj n)
    {i₁ i₂ : Fin (n + 1)} {ε : CubeSign}
    (h1 : (i₁, ε) ≠ (i₀, ε₀)) (hi : i₁ = i₂) :
    y ⟨(i₁, ε), h1⟩ = y ⟨(i₂, ε), hi ▸ h1⟩ :=
  congrArg y (Subtype.ext (Prod.ext hi rfl))

private def contractibleHornBoundary (X : KanCubicalSet.{u}) {m : ℕ}
    (i₀ : Fin (m + 2)) (ε₀ : CubeSign)
    (y : {p : Fin (m + 2) × CubeSign // p ≠ (i₀, ε₀)} → X.obj (m + 1)) :
    Fin (m + 1) × CubeSign → X.obj m := fun r ↦
  have hj : (i₀.succAbove r.1, r.2) ≠ (i₀, ε₀) :=
    fun h ↦ Fin.succAbove_ne i₀ r.1 (Prod.mk.inj h).1
  if hlt : r.1.castSucc < i₀ then
    let k : Fin (m + 1) := ⟨i₀.val - 1, by
      have := i₀.isLt
      have : 0 < i₀.val := lt_of_le_of_lt (Nat.zero_le _) hlt
      omega⟩
    X.face k ε₀ (y ⟨(i₀.succAbove r.1, r.2), hj⟩)
  else
    let k : Fin (m + 1) := ⟨i₀.val, lt_of_le_of_lt (not_lt.mp hlt) r.1.isLt⟩
    X.face k ε₀ (y ⟨(i₀.succAbove r.1, r.2), hj⟩)

private lemma isSphereFamily_contractibleHornBoundary {X : KanCubicalSet.{u}} {m : ℕ}
    {i₀ : Fin (m + 2)} {ε₀ : CubeSign}
    {y : {p : Fin (m + 2) × CubeSign // p ≠ (i₀, ε₀)} → X.obj (m + 1)}
    (hy : IsHornFamily X i₀ ε₀ y) :
    IsSphereFamily X (contractibleHornBoundary X i₀ ε₀ y) := by
  cases m with
  | zero => trivial
  | succ d =>
    intro a b hab ε₁ ε₂
    have hja : (i₀.succAbove a.castSucc, ε₁) ≠ (i₀, ε₀) :=
      fun h ↦ Fin.succAbove_ne i₀ _ (Prod.mk.inj h).1
    have hjb : (i₀.succAbove b.succ, ε₂) ≠ (i₀, ε₀) :=
      fun h ↦ Fin.succAbove_ne i₀ _ (Prod.mk.inj h).1
    by_cases ha : a.castSucc.castSucc < i₀ <;> by_cases hb : b.succ.castSucc < i₀
    · simp only [contractibleHornBoundary, ha, hb, ↓reduceDIte]
      let k : Fin (d + 1) := ⟨i₀.val - 2, by
        have := i₀.isLt
        have : b.val + 1 < i₀.val := hb
        omega⟩
      have hbk : b ≤ k := by
        change b.val ≤ i₀.val - 2
        have : b.val + 1 < i₀.val := hb
        omega
      have hak : a ≤ k := hab.trans hbk
      have hk1 : (⟨i₀.val - 1, by
          have := i₀.isLt
          have : 0 < i₀.val := lt_of_le_of_lt (Nat.zero_le _) ha
          omega⟩ : Fin (d + 2)) = k.succ := by
        ext; simp [k]; have : b.val + 1 < i₀.val := hb; omega
      have hss_a : i₀.succAbove a.castSucc = a.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt i₀ a.castSucc ha
      have hss_b : i₀.succAbove b.succ = b.castSucc.succ := by
        rw [Fin.succAbove_of_castSucc_lt i₀ b.succ hb]; rfl
      rw [hk1, horn_congrArg_index y hja hss_a, horn_congrArg_index y hjb hss_b,
        X.face_face_le hak ε₁ ε₀, X.face_face_le hbk ε₂ ε₀,
        hy (Fin.castSucc_le_castSucc_iff.mpr hab) ε₁ ε₂ (hss_a ▸ hja) (hss_b ▸ hjb)]
    · simp only [contractibleHornBoundary, ha, hb, ↓reduceDIte]
      let k : Fin (d + 1) := ⟨i₀.val - 1, by
        have : i₀.val ≤ b.val + 1 := not_lt.mp hb
        have := b.isLt
        omega⟩
      have hak : a ≤ k := by
        change a.val ≤ i₀.val - 1
        have : a.val < i₀.val := ha
        omega
      have hkb : k ≤ b := by
        change i₀.val - 1 ≤ b.val
        have : i₀.val ≤ b.val + 1 := not_lt.mp hb
        omega
      have hk_cs : (⟨i₀.val - 1, by
          have := i₀.isLt
          have : 0 < i₀.val := lt_of_le_of_lt (Nat.zero_le _) ha
          omega⟩ : Fin (d + 2)) = k.castSucc := by ext; simp [k]
      have hk_su : (⟨i₀.val, lt_of_le_of_lt (not_lt.mp hb) b.succ.isLt⟩ : Fin (d + 2)) =
          k.succ := by
        ext; simp [k]; have : 0 < i₀.val := lt_of_le_of_lt (Nat.zero_le _) ha; omega
      have hss_a : i₀.succAbove a.castSucc = a.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt i₀ a.castSucc ha
      have hss_b : i₀.succAbove b.succ = b.succ.succ :=
        Fin.succAbove_of_le_castSucc i₀ b.succ (not_lt.mp hb)
      have hle_ab : a.castSucc ≤ b.succ :=
        (Fin.castSucc_le_castSucc_iff.mpr hab).trans b.castSucc_lt_succ.le
      rw [hk_su, hk_cs, horn_congrArg_index y hja hss_a, horn_congrArg_index y hjb hss_b,
        X.face_face_le hak ε₁ ε₀, ← X.face_face_le hkb ε₀ ε₂,
        hy hle_ab ε₁ ε₂ (hss_a ▸ hja) (hss_b ▸ hjb)]
    · exfalso
      have : a.val < b.val + 1 := Fin.castSucc_lt_succ_iff.mpr hab
      have : b.val + 1 < i₀.val := hb
      have : i₀.val ≤ a.val := not_lt.mp ha
      omega
    · simp only [contractibleHornBoundary, ha, hb, ↓reduceDIte]
      let k : Fin (d + 1) := ⟨i₀.val, lt_of_le_of_lt (not_lt.mp ha) a.isLt⟩
      have hka : k ≤ a := not_lt.mp ha
      have hkb : k ≤ b := hka.trans hab
      have hss_a : i₀.succAbove a.castSucc = a.succ.castSucc := by
        rw [Fin.succAbove_of_le_castSucc i₀ a.castSucc (not_lt.mp ha)]; rfl
      have hss_b : i₀.succAbove b.succ = b.succ.succ :=
        Fin.succAbove_of_le_castSucc i₀ b.succ (not_lt.mp hb)
      change X.face a ε₁ (X.face k.castSucc ε₀ (y ⟨(i₀.succAbove b.succ, ε₂), hjb⟩)) =
        X.face b ε₂ (X.face k.castSucc ε₀ (y ⟨(i₀.succAbove a.castSucc, ε₁), hja⟩))
      rw [horn_congrArg_index y hja hss_a, horn_congrArg_index y hjb hss_b,
        ← X.face_face_le hka ε₀ ε₁, ← X.face_face_le hkb ε₀ ε₂,
        hy (Fin.succ_le_succ_iff.mpr hab) ε₁ ε₂ (hss_a ▸ hja) (hss_b ▸ hjb)]

private lemma isSphereFamily_extendHorn {X : KanCubicalSet.{u}} {m : ℕ}
    {i₀ : Fin (m + 2)} {ε₀ : CubeSign}
    {y : {p : Fin (m + 2) × CubeSign // p ≠ (i₀, ε₀)} → X.obj (m + 1)}
    (hy : IsHornFamily X i₀ ε₀ y) {z : X.obj (m + 1)}
    (hz : ∀ q, X.face q.1 q.2 z = contractibleHornBoundary X i₀ ε₀ y q) :
    IsSphereFamily X (fun q ↦ if hq : q ≠ (i₀, ε₀) then y ⟨q, hq⟩ else z) := by
  intro j k hjk ε₁ ε₂
  by_cases hj : (j.castSucc, ε₁) ≠ (i₀, ε₀) <;> by_cases hk : (k.succ, ε₂) ≠ (i₀, ε₀)
  · simp [hj, hk, hy hjk ε₁ ε₂ hj hk]
  · simp only [eq_true hj, eq_false hk, ↓reduceDIte]
    push Not at hk
    rcases Prod.mk.inj hk with ⟨hi0, hε⟩
    rw [hε]
    have hlt : j.castSucc < i₀ := by rw [← hi0]; exact Fin.castSucc_lt_succ_iff.mpr hjk
    have hss : i₀.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i₀ j hlt
    have hzj := hz (j, ε₁)
    simp only [contractibleHornBoundary, hlt, ↓reduceDIte] at hzj
    have hk_eq : (⟨i₀.val - 1, by
        have := i₀.isLt
        have : 0 < i₀.val := lt_of_le_of_lt (Nat.zero_le _) hlt
        omega⟩ : Fin (m + 1)) = k := by
      ext; have := congrArg Fin.val hi0; simp at this ⊢; omega
    rw [hzj, hk_eq]
    exact congrArg (X.face k ε₀) (horn_congrArg_index y _ hss)
  · simp only [eq_false hj, eq_true hk, ↓reduceDIte]
    push Not at hj
    rcases Prod.mk.inj hj with ⟨hi0, hε⟩
    rw [hε]
    have hnlt : ¬ k.castSucc < i₀ := by
      rw [← hi0]; exact not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr hjk)
    have hss : i₀.succAbove k = k.succ :=
      Fin.succAbove_of_le_castSucc i₀ k (not_lt.mp hnlt)
    have hzk := hz (k, ε₂)
    simp only [contractibleHornBoundary, hnlt, ↓reduceDIte] at hzk
    have hj_eq : (⟨i₀.val, lt_of_le_of_lt (not_lt.mp hnlt) k.isLt⟩ : Fin (m + 1)) = j := by
      ext; simpa using (congrArg Fin.val hi0).symm
    rw [hzk, hj_eq]
    exact congrArg (X.face j ε₀) (horn_congrArg_index y _ hss.symm)
  · push Not at hj hk
    rcases Prod.mk.inj hj with ⟨hi0_j, _⟩
    rcases Prod.mk.inj hk with ⟨hi0_k, _⟩
    have hlt : j.castSucc < k.succ := Fin.castSucc_lt_succ_iff.mpr hjk
    rw [hi0_j, hi0_k] at hlt
    exact False.elim (lt_irrefl _ hlt)

/-- Every combinatorially contractible cubical set is a Kan set: fill the boundary sphere of the
missing face to extend any horn to a full sphere, then fill the sphere. -/
theorem IsCombinatoriallyContractible.isKanSet {X : KanCubicalSet.{u}}
    (hX : X.IsCombinatoriallyContractible) : X.IsKanSet := by
  rcases hX with ⟨⟨x₀⟩, hfill⟩
  intro n i₀ ε₀ y hy
  cases n with
  | zero =>
    -- Step 1: Assign any basepoint `x₀` to the missing $0$-face and fill the resulting $1$-sphere.
    let full : Fin 1 × CubeSign → X.obj 0 := fun q ↦
      if hq : q ≠ (i₀, ε₀) then y ⟨q, hq⟩ else x₀
    obtain ⟨x, hx⟩ := hfill full trivial
    refine ⟨x, fun q ↦ ?_⟩
    simpa [full, q.2] using hx q.1
  | succ m =>
    -- Step 1: Fill the boundary sphere of the missing $(m + 1)$-face.
    obtain ⟨z, hz⟩ := hfill (contractibleHornBoundary X i₀ ε₀ y)
      (isSphereFamily_contractibleHornBoundary hy)
    -- Step 2: Extend the horn to a full $(m + 2)$-sphere using `z`, then fill it.
    let full : Fin (m + 2) × CubeSign → X.obj (m + 1) := fun q ↦
      if hq : q ≠ (i₀, ε₀) then y ⟨q, hq⟩ else z
    obtain ⟨x, hx⟩ := hfill full (isSphereFamily_extendHorn hy hz)
    refine ⟨x, fun q ↦ ?_⟩
    simpa [full, q.2] using hx q.1

/-- **Formal Kan implication (total space)**: if $p_\bullet : E_\bullet \to B_\bullet$ is a Kan
fibration over a Kan set $B_\bullet$, then $E_\bullet$ is a Kan set. -/
theorem IsKanFibration.domain_isKanSet {E B : KanCubicalSet.{u}} {p : E ⟶ B}
    (hp : IsKanFibration p) (hB : B.IsKanSet) : E.IsKanSet := by
  intro n i₀ ε₀ eFaces he
  let bFaces : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → B.obj n :=
    fun q ↦ p.app n (eFaces q)
  have hb : IsHornFamily B i₀ ε₀ bFaces := by
    cases n with
    | zero => trivial
    | succ _ =>
      intro j k hjk ε₁ ε₂ hj hk
      dsimp only [bFaces]
      rw [← p.map_face, ← p.map_face, he hjk ε₁ ε₂ hj hk]
  obtain ⟨b, hb_fill⟩ := hB i₀ ε₀ bFaces hb
  obtain ⟨e, he_fill, _⟩ := hp i₀ ε₀ eFaces b he fun q ↦ (hb_fill q).symm
  exact ⟨e, he_fill⟩

/-- **Formal Kan implication (fiber)**: for any Kan fibration $p_\bullet : E_\bullet \to B_\bullet$
and any basepoint $b_0 \in B_0$, the fiber $p_\bullet^{-1}(\{b_0\})$ is a Kan set. -/
theorem IsKanFibration.fiber_isKanSet {E B : KanCubicalSet.{u}} {p : E ⟶ B}
    (hp : IsKanFibration p) (b₀ : B.obj 0) :
    (SubcubicalSet.fiber p b₀).toKanCubicalSet.IsKanSet := by
  intro n i₀ ε₀ fFaces hf
  let eFaces : {q : Fin (n + 1) × CubeSign // q ≠ (i₀, ε₀)} → E.obj n :=
    fun q ↦ (fFaces q).1
  have he : IsHornFamily E i₀ ε₀ eFaces := by
    cases n with
    | zero => trivial
    | succ _ =>
      intro j k hjk ε₁ ε₂ hj hk
      exact congrArg Subtype.val (hf hjk ε₁ ε₂ hj hk)
  have hproj : ∀ q, p.app n (eFaces q) = B.face q.1.1 q.1.2 (B.baseCube b₀ (n + 1)) := by
    intro q
    rw [B.face_baseCube]
    exact (fFaces q).2
  obtain ⟨e, he_fill, he_base⟩ := hp i₀ ε₀ eFaces (B.baseCube b₀ (n + 1)) he hproj
  refine ⟨⟨e, he_base⟩, fun q ↦ Subtype.ext (he_fill q)⟩

private def transHornZero (K : KanCubicalSet.{u}) (x₀ : K.obj 0) (w₁ w₂ : K.obj 1) :
    {q : Fin 2 × CubeSign // q ≠ ((1 : Fin 2), .pos)} → K.obj 1 := fun q ↦
  Fin.cases (match q.1.2 with | .neg => w₁ | .pos => w₂) (fun _ ↦ K.degen 0 x₀) q.1.1

private lemma isHornFamily_transHornZero {K : KanCubicalSet.{u}} {x₀ : K.obj 0}
    {w₁ w₂ : K.obj 1} (hw1_neg : K.face 0 .neg w₁ = x₀) (hw2_neg : K.face 0 .neg w₂ = x₀) :
    IsHornFamily K (1 : Fin 2) .pos (transHornZero K x₀ w₁ w₂) := by
  intro a b _ ε₁ ε₂
  rw [Fin.eq_zero a, Fin.eq_zero b]
  intro _ hb
  have hε₂ : ε₂ = .neg := by
    cases ε₂ with
    | neg => rfl
    | pos => exact False.elim (hb rfl)
  subst hε₂
  dsimp only [transHornZero, Fin.cases_zero, Fin.cases_succ]
  cases ε₁ with
  | neg => simp [hw1_neg]
  | pos => simp [hw2_neg]

private def transHornSucc (K : KanCubicalSet.{u}) {m : ℕ} (x₀ : K.obj (m + 1))
    (w₁ w₂ : K.obj (m + 2)) :
    {q : Fin (m + 3) × CubeSign // q ≠ ((0 : Fin (m + 2)).succ, .pos)} → K.obj (m + 2) :=
  fun q ↦
    Fin.cases
      (match q.1.2 with | .neg => w₁ | .pos => w₂)
      (fun r ↦ Fin.cases
        (K.degen 0 x₀)
        (fun j ↦ K.degen 1 (K.degen 0 (K.face j q.1.2 x₀)))
        r)
      q.1.1

private lemma isHornFamily_transHornSucc {K : KanCubicalSet.{u}} {m : ℕ}
    {x₀ : K.obj (m + 1)} {w₁ w₂ : K.obj (m + 2)}
    (hw1_neg : K.face 0 .neg w₁ = x₀) (hw2_neg : K.face 0 .neg w₂ = x₀)
    (hw1_side : ∀ (j : Fin (m + 1)) (ε : CubeSign),
      K.face j.succ ε w₁ = K.degen 0 (K.face j ε x₀))
    (hw2_side : ∀ (j : Fin (m + 1)) (ε : CubeSign),
      K.face j.succ ε w₂ = K.degen 0 (K.face j ε x₀)) :
    IsHornFamily K ((0 : Fin (m + 2)).succ) .pos (transHornSucc K x₀ w₁ w₂) := by
  intro a b hab ε₁ ε₂
  revert hab
  refine Fin.cases ?_ (fun a' ↦ ?_) a
  · refine Fin.cases ?_ (fun b' ↦ ?_) b
    · intro _ _ hb
      have hε₂ : ε₂ = .neg := by
        cases ε₂ with
        | neg => rfl
        | pos => exact False.elim (hb rfl)
      subst hε₂
      dsimp only [transHornSucc, Fin.cases_zero, Fin.cases_succ]
      cases ε₁ with
      | neg => simp [hw1_neg]
      | pos => simp [hw2_neg]
    · intro _ _ _
      dsimp only [transHornSucc, Fin.cases_zero, Fin.cases_succ]
      have hdeg : K.degen 1 (K.degen 0 (K.face b' ε₂ x₀)) =
          K.degen 0 (K.degen 0 (K.face b' ε₂ x₀)) :=
        (K.degen_degen_le (i := 0) (j := 0) le_rfl (K.face b' ε₂ x₀)).symm
      rw [hdeg, K.face_degen_self]
      cases ε₁ with
      | neg => simp [hw1_side b' ε₂]
      | pos => simp [hw2_side b' ε₂]
  · refine Fin.cases ?_ (fun b' ↦ ?_) b
    · intro hab
      exact False.elim (Nat.not_succ_le_zero a'.val hab)
    · refine Fin.cases ?_ (fun a'' ↦ ?_) a'
      · intro _ ha _
        have hε₁ : ε₁ = .neg := by
          cases ε₁ with
          | neg => rfl
          | pos => exact False.elim (ha rfl)
        subst hε₁
        change K.face (1 : Fin (m + 2)) .neg
            (K.degen (1 : Fin (m + 2)) (K.degen 0 (K.face b' ε₂ x₀))) =
          K.face b'.succ ε₂ (K.degen 0 x₀)
        rw [K.face_degen_self]
        simpa using (K.face_degen_gt (i := b') (j := 0) (Fin.zero_le b') ε₂ x₀).symm
      · refine Fin.cases ?_ (fun b'' ↦ ?_) b'
        · intro hab
          have hab' : a''.succ ≤ 0 := Fin.succ_le_succ_iff.mp hab
          exact False.elim (Nat.not_succ_le_zero a''.val hab')
        · intro hab _ _
          have hab'' : a'' ≤ b'' :=
            Fin.succ_le_succ_iff.mp (Fin.succ_le_succ_iff.mp hab)
          dsimp only [transHornSucc, Fin.cases_succ]
          cases m with
          | zero => exact a''.elim0
          | succ d' =>
            have h1 : (1 : Fin (d' + 3)) = (1 : Fin (d' + 2)).castSucc := rfl
            have h0 : (0 : Fin (d' + 2)) = (0 : Fin (d' + 1)).castSucc := rfl
            change K.face a''.succ.succ ε₁
                (K.degen (1 : Fin (d' + 3)) (K.degen 0 (K.face b''.succ ε₂ x₀))) =
              K.face b''.succ.succ ε₂
                (K.degen (1 : Fin (d' + 3)) (K.degen 0 (K.face a''.castSucc ε₁ x₀)))
            rw [h1, K.face_degen_gt (i := a''.succ) (j := 1)
                (Fin.succ_le_succ_iff.mpr (Fin.zero_le a'')) ε₁,
              K.face_degen_gt (i := b''.succ) (j := 1)
                (Fin.succ_le_succ_iff.mpr (Fin.zero_le b'')) ε₂,
              h0, K.face_degen_gt (i := a'') (j := 0) (Fin.zero_le a'') ε₁,
              K.face_degen_gt (i := b'') (j := 0) (Fin.zero_le b'') ε₂,
              K.face_face_le hab'' ε₁ ε₂ x₀]

/-- On any Kan set $K_\bullet$, `CubeHomotopic x₀ x₁` and `CubeHomotopic x₀ x₂` imply
`CubeHomotopic x₁ x₂` via an $(n + 2)$-horn filler missing $(1, +1)$. -/
theorem IsKanSet.cubeHomotopic_right_of_left {K : KanCubicalSet.{u}} (hK : K.IsKanSet) :
    ∀ {n : ℕ} {x₀ x₁ x₂ : K.obj n},
      CubeHomotopic x₀ x₁ → CubeHomotopic x₀ x₂ → CubeHomotopic x₁ x₂
  | 0, x₀, x₁, x₂, ⟨w₁, hw1_neg, hw1_pos⟩, ⟨w₂, hw2_neg, hw2_pos⟩ => by
    -- Step 1: Fill the $2$-horn missing $(1, +1)$ built from $w_1$, $w_2$, and $\sigma_0 x_0$.
    let i₀ : Fin 2 := 1
    obtain ⟨H, hH⟩ := hK i₀ .pos (transHornZero K x₀ w₁ w₂)
      (isHornFamily_transHornZero hw1_neg hw2_neg)
    -- Step 2: Restrict to the missing $(1, +1)$-face to witness `CubeHomotopic x₁ x₂`.
    refine ⟨K.face i₀ .pos H, ?_, ?_⟩
    · have hstep := K.face_face_le (i := 0) (j := 0) le_rfl .neg .pos H
      have h0 : K.face 0 .neg H = w₁ := hH ⟨(0, .neg), by decide⟩
      simpa [i₀, transHornZero, h0, hw1_pos] using hstep
    · have hstep := K.face_face_le (i := 0) (j := 0) le_rfl .pos .pos H
      have h0 : K.face 0 .pos H = w₂ := hH ⟨(0, .pos), by decide⟩
      simpa [i₀, transHornZero, h0, hw2_pos] using hstep
  | m + 1, x₀, x₁, x₂, ⟨hf01, w₁, hw1_neg, hw1_pos, hw1_side⟩,
      ⟨hf02, w₂, hw2_neg, hw2_pos, hw2_side⟩ => by
    -- Step 1: Match boundary faces of $x_1, x_2$ and fill the $(m + 3)$-horn missing $(1, +1)$.
    have hfaces12 : ∀ (i : Fin (m + 1)) (ε : CubeSign), K.face i ε x₁ = K.face i ε x₂ :=
      fun i ε ↦ (hf01 i ε).symm.trans (hf02 i ε)
    let i₀ : Fin (m + 3) := (0 : Fin (m + 2)).succ
    obtain ⟨H, hH⟩ := hK i₀ .pos (transHornSucc K x₀ w₁ w₂)
      (isHornFamily_transHornSucc hw1_neg hw2_neg hw1_side hw2_side)
    -- Step 2: Extract `K.face i₀ .pos H` as the connecting $(m + 2)$-cube from $x_1$ to $x_2$.
    refine ⟨hfaces12, K.face i₀ .pos H, ?_, ?_, fun j ε ↦ ?_⟩
    · have hstep := K.face_face_le (i := 0) (j := 0) le_rfl .neg .pos H
      have hne0f : ((0 : Fin (m + 3)), CubeSign.neg) ≠ (i₀, CubeSign.pos) := fun h ↦ by
        have := congrArg (fun p : Fin (m + 3) × CubeSign ↦ p.1.val) h
        simp [i₀] at this
      have h0 : K.face 0 .neg H = w₁ := hH ⟨(0, .neg), hne0f⟩
      simpa [i₀, transHornSucc, h0, hw1_pos] using hstep
    · have hstep := K.face_face_le (i := 0) (j := 0) le_rfl .pos .pos H
      have hne0t : ((0 : Fin (m + 3)), CubeSign.pos) ≠ (i₀, CubeSign.pos) := fun h ↦ by
        have := congrArg (fun p : Fin (m + 3) × CubeSign ↦ p.1.val) h
        simp [i₀] at this
      have h0 : K.face 0 .pos H = w₂ := hH ⟨(0, .pos), hne0t⟩
      simpa [i₀, transHornSucc, h0, hw2_pos] using hstep
    · have hj_ne : (j.succ.succ, ε) ≠ (i₀, .pos) := by
        intro h
        have := congrArg (fun p : Fin (m + 3) × CubeSign ↦ p.1.val) h
        simp [i₀] at this
      have hj_val : K.face j.succ.succ ε H = K.degen 1 (K.degen 0 (K.face j ε x₀)) :=
        hH ⟨(j.succ.succ, ε), hj_ne⟩
      have hstep' := (K.face_face_le (i := (1 : Fin (m + 2))) (j := j.succ)
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)) .pos ε H).symm
      have h1cs : (1 : Fin (m + 2)).castSucc = i₀ := rfl
      rw [h1cs] at hstep'
      rw [hstep', hj_val, K.face_degen_self, hf01 j ε]

/-- Symmetry of `CubeHomotopic` on a Kan set. -/
theorem IsKanSet.cubeHomotopic_symm {K : KanCubicalSet.{u}} (hK : K.IsKanSet) {n : ℕ}
    {x y : K.obj n} (hxy : CubeHomotopic x y) : CubeHomotopic y x :=
  hK.cubeHomotopic_right_of_left hxy (cubeHomotopic_refl x)

/-- Transitivity of `CubeHomotopic` on a Kan set. -/
theorem IsKanSet.cubeHomotopic_trans {K : KanCubicalSet.{u}} (hK : K.IsKanSet) {n : ℕ}
    {x y z : K.obj n} (hxy : CubeHomotopic x y) (hyz : CubeHomotopic y z) :
    CubeHomotopic x z :=
  hK.cubeHomotopic_right_of_left (hK.cubeHomotopic_symm hxy) hyz

/-- On any Kan set $K_\bullet$, elementwise homotopy `CubeHomotopic` is an equivalence relation in
every dimension $n \ge 0$. -/
theorem IsKanSet.equivalence_cubeHomotopic {K : KanCubicalSet.{u}} (hK : K.IsKanSet) (n : ℕ) :
    Equivalence (@CubeHomotopic K n) :=
  ⟨cubeHomotopic_refl, hK.cubeHomotopic_symm, hK.cubeHomotopic_trans⟩

/-! ### 2. Combinatorial Homotopy Sets, Weak Equivalences, Zig-Zag Maps, and Homotopy Fibers -/

/-- Elementary edge relation on $0$-cubes: $x \sim_1 y$ if some $1$-cube $e \in X_1$ satisfies
$\partial_0^- e = x$ and $\partial_0^+ e = y$. -/
@[expose] def EdgeRel (X : KanCubicalSet.{u}) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1, X.face 0 .neg e = x ∧ X.face 0 .pos e = y

/-- In degree $0$, `EdgeRel` agrees definitionally with `CubeHomotopic`. -/
theorem edgeRel_iff_cubeHomotopic {X : KanCubicalSet.{u}} {x y : X.obj 0} :
    EdgeRel X x y ↔ CubeHomotopic x y :=
  Iff.rfl

/-- Combinatorial path components $\pi_0(X_\bullet) = X_0 / {\sim_{\mathrm{homotopy}}}$. -/
@[expose] def combPiZero (X : KanCubicalSet.{u}) : Type u :=
  Quot (EdgeRel X)

/-- Canonical quotient map $X_0 \to \pi_0(X_\bullet)$. -/
@[expose] def toCombPiZero (X : KanCubicalSet.{u}) (x : X.obj 0) : combPiZero X :=
  Quot.mk (EdgeRel X) x

/-- Functorial action $\pi_0(f_\bullet) : \pi_0(X_\bullet) \to \pi_0(Y_\bullet)$ of a cubical map.
-/
def combPiZeroMap {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y) :
    combPiZero X → combPiZero Y :=
  Quot.lift (fun x ↦ toCombPiZero Y (f.app 0 x)) fun _ _ ⟨e, h0, h1⟩ ↦
    Quot.sound ⟨f.app 1 e, by rw [← f.map_face, h0], by rw [← f.map_face, h1]⟩

@[simp, grind =]
theorem combPiZeroMap_mk {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y)
    (x : X.obj 0) :
    combPiZeroMap f (toCombPiZero X x) = toCombPiZero Y (f.app 0 x) := by rfl

@[simp, grind =]
theorem combPiZeroMap_id (X : KanCubicalSet.{u}) :
    combPiZeroMap (𝟙 X) = _root_.id := by
  funext q
  refine Quot.inductionOn q fun _ ↦ rfl

@[simp, grind =]
theorem combPiZeroMap_comp {X Y Z : KanCubicalSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    combPiZeroMap (f ≫ g) = combPiZeroMap g ∘ combPiZeroMap f := by
  funext q
  refine Quot.inductionOn q fun _ ↦ rfl

/-- On a Kan set $K_\bullet$, two $0$-cubes represent the same class in `combPiZero K` if and only
if they are connected by a single $1$-cube (`EdgeRel K x y`). -/
theorem IsKanSet.toCombPiZero_eq_iff {K : KanCubicalSet.{u}} (hK : K.IsKanSet)
    {x y : K.obj 0} :
    toCombPiZero K x = toCombPiZero K y ↔ EdgeRel K x y := by
  have heq : Equivalence (EdgeRel K) := hK.equivalence_cubeHomotopic 0
  let relFromX : combPiZero K → Prop :=
    Quot.lift (fun z ↦ EdgeRel K x z) fun a b hab ↦
      propext ⟨fun hxa ↦ heq.trans hxa hab, fun hxb ↦ heq.trans hxb (heq.symm hab)⟩
  constructor
  · intro h
    have hiff : relFromX (toCombPiZero K x) = relFromX (toCombPiZero K y) :=
      congrArg relFromX h
    exact Eq.mp hiff (heq.refl x)
  · exact Quot.sound

/-- Combinatorial $(n + 1)$-fold loop space $\Omega^{n+1}_{k_0} K_\bullet$ of cubes whose boundary
faces all equal the iterated basepoint `K.baseCube k₀ n`. -/
@[expose] def combLoop (K : KanCubicalSet.{u}) (k₀ : K.obj 0) (n : ℕ) : Type u :=
  {k : K.obj (n + 1) // ∀ (i : Fin (n + 1)) (ε : CubeSign),
    K.face i ε k = K.baseCube k₀ n}

/-- Trivial $(n + 1)$-loop `K.baseCube k₀ (n + 1)` in `combLoop K k₀ n`. -/
@[expose] def combLoopBase (K : KanCubicalSet.{u}) (k₀ : K.obj 0) (n : ℕ) : combLoop K k₀ n :=
  ⟨K.baseCube k₀ (n + 1), K.face_baseCube k₀ n⟩

/-- Higher combinatorial homotopy set $\pi_{n+1}(K_\bullet, k_0) = \Omega^{n+1}_{k_0}(K_\bullet) /
{\sim_{\mathrm{homotopy}}}$. -/
@[expose] def combPi (K : KanCubicalSet.{u}) (k₀ : K.obj 0) (n : ℕ) : Type u :=
  Quot fun a b : combLoop K k₀ n ↦ CubeHomotopic a.1 b.1

/-- Functorial action $\pi_{n+1}(f_\bullet) : \pi_{n+1}(X_\bullet, x_0) \to
\pi_{n+1}(Y_\bullet, f_0(x_0))$. -/
def combPiMap {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y) (x₀ : X.obj 0)
    (n : ℕ) : combPi X x₀ n → combPi Y (f.app 0 x₀) n :=
  Quot.lift
    (fun a ↦ Quot.mk _ ⟨f.app (n + 1) a.1, fun i ε ↦ by
      rw [← f.map_face, a.2 i ε, f.map_baseCube]⟩)
    fun _ _ h ↦ Quot.sound (f.map_cubeHomotopic h)

@[simp, grind =]
theorem combPiMap_id (X : KanCubicalSet.{u}) (x₀ : X.obj 0) (n : ℕ) :
    combPiMap (𝟙 X) x₀ n = _root_.id := by
  funext q
  refine Quot.inductionOn q fun _ ↦ rfl

@[simp, grind =]
theorem combPiMap_comp {X Y Z : KanCubicalSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x₀ : X.obj 0)
    (n : ℕ) :
    combPiMap (f ≫ g) x₀ n = combPiMap g (f.app 0 x₀) n ∘ combPiMap f x₀ n := by
  funext q
  refine Quot.inductionOn q fun _ ↦ rfl

/-- A cubical map $f_\bullet : X_\bullet \to Y_\bullet$ is a **combinatorial weak equivalence** if
it induces a bijection on $\pi_0$ and on $\pi_{n+1}$ at every basepoint $x_0 \in X_0$ and degree
$n \ge 0$. -/
def IsCubicalWeakEquiv {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y) : Prop :=
  Function.Bijective (combPiZeroMap f) ∧
    ∀ (x₀ : X.obj 0) (n : ℕ), Function.Bijective (combPiMap f x₀ n)

/-- Definitional unfolding of `KanCubicalSet.IsCubicalWeakEquiv`. -/
theorem isCubicalWeakEquiv_def {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}} (f : Hom X Y) :
    IsCubicalWeakEquiv f =
      (Function.Bijective (combPiZeroMap f) ∧
        ∀ (x₀ : X.obj 0) (n : ℕ), Function.Bijective (combPiMap f x₀ n)) := by rfl

/-- Bijectivity on `combPiZero` for a combinatorial weak equivalence. -/
theorem IsCubicalWeakEquiv.bijective_combPiZeroMap {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}}
    {f : Hom X Y} (hf : IsCubicalWeakEquiv f) :
    Function.Bijective (combPiZeroMap f) :=
  hf.1

/-- Bijectivity on `combPi` at every basepoint and degree for a combinatorial weak equivalence. -/
theorem IsCubicalWeakEquiv.bijective_combPiMap {X : KanCubicalSet.{u}} {Y : KanCubicalSet.{v}}
    {f : Hom X Y} (hf : IsCubicalWeakEquiv f) (x₀ : X.obj 0) (n : ℕ) :
    Function.Bijective (combPiMap f x₀ n) :=
  hf.2 x₀ n

/-- Identity cubical maps are combinatorial weak equivalences. -/
theorem IsCubicalWeakEquiv.id (X : KanCubicalSet.{u}) :
    IsCubicalWeakEquiv (𝟙 X) := by
  refine ⟨?_, fun x₀ n ↦ ?_⟩
  · rw [combPiZeroMap_id]
    exact Function.bijective_id
  · rw [combPiMap_id]
    exact Function.bijective_id

/-- Combinatorial weak equivalences are closed under composition. -/
theorem IsCubicalWeakEquiv.comp {X Y Z : KanCubicalSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCubicalWeakEquiv f) (hg : IsCubicalWeakEquiv g) :
    IsCubicalWeakEquiv (f ≫ g) := by
  refine ⟨?_, fun x₀ n ↦ ?_⟩
  · rw [combPiZeroMap_comp]
    exact hg.1.comp hf.1
  · rw [combPiMap_comp]
    exact (hg.2 (f.app 0 x₀) n).comp (hf.2 x₀ n)

/-- **Two-out-of-three (right factor under $0$-cube surjectivity)**: if $f_\bullet$ and
$f_\bullet \gg g_\bullet$ are combinatorial weak equivalences and $f_0$ is surjective, then
$g_\bullet$ is a combinatorial weak equivalence. -/
theorem IsCubicalWeakEquiv.of_comp_left_surj {X Y Z : KanCubicalSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCubicalWeakEquiv f) (hfg : IsCubicalWeakEquiv (f ≫ g))
    (hsurj₀ : Function.Surjective (f.app 0)) :
    IsCubicalWeakEquiv g := by
  refine ⟨?_, fun y₀ n ↦ ?_⟩
  · have hcomp := hfg.1
    rw [combPiZeroMap_comp] at hcomp
    exact (Function.Bijective.of_comp_iff (combPiZeroMap g) hf.1).mp hcomp
  · obtain ⟨x₀, rfl⟩ := hsurj₀ y₀
    have hcomp := hfg.2 x₀ n
    rw [combPiMap_comp] at hcomp
    exact (Function.Bijective.of_comp_iff (combPiMap g (f.app 0 x₀) n) (hf.2 x₀ n)).mp hcomp

/-- **Two-out-of-three (left factor)**: if $g_\bullet$ and $f_\bullet \gg g_\bullet$ are
combinatorial weak equivalences, then $f_\bullet$ is a combinatorial weak equivalence. -/
theorem IsCubicalWeakEquiv.of_comp_right {X Y Z : KanCubicalSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsCubicalWeakEquiv g) (hfg : IsCubicalWeakEquiv (f ≫ g)) :
    IsCubicalWeakEquiv f := by
  refine ⟨?_, fun x₀ n ↦ ?_⟩
  · have hcomp := hfg.1
    rw [combPiZeroMap_comp] at hcomp
    exact (Function.Bijective.of_comp_iff' hg.1 (combPiZeroMap f)).mp hcomp
  · have hcomp := hfg.2 x₀ n
    rw [combPiMap_comp] at hcomp
    exact (Function.Bijective.of_comp_iff' (hg.2 (f.app 0 x₀) n) (combPiMap f x₀ n)).mp hcomp

/-- A **cubical zig-zag morphism** $X_\bullet \dashrightarrow Y_\bullet$: a cubical subset
$A_\bullet \subseteq X_\bullet$ whose ambient inclusion $A_\bullet \hookrightarrow X_\bullet$ is a
combinatorial weak equivalence, together with a genuine cubical map $A_\bullet \to Y_\bullet$. -/
structure ZigZagHom (X Y : KanCubicalSet.{u}) where
  /-- Domain cubical subset $A_\bullet \subseteq X_\bullet$. -/
  domain : SubcubicalSet X
  /-- Weak-equivalence proof for the ambient inclusion $A_\bullet \hookrightarrow X_\bullet$. -/
  isWeakEquiv_subtype : IsCubicalWeakEquiv domain.subtypeHom
  /-- Underlying cubical map $A_\bullet \to Y_\bullet$. -/
  map : domain.toKanCubicalSet ⟶ Y

namespace ZigZagHom

/-- A cubical zig-zag morphism $X_\bullet \xleftarrow{\sim} A_\bullet \to Y_\bullet$ is a
**combinatorial weak equivalence** if its forward leg $A_\bullet \to Y_\bullet$ is a combinatorial
weak equivalence. -/
def IsWeakEquiv {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) : Prop :=
  IsCubicalWeakEquiv z.map

@[simp, grind =]
theorem isWeakEquiv_iff {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    z.IsWeakEquiv ↔ IsCubicalWeakEquiv z.map :=
  Iff.rfl

/-- Canonical bijection $\pi_0(A_\bullet) \simeq \pi_0(X_\bullet)$ induced by the weakly equivalent
inclusion $A_\bullet \hookrightarrow X_\bullet$. -/
def domainPiZeroEquiv {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    combPiZero z.domain.toKanCubicalSet ≃ combPiZero X :=
  Equiv.ofBijective (combPiZeroMap z.domain.subtypeHom) z.isWeakEquiv_subtype.1

@[simp, grind =]
theorem domainPiZeroEquiv_mk {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a : z.domain.toKanCubicalSet.obj 0) :
    z.domainPiZeroEquiv (toCombPiZero z.domain.toKanCubicalSet a) = toCombPiZero X a.1 := by
  rfl

/-- Canonical map $\pi_0(z) : \pi_0(X_\bullet) \to \pi_0(Y_\bullet)$ induced by a zig-zag morphism
$X_\bullet \xleftarrow{\sim} A_\bullet \to Y_\bullet$. -/
def piZeroMap {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    combPiZero X → combPiZero Y :=
  combPiZeroMap z.map ∘ (z.domainPiZeroEquiv).symm

@[simp, grind =]
theorem piZeroMap_subtype {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y)
    (a : z.domain.toKanCubicalSet.obj 0) :
    z.piZeroMap (toCombPiZero X a.1) = toCombPiZero Y (z.map.app 0 a) := by
  change combPiZeroMap z.map
      (z.domainPiZeroEquiv.symm (z.domainPiZeroEquiv (toCombPiZero _ a))) = _
  rw [Equiv.symm_apply_apply, combPiZeroMap_mk]

/-- `z.piZeroMap` is injective if and only if `combPiZeroMap z.map` is injective. -/
theorem injective_piZeroMap_iff {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    Function.Injective z.piZeroMap ↔ Function.Injective (combPiZeroMap z.map) :=
  z.domainPiZeroEquiv.symm.injective_comp (combPiZeroMap z.map)

/-- `z.piZeroMap` is bijective if and only if `combPiZeroMap z.map` is bijective. -/
theorem bijective_piZeroMap_iff {X Y : KanCubicalSet.{u}} (z : ZigZagHom X Y) :
    Function.Bijective z.piZeroMap ↔ Function.Bijective (combPiZeroMap z.map) :=
  z.domainPiZeroEquiv.symm.bijective_comp (combPiZeroMap z.map)

end ZigZagHom

/-- Shifted path cubical set $P_\bullet K \cong K_{\bullet + 1}$ whose $n$-cubes are $(n + 1)$-cubes
of $K_\bullet$ with face and degeneracy indices shifted by $1$, and endpoint evaluations
$\mathrm{ev}_\varepsilon = \partial_0^\varepsilon$. -/
@[expose] def shiftedPathCubicalSet (K : KanCubicalSet.{u}) : KanCubicalSet.{u} where
  obj n := K.obj (n + 1)
  face i ε k := K.face i.succ ε k
  degen i k := K.degen i.succ k
  face_face_le hij ε₁ ε₂ k := K.face_face_le (Fin.succ_le_succ_iff.mpr hij) ε₁ ε₂ k
  degen_degen_le hij k := K.degen_degen_le (Fin.succ_le_succ_iff.mpr hij) k
  face_degen_lt hij ε k := K.face_degen_lt (Fin.succ_le_succ_iff.mpr hij) ε k
  face_degen_self i ε k := K.face_degen_self i.succ ε k
  face_degen_gt hji ε k := K.face_degen_gt (Fin.succ_le_succ_iff.mpr hji) ε k

/-- Endpoint evaluation cubical map $\mathrm{ev}_\varepsilon : P_\bullet K \to K_\bullet$ given in
degree $n$ by $\partial_0^\varepsilon : K_{n+1} \to K_n$. -/
@[expose] def pathEvalHom (K : KanCubicalSet.{u}) (ε : CubeSign) : shiftedPathCubicalSet K ⟶ K where
  app _ k := K.face 0 ε k
  map_face {n} i ε₂ k := by
    dsimp only [shiftedPathCubicalSet]
    exact K.face_face_le (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) ε ε₂ k
  map_degen {n} i k := by
    dsimp only [shiftedPathCubicalSet]
    exact K.face_degen_lt (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) ε k

/-- Constant-path section $s_\bullet : K_\bullet \to P_\bullet K$ given in degree $n$ by
$\sigma_0 : K_n \to K_{n+1}$. -/
@[expose] def constPathHom (K : KanCubicalSet.{u}) : K ⟶ shiftedPathCubicalSet K where
  app _ k := K.degen 0 k
  map_face {n} i ε k := by
    dsimp only [shiftedPathCubicalSet]
    exact (K.face_degen_gt (i := i) (j := (0 : Fin (n + 1))) (Fin.zero_le i) ε k).symm
  map_degen {n} i k := by
    dsimp only [shiftedPathCubicalSet]
    exact K.degen_degen_le (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) k

/-- A **cubical homotopy** between $f_\bullet, g_\bullet : X_\bullet \to Y_\bullet$ stationary on
$A_\bullet \subseteq X_\bullet$, represented via the exponential path-space transpose
$H_\bullet : X_\bullet \to P_\bullet Y$. -/
structure CubicalHomotopyRel {X Y : KanCubicalSet.{u}} (A : SubcubicalSet X) (f g : X ⟶ Y) where
  /-- Prism morphism $H_\bullet : X_\bullet \to P_\bullet Y$. -/
  hom : X ⟶ shiftedPathCubicalSet Y
  /-- Initial endpoint $\mathrm{ev}_- \circ H_\bullet = f_\bullet$. -/
  eval_neg : hom ≫ pathEvalHom Y .neg = f
  /-- Terminal endpoint $\mathrm{ev}_+ \circ H_\bullet = g_\bullet$. -/
  eval_pos : hom ≫ pathEvalHom Y .pos = g
  /-- Stationarity on $A_\bullet$: $H_\bullet|_{A_\bullet}$ factors through `constPathHom Y`. -/
  stationary : A.subtypeHom ≫ hom = A.subtypeHom ≫ f ≫ constPathHom Y

/-- Two cubical maps $f_\bullet, g_\bullet : X_\bullet \to Y_\bullet$ are **cubically homotopic
relative to $A_\bullet$** if there exists a `CubicalHomotopyRel A f g`. -/
def CubicalMapHomotopicRel {X Y : KanCubicalSet.{u}} (A : SubcubicalSet X)
    (f g : X ⟶ Y) : Prop :=
  Nonempty (CubicalHomotopyRel A f g)

/-- Definitional unfolding of `KanCubicalSet.CubicalMapHomotopicRel`. -/
theorem cubicalMapHomotopicRel_def {X Y : KanCubicalSet.{u}} (A : SubcubicalSet X)
    (f g : X ⟶ Y) :
    CubicalMapHomotopicRel A f g = Nonempty (CubicalHomotopyRel A f g) := by rfl

/-- Two cubical maps $f_\bullet, g_\bullet : X_\bullet \to Y_\bullet$ are **cubically homotopic**
if they are homotopic relative to the empty cubical subset $\bot$. -/
def CubicalMapHomotopic {X Y : KanCubicalSet.{u}} (f g : X ⟶ Y) : Prop :=
  CubicalMapHomotopicRel ⊥ f g

/-- Definitional unfolding of `KanCubicalSet.CubicalMapHomotopic`. -/
theorem cubicalMapHomotopic_def {X Y : KanCubicalSet.{u}} (f g : X ⟶ Y) :
    CubicalMapHomotopic f g = CubicalMapHomotopicRel ⊥ f g := by rfl

/-- Reflexivity of `CubicalMapHomotopicRel`. -/
theorem cubicalMapHomotopicRel_refl {X Y : KanCubicalSet.{u}} (A : SubcubicalSet X) (f : X ⟶ Y) :
    CubicalMapHomotopicRel A f f :=
  ⟨{ hom := f ≫ constPathHom Y
     eval_neg := Hom.ext (funext fun _ ↦ funext fun x ↦ Y.face_degen_self 0 .neg (f.app _ x))
     eval_pos := Hom.ext (funext fun _ ↦ funext fun x ↦ Y.face_degen_self 0 .pos (f.app _ x))
     stationary := rfl }⟩

/-- Cubically homotopic maps induce identical maps on combinatorial path components $\pi_0$. -/
theorem CubicalMapHomotopic.combPiZeroMap_eq {X Y : KanCubicalSet.{u}} {f g : X ⟶ Y}
    (hfg : CubicalMapHomotopic f g) :
    combPiZeroMap f = combPiZeroMap g := by
  rcases hfg with ⟨H⟩
  funext q
  refine Quot.inductionOn q fun x ↦ ?_
  apply Quot.sound
  refine ⟨H.hom.app 0 x, ?_, ?_⟩
  · exact congrArg (fun k : Hom X Y ↦ k.app 0 x) H.eval_neg
  · exact congrArg (fun k : Hom X Y ↦ k.app 0 x) H.eval_pos

/-- Mapping path space $P_\bullet(f) = \{(x, k) \in X_n \times K_{n+1} : \partial_0^+ k = f_n(x)\}$
of a cubical map $f_\bullet : X_\bullet \to K_\bullet$. -/
@[expose] def cubicalMappingPathSpace {X K : KanCubicalSet.{u}} (f : X ⟶ K) :
    KanCubicalSet.{u} where
  obj n := {p : X.obj n × K.obj (n + 1) // K.face 0 .pos p.2 = f.app n p.1}
  face {n} i ε p :=
    ⟨(X.face i ε p.1.1, K.face i.succ ε p.1.2), by
      have hff := K.face_face_le (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) .pos ε p.1.2
      have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      rw [h0] at hff
      rw [hff, p.2, f.map_face]⟩
  degen {n} i p :=
    ⟨(X.degen i p.1.1, K.degen i.succ p.1.2), by
      have hlt := K.face_degen_lt (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) .pos p.1.2
      simpa [p.2, f.map_degen] using hlt⟩
  face_face_le hij ε₁ ε₂ p :=
    Subtype.ext (Prod.ext (X.face_face_le hij ε₁ ε₂ p.1.1)
      (K.face_face_le (Fin.succ_le_succ_iff.mpr hij) ε₁ ε₂ p.1.2))
  degen_degen_le hij p :=
    Subtype.ext (Prod.ext (X.degen_degen_le hij p.1.1)
      (K.degen_degen_le (Fin.succ_le_succ_iff.mpr hij) p.1.2))
  face_degen_lt hij ε p :=
    Subtype.ext (Prod.ext (X.face_degen_lt hij ε p.1.1)
      (K.face_degen_lt (Fin.succ_le_succ_iff.mpr hij) ε p.1.2))
  face_degen_self i ε p :=
    Subtype.ext (Prod.ext (X.face_degen_self i ε p.1.1) (K.face_degen_self i.succ ε p.1.2))
  face_degen_gt hji ε p :=
    Subtype.ext (Prod.ext (X.face_degen_gt hji ε p.1.1)
      (K.face_degen_gt (Fin.succ_le_succ_iff.mpr hji) ε p.1.2))

/-- Endpoint projection $q_\bullet : P_\bullet(f) \to K_\bullet$ sending $(x, k) \mapsto
\partial_0^- k$. -/
@[expose] def mappingPathTarget {X K : KanCubicalSet.{u}} (f : X ⟶ K) :
    cubicalMappingPathSpace f ⟶ K where
  app n (p : {q : X.obj n × K.obj (n + 1) // K.face 0 .pos q.2 = f.app n q.1}) :=
    K.face 0 .neg p.1.2
  map_face {n} i ε
      (p : {q : X.obj (n + 1) × K.obj (n + 2) // K.face 0 .pos q.2 = f.app (n + 1) q.1}) := by
    dsimp only [cubicalMappingPathSpace]
    exact K.face_face_le (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) .neg ε p.1.2
  map_degen {n} i (p : {q : X.obj n × K.obj (n + 1) // K.face 0 .pos q.2 = f.app n q.1}) := by
    dsimp only [cubicalMappingPathSpace]
    exact K.face_degen_lt (i := (0 : Fin (n + 1))) (j := i) (Fin.zero_le i) .neg p.1.2

/-- The **cubical homotopy fiber** $\mathrm{hofib}_\bullet(f_\bullet; k_0) = q_\bullet^{-1}(\{k_0\})
= \{(x, k) \in X_n \times K_{n+1} : \partial_0^+ k = f_n(x),\, \partial_0^- k = k_0\}$. -/
@[expose] def cubicalHomotopyFiber {X K : KanCubicalSet.{u}} (f : X ⟶ K) (k₀ : K.obj 0) :
    KanCubicalSet.{u} :=
  (SubcubicalSet.fiber (mappingPathTarget f) k₀).toKanCubicalSet

/-! ### 3. Concrete Positive and Hypothesis-Sharpness Witnesses -/

/-- `terminalCubicalSet` is combinatorially contractible (and hence a Kan set). -/
theorem isCombinatoriallyContractible_terminalCubicalSet :
    terminalCubicalSet.{u}.IsCombinatoriallyContractible :=
  ⟨⟨PUnit.unit⟩, fun _ _ ↦ ⟨PUnit.unit, fun _ ↦ rfl⟩⟩

/-- `singularCubicalSet PUnit` is combinatorially contractible (and hence a Kan set). -/
theorem isCombinatoriallyContractible_singularPUnit :
    (singularCubicalSet PUnit.{u + 1}).IsCombinatoriallyContractible :=
  ⟨⟨ContinuousMap.const _ PUnit.unit⟩, fun _ _ ↦
    ⟨ContinuousMap.const _ PUnit.unit, fun _ ↦ ContinuousMap.ext fun _ ↦ rfl⟩⟩

/-- The cubical set of real affine functions $x \mapsto c + \sum_{i=1}^n v_i x_i$ on $I^n$,
represented by pairs `(c, v) : ℝ × (Fin n → ℝ)`, with face evaluation at $x_i = \pm 1$ and
degeneracy insertion of a zero slope at coordinate $i$. -/
@[expose] def affineSumCubicalSet : KanCubicalSet.{0} where
  obj n := ℝ × (Fin n → ℝ)
  face i ε p :=
    (p.1 + signReal ε * p.2 i, i.removeNth p.2)
  degen i p :=
    (p.1, i.insertNth 0 p.2)
  face_face_le {_ i j} hij ε₁ ε₂ p := by
    ext
    · dsimp only [Fin.removeNth]
      have hkey1 : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
      have hkey2 : i.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
      rw [hkey1, hkey2]
      ring
    · rename_i k
      have h := congrArg (fun v : EuclCube _ ↦ v.ofLp k)
        (euclProj_euclProj_le hij (WithLp.toLp 2 p.2))
      rw [euclProj_def, euclProj_def, euclProj_def, euclProj_def] at h
      simpa [Fin.removeNth] using h.symm
  degen_degen_le {_ i j} hij p := by
    ext
    · rfl
    · rename_i k
      have h := congrArg (fun v : EuclCube _ ↦ v.ofLp k)
        (euclInsert_euclInsert_le hij 0 0 (WithLp.toLp 2 p.2))
      rw [euclInsert_def, euclInsert_def, euclInsert_def, euclInsert_def] at h
      exact h.symm
  face_degen_lt {_ i j} hij ε p := by
    ext
    · dsimp only
      have hkey : j.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
      rw [← hkey, Fin.insertNth_apply_succAbove]
    · rename_i k
      have h := congrArg (fun v : EuclCube _ ↦ v.ofLp k)
        (euclProj_euclInsert_gt hij 0 (WithLp.toLp 2 p.2))
      rw [euclProj_def, euclInsert_def, euclInsert_def, euclProj_def] at h
      simpa [Fin.removeNth] using h
  face_degen_self _ _ p := by
    ext
    · simp
    · rename_i k
      simp [Fin.removeNth]
  face_degen_gt {_ i j} hji ε p := by
    ext
    · dsimp only
      have hkey : j.castSucc.succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc j.castSucc i (Fin.castSucc_le_castSucc_iff.mpr hji)
      rw [← hkey, Fin.insertNth_apply_succAbove]
    · rename_i k
      have h := congrArg (fun v : EuclCube _ ↦ v.ofLp k)
        (euclProj_euclInsert_lt hji 0 (WithLp.toLp 2 p.2))
      rw [euclProj_def, euclInsert_def, euclInsert_def, euclProj_def] at h
      simpa [Fin.removeNth] using h

/-- **Hypothesis-sharpness witness**: the cubical set `affineSumCubicalSet` of affine functions on
$I^n$ is NOT a Kan set, because a compatible $2$-horn with independent slopes on opposite faces
cannot be extended to an affine function on $I^2$. -/
theorem not_isKanSet_affineSumCubicalSet :
    ¬ affineSumCubicalSet.IsKanSet := by
  intro hKan
  let i₀ : Fin 2 := 1
  let horn : {q : Fin 2 × CubeSign // q ≠ (i₀, .pos)} → affineSumCubicalSet.obj 1 := fun q ↦
    if q.1.1 = 0 then
      match q.1.2 with
      | .neg => (0, fun _ ↦ 0)
      | .pos => (2, fun _ ↦ 2)
    else
      (0, fun _ ↦ 0)
  have hcompat : IsHornFamily affineSumCubicalSet i₀ .pos horn := by
    intro j k _ ε₁ ε₂
    rw [Fin.eq_zero j, Fin.eq_zero k]
    intro _ hk
    cases ε₁ <;> cases ε₂
    · apply Prod.ext
      · simp [affineSumCubicalSet, horn]
      · funext r; exact r.elim0
    · exact False.elim (hk rfl)
    · apply Prod.ext
      · simp [affineSumCubicalSet, horn]
      · funext r; exact r.elim0
    · exact False.elim (hk rfl)
  obtain ⟨⟨c, v⟩, hfill⟩ := hKan i₀ .pos horn hcompat
  have h0f := congrArg (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0)
    (hfill ⟨(0, .neg), by decide⟩)
  have h0t := congrArg (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0)
    (hfill ⟨(0, .pos), by decide⟩)
  simp [affineSumCubicalSet, horn] at h0f h0t
  linarith

end KanCubicalSet

end AlgebraicTopology
