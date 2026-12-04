module

public import PaperLib.Algebra.QuantumGroup.SimplexEquation.Defs

import Mathlib.Tactic.FinCases

/-!
# Ternary Algebraic Systems and Tetrahedron Equation Characterization

Algebraic systems associated to set-theoretic solutions of the Zamolodchikov tetrahedron equation
($3$-SE):

- `PaperLib.SimplexEquation.Ternar`, `PaperLib.SimplexEquation.ThreeTernoid`, and the six-equation
  characterization `PaperLib.SimplexEquation.ThreeTernoid.isSolution_iff`.
- Elementary $1$-, $2$-, and $3$-solution characterizations for ternars:
  `PaperLib.SimplexEquation.Ternar.isSolution_elem1_iff`,
  `PaperLib.SimplexEquation.Ternar.isSolution_elem2_iff`,
  `PaperLib.SimplexEquation.Ternar.isSolution_elem3_iff`, plus $P_{13}$ duality between elementary
  $1$-solutions and elementary $3$-solutions.
- `PaperLib.SimplexEquation.T1Groupoid`, `PaperLib.SimplexEquation.ReducedT1Groupoid`, and
  `PaperLib.SimplexEquation.T2Groupoid`, together with their associated elementary $1$- and
  $2$-solutions of the tetrahedron equation and extraction of a `T2Groupoid` from a pointed
  invertible ternar (`PaperLib.SimplexEquation.T2Groupoid.ofTernar`).

## Main declarations

- `PaperLib.SimplexEquation.Ternar`, `PaperLib.SimplexEquation.ThreeTernoid`,
  `PaperLib.SimplexEquation.ThreeTernoid.toMap`,
  `PaperLib.SimplexEquation.ThreeTernoid.isSolution_iff`:
  ternars, $3$-ternoids, and the six-identity criterion for solutions of the TE.
- `PaperLib.SimplexEquation.Ternar.elem1Map`, `PaperLib.SimplexEquation.Ternar.elem2Map`,
  `PaperLib.SimplexEquation.Ternar.elem3Map`,
  `PaperLib.SimplexEquation.Ternar.isSolution_elem1_iff`,
  `PaperLib.SimplexEquation.Ternar.isSolution_elem2_iff`,
  `PaperLib.SimplexEquation.Ternar.isSolution_elem3_iff`:
  elementary solutions of types 1, 2, 3.
- `PaperLib.SimplexEquation.T1Groupoid`, `PaperLib.SimplexEquation.T1Groupoid.isSolution`,
  `PaperLib.SimplexEquation.ReducedT1Groupoid`,
  `PaperLib.SimplexEquation.ReducedT1Groupoid.isSolution`,
  `PaperLib.SimplexEquation.T2Groupoid`, `PaperLib.SimplexEquation.T2Groupoid.isSolution`,
  `PaperLib.SimplexEquation.T2Groupoid.ofTernar`: first and second tetrahedral $4$-groupoids and
  reduced $T_1$-groupoids.

## References

- A. B. Zamolodchikov, *Tetrahedra equations and integrable systems in three-dimensional space*,
  Soviet Physics JETP **52** (1980), 325–336.
- J. M. Maillet and F. W. Nijhoff, *The tetrahedron equation and the four-simplex equation*,
  Physics Letters A **134** (1989), 221–228, DOI:10.1016/0375-9601(89)90400-3.
- J. Hietarinta, *Permutation-type solutions to the Yang–Baxter and other $n$-simplex equations*,
  J. Phys. A **30** (1997), no. 13, 4757–4771, DOI:10.1088/0305-4470/30/13/024.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, DOI:10.1007/978-1-4612-0783-2.
-/

public section

namespace PaperLib.SimplexEquation

/-- A ternar: a carrier `X` equipped with a ternary operation `[a, b, c]`. -/
class Ternar (X : Type*) where
  /-- The ternary operation `[a, b, c]`. -/
  ternOp : X → X → X → X

/-- A $3$-ternoid: a carrier `X` equipped with three ternary operations
`tern₁`, `tern₂`, `tern₃`. -/
class ThreeTernoid (X : Type*) where
  /-- First ternary coordinate operation. -/
  tern₁ : X → X → X → X
  /-- Second ternary coordinate operation. -/
  tern₂ : X → X → X → X
  /-- Third ternary coordinate operation. -/
  tern₃ : X → X → X → X

namespace ThreeTernoid

/-- Ternary map $R(a, b, c) = (\mathrm{tern}_1(a,b,c), \mathrm{tern}_2(a,b,c),
\mathrm{tern}_3(a,b,c))$ induced by a $3$-ternoid. -/
def toMap (X : Type*) [ThreeTernoid X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![tern₁ (u 0) (u 1) (u 2), tern₂ (u 0) (u 1) (u 2), tern₃ (u 0) (u 1) (u 2)]

lemma toMap_def (X : Type*) [ThreeTernoid X] (u : Fin 3 → X) :
    toMap X u = ![tern₁ (u 0) (u 1) (u 2), tern₂ (u 0) (u 1) (u 2), tern₃ (u 0) (u 1) (u 2)] := by
  rfl

@[simp]
lemma toMap_apply_zero (X : Type*) [ThreeTernoid X] (a b c : X) :
    toMap X ![a, b, c] 0 = tern₁ a b c := by rfl

@[simp]
lemma toMap_apply_one (X : Type*) [ThreeTernoid X] (a b c : X) :
    toMap X ![a, b, c] 1 = tern₂ a b c := by rfl

@[simp]
lemma toMap_apply_two (X : Type*) [ThreeTernoid X] (a b c : X) :
    toMap X ![a, b, c] 2 = tern₃ a b c := by rfl

/-- Six-identity characterization for the map $R$ of a $3$-ternoid to solve the
tetrahedron equation ($3$-SE). -/
theorem isSolution_iff (X : Type*) [ThreeTernoid X] :
    IsSolution 3 (toMap X) ↔
      ∀ x y z t p q : X,
        tern₁ (tern₁ x (tern₂ y t (tern₃ z p q)) (tern₂ z p q))
              (tern₁ y t (tern₃ z p q))
              (tern₁ z p q) =
          tern₁ (tern₁ x y z) t p ∧
        tern₂ (tern₁ x (tern₂ y t (tern₃ z p q)) (tern₂ z p q))
              (tern₁ y t (tern₃ z p q))
              (tern₁ z p q) =
          tern₁ (tern₂ x y z) (tern₂ (tern₁ x y z) t p) q ∧
        tern₃ (tern₁ x (tern₂ y t (tern₃ z p q)) (tern₂ z p q))
              (tern₁ y t (tern₃ z p q))
              (tern₁ z p q) =
          tern₁ (tern₃ x y z) (tern₃ (tern₁ x y z) t p)
                (tern₃ (tern₂ x y z) (tern₂ (tern₁ x y z) t p) q) ∧
        tern₂ x (tern₂ y t (tern₃ z p q)) (tern₂ z p q) =
          tern₂ (tern₂ x y z) (tern₂ (tern₁ x y z) t p) q ∧
        tern₃ x (tern₂ y t (tern₃ z p q)) (tern₂ z p q) =
          tern₂ (tern₃ x y z) (tern₃ (tern₁ x y z) t p)
                (tern₃ (tern₂ x y z) (tern₂ (tern₁ x y z) t p) q) ∧
        tern₃ y t (tern₃ z p q) =
          tern₃ (tern₃ x y z) (tern₃ (tern₁ x y z) t p)
                (tern₃ (tern₂ x y z) (tern₂ (tern₁ x y z) t p) q) := by
  rw [PaperLib.SimplexEquation.isSolution_three_iff, funext_iff]
  constructor
  · intro h x y z t p q
    have h6 := h ![x, y, z, t, p, q]
    simp only [Function.comp_apply, toMap_apply_zero, toMap_apply_one, toMap_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h6
    have hc0 := congr_fun h6 0
    have hc1 := congr_fun h6 1
    have hc2 := congr_fun h6 2
    have hc3 := congr_fun h6 3
    have hc4 := congr_fun h6 4
    have hc5 := congr_fun h6 5
    exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  · intro h u
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    ext e
    fin_cases e <;>
      simp only [Function.comp_apply, toMap_apply_zero, toMap_apply_one, toMap_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

end ThreeTernoid

namespace Ternar

/-- Elementary $1$-map $R(a, b, c) = ([a, b, c], b, c)$. -/
def elem1Map (X : Type*) [Ternar X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![ternOp (u 0) (u 1) (u 2), u 1, u 2]

/-- Elementary $2$-map $R(a, b, c) = (a, [a, b, c], c)$. -/
def elem2Map (X : Type*) [Ternar X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![u 0, ternOp (u 0) (u 1) (u 2), u 2]

/-- Elementary $3$-map $R(a, b, c) = (a, b, [a, b, c])$. -/
def elem3Map (X : Type*) [Ternar X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![u 0, u 1, ternOp (u 0) (u 1) (u 2)]

@[simp] lemma elem1Map_apply (X : Type*) [Ternar X] (a b c : X) :
    elem1Map X ![a, b, c] = ![ternOp a b c, b, c] := by rfl

@[simp] lemma elem2Map_apply (X : Type*) [Ternar X] (a b c : X) :
    elem2Map X ![a, b, c] = ![a, ternOp a b c, c] := by rfl

@[simp] lemma elem3Map_apply (X : Type*) [Ternar X] (a b c : X) :
    elem3Map X ![a, b, c] = ![a, b, ternOp a b c] := by rfl

/-- Characterization of elementary $1$-solutions of the TE. -/
theorem isSolution_elem1_iff (X : Type*) [Ternar X] :
    IsSolution 3 (elem1Map X) ↔
      ∀ x y z t p q : X,
        ternOp (ternOp x t p) (ternOp y t q) (ternOp z p q) = ternOp (ternOp x y z) t p := by
  let _ : ThreeTernoid X :=
    { tern₁ := ternOp
      tern₂ := fun _ b _ ↦ b
      tern₃ := fun _ _ c ↦ c }
  change IsSolution 3 (ThreeTernoid.toMap X) ↔ _
  rw [ThreeTernoid.isSolution_iff]
  constructor
  · intro h x y z t p q
    exact (h x y z t p q).1
  · intro h x y z t p q
    exact ⟨h x y z t p q, rfl, rfl, rfl, rfl, rfl⟩

/-- Characterization of elementary $2$-solutions of the TE. -/
theorem isSolution_elem2_iff (X : Type*) [Ternar X] :
    IsSolution 3 (elem2Map X) ↔
      ∀ x y z t p q : X,
        ternOp (ternOp x y z) (ternOp x t p) q = ternOp x (ternOp y t q) (ternOp z p q) := by
  let _ : ThreeTernoid X :=
    { tern₁ := fun a _ _ ↦ a
      tern₂ := ternOp
      tern₃ := fun _ _ c ↦ c }
  change IsSolution 3 (ThreeTernoid.toMap X) ↔ _
  rw [ThreeTernoid.isSolution_iff]
  constructor
  · intro h x y z t p q
    exact (h x y z t p q).2.2.2.1.symm
  · intro h x y z t p q
    refine ⟨rfl, rfl, rfl, (h x y z t p q).symm, rfl, rfl⟩

/-- Characterization of elementary $3$-solutions of the TE. -/
theorem isSolution_elem3_iff (X : Type*) [Ternar X] :
    IsSolution 3 (elem3Map X) ↔
      ∀ x y z t p q : X,
        ternOp (ternOp x y z) (ternOp x t p) (ternOp y t q) = ternOp y t (ternOp z p q) := by
  let _ : ThreeTernoid X :=
    { tern₁ := fun a _ _ ↦ a
      tern₂ := fun _ b _ ↦ b
      tern₃ := ternOp }
  change IsSolution 3 (ThreeTernoid.toMap X) ↔ _
  rw [ThreeTernoid.isSolution_iff]
  constructor
  · intro h x y z t p q
    exact (h x y z t p q).2.2.2.2.2.symm
  · intro h x y z t p q
    refine ⟨rfl, rfl, rfl, rfl, rfl, (h x y z t p q).symm⟩

/-- Reversal conjugation $P_{13} \circ R \circ P_{13}$ turns `elem1Map` of
$(X, [\cdot,\cdot,\cdot])$ into `elem3Map` of the reversed ternar
$(X, (a, b, c) \mapsto [c, b, a])$. -/
theorem perm13_conj_elem1Map (X : Type*) [inst : Ternar X] :
    let P13 : (Fin 3 → X) → (Fin 3 → X) := fun u ↦ ![u 2, u 1, u 0]
    let rev : Ternar X := ⟨fun a b c ↦ inst.ternOp c b a⟩
    P13 ∘ @elem1Map X inst ∘ P13 = @elem3Map X rev := by
  intro P13 rev
  ext u i
  change P13 (@elem1Map X inst (P13 u)) i = @elem3Map X rev u i
  dsimp only [P13, elem1Map, elem3Map, rev]
  fin_cases i <;> rfl

end Ternar

/-- First tetrahedral $4$-groupoid ($T_1$-groupoid) $(X, \overline{\ast}, \overline{\circ},
\overline{\triangleleft}, \overline{\triangleright})$. -/
class T1Groupoid (X : Type*) where
  /-- Operation $\overline{\ast}$. -/
  star : X → X → X
  /-- Operation $\overline{\circ}$. -/
  circ : X → X → X
  /-- Operation $\overline{\triangleleft}$. -/
  trl : X → X → X
  /-- Operation $\overline{\triangleright}$. -/
  trr : X → X → X
  /-- Compatibility of $\overline{\circ}$ with $\overline{\triangleleft}$. -/
  circ_trl : ∀ x y z : X, circ x y = circ (trl x z) (trl y z)
  /-- Mediality between $\overline{\ast}$ and $\overline{\circ}$. -/
  star_circ_dist : ∀ x y z w : X, star (circ x y) (circ z w) = circ (star x z) (star y w)
  /-- Right distributivity of $\overline{\triangleright}$ with $\overline{\ast}$. -/
  trr_dist : ∀ x y z : X, trr (trr x y) z = trr (trr x z) (star y z)
  /-- Mixed associativity relating $\overline{\ast}, \overline{\triangleleft}$ and
  $\overline{\triangleright}, \overline{\circ}$. -/
  star_trl_eq_trr_circ : ∀ x y z : X, trl (star x y) z = trr x (circ y z)

namespace T1Groupoid

/-- Elementary $1$-map $R(x, y, z) = (x \overline{\triangleright} (y \overline{\circ} z), y, z)$
associated to a $T_1$-groupoid. -/
def elem1Map (X : Type*) [T1Groupoid X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![trr (u 0) (circ (u 1) (u 2)), u 1, u 2]

/-- Every $T_1$-groupoid yields an elementary $1$-solution of the tetrahedron equation. -/
theorem isSolution (X : Type*) [T1Groupoid X] : IsSolution 3 (elem1Map X) := by
  let _ : Ternar X := ⟨fun x y z ↦ trr x (circ y z)⟩
  change IsSolution 3 (Ternar.elem1Map X)
  rw [Ternar.isSolution_elem1_iff]
  intro x y z t p q
  exact show trr (trr x (circ t p)) (circ (trr y (circ t q)) (trr z (circ p q))) =
      trr (trr x (circ y z)) (circ t p) by
    rw [← star_trl_eq_trr_circ y t q, ← star_trl_eq_trr_circ z p q, ← circ_trl,
      ← star_circ_dist, ← trr_dist]

end T1Groupoid

/-- Reduced $T_1$-groupoid $(X, \overline{\ast}, \overline{\circ})$. -/
class ReducedT1Groupoid (X : Type*) where
  /-- Operation $\overline{\ast}$. -/
  star : X → X → X
  /-- Operation $\overline{\circ}$. -/
  circ : X → X → X
  /-- Self-distributivity for $\overline{\circ}$. -/
  circ_self_dist : ∀ x y z : X, circ x y = circ (circ x z) (circ y z)
  /-- Right self-distributivity for $\overline{\ast}$. -/
  star_self_dist : ∀ x y z : X, star (star x y) z = star (star x z) (star y z)
  /-- Mediality between $\overline{\ast}$ and $\overline{\circ}$. -/
  star_circ_dist : ∀ x y z w : X, star (circ x y) (circ z w) = circ (star x z) (star y w)

namespace ReducedT1Groupoid

/-- Elementary $1$-map $R(x, y, z) = (x \overline{\ast} (y \overline{\circ} z), y, z)$
associated to a reduced $T_1$-groupoid. -/
def elem1Map (X : Type*) [ReducedT1Groupoid X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![star (u 0) (circ (u 1) (u 2)), u 1, u 2]

/-- Every reduced $T_1$-groupoid yields an elementary $1$-solution of the tetrahedron equation. -/
theorem isSolution (X : Type*) [ReducedT1Groupoid X] : IsSolution 3 (elem1Map X) := by
  let _ : Ternar X := ⟨fun x y z ↦ star x (circ y z)⟩
  change IsSolution 3 (Ternar.elem1Map X)
  rw [Ternar.isSolution_elem1_iff]
  intro x y z t p q
  exact show star (star x (circ t p)) (circ (star y (circ t q)) (star z (circ p q))) =
      star (star x (circ y z)) (circ t p) by
    rw [← star_circ_dist, ← circ_self_dist t p q, ← star_self_dist]

/-- Any `T1Groupoid` in which `star = trr` and `trl = circ` yields a `ReducedT1Groupoid` by
forgetting `trl` and `trr`. -/
@[instance_reducible]
def ofT1Groupoid (X : Type*) [T1Groupoid X]
    (h1 : ∀ x y : X, T1Groupoid.star x y = T1Groupoid.trr x y)
    (h2 : ∀ x y : X, T1Groupoid.trl x y = T1Groupoid.circ x y) :
    ReducedT1Groupoid X where
  star := T1Groupoid.star
  circ := T1Groupoid.circ
  circ_self_dist x y z := by rw [← h2 x z, ← h2 y z, T1Groupoid.circ_trl]
  star_self_dist x y z := by
    rw [h1 x y, h1 (T1Groupoid.trr x y) z, h1 x z, h1 (T1Groupoid.trr x z) (T1Groupoid.star y z)]
    exact T1Groupoid.trr_dist x y z
  star_circ_dist := T1Groupoid.star_circ_dist

end ReducedT1Groupoid

/-- Second tetrahedral $4$-groupoid ($T_2$-groupoid)
$(X, \ast, \circ, \triangleleft, \triangleright)$. -/
class T2Groupoid (X : Type*) where
  /-- Operation $\ast$. -/
  star : X → X → X
  /-- Operation $\circ$. -/
  circ : X → X → X
  /-- Operation $\triangleleft$. -/
  trl : X → X → X
  /-- Operation $\triangleright$. -/
  trr : X → X → X
  /-- Left distributivity of $\triangleright$ over $\ast$. -/
  trr_star_dist : ∀ x y z : X, trr x (star y z) = star (trr x y) (trr x z)
  /-- Right distributivity of $\triangleleft$ over $\circ$. -/
  circ_trl_dist : ∀ x y z : X, trl (circ x y) z = circ (trl x z) (trl y z)
  /-- Mediality between $\ast$ and $\circ$. -/
  star_circ_dist : ∀ x y z w : X, circ (star x y) (star z w) = star (circ x z) (circ y w)
  /-- Mixed associativity between $\triangleright$ and $\triangleleft$. -/
  trr_trl_assoc : ∀ x y z : X, trl (trr x y) z = trr x (trl y z)
  /-- Mixed associativity relating $\ast, \triangleleft$ and $\triangleright, \circ$. -/
  star_trl_eq_trr_circ : ∀ x y z : X, trl (star x y) z = trr x (circ y z)

namespace T2Groupoid

/-- Elementary $2$-map $R(x, y, z) = (x, x \triangleright (y \circ z), z)$
associated to a $T_2$-groupoid. -/
def elem2Map (X : Type*) [T2Groupoid X] : (Fin 3 → X) → (Fin 3 → X) :=
  fun u ↦ ![u 0, trr (u 0) (circ (u 1) (u 2)), u 2]

/-- Every $T_2$-groupoid yields an elementary $2$-solution of the tetrahedron equation. -/
theorem isSolution (X : Type*) [T2Groupoid X] : IsSolution 3 (elem2Map X) := by
  let _ : Ternar X := ⟨fun x y z ↦ trr x (circ y z)⟩
  change IsSolution 3 (Ternar.elem2Map X)
  rw [Ternar.isSolution_elem2_iff]
  intro x y z t p q
  exact show trr (trr x (circ y z)) (circ (trr x (circ t p)) q) =
      trr x (circ (trr y (circ t q)) (trr z (circ p q))) by
    calc trr (trr x (circ y z)) (circ (trr x (circ t p)) q)
        = trl (star (trr x (circ y z)) (trr x (circ t p))) q :=
          (star_trl_eq_trr_circ _ _ _).symm
      _ = trl (trr x (star (circ y z) (circ t p))) q := by rw [← trr_star_dist]
      _ = trr x (trl (star (circ y z) (circ t p)) q) := trr_trl_assoc _ _ _
      _ = trr x (trl (circ (star y t) (star z p)) q) := by rw [← star_circ_dist]
      _ = trr x (circ (trl (star y t) q) (trl (star z p) q)) := by rw [circ_trl_dist]
      _ = trr x (circ (trr y (circ t q)) (trr z (circ p q))) := by
          rw [star_trl_eq_trr_circ, star_trl_eq_trr_circ]

/-- Constructing a `T2Groupoid` from an elementary $2$-solution `Ternar` $(X, [\cdot,\cdot,\cdot])$,
an idempotent base point $c = [c, c, c]$, and a map $\{\cdot\}$ satisfying
$\{[c,x,c]\} = [c,\{x\},c] = x$, $[\{x\},\{y\},c] = \{[x,y,c]\}$, and
$[c,\{x\},\{y\}] = \{[c,x,y]\}$. -/
@[instance_reducible]
def ofTernar (X : Type*) [Ternar X]
    (hSol : IsSolution 3 (Ternar.elem2Map X))
    (c : X) (hc : Ternar.ternOp c c c = c)
    (br : X → X)
    (hbr_left : ∀ x : X, br (Ternar.ternOp c x c) = x)
    (hbr_cR : ∀ x y : X, Ternar.ternOp (br x) (br y) c = br (Ternar.ternOp x y c))
    (hbr_cL : ∀ x y : X, Ternar.ternOp c (br x) (br y) = br (Ternar.ternOp c x y)) :
    T2Groupoid X := by
  have heq := (Ternar.isSolution_elem2_iff X).mp hSol
  refine
    { star := fun x y ↦ Ternar.ternOp x y c
      circ := fun x y ↦ Ternar.ternOp c x y
      trl := fun x y ↦ Ternar.ternOp c (br x) y
      trr := fun x y ↦ Ternar.ternOp x (br y) c
      trr_star_dist := fun x y z ↦ ?_
      circ_trl_dist := fun x y z ↦ ?_
      star_circ_dist := fun x y z w ↦ ?_
      trr_trl_assoc := fun x y z ↦ ?_
      star_trl_eq_trr_circ := fun x y z ↦ ?_ }
  · calc Ternar.ternOp x (br (Ternar.ternOp y z c)) c
        = Ternar.ternOp x (Ternar.ternOp (br y) (br z) c) (Ternar.ternOp c c c) := by
          rw [hbr_cR, hc]
      _ = Ternar.ternOp (Ternar.ternOp x (br y) c) (Ternar.ternOp x (br z) c) c :=
          (heq x (br y) c (br z) c c).symm
  · calc Ternar.ternOp c (br (Ternar.ternOp c x y)) z
        = Ternar.ternOp (Ternar.ternOp c c c) (Ternar.ternOp c (br x) (br y)) z := by
          rw [hc, hbr_cL]
      _ = Ternar.ternOp c (Ternar.ternOp c (br x) z) (Ternar.ternOp c (br y) z) :=
          heq c c c (br x) (br y) z
  · exact (heq c x z y w c).symm
  · have h1 := hbr_cL (Ternar.ternOp x (br y) c) (Ternar.ternOp c z c)
    have h2 : Ternar.ternOp c (Ternar.ternOp x (br y) c) (Ternar.ternOp c z c) =
        Ternar.ternOp (Ternar.ternOp c x c) (Ternar.ternOp c (br y) z) c :=
      (heq c x c (br y) z c).symm
    calc Ternar.ternOp c (br (Ternar.ternOp x (br y) c)) z
        = Ternar.ternOp c (br (Ternar.ternOp x (br y) c)) (br (Ternar.ternOp c z c)) := by
          rw [hbr_left z]
      _ = br (Ternar.ternOp c (Ternar.ternOp x (br y) c) (Ternar.ternOp c z c)) := h1
      _ = br (Ternar.ternOp (Ternar.ternOp c x c) (Ternar.ternOp c (br y) z) c) := by rw [h2]
      _ = Ternar.ternOp (br (Ternar.ternOp c x c)) (br (Ternar.ternOp c (br y) z)) c :=
          (hbr_cR _ _).symm
      _ = Ternar.ternOp x (br (Ternar.ternOp c (br y) z)) c := by rw [hbr_left x]
  · have h1 := hbr_cL (Ternar.ternOp x y c) (Ternar.ternOp c z c)
    have h2 : Ternar.ternOp c (Ternar.ternOp x y c) (Ternar.ternOp c z c) =
        Ternar.ternOp (Ternar.ternOp c x c) (Ternar.ternOp c y z) c :=
      (heq c x c y z c).symm
    calc Ternar.ternOp c (br (Ternar.ternOp x y c)) z
        = Ternar.ternOp c (br (Ternar.ternOp x y c)) (br (Ternar.ternOp c z c)) := by
          rw [hbr_left z]
      _ = br (Ternar.ternOp c (Ternar.ternOp x y c) (Ternar.ternOp c z c)) := h1
      _ = br (Ternar.ternOp (Ternar.ternOp c x c) (Ternar.ternOp c y z) c) := by rw [h2]
      _ = Ternar.ternOp (br (Ternar.ternOp c x c)) (br (Ternar.ternOp c y z)) c :=
          (hbr_cR _ _).symm
      _ = Ternar.ternOp x (br (Ternar.ternOp c y z)) c := by rw [hbr_left x]

end T2Groupoid

end PaperLib.SimplexEquation
