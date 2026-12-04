module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Lie Algebras, Representations, Subalgebras, and Morphisms

This module develops the foundational algebraic theory of $3$-Lie algebras (Filippov ternary Lie
algebras) over an arbitrary commutative ring $R$ under standard Lean axioms:

1. **Three-Lie algebras (`PaperLib.ThreeLieAlgebra`)**: an $R$-module $G$ equipped with an
   alternating $R$-trilinear bracket `bracket : G [⋀^Fin 3]→ₗ[R] G` satisfying the
   Filippov–Jacobi (fundamental / Nambu) identity:
   `[x₁, x₂, [x₃, x₄, x₅]] = [[x₁, x₂, x₃], x₄, x₅] + [x₃, [x₁, x₂, x₄], x₅]`
   `  + [x₃, x₄, [x₁, x₂, x₅]]`.
2. **Morphisms and isomorphisms (`PaperLib.ThreeLieHom`, `PaperLib.ThreeLieEquiv`)**: $R$-linear
   maps and equivalences preserving the ternary bracket, with composition, identity, and
   `FunLike` / `EquivLike` extensionality.
3. **Subalgebras (`PaperLib.ThreeLieSubalgebra`)**: $R$-submodules closed under the ternary
   bracket, inheriting a canonical `PaperLib.ThreeLieAlgebra` structure and supporting images
   along morphisms.
4. **Representations (`PaperLib.ThreeLieRepresentation`)**: an $R$-module $V$ together with an
   alternating $R$-bilinear action `act : G [⋀^Fin 2]→ₗ[R] Module.End R V` satisfying the two
   Filippov–Kasymov representation identities, together with the trivial representation `trivial`,
   the canonical adjoint representation `adjointRep`, and the lifted action on the second exterior
   power `⋀[R]^2 G`.
5. **Fundamental examples**: the canonical $3$-dimensional $3$-Lie algebra
   `PaperLib.ThreeLieAlgebra.dimThree R` on `Fin 3 → R` with $[e_0, e_1, e_2] = e_1$, and the
   $4$-dimensional simple $3$-Lie algebra `PaperLib.ThreeLieAlgebra.dimFour R` on `Fin 4 → R` with
   $[e_i, e_j, e_k] = \varepsilon_{ijkl} e_l$.

## Main definitions

- `PaperLib.ThreeLieAlgebra`, `PaperLib.ThreeLieAlgebra.br`, `PaperLib.ThreeLieAlgebra.abelian`,
  `PaperLib.ThreeLieAlgebra.leftMulAlt`, `PaperLib.ThreeLieAlgebra.bracketWedge`,
  `PaperLib.ThreeLieAlgebra.adjointRep`, `PaperLib.ThreeLieAlgebra.dimThree`,
  `PaperLib.ThreeLieAlgebra.dimFour`.
- `PaperLib.ThreeLieHom`, `PaperLib.ThreeLieHom.id`, `PaperLib.ThreeLieHom.comp`.
- `PaperLib.ThreeLieEquiv`, `PaperLib.ThreeLieEquiv.toThreeLieHom`,
  `PaperLib.ThreeLieEquiv.refl`, `PaperLib.ThreeLieEquiv.symm`, `PaperLib.ThreeLieEquiv.trans`.
- `PaperLib.ThreeLieSubalgebra`, `PaperLib.ThreeLieSubalgebra.toThreeLieAlgebra`,
  `PaperLib.ThreeLieSubalgebra.map`.
- `PaperLib.ThreeLieRepresentation`, `PaperLib.ThreeLieRepresentation.op`,
  `PaperLib.ThreeLieRepresentation.actWedge`, `PaperLib.ThreeLieRepresentation.trivial`,
  `PaperLib.ThreeLieRepresentation.adjointRep`.

## Main results

- `PaperLib.ThreeLieAlgebra.filippov_jacobi`, `PaperLib.ThreeLieAlgebra.br_swap₁₂`,
  `PaperLib.ThreeLieAlgebra.br_swap₂₃`, `PaperLib.ThreeLieAlgebra.br_swap₁₃`,
  `PaperLib.ThreeLieAlgebra.br_cycle`, `PaperLib.ThreeLieAlgebra.br_self₁₂`,
  `PaperLib.ThreeLieAlgebra.br_self₂₃`, `PaperLib.ThreeLieAlgebra.br_self₁₃`,
  `PaperLib.ThreeLieAlgebra.bracketWedge_br`.
- `PaperLib.ThreeLieRepresentation.op_comp_op`, `PaperLib.ThreeLieRepresentation.op_bracket`,
  `PaperLib.ThreeLieRepresentation.op_swap`, `PaperLib.ThreeLieRepresentation.actWedge_op`,
  `PaperLib.ThreeLieRepresentation.trivial_op`, `PaperLib.ThreeLieRepresentation.adjointRep_op`.
- `PaperLib.ThreeLieAlgebra.dimThree_br_apply`, `PaperLib.ThreeLieAlgebra.dimThree_br_basis`,
  `PaperLib.ThreeLieAlgebra.dimThree_br_ne_zero`, `PaperLib.ThreeLieAlgebra.dimFour_br_apply`,
  `PaperLib.ThreeLieAlgebra.dimFour_br_012`, `PaperLib.ThreeLieAlgebra.dimFour_br_123`.

## References

- V. T. Filippov, *n-Lie algebras*, Siberian Mathematical Journal, 1985,
  DOI: `10.1007/bf00969110`.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972,
  DOI: `10.1007/978-1-4612-6398-2`.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Springer, 1984,
  DOI: `10.1007/978-1-4612-1126-6`.
-/

universe u v w u' v'

public section

namespace PaperLib

/-! ### 1. Three-Lie Algebras -/

/-- A $3$-Lie algebra (Filippov ternary Lie algebra) over a commutative ring $R$: an $R$-module
`G` equipped with an alternating $R$-trilinear bracket `bracket : G [⋀^Fin 3]→ₗ[R] G` satisfying
the Filippov–Jacobi (fundamental) identity. -/
@[ext]
structure ThreeLieAlgebra (R : Type u) (G : Type v) [CommRing R] [AddCommGroup G]
    [Module R G] where
  /-- The alternating $R$-trilinear bracket $[\cdot, \cdot, \cdot] : \wedge^3 G \to G$. -/
  bracket : G [⋀^Fin 3]→ₗ[R] G
  /-- The Filippov–Jacobi (fundamental / Nambu) identity:
  $[x_1, x_2, [x_3, x_4, x_5]] = [[x_1, x_2, x_3], x_4, x_5] + [x_3, [x_1, x_2, x_4], x_5]
    + [x_3, x_4, [x_1, x_2, x_5]]$. -/
  filippov_jacobi' : ∀ x₁ x₂ x₃ x₄ x₅ : G,
    bracket ![x₁, x₂, bracket ![x₃, x₄, x₅]] =
      bracket ![bracket ![x₁, x₂, x₃], x₄, x₅] +
      bracket ![x₃, bracket ![x₁, x₂, x₄], x₅] +
      bracket ![x₃, x₄, bracket ![x₁, x₂, x₅]]

namespace ThreeLieAlgebra

section BasicAPI

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Pointwise ternary bracket `L.br x y z = L.bracket ![x, y, z]`. -/
def br (L : ThreeLieAlgebra R G) (x y z : G) : G :=
  L.bracket ![x, y, z]

/-- Definitional unfolding of `PaperLib.ThreeLieAlgebra.br`. -/
theorem br_def (L : ThreeLieAlgebra R G) (x y z : G) :
    L.br x y z = L.bracket ![x, y, z] := by rfl

/-- Evaluating `L.bracket` on `![x, y, z]` gives `L.br x y z`. -/
@[simp, grind =]
theorem bracket_vecCons (L : ThreeLieAlgebra R G) (x y z : G) :
    L.bracket ![x, y, z] = L.br x y z := by rfl

/-- The Filippov–Jacobi identity stated in terms of `PaperLib.ThreeLieAlgebra.br`. -/
theorem filippov_jacobi (L : ThreeLieAlgebra R G) (x₁ x₂ x₃ x₄ x₅ : G) :
    L.br x₁ x₂ (L.br x₃ x₄ x₅) =
      L.br (L.br x₁ x₂ x₃) x₄ x₅ + L.br x₃ (L.br x₁ x₂ x₄) x₅ +
        L.br x₃ x₄ (L.br x₁ x₂ x₅) :=
  L.filippov_jacobi' x₁ x₂ x₃ x₄ x₅

private lemma update_vec3_zero {α : Type*} (x y z w : α) :
    Function.update ![x, y, z] 0 w = ![w, y, z] := by
  ext i; fin_cases i <;> rfl

private lemma update_vec3_one {α : Type*} (x y z w : α) :
    Function.update ![x, y, z] 1 w = ![x, w, z] := by
  ext i; fin_cases i <;> rfl

private lemma update_vec3_two {α : Type*} (x y z w : α) :
    Function.update ![x, y, z] 2 w = ![x, y, w] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem br_add_left (L : ThreeLieAlgebra R G) (x₁ x₂ y z : G) :
    L.br (x₁ + x₂) y z = L.br x₁ y z + L.br x₂ y z := by
  simpa only [br, update_vec3_zero] using L.bracket.map_update_add ![x₁, y, z] 0 x₁ x₂

@[simp, grind =]
theorem br_add_mid (L : ThreeLieAlgebra R G) (x y₁ y₂ z : G) :
    L.br x (y₁ + y₂) z = L.br x y₁ z + L.br x y₂ z := by
  simpa only [br, update_vec3_one] using L.bracket.map_update_add ![x, y₁, z] 1 y₁ y₂

@[simp, grind =]
theorem br_add_right (L : ThreeLieAlgebra R G) (x y z₁ z₂ : G) :
    L.br x y (z₁ + z₂) = L.br x y z₁ + L.br x y z₂ := by
  simpa only [br, update_vec3_two] using L.bracket.map_update_add ![x, y, z₁] 2 z₁ z₂

@[simp, grind =]
theorem br_smul_left (L : ThreeLieAlgebra R G) (r : R) (x y z : G) :
    L.br (r • x) y z = r • L.br x y z := by
  simpa only [br, update_vec3_zero] using L.bracket.map_update_smul ![x, y, z] 0 r x

@[simp, grind =]
theorem br_smul_mid (L : ThreeLieAlgebra R G) (r : R) (x y z : G) :
    L.br x (r • y) z = r • L.br x y z := by
  simpa only [br, update_vec3_one] using L.bracket.map_update_smul ![x, y, z] 1 r y

@[simp, grind =]
theorem br_smul_right (L : ThreeLieAlgebra R G) (r : R) (x y z : G) :
    L.br x y (r • z) = r • L.br x y z := by
  simpa only [br, update_vec3_two] using L.bracket.map_update_smul ![x, y, z] 2 r z

@[simp, grind =]
theorem br_zero_left (L : ThreeLieAlgebra R G) (y z : G) : L.br 0 y z = 0 := by
  simpa [zero_smul] using L.br_smul_left 0 0 y z

@[simp, grind =]
theorem br_zero_mid (L : ThreeLieAlgebra R G) (x z : G) : L.br x 0 z = 0 := by
  simpa [zero_smul] using L.br_smul_mid 0 x 0 z

@[simp, grind =]
theorem br_zero_right (L : ThreeLieAlgebra R G) (x y : G) : L.br x y 0 = 0 := by
  simpa [zero_smul] using L.br_smul_right 0 x y 0

@[simp, grind =]
theorem br_neg_left (L : ThreeLieAlgebra R G) (x y z : G) : L.br (-x) y z = -L.br x y z := by
  simpa using L.br_smul_left (-1) x y z

@[simp, grind =]
theorem br_neg_mid (L : ThreeLieAlgebra R G) (x y z : G) : L.br x (-y) z = -L.br x y z := by
  simpa using L.br_smul_mid (-1) x y z

@[simp, grind =]
theorem br_neg_right (L : ThreeLieAlgebra R G) (x y z : G) : L.br x y (-z) = -L.br x y z := by
  simpa using L.br_smul_right (-1) x y z

@[simp, grind =]
theorem br_sub_left (L : ThreeLieAlgebra R G) (x₁ x₂ y z : G) :
    L.br (x₁ - x₂) y z = L.br x₁ y z - L.br x₂ y z := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem br_sub_mid (L : ThreeLieAlgebra R G) (x y₁ y₂ z : G) :
    L.br x (y₁ - y₂) z = L.br x y₁ z - L.br x y₂ z := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem br_sub_right (L : ThreeLieAlgebra R G) (x y z₁ z₂ : G) :
    L.br x y (z₁ - z₂) = L.br x y z₁ - L.br x y z₂ := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem br_self₁₂ (L : ThreeLieAlgebra R G) (x z : G) : L.br x x z = 0 :=
  L.bracket.map_eq_zero_of_eq ![x, x, z] (i := 0) (j := 1) rfl (by decide)

@[simp, grind =]
theorem br_self₂₃ (L : ThreeLieAlgebra R G) (x y : G) : L.br x y y = 0 :=
  L.bracket.map_eq_zero_of_eq ![x, y, y] (i := 1) (j := 2) rfl (by decide)

@[simp, grind =]
theorem br_self₁₃ (L : ThreeLieAlgebra R G) (x y : G) : L.br x y x = 0 :=
  L.bracket.map_eq_zero_of_eq ![x, y, x] (i := 0) (j := 2) rfl (by decide)

/-- Skew-symmetry of the ternary bracket in the first two arguments. -/
theorem br_swap₁₂ (L : ThreeLieAlgebra R G) (x y z : G) : L.br y x z = -L.br x y z := by
  have h := L.br_self₁₂ (x + y) z
  rw [br_add_left, br_add_mid, br_add_mid, br_self₁₂, br_self₁₂, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Skew-symmetry of the ternary bracket in the last two arguments. -/
theorem br_swap₂₃ (L : ThreeLieAlgebra R G) (x y z : G) : L.br x z y = -L.br x y z := by
  have h := L.br_self₂₃ x (y + z)
  rw [br_add_mid, br_add_right, br_add_right, br_self₂₃, br_self₂₃, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Skew-symmetry of the ternary bracket in the first and third arguments. -/
theorem br_swap₁₃ (L : ThreeLieAlgebra R G) (x y z : G) : L.br z y x = -L.br x y z := by
  have h := L.br_self₁₃ (x + z) y
  rw [br_add_left, br_add_right, br_add_right, br_self₁₃, br_self₁₃, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Cyclic invariance of the ternary bracket: $[y, z, x] = [x, y, z]$. -/
theorem br_cycle (L : ThreeLieAlgebra R G) (x y z : G) : L.br y z x = L.br x y z := by
  rw [br_swap₂₃, br_swap₁₂, neg_neg]

end BasicAPI

/-- The abelian (zero-bracket) $3$-Lie algebra on an $R$-module $G$. -/
def abelian (R : Type u) (G : Type v) [CommRing R] [AddCommGroup G] [Module R G] :
    ThreeLieAlgebra R G where
  bracket := 0
  filippov_jacobi' _ _ _ _ _ := by simp

/-- The ternary bracket of `PaperLib.ThreeLieAlgebra.abelian R G` vanishes identically. -/
@[simp]
theorem abelian_br {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (x y z : G) : (abelian R G).br x y z = 0 := by rfl

section BasicAPI

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- The ternary bracket of $L$ curried as an alternating bilinear map
$G \wedge G \to \mathrm{End}_R(G)$ sending $(x, y) \mapsto [x, y, -]$. -/
def leftMulAlt (L : ThreeLieAlgebra R G) : G [⋀^Fin 2]→ₗ[R] Module.End R G :=
  let h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
  let h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  let m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ G) (Module.End R G) :=
    { toFun := fun v ↦
        { toFun := fun z ↦ L.br (v 0) (v 1) z
          map_add' := fun z₁ z₂ ↦ L.br_add_right _ _ _ _
          map_smul' := fun r z ↦ L.br_smul_right _ _ _ _ }
      map_update_add' := fun v i a b ↦ by
        rcases i with ⟨_ | _ | i, hi⟩
        · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl; rw [hi0]
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Function.update_self,
            Function.update_of_ne h10]
          exact L.br_add_left a b (v 1) z
        · have hi1 : (⟨0 + 1, hi⟩ : Fin 2) = 1 := rfl; rw [hi1]
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Function.update_self,
            Function.update_of_ne h01]
          exact L.br_add_mid (v 0) a b z
        · omega
      map_update_smul' := fun v i r a ↦ by
        rcases i with ⟨_ | _ | i, hi⟩
        · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl; rw [hi0]
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Function.update_self,
            Function.update_of_ne h10]
          exact L.br_smul_left r a (v 1) z
        · have hi1 : (⟨0 + 1, hi⟩ : Fin 2) = 1 := rfl; rw [hi1]
          ext z
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Function.update_self,
            Function.update_of_ne h01]
          exact L.br_smul_mid r (v 0) a z
        · omega }
  AlternatingMap.mk m
    (fun v i j hv hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · ext z; change L.br (v 0) (v 1) z = 0; have hv' : v 0 = v 1 := hv; rw [hv', L.br_self₁₂]
      · ext z; change L.br (v 0) (v 1) z = 0; have hv' : v 1 = v 0 := hv; rw [hv', L.br_self₁₂]
      · exact (hij rfl).elim)

@[simp, grind =]
theorem leftMulAlt_apply (L : ThreeLieAlgebra R G) (x y z : G) :
    L.leftMulAlt ![x, y] z = L.br x y z := by rfl

/-- The linear action of the exterior square $\wedge^2 G$ on $G$ induced by `leftMulAlt`,
extending $(x \wedge y, z) \mapsto [x, y, z]$ linearly to all fundamental elements
$\mathfrak{X} \in \wedge^2 G$. -/
noncomputable def bracketWedge (L : ThreeLieAlgebra R G) :
    (⋀[R]^2 G) →ₗ[R] Module.End R G :=
  exteriorPower.alternatingMapLinearEquiv L.leftMulAlt

/-- Definitional characterization of `PaperLib.ThreeLieAlgebra.bracketWedge`. -/
theorem bracketWedge_def (L : ThreeLieAlgebra R G) :
    L.bracketWedge = exteriorPower.alternatingMapLinearEquiv L.leftMulAlt := by rfl

@[simp, grind =]
theorem bracketWedge_ιMulti (L : ThreeLieAlgebra R G) (x y z : G) :
    L.bracketWedge (exteriorPower.ιMulti R 2 ![x, y]) z = L.br x y z := by
  rw [bracketWedge_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

/-- Every element $\mathfrak{X} \in \wedge^2 G$ acts as a derivation of the ternary bracket:
$[\mathfrak{X}, [z_1, z_2, z_3]] = [[\mathfrak{X}, z_1], z_2, z_3] + [z_1, [\mathfrak{X}, z_2], z_3]
  + [z_1, z_2, [\mathfrak{X}, z_3]]$. -/
theorem bracketWedge_br (L : ThreeLieAlgebra R G) (X : ⋀[R]^2 G) (z₁ z₂ z₃ : G) :
    L.bracketWedge X (L.br z₁ z₂ z₃) =
      L.br (L.bracketWedge X z₁) z₂ z₃ +
      L.br z₁ (L.bracketWedge X z₂) z₃ +
      L.br z₁ z₂ (L.bracketWedge X z₃) := by
  have hmem : X ∈ Submodule.span R
      (Set.range (exteriorPower.ιMulti R 2 : (Fin 2 → G) → ⋀[R]^2 G)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    simp only [bracketWedge_ιMulti]
    exact L.filippov_jacobi (v 0) (v 1) z₁ z₂ z₃
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    simp only [map_add, LinearMap.add_apply, br_add_left, br_add_mid, br_add_right, h₁, h₂]
    abel
  · intro r X₁ _ h₁
    simp only [map_smul, LinearMap.smul_apply, br_smul_left, br_smul_mid, br_smul_right, h₁,
      smul_add]

end BasicAPI

end ThreeLieAlgebra

/-! ### 2. Morphisms and Isomorphisms of $3$-Lie Algebras -/

/-- A morphism of $3$-Lie algebras over $R$: an $R$-linear map preserving the ternary bracket. -/
@[ext]
structure ThreeLieHom {R : Type u} {G : Type v} {G' : Type v'} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
    (L : ThreeLieAlgebra R G) (L' : ThreeLieAlgebra R G') extends G →ₗ[R] G' where
  /-- Preservation of the ternary bracket. -/
  map_br' : ∀ x y z : G, toFun (L.br x y z) = L'.br (toFun x) (toFun y) (toFun z)

namespace ThreeLieHom

variable {R : Type u} {G : Type v} {G' : Type v'} {G'' : Type w} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
  [AddCommGroup G''] [Module R G'']
  {L : ThreeLieAlgebra R G} {L' : ThreeLieAlgebra R G'} {L'' : ThreeLieAlgebra R G''}

instance instFunLike : FunLike (ThreeLieHom L L') G G' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact LinearMap.ext (congrFun h)

instance instLinearMapClass : LinearMapClass (ThreeLieHom L L') R G G' where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =]
theorem coe_toLinearMap (f : ThreeLieHom L L') : (f.toLinearMap : G → G') = f := rfl

@[simp, grind =]
theorem map_br (f : ThreeLieHom L L') (x y z : G) :
    f (L.br x y z) = L'.br (f x) (f y) (f z) :=
  f.map_br' x y z

/-- The identity morphism of a $3$-Lie algebra. -/
def id (L : ThreeLieAlgebra R G) : ThreeLieHom L L where
  toLinearMap := LinearMap.id
  map_br' _ _ _ := rfl

@[simp]
theorem id_apply (x : G) : ThreeLieHom.id L x = x := by rfl

/-- Composition of $3$-Lie algebra morphisms. -/
def comp (g : ThreeLieHom L' L'') (f : ThreeLieHom L L') : ThreeLieHom L L'' where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_br' x y z := by
    change g.toLinearMap (f.toLinearMap (L.br x y z)) =
      L''.br (g.toLinearMap (f.toLinearMap x)) (g.toLinearMap (f.toLinearMap y))
        (g.toLinearMap (f.toLinearMap z))
    rw [coe_toLinearMap, coe_toLinearMap, map_br, map_br]

@[simp]
theorem comp_apply (g : ThreeLieHom L' L'') (f : ThreeLieHom L L') (x : G) :
    (g.comp f) x = g (f x) := by rfl

end ThreeLieHom

/-- An isomorphism of $3$-Lie algebras over $R$: an $R$-linear equivalence preserving the ternary
bracket. -/
@[ext]
structure ThreeLieEquiv {R : Type u} {G : Type v} {G' : Type v'} [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
    (L : ThreeLieAlgebra R G) (L' : ThreeLieAlgebra R G') extends G ≃ₗ[R] G' where
  /-- Preservation of the ternary bracket. -/
  map_br' : ∀ x y z : G, toFun (L.br x y z) = L'.br (toFun x) (toFun y) (toFun z)

namespace ThreeLieEquiv

variable {R : Type u} {G : Type v} {G' : Type v'} {G'' : Type w} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
  [AddCommGroup G''] [Module R G'']
  {L : ThreeLieAlgebra R G} {L' : ThreeLieAlgebra R G'} {L'' : ThreeLieAlgebra R G''}

instance instEquivLike : EquivLike (ThreeLieEquiv L L') G G' where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂
    congr
    exact LinearEquiv.ext (congrFun h₁)

instance instLinearEquivClass : LinearEquivClass (ThreeLieEquiv L L') R G G' where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, grind =]
theorem coe_toLinearEquiv (e : ThreeLieEquiv L L') : (e.toLinearEquiv : G → G') = e := rfl

@[simp, grind =]
theorem map_br (e : ThreeLieEquiv L L') (x y z : G) :
    e (L.br x y z) = L'.br (e x) (e y) (e z) :=
  e.map_br' x y z

/-- Underlying morphism of a $3$-Lie algebra isomorphism. -/
def toThreeLieHom (e : ThreeLieEquiv L L') : ThreeLieHom L L' where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_br' := e.map_br'

@[simp]
theorem toThreeLieHom_apply (e : ThreeLieEquiv L L') (x : G) : e.toThreeLieHom x = e x := by rfl

/-- The identity isomorphism of a $3$-Lie algebra. -/
def refl (L : ThreeLieAlgebra R G) : ThreeLieEquiv L L where
  toLinearEquiv := LinearEquiv.refl R G
  map_br' _ _ _ := rfl

@[simp]
theorem refl_apply (x : G) : ThreeLieEquiv.refl L x = x := by rfl

/-- The inverse of a $3$-Lie algebra isomorphism. -/
def symm (e : ThreeLieEquiv L L') : ThreeLieEquiv L' L where
  toLinearEquiv := e.toLinearEquiv.symm
  map_br' x y z := by
    apply e.toLinearEquiv.injective
    have hx : e.toLinearEquiv (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e.toLinearEquiv (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e.toLinearEquiv (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    change e.toLinearEquiv (e.toLinearEquiv.symm (L'.br x y z)) =
      e.toLinearEquiv (L.br (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
        (e.toLinearEquiv.symm z))
    rw [e.toLinearEquiv.apply_symm_apply, coe_toLinearEquiv, map_br,
      ← coe_toLinearEquiv, hx, hy, hz]

@[simp]
theorem symm_apply_apply (e : ThreeLieEquiv L L') (x : G) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : ThreeLieEquiv L L') (y : G') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of $3$-Lie algebra isomorphisms. -/
def trans (e₁ : ThreeLieEquiv L L') (e₂ : ThreeLieEquiv L' L'') : ThreeLieEquiv L L'' where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_br' x y z := by
    change e₂.toLinearEquiv (e₁.toLinearEquiv (L.br x y z)) =
      L''.br (e₂.toLinearEquiv (e₁.toLinearEquiv x)) (e₂.toLinearEquiv (e₁.toLinearEquiv y))
        (e₂.toLinearEquiv (e₁.toLinearEquiv z))
    rw [coe_toLinearEquiv, coe_toLinearEquiv, map_br, map_br]

@[simp]
theorem trans_apply (e₁ : ThreeLieEquiv L L') (e₂ : ThreeLieEquiv L' L'') (x : G) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

end ThreeLieEquiv

/-! ### 3. Subalgebras of $3$-Lie Algebras -/

/-- A $3$-Lie subalgebra of `L`: an $R$-submodule of $G$ closed under the ternary bracket. -/
@[ext]
structure ThreeLieSubalgebra {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (L : ThreeLieAlgebra R G) where
  /-- The underlying $R$-submodule. -/
  toSubmodule : Submodule R G
  /-- Closure under the ternary bracket. -/
  br_mem' : ∀ {x y z : G}, x ∈ toSubmodule → y ∈ toSubmodule → z ∈ toSubmodule →
    L.br x y z ∈ toSubmodule

namespace ThreeLieSubalgebra

variable {R : Type u} {G : Type v} {G' : Type v'} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
  {L : ThreeLieAlgebra R G} {L' : ThreeLieAlgebra R G'}

instance instSetLike : SetLike (ThreeLieSubalgebra L) G where
  coe S := S.toSubmodule
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂
    congr
    exact SetLike.coe_injective h

@[simp, grind =]
theorem mem_toSubmodule (S : ThreeLieSubalgebra L) (x : G) :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- A $3$-Lie subalgebra is closed under the ternary bracket. -/
theorem br_mem (S : ThreeLieSubalgebra L) {x y z : G}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : L.br x y z ∈ S :=
  S.br_mem' hx hy hz

private def toThreeLieMultilinear (S : ThreeLieSubalgebra L) :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ S.toSubmodule) S.toSubmodule where
  toFun v := ⟨L.br (v 0).1 (v 1).1 (v 2).1, S.br_mem (v 0).2 (v 1).2 (v 2).2⟩
  map_update_add' v i a b := by
    have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
    have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl; rw [hi0]
      apply Subtype.ext
      simp only [Submodule.coe_add, Function.update_self,
        Function.update_of_ne h10, Function.update_of_ne h20]
      exact L.br_add_left a.1 b.1 (v 1).1 (v 2).1
    · have hi1 : (⟨0 + 1, hi⟩ : Fin 3) = 1 := rfl; rw [hi1]
      apply Subtype.ext
      simp only [Submodule.coe_add, Function.update_of_ne h01,
        Function.update_self, Function.update_of_ne h21]
      exact L.br_add_mid (v 0).1 a.1 b.1 (v 2).1
    · have hi2 : (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 := rfl; rw [hi2]
      apply Subtype.ext
      simp only [Submodule.coe_add, Function.update_of_ne h02,
        Function.update_of_ne h12, Function.update_self]
      exact L.br_add_right (v 0).1 (v 1).1 a.1 b.1
    · omega
  map_update_smul' v i r a := by
    have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)
    have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl; rw [hi0]
      apply Subtype.ext
      simp only [Submodule.coe_smul, Function.update_self,
        Function.update_of_ne h10, Function.update_of_ne h20]
      exact L.br_smul_left r a.1 (v 1).1 (v 2).1
    · have hi1 : (⟨0 + 1, hi⟩ : Fin 3) = 1 := rfl; rw [hi1]
      apply Subtype.ext
      simp only [Submodule.coe_smul, Function.update_of_ne h01,
        Function.update_self, Function.update_of_ne h21]
      exact L.br_smul_mid r (v 0).1 a.1 (v 2).1
    · have hi2 : (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 := rfl; rw [hi2]
      apply Subtype.ext
      simp only [Submodule.coe_smul, Function.update_of_ne h02,
        Function.update_of_ne h12, Function.update_self]
      exact L.br_smul_right r (v 0).1 (v 1).1 a.1
    · omega

/-- The induced $3$-Lie algebra structure on a $3$-Lie subalgebra `S`. -/
def toThreeLieAlgebra (S : ThreeLieSubalgebra L) : ThreeLieAlgebra R S.toSubmodule where
  bracket :=
    AlternatingMap.mk (toThreeLieMultilinear S)
      (fun v i j hv hij ↦ Subtype.ext <| by
        have h : (v i : G) = (v j : G) := congrArg Subtype.val hv
        change L.br (v 0).1 (v 1).1 (v 2).1 = 0
        rw [ThreeLieAlgebra.br_def]
        have hv' : ![((v 0 : S.toSubmodule) : G), ((v 1 : S.toSubmodule) : G),
            ((v 2 : S.toSubmodule) : G)] = fun k ↦ (v k).1 := by
          ext k; fin_cases k <;> rfl
        rw [hv']
        exact L.bracket.map_eq_zero_of_eq (fun k ↦ (v k).1) h hij)
  filippov_jacobi' x₁ x₂ x₃ x₄ x₅ := Subtype.ext <|
    L.filippov_jacobi x₁.1 x₂.1 x₃.1 x₄.1 x₅.1

@[simp, grind =]
theorem toThreeLieAlgebra_br_val (S : ThreeLieSubalgebra L) (x y z : S.toSubmodule) :
    (S.toThreeLieAlgebra.br x y z : G) = L.br x.1 y.1 z.1 := by rfl

/-- The image of a $3$-Lie subalgebra under a $3$-Lie algebra morphism is a $3$-Lie subalgebra. -/
def map (f : ThreeLieHom L L') (S : ThreeLieSubalgebra L) : ThreeLieSubalgebra L' where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  br_mem' := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨L.br x y z, S.br_mem hx hy hz, f.map_br x y z⟩

@[simp, grind =]
theorem mem_map (f : ThreeLieHom L L') (S : ThreeLieSubalgebra L) (y : G') :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

end ThreeLieSubalgebra

/-! ### 4. Representations of $3$-Lie Algebras -/

/-- A representation (module) of a $3$-Lie algebra `L` over $R$ on an $R$-module `V`:
an alternating $R$-bilinear map `act : G [⋀^Fin 2]→ₗ[R] Module.End R V` satisfying the two
Filippov–Kasymov representation identities:
1. $\rho(x_1, x_2)\rho(x_3, x_4) = \rho([x_1, x_2, x_3], x_4) + \rho(x_3, [x_1, x_2, x_4])
     + \rho(x_3, x_4)\rho(x_1, x_2)$,
2. $\rho([x_1, x_2, x_3], x_4) = \rho(x_1, x_2)\rho(x_3, x_4) + \rho(x_2, x_3)\rho(x_1, x_4)
     + \rho(x_3, x_1)\rho(x_2, x_4)$. -/
@[ext]
structure ThreeLieRepresentation {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G]
    [Module R G] (L : ThreeLieAlgebra R G) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- The alternating $R$-bilinear action $\rho : \wedge^2 G \to \mathrm{End}_R(V)$. -/
  act : G [⋀^Fin 2]→ₗ[R] Module.End R V
  /-- First representation identity (commutator law). -/
  act_comp_act' : ∀ x₁ x₂ x₃ x₄ : G, ∀ v : V,
    act ![x₁, x₂] (act ![x₃, x₄] v) =
      act ![L.br x₁ x₂ x₃, x₄] v + act ![x₃, L.br x₁ x₂ x₄] v +
        act ![x₃, x₄] (act ![x₁, x₂] v)
  /-- Second representation identity (cyclic bracket law). -/
  act_bracket' : ∀ x₁ x₂ x₃ x₄ : G, ∀ v : V,
    act ![L.br x₁ x₂ x₃, x₄] v =
      act ![x₁, x₂] (act ![x₃, x₄] v) + act ![x₂, x₃] (act ![x₁, x₄] v) +
        act ![x₃, x₁] (act ![x₂, x₄] v)

namespace ThreeLieRepresentation

section BasicAPI

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R]
  [AddCommGroup G] [Module R G] [AddCommGroup V] [Module R V]
  {L : ThreeLieAlgebra R G}

/-- Pointwise evaluation `ρ.op x y v = ρ.act ![x, y] v`. -/
def op (ρ : ThreeLieRepresentation L V) (x y : G) : Module.End R V :=
  ρ.act ![x, y]

/-- Definitional unfolding of `PaperLib.ThreeLieRepresentation.op`. -/
theorem op_def (ρ : ThreeLieRepresentation L V) (x y : G) :
    ρ.op x y = ρ.act ![x, y] := by rfl

@[simp, grind =]
theorem act_vecCons (ρ : ThreeLieRepresentation L V) (x y : G) :
    ρ.act ![x, y] = ρ.op x y := by rfl

/-- First representation identity in terms of `PaperLib.ThreeLieRepresentation.op`. -/
theorem op_comp_op (ρ : ThreeLieRepresentation L V) (x₁ x₂ x₃ x₄ : G) (v : V) :
    ρ.op x₁ x₂ (ρ.op x₃ x₄ v) =
      ρ.op (L.br x₁ x₂ x₃) x₄ v + ρ.op x₃ (L.br x₁ x₂ x₄) v +
        ρ.op x₃ x₄ (ρ.op x₁ x₂ v) :=
  ρ.act_comp_act' x₁ x₂ x₃ x₄ v

/-- Second representation identity in terms of `PaperLib.ThreeLieRepresentation.op`. -/
theorem op_bracket (ρ : ThreeLieRepresentation L V) (x₁ x₂ x₃ x₄ : G) (v : V) :
    ρ.op (L.br x₁ x₂ x₃) x₄ v =
      ρ.op x₁ x₂ (ρ.op x₃ x₄ v) + ρ.op x₂ x₃ (ρ.op x₁ x₄ v) +
        ρ.op x₃ x₁ (ρ.op x₂ x₄ v) :=
  ρ.act_bracket' x₁ x₂ x₃ x₄ v

private lemma update_vec2_zero {α : Type*} (x y w : α) :
    Function.update ![x, y] 0 w = ![w, y] := by
  ext i; fin_cases i <;> rfl

private lemma update_vec2_one {α : Type*} (x y w : α) :
    Function.update ![x, y] 1 w = ![x, w] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem op_add_left (ρ : ThreeLieRepresentation L V) (x₁ x₂ y : G) (v : V) :
    ρ.op (x₁ + x₂) y v = ρ.op x₁ y v + ρ.op x₂ y v := by
  have h := ρ.act.map_update_add ![x₁, y] 0 x₁ x₂
  simp only [update_vec2_zero] at h
  exact congrArg (fun f : Module.End R V ↦ f v) h

@[simp, grind =]
theorem op_add_right (ρ : ThreeLieRepresentation L V) (x y₁ y₂ : G) (v : V) :
    ρ.op x (y₁ + y₂) v = ρ.op x y₁ v + ρ.op x y₂ v := by
  have h := ρ.act.map_update_add ![x, y₁] 1 y₁ y₂
  simp only [update_vec2_one] at h
  exact congrArg (fun f : Module.End R V ↦ f v) h

@[simp, grind =]
theorem op_smul_left (ρ : ThreeLieRepresentation L V) (r : R) (x y : G) (v : V) :
    ρ.op (r • x) y v = r • ρ.op x y v := by
  have h := ρ.act.map_update_smul ![x, y] 0 r x
  simp only [update_vec2_zero] at h
  exact congrArg (fun f : Module.End R V ↦ f v) h

@[simp, grind =]
theorem op_smul_right (ρ : ThreeLieRepresentation L V) (r : R) (x y : G) (v : V) :
    ρ.op x (r • y) v = r • ρ.op x y v := by
  have h := ρ.act.map_update_smul ![x, y] 1 r y
  simp only [update_vec2_one] at h
  exact congrArg (fun f : Module.End R V ↦ f v) h

@[simp, grind =]
theorem op_zero_left (ρ : ThreeLieRepresentation L V) (y : G) (v : V) : ρ.op 0 y v = 0 := by
  simpa [zero_smul] using ρ.op_smul_left 0 0 y v

@[simp, grind =]
theorem op_zero_right (ρ : ThreeLieRepresentation L V) (x : G) (v : V) : ρ.op x 0 v = 0 := by
  simpa [zero_smul] using ρ.op_smul_right 0 x 0 v

@[simp, grind =]
theorem op_neg_left (ρ : ThreeLieRepresentation L V) (x y : G) (v : V) :
    ρ.op (-x) y v = -ρ.op x y v := by
  simpa using ρ.op_smul_left (-1) x y v

@[simp, grind =]
theorem op_neg_right (ρ : ThreeLieRepresentation L V) (x y : G) (v : V) :
    ρ.op x (-y) v = -ρ.op x y v := by
  simpa using ρ.op_smul_right (-1) x y v

@[simp, grind =]
theorem op_sub_left (ρ : ThreeLieRepresentation L V) (x₁ x₂ y : G) (v : V) :
    ρ.op (x₁ - x₂) y v = ρ.op x₁ y v - ρ.op x₂ y v := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem op_sub_right (ρ : ThreeLieRepresentation L V) (x y₁ y₂ : G) (v : V) :
    ρ.op x (y₁ - y₂) v = ρ.op x y₁ v - ρ.op x y₂ v := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem op_self (ρ : ThreeLieRepresentation L V) (x : G) (v : V) : ρ.op x x v = 0 := by
  have h := ρ.act.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  exact congrArg (fun f : Module.End R V ↦ f v) h

/-- Skew-symmetry of the representation action: $\rho(y, x) v = -\rho(x, y) v$. -/
theorem op_swap (ρ : ThreeLieRepresentation L V) (x y : G) (v : V) :
    ρ.op y x v = -ρ.op x y v := by
  have h := ρ.op_self (x + y) v
  rw [op_add_left, op_add_right, op_add_right, op_self, op_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The canonical action of $\wedge^2 G$ on $V$ lifting `ρ.act` via the universal property of the
second exterior power. -/
noncomputable def actWedge (ρ : ThreeLieRepresentation L V) :
    (⋀[R]^2 G) →ₗ[R] Module.End R V :=
  exteriorPower.alternatingMapLinearEquiv ρ.act

/-- Definitional characterization of `PaperLib.ThreeLieRepresentation.actWedge`. -/
theorem actWedge_def (ρ : ThreeLieRepresentation L V) :
    ρ.actWedge = exteriorPower.alternatingMapLinearEquiv ρ.act := by rfl

@[simp, grind =]
theorem actWedge_ιMulti (ρ : ThreeLieRepresentation L V) (x y : G) (v : V) :
    ρ.actWedge (exteriorPower.ιMulti R 2 ![x, y]) v = ρ.op x y v := by
  rw [actWedge_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

/-- Commutator identity for `actWedge`:
$\rho(\mathfrak{X})(\rho(z_1, z_2) v) = \rho([\mathfrak{X}, z_1], z_2) v
  + \rho(z_1, [\mathfrak{X}, z_2]) v + \rho(z_1, z_2)(\rho(\mathfrak{X}) v)$. -/
theorem actWedge_op (ρ : ThreeLieRepresentation L V) (X : ⋀[R]^2 G) (z₁ z₂ : G) (v : V) :
    ρ.actWedge X (ρ.op z₁ z₂ v) =
      ρ.op (L.bracketWedge X z₁) z₂ v + ρ.op z₁ (L.bracketWedge X z₂) v +
        ρ.op z₁ z₂ (ρ.actWedge X v) := by
  have hmem : X ∈ Submodule.span R
      (Set.range (exteriorPower.ιMulti R 2 : (Fin 2 → G) → ⋀[R]^2 G)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨w, rfl⟩
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw]
    simp only [actWedge_ιMulti, ThreeLieAlgebra.bracketWedge_ιMulti]
    exact ρ.op_comp_op (w 0) (w 1) z₁ z₂ v
  · simp
  · intro X₁ X₂ _ _ h₁ h₂
    simp only [map_add, LinearMap.add_apply, op_add_left, op_add_right, h₁, h₂]
    abel
  · intro r X₁ _ h₁
    simp only [map_smul, LinearMap.smul_apply, op_smul_left, op_smul_right, h₁, smul_add]

end BasicAPI

/-- The trivial representation of `L` on any $R$-module `V`. -/
def trivial {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (L : ThreeLieAlgebra R G) (V : Type w) [AddCommGroup V] [Module R V] :
    ThreeLieRepresentation L V where
  act := 0
  act_comp_act' _ _ _ _ _ := by simp
  act_bracket' _ _ _ _ _ := by simp

/-- The trivial representation acts as zero on all elements. -/
@[simp, grind =]
theorem trivial_op {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]
    (L : ThreeLieAlgebra R G) (V : Type w) [AddCommGroup V] [Module R V]
    (x y : G) (v : V) :
    (trivial L V).op x y v = 0 := by rfl

section BasicAPI

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- The adjoint representation of a $3$-Lie algebra `L` on itself, given by
$\mathrm{ad}(x, y)(z) = [x, y, z]$. -/
def adjointRep (L : ThreeLieAlgebra R G) : ThreeLieRepresentation L G where
  act := L.leftMulAlt
  act_comp_act' x₁ x₂ x₃ x₄ z := by
    simpa only [ThreeLieAlgebra.leftMulAlt_apply] using L.filippov_jacobi x₁ x₂ x₃ x₄ z
  act_bracket' x₁ x₂ x₃ x₄ z := by
    simp only [ThreeLieAlgebra.leftMulAlt_apply]
    have h := L.filippov_jacobi x₄ z x₁ x₂ x₃
    have h1 : L.br (L.br x₁ x₂ x₃) x₄ z = L.br x₄ z (L.br x₁ x₂ x₃) :=
      (L.br_cycle (L.br x₁ x₂ x₃) x₄ z).symm
    have h2 : L.br (L.br x₄ z x₁) x₂ x₃ = L.br x₂ x₃ (L.br x₁ x₄ z) := by
      rw [← L.br_cycle x₁ x₄ z, ← L.br_cycle (L.br x₄ z x₁) x₂ x₃]
    have h3 : L.br x₁ (L.br x₄ z x₂) x₃ = L.br x₃ x₁ (L.br x₂ x₄ z) := by
      rw [← L.br_cycle x₂ x₄ z, ← L.br_cycle x₃ x₁ (L.br x₄ z x₂)]
    have h4 : L.br x₁ x₂ (L.br x₄ z x₃) = L.br x₁ x₂ (L.br x₃ x₄ z) := by
      rw [← L.br_cycle x₃ x₄ z]
    rw [h1, h, h2, h3, h4]
    abel

end BasicAPI

end ThreeLieRepresentation

/-- The adjoint representation of a $3$-Lie algebra `L` on itself, given by
$\mathrm{ad}(x, y)(z) = [x, y, z]$. -/
abbrev ThreeLieAlgebra.adjointRep {R : Type u} {G : Type v} [CommRing R]
    [AddCommGroup G] [Module R G] (L : ThreeLieAlgebra R G) :
    ThreeLieRepresentation L G :=
  ThreeLieRepresentation.adjointRep L

@[simp, grind =]
theorem ThreeLieRepresentation.adjointRep_op {R : Type u} {G : Type v} [CommRing R]
    [AddCommGroup G] [Module R G] (L : ThreeLieAlgebra R G) (x y z : G) :
    (ThreeLieRepresentation.adjointRep L).op x y z = L.br x y z := by rfl

/-! ### 5. Concrete Non-Degenerate $3$-Lie Algebra Examples -/

namespace ThreeLieAlgebra

section ConcreteExamples

variable (R : Type u) [CommRing R]

private theorem cross4_alt (v : Fin 3 → Fin 4 → R) {i j : Fin 3}
    (hv : v i = v j) (hij : i ≠ j) (k : Fin 4) :
    (match k with
      | 0 =>
        -(v 0 1 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
          v 0 2 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) +
          v 0 3 * (v 1 1 * v 2 2 - v 1 2 * v 2 1))
      | 1 =>
        v 0 0 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
        v 0 2 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
        v 0 3 * (v 1 0 * v 2 2 - v 1 2 * v 2 0)
      | 2 =>
        -(v 0 0 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) -
          v 0 1 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
          v 0 3 * (v 1 0 * v 2 1 - v 1 1 * v 2 0))
      | 3 =>
        v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
        v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
        v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)) = 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all <;> ring

private theorem cross4_jacobi (f : (Fin 3 → Fin 4 → R) → Fin 4 → R)
    (hf : ∀ v i, f v i = match i with
      | 0 =>
        -(v 0 1 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
          v 0 2 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) +
          v 0 3 * (v 1 1 * v 2 2 - v 1 2 * v 2 1))
      | 1 =>
        v 0 0 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
        v 0 2 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
        v 0 3 * (v 1 0 * v 2 2 - v 1 2 * v 2 0)
      | 2 =>
        -(v 0 0 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) -
          v 0 1 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
          v 0 3 * (v 1 0 * v 2 1 - v 1 1 * v 2 0))
      | 3 =>
        v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
        v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
        v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0))
    (x₁ x₂ x₃ x₄ x₅ : Fin 4 → R) (k : Fin 4) :
    f ![x₁, x₂, f ![x₃, x₄, x₅]] k =
      f ![f ![x₁, x₂, x₃], x₄, x₅] k +
      f ![x₃, f ![x₁, x₂, x₄], x₅] k +
      f ![x₃, x₄, f ![x₁, x₂, x₅]] k := by
  fin_cases k <;> simp [hf] <;> ring

private def dimThreeMultilinear :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ Fin 3 → R) (Fin 3 → R) where
  toFun v i :=
    if i = 1 then
      v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
      v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
      v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)
    else 0
  map_update_add' v k a b := by
    have h00 (x : Fin 3 → R) : Function.update v 0 x 0 = x := Function.update_self 0 x v
    have h01 (x : Fin 3 → R) : Function.update v 0 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)) x v
    have h02 (x : Fin 3 → R) : Function.update v 0 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)) x v
    have h10 (x : Fin 3 → R) : Function.update v 1 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) x v
    have h11 (x : Fin 3 → R) : Function.update v 1 x 1 = x := Function.update_self 1 x v
    have h12 (x : Fin 3 → R) : Function.update v 1 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)) x v
    have h20 (x : Fin 3 → R) : Function.update v 2 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)) x v
    have h21 (x : Fin 3 → R) : Function.update v 2 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) x v
    have h22 (x : Fin 3 → R) : Function.update v 2 x 2 = x := Function.update_self 2 x v
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl; rw [hk0]
      funext i; dsimp only [Pi.add_apply]; rw [h00, h01, h02, h00, h01, h02, h00, h01, h02]
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
    · have hk1 : (⟨0 + 1, hk⟩ : Fin 3) = 1 := rfl; rw [hk1]
      funext i; dsimp only [Pi.add_apply]; rw [h10, h11, h12, h10, h11, h12, h10, h11, h12]
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
    · have hk2 : (⟨0 + 1 + 1, hk⟩ : Fin 3) = 2 := rfl; rw [hk2]
      funext i; dsimp only [Pi.add_apply]; rw [h20, h21, h22, h20, h21, h22, h20, h21, h22]
      split_ifs <;> (try simp only [Pi.add_apply]) <;> ring
    · omega
  map_update_smul' v k r a := by
    have h00 (x : Fin 3 → R) : Function.update v 0 x 0 = x := Function.update_self 0 x v
    have h01 (x : Fin 3 → R) : Function.update v 0 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)) x v
    have h02 (x : Fin 3 → R) : Function.update v 0 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)) x v
    have h10 (x : Fin 3 → R) : Function.update v 1 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) x v
    have h11 (x : Fin 3 → R) : Function.update v 1 x 1 = x := Function.update_self 1 x v
    have h12 (x : Fin 3 → R) : Function.update v 1 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)) x v
    have h20 (x : Fin 3 → R) : Function.update v 2 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)) x v
    have h21 (x : Fin 3 → R) : Function.update v 2 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) x v
    have h22 (x : Fin 3 → R) : Function.update v 2 x 2 = x := Function.update_self 2 x v
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl; rw [hk0]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h00, h01, h02, h00, h01, h02]
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
    · have hk1 : (⟨0 + 1, hk⟩ : Fin 3) = 1 := rfl; rw [hk1]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h10, h11, h12, h10, h11, h12]
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
    · have hk2 : (⟨0 + 1 + 1, hk⟩ : Fin 3) = 2 := rfl; rw [hk2]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h20, h21, h22, h20, h21, h22]
      split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul]) <;> ring
    · omega

/-- The $3$-dimensional $3$-Lie algebra on `Fin 3 → R` with basis $\{e_0, e_1, e_2\}$ and
unique nonzero bracket $[e_0, e_1, e_2] = e_1$ (extended via the $3 \times 3$ determinant). -/
def dimThree : ThreeLieAlgebra R (Fin 3 → R) where
  bracket :=
    AlternatingMap.mk (dimThreeMultilinear R)
      (fun v i j hv hij ↦ by
        funext k
        dsimp only [dimThreeMultilinear, MultilinearMap.coe_mk, Pi.zero_apply]
        split_ifs
        · fin_cases i <;> fin_cases j <;> simp_all <;> ring
        · rfl)
  filippov_jacobi' x₁ x₂ x₃ x₄ x₅ := by
    have hb0 (a b c : Fin 3 → R) : dimThreeMultilinear R ![a, b, c] 0 = 0 := rfl
    have hb2 (a b c : Fin 3 → R) : dimThreeMultilinear R ![a, b, c] 2 = 0 := rfl
    have hb1 (a b c : Fin 3 → R) : dimThreeMultilinear R ![a, b, c] 1 =
        a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
          a 2 * (b 0 * c 1 - b 1 * c 0) := rfl
    funext i
    change dimThreeMultilinear R ![x₁, x₂, dimThreeMultilinear R ![x₃, x₄, x₅]] i =
      dimThreeMultilinear R ![dimThreeMultilinear R ![x₁, x₂, x₃], x₄, x₅] i +
      dimThreeMultilinear R ![x₃, dimThreeMultilinear R ![x₁, x₂, x₄], x₅] i +
      dimThreeMultilinear R ![x₃, x₄, dimThreeMultilinear R ![x₁, x₂, x₅]] i
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have hi0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl
      rw [hi0, hb0, hb0, hb0, hb0]; ring
    · change dimThreeMultilinear R ![x₁, x₂, dimThreeMultilinear R ![x₃, x₄, x₅]] 1 =
        dimThreeMultilinear R ![dimThreeMultilinear R ![x₁, x₂, x₃], x₄, x₅] 1 +
        dimThreeMultilinear R ![x₃, dimThreeMultilinear R ![x₁, x₂, x₄], x₅] 1 +
        dimThreeMultilinear R ![x₃, x₄, dimThreeMultilinear R ![x₁, x₂, x₅]] 1
      simp only [hb0, hb1, hb2]
      ring
    · have hi2 : (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 := rfl
      rw [hi2, hb2, hb2, hb2, hb2]; ring
    · omega

/-- Coordinate formula for the ternary bracket of `PaperLib.ThreeLieAlgebra.dimThree R`. -/
@[simp, grind =]
theorem dimThree_br_apply (x y z : Fin 3 → R) (i : Fin 3) :
    (dimThree R).br x y z i =
      if i = 1 then
        x 0 * (y 1 * z 2 - y 2 * z 1) -
        x 1 * (y 0 * z 2 - y 2 * z 0) +
        x 2 * (y 0 * z 1 - y 1 * z 0)
      else 0 := by rfl

/-- On the standard basis of `dimThree R`, $[e_0, e_1, e_2] = e_1$. -/
theorem dimThree_br_basis :
    (dimThree R).br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) = Pi.single 1 1 := by
  funext i; fin_cases i <;> simp

private def dimFourMultilinear :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ Fin 4 → R) (Fin 4 → R) where
  toFun v i :=
    match i with
    | 0 =>
      -(v 0 1 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
        v 0 2 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) +
        v 0 3 * (v 1 1 * v 2 2 - v 1 2 * v 2 1))
    | 1 =>
      v 0 0 * (v 1 2 * v 2 3 - v 1 3 * v 2 2) -
      v 0 2 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
      v 0 3 * (v 1 0 * v 2 2 - v 1 2 * v 2 0)
    | 2 =>
      -(v 0 0 * (v 1 1 * v 2 3 - v 1 3 * v 2 1) -
        v 0 1 * (v 1 0 * v 2 3 - v 1 3 * v 2 0) +
        v 0 3 * (v 1 0 * v 2 1 - v 1 1 * v 2 0))
    | 3 =>
      v 0 0 * (v 1 1 * v 2 2 - v 1 2 * v 2 1) -
      v 0 1 * (v 1 0 * v 2 2 - v 1 2 * v 2 0) +
      v 0 2 * (v 1 0 * v 2 1 - v 1 1 * v 2 0)
  map_update_add' v k a b := by
    have h00 (x : Fin 4 → R) : Function.update v 0 x 0 = x := Function.update_self 0 x v
    have h01 (x : Fin 4 → R) : Function.update v 0 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)) x v
    have h02 (x : Fin 4 → R) : Function.update v 0 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)) x v
    have h10 (x : Fin 4 → R) : Function.update v 1 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) x v
    have h11 (x : Fin 4 → R) : Function.update v 1 x 1 = x := Function.update_self 1 x v
    have h12 (x : Fin 4 → R) : Function.update v 1 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)) x v
    have h20 (x : Fin 4 → R) : Function.update v 2 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)) x v
    have h21 (x : Fin 4 → R) : Function.update v 2 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) x v
    have h22 (x : Fin 4 → R) : Function.update v 2 x 2 = x := Function.update_self 2 x v
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl; rw [hk0]
      funext i; dsimp only [Pi.add_apply]; rw [h00, h01, h02, h00, h01, h02, h00, h01, h02]
      fin_cases i <;> dsimp only [Pi.add_apply] <;> ring
    · have hk1 : (⟨0 + 1, hk⟩ : Fin 3) = 1 := rfl; rw [hk1]
      funext i; dsimp only [Pi.add_apply]; rw [h10, h11, h12, h10, h11, h12, h10, h11, h12]
      fin_cases i <;> dsimp only [Pi.add_apply] <;> ring
    · have hk2 : (⟨0 + 1 + 1, hk⟩ : Fin 3) = 2 := rfl; rw [hk2]
      funext i; dsimp only [Pi.add_apply]; rw [h20, h21, h22, h20, h21, h22, h20, h21, h22]
      fin_cases i <;> dsimp only [Pi.add_apply] <;> ring
    · omega
  map_update_smul' v k r a := by
    have h00 (x : Fin 4 → R) : Function.update v 0 x 0 = x := Function.update_self 0 x v
    have h01 (x : Fin 4 → R) : Function.update v 0 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0)) x v
    have h02 (x : Fin 4 → R) : Function.update v 0 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0)) x v
    have h10 (x : Fin 4 → R) : Function.update v 1 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) x v
    have h11 (x : Fin 4 → R) : Function.update v 1 x 1 = x := Function.update_self 1 x v
    have h12 (x : Fin 4 → R) : Function.update v 1 x 2 = v 2 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 1)) x v
    have h20 (x : Fin 4 → R) : Function.update v 2 x 0 = v 0 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)) x v
    have h21 (x : Fin 4 → R) : Function.update v 2 x 1 = v 1 :=
      Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) x v
    have h22 (x : Fin 4 → R) : Function.update v 2 x 2 = x := Function.update_self 2 x v
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin 3) = 0 := rfl; rw [hk0]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h00, h01, h02, h00, h01, h02]
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring
    · have hk1 : (⟨0 + 1, hk⟩ : Fin 3) = 1 := rfl; rw [hk1]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h10, h11, h12, h10, h11, h12]
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring
    · have hk2 : (⟨0 + 1 + 1, hk⟩ : Fin 3) = 2 := rfl; rw [hk2]
      funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [h20, h21, h22, h20, h21, h22]
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring
    · omega

/-- The $4$-dimensional simple $3$-Lie algebra $A_4$ on `Fin 4 → R` with basis
$\{e_0, e_1, e_2, e_3\}$ and ternary cross-product bracket
$[e_i, e_j, e_k] = \varepsilon_{ijkl} e_l$. -/
def dimFour : ThreeLieAlgebra R (Fin 4 → R) where
  bracket :=
    AlternatingMap.mk (dimFourMultilinear R)
      (fun v _ _ hv hij ↦ funext (cross4_alt R v hv hij))
  filippov_jacobi' x₁ x₂ x₃ x₄ x₅ :=
    funext (cross4_jacobi R _ (fun _ _ ↦ rfl) x₁ x₂ x₃ x₄ x₅)

/-- Coordinate formula for the ternary bracket of `PaperLib.ThreeLieAlgebra.dimFour R`. -/
@[simp, grind =]
theorem dimFour_br_apply (x y z : Fin 4 → R) (i : Fin 4) :
    (dimFour R).br x y z i =
      match i with
      | 0 =>
        -(x 1 * (y 2 * z 3 - y 3 * z 2) -
          x 2 * (y 1 * z 3 - y 3 * z 1) +
          x 3 * (y 1 * z 2 - y 2 * z 1))
      | 1 =>
        x 0 * (y 2 * z 3 - y 3 * z 2) -
        x 2 * (y 0 * z 3 - y 3 * z 0) +
        x 3 * (y 0 * z 2 - y 2 * z 0)
      | 2 =>
        -(x 0 * (y 1 * z 3 - y 3 * z 1) -
          x 1 * (y 0 * z 3 - y 3 * z 0) +
          x 3 * (y 0 * z 1 - y 1 * z 0))
      | 3 =>
        x 0 * (y 1 * z 2 - y 2 * z 1) -
        x 1 * (y 0 * z 2 - y 2 * z 0) +
        x 2 * (y 0 * z 1 - y 1 * z 0) := by rfl

/-- On the standard basis of `dimFour R`, $[e_0, e_1, e_2] = e_3$. -/
@[simp]
theorem dimFour_br_012 :
    (dimFour R).br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) = Pi.single 3 1 := by
  funext i; fin_cases i <;> simp

/-- On the standard basis of `dimFour R`, $[e_1, e_2, e_3] = -e_0$. -/
@[simp]
theorem dimFour_br_123 :
    (dimFour R).br (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1) = -Pi.single 0 1 := by
  funext i; fin_cases i <;> simp

/-- `dimThree R` is non-abelian whenever `R` is nontrivial. -/
theorem dimThree_br_ne_zero [Nontrivial R] :
    (dimThree R).br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) ≠ 0 := by
  rw [dimThree_br_basis]
  intro h
  simpa using congrFun h 1

end ConcreteExamples

end ThreeLieAlgebra

end PaperLib
