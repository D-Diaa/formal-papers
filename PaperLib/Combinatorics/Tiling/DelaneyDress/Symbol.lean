module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional Chamber Complexes, Delaney–Dress Symbols, and Invertible GLUE/SPLIT Operations

This module develops the combinatorial theory of 2-dimensional chamber complexes and
Delaney–Dress symbols (Dress 1987; Dress–Huson 1987; Delgado-Friedrichs 2003;
Blatov–O'Keeffe–Proserpio 2010), including morphisms, isomorphisms, cusp-aware Delaney–Dress
curvature, continuous-family invariance, and mutually inverse `GLUE` and `SPLIT` operations on
`{s₀, s₂}`-invariant chamber subsets. All results are formalized under standard Lean axioms.

## Main declarations

* `PaperLib.ChamberComplex`: a 2-dimensional chamber complex on a chamber set `D`, given by three
  involutions `s₀, s₁, s₂ : Equiv.Perm D` with `s₀ * s₂` involutive (equivalently `s₀` and `s₂`
  commute).
* `PaperLib.ChamberComplex.monodromyGroup`, `PaperLib.ChamberComplex.tileOrbit`,
  `PaperLib.ChamberComplex.edgeOrbit`, `PaperLib.ChamberComplex.vertexOrbit`,
  `PaperLib.ChamberComplex.IsConnected`, `PaperLib.ChamberComplex.IsMirror`:
  monodromy subgroups, tile/edge/vertex chamber orbits, connectedness, and boundary/mirror
  chambers.
* `PaperLib.ChamberHom`, `PaperLib.ChamberEquiv`: structure-preserving chamber morphisms and
  equivalences.
* `PaperLib.DelaneySymbol`: a `PaperLib.ChamberComplex D` decorated with orbit-constant degree
  functions `m₀₁, m₁₂ : D → ℕ` (where `m₁₂ d = 0` canonically encodes an ideal cusp $\infty$)
  satisfying `((s₀ * s₁) ^ m₀₁ d) d = d` and `((s₁ * s₂) ^ m₁₂ d) d = d`.
* `PaperLib.DelaneyEquiv`: isomorphism of Delaney–Dress symbols.
* `PaperLib.DelaneySymbol.degreeTerm`, `PaperLib.DelaneySymbol.tendsto_degreeTerm_atTop`,
  `PaperLib.DelaneySymbol.curvature`, `PaperLib.DelaneyEquiv.curvature_eq`,
  `PaperLib.DelaneySymbol.tendsto_curvature_cuspApprox`: the rational Delaney–Dress curvature
  invariant (with explicit cusp limit $\lim_{n \to \infty} \frac{1}{2n} = 0$) and its invariance
  under isomorphism.
* `PaperLib.ChamberComplex.eq_of_continuous_family`,
  `PaperLib.DelaneySymbol.eq_of_continuous_family`,
  `PaperLib.DelaneySymbol.nonempty_delaneyEquiv_of_continuous_family`: constancy of continuous
  families of chamber complexes and Delaney–Dress symbols over preconnected parameter spaces.
* `PaperLib.ChamberComplex.glue`, `PaperLib.ChamberComplex.split`,
  `PaperLib.ChamberComplex.split_glue`, `PaperLib.ChamberComplex.glue_split`,
  `PaperLib.ChamberComplex.equiv_iff_glue_equiv`,
  `PaperLib.ChamberComplex.equiv_iff_split_equiv`: mutually inverse `GLUE` and `SPLIT` operations
  on `{s₀, s₂}`-invariant chamber sets, preserving and reflecting chamber equivalence.
* `PaperLib.ChamberComplex.polygonChamberComplex`,
  `PaperLib.ChamberComplex.mirrorPolygonChamberComplex`,
  `PaperLib.DelaneySymbol.polygonDelaneySymbol`,
  `PaperLib.DelaneySymbol.cuspPolygonDelaneySymbol`: concrete finite nontrivial chamber complexes,
  curvature computations, and non-isomorphic symbol witnesses.

## References

* A. W. M. Dress, *Presentations of discrete groups, acting on simply connected manifolds, in
  terms of parametrized systems of Coxeter matrices—A systematic approach*, Advances in
  Mathematics 63 (1987), 196–212.
* A. W. M. Dress and D. H. Huson, *On tilings of the plane*, Geometriae Dedicata 24 (1987),
  295–310.
* O. Delgado-Friedrichs, *Data structures and algorithms for tilings I*, Theoretical Computer
  Science 303 (2003), 431–445.
* V. A. Blatov, M. O'Keeffe, and D. M. Proserpio, *Vertex-, face-, point-, Schläfli-, and
  Delaney-symbols in nets, polyhedra and tilings: recommended terminology*, CrystEngComm 12
  (2010), 44–48.
-/

public section

namespace PaperLib

open Set MulAction Filter
open scoped Topology

/-! ### 2-dimensional chamber complexes -/

/-- A **2-dimensional chamber complex** (chamber system) on a type `D` of chambers: three
involutions `s₀, s₁, s₂ : Equiv.Perm D` such that `s₀ * s₂` is also involutive (equivalently,
`s₀` and `s₂` commute). -/
@[ext]
structure ChamberComplex (D : Type*) where
  /-- The $0$-adjacency involution (changing the vertex of a chamber within an edge and tile). -/
  s₀ : Equiv.Perm D
  /-- The $1$-adjacency involution (changing the edge of a chamber within a vertex and tile). -/
  s₁ : Equiv.Perm D
  /-- The $2$-adjacency involution (crossing an edge between adjacent tiles). -/
  s₂ : Equiv.Perm D
  /-- `s₀` is an involution. -/
  s₀_involutive : Function.Involutive s₀
  /-- `s₁` is an involution. -/
  s₁_involutive : Function.Involutive s₁
  /-- `s₂` is an involution. -/
  s₂_involutive : Function.Involutive s₂
  /-- `s₀ * s₂` is an involution. -/
  s₀_s₂_involutive : Function.Involutive (s₀ * s₂)

namespace ChamberComplex

section Basic

variable {D : Type*} (C : ChamberComplex D)

@[simp, grind =] theorem s₀_apply_s₀ (d : D) : C.s₀ (C.s₀ d) = d := C.s₀_involutive d

@[simp, grind =] theorem s₁_apply_s₁ (d : D) : C.s₁ (C.s₁ d) = d := C.s₁_involutive d

@[simp, grind =] theorem s₂_apply_s₂ (d : D) : C.s₂ (C.s₂ d) = d := C.s₂_involutive d

@[simp, grind =] theorem s₀_mul_s₀ : C.s₀ * C.s₀ = 1 := Equiv.ext C.s₀_apply_s₀

@[simp, grind =] theorem s₁_mul_s₁ : C.s₁ * C.s₁ = 1 := Equiv.ext C.s₁_apply_s₁

@[simp, grind =] theorem s₂_mul_s₂ : C.s₂ * C.s₂ = 1 := Equiv.ext C.s₂_apply_s₂

@[simp, grind =] theorem s₀_inv : C.s₀⁻¹ = C.s₀ := inv_eq_of_mul_eq_one_right C.s₀_mul_s₀

@[simp, grind =] theorem s₁_inv : C.s₁⁻¹ = C.s₁ := inv_eq_of_mul_eq_one_right C.s₁_mul_s₁

@[simp, grind =] theorem s₂_inv : C.s₂⁻¹ = C.s₂ := inv_eq_of_mul_eq_one_right C.s₂_mul_s₂

@[simp, grind =] theorem s₀_symm : C.s₀.symm = C.s₀ := C.s₀_inv

@[simp, grind =] theorem s₁_symm : C.s₁.symm = C.s₁ := C.s₁_inv

@[simp, grind =] theorem s₂_symm : C.s₂.symm = C.s₂ := C.s₂_inv

@[simp, grind =]
theorem s₀_s₂_mul_self : (C.s₀ * C.s₂) * (C.s₀ * C.s₂) = 1 := Equiv.ext C.s₀_s₂_involutive

/-- `s₀` and `s₂` commute in every 2-dimensional chamber complex. -/
theorem s₀_comm_s₂ : C.s₀ * C.s₂ = C.s₂ * C.s₀ := by
  have hinv : (C.s₀ * C.s₂)⁻¹ = C.s₀ * C.s₂ := inv_eq_of_mul_eq_one_right C.s₀_s₂_mul_self
  rw [mul_inv_rev, C.s₀_inv, C.s₂_inv] at hinv
  exact hinv.symm

/-- Pointwise commutation of `s₀` and `s₂`. -/
theorem s₀_s₂_apply (d : D) : C.s₀ (C.s₂ d) = C.s₂ (C.s₀ d) :=
  congrArg (fun σ : Equiv.Perm D ↦ σ d) C.s₀_comm_s₂

/-- The **monodromy group** generated by `{s₀, s₁, s₂}` inside `Equiv.Perm D`. -/
@[expose] def monodromyGroup : Subgroup (Equiv.Perm D) := Subgroup.closure {C.s₀, C.s₁, C.s₂}

/-- The subgroup generated by `{s₀, s₁}` (whose orbits are tiles / 2-cells). -/
@[expose] def tileGroup : Subgroup (Equiv.Perm D) := Subgroup.closure {C.s₀, C.s₁}

/-- The subgroup generated by `{s₀, s₂}` (whose orbits are edges / 1-cells). -/
@[expose] def edgeGroup : Subgroup (Equiv.Perm D) := Subgroup.closure {C.s₀, C.s₂}

/-- The subgroup generated by `{s₁, s₂}` (whose orbits are vertices / 0-cells). -/
@[expose] def vertexGroup : Subgroup (Equiv.Perm D) := Subgroup.closure {C.s₁, C.s₂}

/-- The **tile orbit** (2-cell chamber orbit) of a chamber `d`. -/
def tileOrbit (d : D) : Set D := MulAction.orbit C.tileGroup d

/-- The **edge orbit** (1-cell chamber orbit) of a chamber `d`. -/
def edgeOrbit (d : D) : Set D := MulAction.orbit C.edgeGroup d

/-- The **vertex orbit** (0-cell chamber orbit) of a chamber `d`. -/
def vertexOrbit (d : D) : Set D := MulAction.orbit C.vertexGroup d

theorem tileOrbit_def (d : D) : C.tileOrbit d = MulAction.orbit C.tileGroup d := by
  unfold tileOrbit; rfl

theorem edgeOrbit_def (d : D) : C.edgeOrbit d = MulAction.orbit C.edgeGroup d := by
  unfold edgeOrbit; rfl

theorem vertexOrbit_def (d : D) : C.vertexOrbit d = MulAction.orbit C.vertexGroup d := by
  unfold vertexOrbit; rfl

theorem mem_tileOrbit_self (d : D) : d ∈ C.tileOrbit d := MulAction.mem_orbit_self d

theorem mem_edgeOrbit_self (d : D) : d ∈ C.edgeOrbit d := MulAction.mem_orbit_self d

theorem mem_vertexOrbit_self (d : D) : d ∈ C.vertexOrbit d := MulAction.mem_orbit_self d

/-- Every edge orbit has at most four chambers, explicitly `{d, s₀ d, s₂ d, s₀ (s₂ d)}`. -/
theorem edgeOrbit_eq (d : D) :
    C.edgeOrbit d = {d, C.s₀ d, C.s₂ d, C.s₀ (C.s₂ d)} := by
  ext x
  simp only [edgeOrbit, MulAction.mem_orbit_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    change g d = d ∨ g d = C.s₀ d ∨ g d = C.s₂ d ∨ g d = C.s₀ (C.s₂ d)
    have hmem : ∀ σ ∈ C.edgeGroup, σ = 1 ∨ σ = C.s₀ ∨ σ = C.s₂ ∨ σ = C.s₀ * C.s₂ := by
      intro σ hσ
      refine Subgroup.closure_induction ?_ (Or.inl rfl) ?_ ?_ hσ
      · rintro τ (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · intro a b _ _ iha ihb
        rcases iha with rfl | rfl | rfl | rfl <;> rcases ihb with rfl | rfl | rfl | rfl
        · exact Or.inl (mul_one 1)
        · exact Or.inr (Or.inl (one_mul _))
        · exact Or.inr (Or.inr (Or.inl (one_mul _)))
        · exact Or.inr (Or.inr (Or.inr (one_mul _)))
        · exact Or.inr (Or.inl (mul_one _))
        · exact Or.inl C.s₀_mul_s₀
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, C.s₀_mul_s₀, one_mul])))
        · exact Or.inr (Or.inr (Or.inl (mul_one _)))
        · exact Or.inr (Or.inr (Or.inr C.s₀_comm_s₂.symm))
        · exact Or.inl C.s₂_mul_s₂
        · exact Or.inr (Or.inl (by
            rw [← mul_assoc, ← C.s₀_comm_s₂, mul_assoc, C.s₂_mul_s₂, mul_one]))
        · exact Or.inr (Or.inr (Or.inr (mul_one _)))
        · exact Or.inr (Or.inr (Or.inl (by
            rw [mul_assoc, ← C.s₀_comm_s₂, ← mul_assoc, C.s₀_mul_s₀, one_mul])))
        · exact Or.inr (Or.inl (by rw [mul_assoc, C.s₂_mul_s₂, mul_one]))
        · exact Or.inl C.s₀_s₂_mul_self
      · intro a _ iha
        rcases iha with rfl | rfl | rfl | rfl
        · exact Or.inl inv_one
        · exact Or.inr (Or.inl C.s₀_inv)
        · exact Or.inr (Or.inr (Or.inl C.s₂_inv))
        · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right C.s₀_s₂_mul_self)))
    rcases hmem g hg with rfl | rfl | rfl | rfl <;> simp
  · have hs₀ : C.s₀ ∈ C.edgeGroup := Subgroup.subset_closure (by simp)
    have hs₂ : C.s₂ ∈ C.edgeGroup := Subgroup.subset_closure (by simp)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨⟨C.s₀, hs₀⟩, rfl⟩
    · exact ⟨⟨C.s₂, hs₂⟩, rfl⟩
    · exact ⟨⟨C.s₀ * C.s₂, C.edgeGroup.mul_mem hs₀ hs₂⟩, rfl⟩

/-- A chamber complex `C` is **connected** if its monodromy group acts pretransitively on `D`. -/
def IsConnected : Prop := MulAction.IsPretransitive C.monodromyGroup D

theorem isConnected_def : C.IsConnected ↔ MulAction.IsPretransitive C.monodromyGroup D := Iff.rfl

@[grind =]
theorem isConnected_iff :
    C.IsConnected ↔ ∀ d₁ d₂ : D, ∃ g ∈ C.monodromyGroup, g d₁ = d₂ :=
  ⟨fun h d₁ d₂ ↦ let ⟨⟨g, hg⟩, heq⟩ := h.exists_smul_eq d₁ d₂; ⟨g, hg, heq⟩,
   fun h ↦ ⟨fun d₁ d₂ ↦ let ⟨g, hg, heq⟩ := h d₁ d₂; ⟨⟨g, hg⟩, heq⟩⟩⟩

/-- A chamber `d` is a **0-boundary chamber** if `s₀ d = d`. -/
def IsBoundary₀ (d : D) : Prop := C.s₀ d = d

/-- A chamber `d` is a **1-boundary chamber** if `s₁ d = d`. -/
def IsBoundary₁ (d : D) : Prop := C.s₁ d = d

/-- A chamber `d` is a **mirror (2-boundary) chamber** if `s₂ d = d`. -/
def IsMirror (d : D) : Prop := C.s₂ d = d

@[simp, grind =] theorem isBoundary₀_iff {d : D} : C.IsBoundary₀ d ↔ C.s₀ d = d := Iff.rfl

@[simp, grind =] theorem isBoundary₁_iff {d : D} : C.IsBoundary₁ d ↔ C.s₁ d = d := Iff.rfl

@[simp, grind =] theorem isMirror_iff {d : D} : C.IsMirror d ↔ C.s₂ d = d := Iff.rfl

end Basic

end ChamberComplex

/-! ### Morphisms and equivalences of chamber complexes -/

/-- A morphism of 2-dimensional chamber complexes intertwining `s₀, s₁, s₂`. -/
@[ext]
structure ChamberHom {D₁ D₂ : Type*} (C₁ : ChamberComplex D₁) (C₂ : ChamberComplex D₂) where
  /-- The underlying map on chambers. -/
  toFun : D₁ → D₂
  /-- Preservation of `s₀`. -/
  map_s₀' : ∀ d, toFun (C₁.s₀ d) = C₂.s₀ (toFun d)
  /-- Preservation of `s₁`. -/
  map_s₁' : ∀ d, toFun (C₁.s₁ d) = C₂.s₁ (toFun d)
  /-- Preservation of `s₂`. -/
  map_s₂' : ∀ d, toFun (C₁.s₂ d) = C₂.s₂ (toFun d)

namespace ChamberHom

variable {D₁ D₂ D₃ : Type*} {C₁ : ChamberComplex D₁} {C₂ : ChamberComplex D₂}
  {C₃ : ChamberComplex D₃}

instance instFunLike : FunLike (ChamberHom C₁ C₂) D₁ D₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem map_s₀ (f : ChamberHom C₁ C₂) (d : D₁) :
    f (C₁.s₀ d) = C₂.s₀ (f d) := f.map_s₀' d

@[simp, grind =] theorem map_s₁ (f : ChamberHom C₁ C₂) (d : D₁) :
    f (C₁.s₁ d) = C₂.s₁ (f d) := f.map_s₁' d

@[simp, grind =] theorem map_s₂ (f : ChamberHom C₁ C₂) (d : D₁) :
    f (C₁.s₂ d) = C₂.s₂ (f d) := f.map_s₂' d

/-- Identity chamber morphism. -/
@[expose] def id (C : ChamberComplex D₁) : ChamberHom C C where
  toFun := _root_.id
  map_s₀' _ := rfl
  map_s₁' _ := rfl
  map_s₂' _ := rfl

/-- Composition of chamber morphisms. -/
@[expose] def comp (g : ChamberHom C₂ C₃) (f : ChamberHom C₁ C₂) : ChamberHom C₁ C₃ where
  toFun d := g (f d)
  map_s₀' d := by rw [f.map_s₀, g.map_s₀]
  map_s₁' d := by rw [f.map_s₁, g.map_s₁]
  map_s₂' d := by rw [f.map_s₂, g.map_s₂]

@[simp, grind =] theorem id_apply (C : ChamberComplex D₁) (d : D₁) :
    ChamberHom.id C d = d := rfl

@[simp, grind =] theorem comp_apply (g : ChamberHom C₂ C₃) (f : ChamberHom C₁ C₂) (d : D₁) :
    g.comp f d = g (f d) := rfl

end ChamberHom

/-- An isomorphism (bijective chamber morphism) between 2-dimensional chamber complexes. -/
structure ChamberEquiv {D₁ D₂ : Type*} (C₁ : ChamberComplex D₁) (C₂ : ChamberComplex D₂)
    extends D₁ ≃ D₂ where
  /-- Preservation of `s₀`. -/
  map_s₀' : ∀ d, toFun (C₁.s₀ d) = C₂.s₀ (toFun d)
  /-- Preservation of `s₁`. -/
  map_s₁' : ∀ d, toFun (C₁.s₁ d) = C₂.s₁ (toFun d)
  /-- Preservation of `s₂`. -/
  map_s₂' : ∀ d, toFun (C₁.s₂ d) = C₂.s₂ (toFun d)

namespace ChamberEquiv

variable {D₁ D₂ D₃ : Type*} {C₁ : ChamberComplex D₁} {C₂ : ChamberComplex D₂}
  {C₃ : ChamberComplex D₃}

instance instEquivLike : EquivLike (ChamberEquiv C₁ C₂) D₁ D₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk eq₁ _ _ _ =>
    cases e₂ with | mk eq₂ _ _ _ =>
    congr
    exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {e₁ e₂ : ChamberEquiv C₁ C₂} (h : ∀ d, e₁ d = e₂ d) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_s₀ (e : ChamberEquiv C₁ C₂) (d : D₁) :
    e (C₁.s₀ d) = C₂.s₀ (e d) := e.map_s₀' d

@[simp, grind =] theorem map_s₁ (e : ChamberEquiv C₁ C₂) (d : D₁) :
    e (C₁.s₁ d) = C₂.s₁ (e d) := e.map_s₁' d

@[simp, grind =] theorem map_s₂ (e : ChamberEquiv C₁ C₂) (d : D₁) :
    e (C₁.s₂ d) = C₂.s₂ (e d) := e.map_s₂' d

/-- Forget invertibility to obtain a `ChamberHom`. -/
@[expose] def toChamberHom (e : ChamberEquiv C₁ C₂) : ChamberHom C₁ C₂ where
  toFun := e
  map_s₀' := e.map_s₀
  map_s₁' := e.map_s₁
  map_s₂' := e.map_s₂

/-- Identity chamber equivalence. -/
@[expose] def refl (C : ChamberComplex D₁) : ChamberEquiv C C where
  toEquiv := Equiv.refl D₁
  map_s₀' _ := rfl
  map_s₁' _ := rfl
  map_s₂' _ := rfl

/-- Inverse of a chamber equivalence. -/
@[expose] def symm (e : ChamberEquiv C₁ C₂) : ChamberEquiv C₂ C₁ where
  toEquiv := e.toEquiv.symm
  map_s₀' d := e.injective (by
    change e (e.toEquiv.symm (C₂.s₀ d)) = e (C₁.s₀ (e.toEquiv.symm d))
    rw [e.map_s₀]
    exact (e.toEquiv.apply_symm_apply _).trans (congrArg C₂.s₀ (e.toEquiv.apply_symm_apply d).symm))
  map_s₁' d := e.injective (by
    change e (e.toEquiv.symm (C₂.s₁ d)) = e (C₁.s₁ (e.toEquiv.symm d))
    rw [e.map_s₁]
    exact (e.toEquiv.apply_symm_apply _).trans (congrArg C₂.s₁ (e.toEquiv.apply_symm_apply d).symm))
  map_s₂' d := e.injective (by
    change e (e.toEquiv.symm (C₂.s₂ d)) = e (C₁.s₂ (e.toEquiv.symm d))
    rw [e.map_s₂]
    exact (e.toEquiv.apply_symm_apply _).trans (congrArg C₂.s₂ (e.toEquiv.apply_symm_apply d).symm))

/-- Composition of chamber equivalences. -/
@[expose] def trans (e₁ : ChamberEquiv C₁ C₂) (e₂ : ChamberEquiv C₂ C₃) : ChamberEquiv C₁ C₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_s₀' d := by change e₂ (e₁ (C₁.s₀ d)) = C₃.s₀ (e₂ (e₁ d)); rw [e₁.map_s₀, e₂.map_s₀]
  map_s₁' d := by change e₂ (e₁ (C₁.s₁ d)) = C₃.s₁ (e₂ (e₁ d)); rw [e₁.map_s₁, e₂.map_s₁]
  map_s₂' d := by change e₂ (e₁ (C₁.s₂ d)) = C₃.s₂ (e₂ (e₁ d)); rw [e₁.map_s₂, e₂.map_s₂]

@[simp, grind =] theorem refl_apply (C : ChamberComplex D₁) (d : D₁) :
    ChamberEquiv.refl C d = d := rfl

@[simp, grind =] theorem symm_apply_apply (e : ChamberEquiv C₁ C₂) (d : D₁) :
    e.symm (e d) = d := e.left_inv d

@[simp, grind =] theorem apply_symm_apply (e : ChamberEquiv C₁ C₂) (d : D₂) :
    e (e.symm d) = d := e.right_inv d

@[simp, grind =] theorem trans_apply (e₁ : ChamberEquiv C₁ C₂) (e₂ : ChamberEquiv C₂ C₃)
    (d : D₁) : (e₁.trans e₂) d = e₂ (e₁ d) := rfl

private theorem permCongr_mem_monodromyGroup (f : ChamberEquiv C₁ C₂) {g : Equiv.Perm D₁}
    (hg : g ∈ C₁.monodromyGroup) : f.toEquiv.permCongr g ∈ C₂.monodromyGroup := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro σ (rfl | rfl | rfl)
    · have heq : f.toEquiv.permCongr C₁.s₀ = C₂.s₀ := Equiv.ext fun x ↦ by
        change f (C₁.s₀ (f.symm x)) = C₂.s₀ x; rw [f.map_s₀, f.apply_symm_apply]
      rw [heq]; exact Subgroup.subset_closure (by simp)
    · have heq : f.toEquiv.permCongr C₁.s₁ = C₂.s₁ := Equiv.ext fun x ↦ by
        change f (C₁.s₁ (f.symm x)) = C₂.s₁ x; rw [f.map_s₁, f.apply_symm_apply]
      rw [heq]; exact Subgroup.subset_closure (by simp)
    · have heq : f.toEquiv.permCongr C₁.s₂ = C₂.s₂ := Equiv.ext fun x ↦ by
        change f (C₁.s₂ (f.symm x)) = C₂.s₂ x; rw [f.map_s₂, f.apply_symm_apply]
      rw [heq]; exact Subgroup.subset_closure (by simp)
  · have h1 : f.toEquiv.permCongr (1 : Equiv.Perm D₁) = 1 :=
      Equiv.ext fun x ↦ by change f (f.symm x) = x; exact f.apply_symm_apply x
    rw [h1]; exact C₂.monodromyGroup.one_mem
  · intro a b _ _ iha ihb
    have hmul : f.toEquiv.permCongr (a * b) = f.toEquiv.permCongr a * f.toEquiv.permCongr b :=
      Equiv.ext fun x ↦ by
        change f (a (b (f.symm x))) = f (a (f.symm (f (b (f.symm x)))))
        rw [f.symm_apply_apply]
    rw [hmul]; exact C₂.monodromyGroup.mul_mem iha ihb
  · intro a _ iha
    have hinv : f.toEquiv.permCongr a⁻¹ = (f.toEquiv.permCongr a)⁻¹ :=
      (inv_eq_of_mul_eq_one_right (Equiv.ext fun x ↦ by
        change f (a (f.symm (f (a⁻¹ (f.symm x))))) = x
        rw [f.symm_apply_apply]
        have ha : a (a⁻¹ (f.symm x)) = f.symm x := a.apply_symm_apply (f.symm x)
        rw [ha, f.apply_symm_apply])).symm
    rw [hinv]; exact C₂.monodromyGroup.inv_mem iha

/-- A chamber equivalence transfers connectedness between chamber complexes. -/
theorem isConnected_iff (e : ChamberEquiv C₁ C₂) : C₁.IsConnected ↔ C₂.IsConnected := by
  rw [ChamberComplex.isConnected_iff, ChamberComplex.isConnected_iff]
  constructor
  · intro h d₁ d₂
    obtain ⟨g, hg, hgd⟩ := h (e.symm d₁) (e.symm d₂)
    refine ⟨e.toEquiv.permCongr g, e.permCongr_mem_monodromyGroup hg, ?_⟩
    change e (g (e.symm d₁)) = d₂
    rw [hgd, e.apply_symm_apply]
  · intro h d₁ d₂
    obtain ⟨g, hg, hgd⟩ := h (e d₁) (e d₂)
    refine ⟨e.symm.toEquiv.permCongr g, e.symm.permCongr_mem_monodromyGroup hg, ?_⟩
    change e.symm (g (e d₁)) = d₂
    rw [hgd, e.symm_apply_apply]

end ChamberEquiv

/-! ### Delaney–Dress symbols and curvature -/

/-- A **2-dimensional Delaney–Dress symbol** on a chamber set `D`: a `ChamberComplex D`
equipped with degree functions `m₀₁, m₁₂ : D → ℕ` that are constant on tile and vertex orbits
respectively and satisfy the orbit-divisibility laws `((s₀ * s₁) ^ m₀₁ d) d = d` and
`((s₁ * s₂) ^ m₁₂ d) d = d`. The value `m₁₂ d = 0` canonically encodes an ideal cusp ($\infty$). -/
@[ext]
structure DelaneySymbol (D : Type*) extends ChamberComplex D where
  /-- Tile degree (number of sides of the tile containing `d`). -/
  m₀₁ : D → ℕ
  /-- Vertex degree (number of tiles meeting at the vertex of `d`, with `0` denoting a cusp). -/
  m₁₂ : D → ℕ
  /-- `m₀₁` is invariant under `s₀`. -/
  m₀₁_s₀ : ∀ d, m₀₁ (s₀ d) = m₀₁ d
  /-- `m₀₁` is invariant under `s₁`. -/
  m₀₁_s₁ : ∀ d, m₀₁ (s₁ d) = m₀₁ d
  /-- `m₁₂` is invariant under `s₁`. -/
  m₁₂_s₁ : ∀ d, m₁₂ (s₁ d) = m₁₂ d
  /-- `m₁₂` is invariant under `s₂`. -/
  m₁₂_s₂ : ∀ d, m₁₂ (s₂ d) = m₁₂ d
  /-- Orbit-divisibility condition on tile orbits. -/
  pow_m₀₁_s₀_mul_s₁ : ∀ d, ((s₀ * s₁) ^ m₀₁ d) d = d
  /-- Orbit-divisibility condition on vertex orbits (vacuously satisfied when `m₁₂ d = 0`). -/
  pow_m₁₂_s₁_mul_s₂ : ∀ d, ((s₁ * s₂) ^ m₁₂ d) d = d

namespace DelaneySymbol

section Basic

variable {D : Type*} (𝒟 : DelaneySymbol D)

/-- A chamber `d` is a **cusp chamber** if `m₁₂ d = 0` (encoding an ideal vertex of order
$\infty$). -/
def IsCusp (d : D) : Prop := 𝒟.m₁₂ d = 0

@[simp, grind =] theorem isCusp_iff {d : D} : 𝒟.IsCusp d ↔ 𝒟.m₁₂ d = 0 := Iff.rfl

private theorem fn_eq_of_mem_closure {f : D → ℕ} {S : Set (Equiv.Perm D)}
    (hS : ∀ σ ∈ S, ∀ d, f (σ d) = f d) {g : Equiv.Perm D} (hg : g ∈ Subgroup.closure S) :
    ∀ d, f (g d) = f d := by
  refine Subgroup.closure_induction hS (fun _ ↦ rfl) ?_ ?_ hg
  · intro a b _ _ iha ihb d
    exact (iha (b d)).trans (ihb d)
  · intro a _ iha d
    have h := iha (a⁻¹ d)
    have ha : a (a⁻¹ d) = d := a.apply_symm_apply d
    rw [ha] at h
    exact h.symm

/-- `m₀₁` is constant along every tile orbit (`⟨s₀, s₁⟩`-orbit). -/
theorem m₀₁_eq_of_mem_tileOrbit {d d' : D} (h : d' ∈ 𝒟.tileOrbit d) :
    𝒟.m₀₁ d' = 𝒟.m₀₁ d := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  refine fn_eq_of_mem_closure ?_ hg d
  rintro σ (rfl | rfl)
  · exact 𝒟.m₀₁_s₀
  · exact 𝒟.m₀₁_s₁

/-- `m₁₂` is constant along every vertex orbit (`⟨s₁, s₂⟩`-orbit). -/
theorem m₁₂_eq_of_mem_vertexOrbit {d d' : D} (h : d' ∈ 𝒟.vertexOrbit d) :
    𝒟.m₁₂ d' = 𝒟.m₁₂ d := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  refine fn_eq_of_mem_closure ?_ hg d
  rintro σ (rfl | rfl)
  · exact 𝒟.m₁₂_s₁
  · exact 𝒟.m₁₂_s₂

/-- The guarded reciprocal term $\frac{1}{2m}$ appearing in the Delaney–Dress curvature,
explicitly returning `0` at a cusp (`m = 0`), matching $\lim_{n \to \infty} \frac{1}{2n} = 0$. -/
def degreeTerm (m : ℕ) : ℚ := if m = 0 then 0 else 1 / (2 * (m : ℚ))

theorem degreeTerm_def (m : ℕ) :
    degreeTerm m = if m = 0 then 0 else 1 / (2 * (m : ℚ)) := by
  unfold degreeTerm; rfl

@[simp, grind =] theorem degreeTerm_zero : degreeTerm 0 = 0 := by
  unfold degreeTerm; rfl

theorem degreeTerm_of_ne_zero {m : ℕ} (hm : m ≠ 0) : degreeTerm m = 1 / (2 * (m : ℚ)) := by
  simp [degreeTerm, hm]

/-- **Cusp Limit Law**: as the branching order $n \to \infty$, the curvature contribution
$\frac{1}{2n}$ converges to the cusp value `degreeTerm 0 = 0`. -/
theorem tendsto_degreeTerm_atTop :
    Tendsto (fun n : ℕ ↦ (degreeTerm n : ℝ)) atTop (𝓝 (degreeTerm 0 : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in atTop, (degreeTerm n : ℝ) = (1 / 2 : ℝ) * (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [degreeTerm_of_ne_zero (by omega)]
    push_cast; ring
  rw [tendsto_congr' hev, degreeTerm_zero, Rat.cast_zero]
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat

/-- The rational **Delaney–Dress curvature** (Euler invariant) of a finite Delaney–Dress symbol:
$$\kappa(\mathcal{D}) = \sum_{d \in D} \left(\frac{1}{2 m_{01}(d)} + \frac{1}{2 m_{12}(d)} -
\frac{1}{4}\right),$$
with cusp terms (`m = 0`) explicitly evaluated as `0` via `degreeTerm`. -/
def curvature [Fintype D] (𝒟 : DelaneySymbol D) : ℚ :=
  ∑ d : D, (degreeTerm (𝒟.m₀₁ d) + degreeTerm (𝒟.m₁₂ d) - 1 / 4)

theorem curvature_def [Fintype D] (𝒟 : DelaneySymbol D) :
    𝒟.curvature = ∑ d : D, (degreeTerm (𝒟.m₀₁ d) + degreeTerm (𝒟.m₁₂ d) - 1 / 4) := by
  unfold curvature; rfl

private theorem tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Approximating every cusp chamber (`m₁₂ d = 0`) of a finite symbol `𝒟` by a finite branching
order `n` produces curvature sums converging in `ℝ` to `(𝒟.curvature : ℝ)` as `n → ∞`. -/
theorem tendsto_curvature_cuspApprox [Fintype D] (𝒟 : DelaneySymbol D) :
    Tendsto
      (fun n : ℕ ↦
        (∑ d : D, (degreeTerm (𝒟.m₀₁ d) +
          degreeTerm (if 𝒟.m₁₂ d = 0 then n else 𝒟.m₁₂ d) - 1 / 4) : ℝ))
      atTop (𝓝 (𝒟.curvature : ℝ)) := by
  rw [curvature_def]
  push_cast
  refine tendsto_sum_real Finset.univ fun d _ ↦ ?_
  by_cases hcusp : 𝒟.m₁₂ d = 0
  · simp only [hcusp, ↓reduceIte]
    exact (tendsto_const_nhds.add tendsto_degreeTerm_atTop).sub tendsto_const_nhds
  · simp only [hcusp, ↓reduceIte]
    exact tendsto_const_nhds

end Basic

end DelaneySymbol

/-- An isomorphism of Delaney–Dress symbols: a `ChamberEquiv` preserving `m₀₁` and `m₁₂`. -/
structure DelaneyEquiv {D₁ D₂ : Type*} (𝒟₁ : DelaneySymbol D₁) (𝒟₂ : DelaneySymbol D₂)
    extends ChamberEquiv 𝒟₁.toChamberComplex 𝒟₂.toChamberComplex where
  /-- Preservation of `m₀₁`. -/
  map_m₀₁' : ∀ d, 𝒟₂.m₀₁ (toFun d) = 𝒟₁.m₀₁ d
  /-- Preservation of `m₁₂`. -/
  map_m₁₂' : ∀ d, 𝒟₂.m₁₂ (toFun d) = 𝒟₁.m₁₂ d

namespace DelaneyEquiv

variable {D₁ D₂ D₃ : Type*} {𝒟₁ : DelaneySymbol D₁} {𝒟₂ : DelaneySymbol D₂}
  {𝒟₃ : DelaneySymbol D₃}

instance instEquivLike : EquivLike (DelaneyEquiv 𝒟₁ 𝒟₂) D₁ D₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk ce₁ _ _ =>
    cases e₂ with | mk ce₂ _ _ =>
    congr
    exact DFunLike.coe_injective h₁

@[ext]
theorem ext {e₁ e₂ : DelaneyEquiv 𝒟₁ 𝒟₂} (h : ∀ d, e₁ d = e₂ d) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_s₀ (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    e (𝒟₁.s₀ d) = 𝒟₂.s₀ (e d) := e.toChamberEquiv.map_s₀ d

@[simp, grind =] theorem map_s₁ (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    e (𝒟₁.s₁ d) = 𝒟₂.s₁ (e d) := e.toChamberEquiv.map_s₁ d

@[simp, grind =] theorem map_s₂ (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    e (𝒟₁.s₂ d) = 𝒟₂.s₂ (e d) := e.toChamberEquiv.map_s₂ d

@[simp, grind =] theorem map_m₀₁ (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    𝒟₂.m₀₁ (e d) = 𝒟₁.m₀₁ d := e.map_m₀₁' d

@[simp, grind =] theorem map_m₁₂ (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    𝒟₂.m₁₂ (e d) = 𝒟₁.m₁₂ d := e.map_m₁₂' d

/-- Identity Delaney–Dress equivalence. -/
@[expose] def refl (𝒟 : DelaneySymbol D₁) : DelaneyEquiv 𝒟 𝒟 where
  toChamberEquiv := ChamberEquiv.refl 𝒟.toChamberComplex
  map_m₀₁' _ := rfl
  map_m₁₂' _ := rfl

/-- Inverse Delaney–Dress equivalence. -/
@[expose] def symm (e : DelaneyEquiv 𝒟₁ 𝒟₂) : DelaneyEquiv 𝒟₂ 𝒟₁ where
  toChamberEquiv := e.toChamberEquiv.symm
  map_m₀₁' d := by
    have h := e.map_m₀₁ (e.toEquiv.symm d)
    change 𝒟₁.m₀₁ (e.toEquiv.symm d) = 𝒟₂.m₀₁ d
    rw [← h]; exact congrArg 𝒟₂.m₀₁ (e.toEquiv.apply_symm_apply d)
  map_m₁₂' d := by
    have h := e.map_m₁₂ (e.toEquiv.symm d)
    change 𝒟₁.m₁₂ (e.toEquiv.symm d) = 𝒟₂.m₁₂ d
    rw [← h]; exact congrArg 𝒟₂.m₁₂ (e.toEquiv.apply_symm_apply d)

/-- Composition of Delaney–Dress equivalences. -/
@[expose] def trans (e₁ : DelaneyEquiv 𝒟₁ 𝒟₂) (e₂ : DelaneyEquiv 𝒟₂ 𝒟₃) : DelaneyEquiv 𝒟₁ 𝒟₃ where
  toChamberEquiv := e₁.toChamberEquiv.trans e₂.toChamberEquiv
  map_m₀₁' d := by change 𝒟₃.m₀₁ (e₂ (e₁ d)) = 𝒟₁.m₀₁ d; rw [e₂.map_m₀₁, e₁.map_m₀₁]
  map_m₁₂' d := by change 𝒟₃.m₁₂ (e₂ (e₁ d)) = 𝒟₁.m₁₂ d; rw [e₂.map_m₁₂, e₁.map_m₁₂]

@[simp, grind =] theorem refl_apply (𝒟 : DelaneySymbol D₁) (d : D₁) :
    DelaneyEquiv.refl 𝒟 d = d := rfl

@[simp, grind =] theorem symm_apply_apply (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₁) :
    e.symm (e d) = d := e.left_inv d

@[simp, grind =] theorem apply_symm_apply (e : DelaneyEquiv 𝒟₁ 𝒟₂) (d : D₂) :
    e (e.symm d) = d := e.right_inv d

@[simp, grind =] theorem trans_apply (e₁ : DelaneyEquiv 𝒟₁ 𝒟₂) (e₂ : DelaneyEquiv 𝒟₂ 𝒟₃)
    (d : D₁) : (e₁.trans e₂) d = e₂ (e₁ d) := rfl

/-- **Curvature Invariance**: isomorphic finite Delaney–Dress symbols have identical curvature. -/
theorem curvature_eq [Fintype D₁] [Fintype D₂] (e : DelaneyEquiv 𝒟₁ 𝒟₂) :
    𝒟₁.curvature = 𝒟₂.curvature := by
  rw [DelaneySymbol.curvature_def, DelaneySymbol.curvature_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun d ↦ ?_
  change DelaneySymbol.degreeTerm (𝒟₁.m₀₁ d) + DelaneySymbol.degreeTerm (𝒟₁.m₁₂ d) - 1 / 4 =
    DelaneySymbol.degreeTerm (𝒟₂.m₀₁ (e d)) + DelaneySymbol.degreeTerm (𝒟₂.m₁₂ (e d)) - 1 / 4
  rw [e.map_m₀₁, e.map_m₁₂]

end DelaneyEquiv

/-! ### Continuous-family (Teichmüller deformation) invariance -/

section DeformationInvariance

variable {T D : Type*} [TopologicalSpace T] [PreconnectedSpace T]

private theorem constant_of_continuous_discrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] {f : T → Y} (hf : Continuous f) (t₁ t₂ : T) : f t₁ = f t₂ := by
  have hclopen : IsClopen (f ⁻¹' {f t₁}) := (isClopen_discrete {f t₁}).preimage hf
  have huniv : f ⁻¹' {f t₁} = Set.univ := hclopen.eq_univ ⟨t₁, rfl⟩
  have ht₂ : t₂ ∈ f ⁻¹' {f t₁} := huniv ▸ Set.mem_univ t₂
  exact (Set.mem_singleton_iff.mp ht₂).symm

/-- **Continuous-Family Invariance for Chamber Complexes**: any continuous family
`f : T → ChamberComplex D` from a preconnected parameter space `T` into `ChamberComplex D`
equipped with the discrete topology is constant. -/
theorem ChamberComplex.eq_of_continuous_family [TopologicalSpace (ChamberComplex D)]
    [DiscreteTopology (ChamberComplex D)] {f : T → ChamberComplex D} (hf : Continuous f)
    (t₁ t₂ : T) : f t₁ = f t₂ :=
  constant_of_continuous_discrete hf t₁ t₂

/-- **Continuous-Family Invariance for Delaney–Dress Symbols**: any continuous family
`f : T → DelaneySymbol D` from a preconnected parameter space `T` (such as a Teichmüller space)
into `DelaneySymbol D` with the discrete topology is constant. -/
theorem DelaneySymbol.eq_of_continuous_family [TopologicalSpace (DelaneySymbol D)]
    [DiscreteTopology (DelaneySymbol D)] {f : T → DelaneySymbol D} (hf : Continuous f)
    (t₁ t₂ : T) : f t₁ = f t₂ :=
  constant_of_continuous_discrete hf t₁ t₂

/-- Setoid of isomorphism classes of Delaney–Dress symbols on a chamber carrier `D`. -/
@[expose] def DelaneySymbol.isoSetoid (D : Type*) : Setoid (DelaneySymbol D) where
  r 𝒟₁ 𝒟₂ := Nonempty (DelaneyEquiv 𝒟₁ 𝒟₂)
  iseqv :=
    ⟨fun 𝒟 ↦ ⟨DelaneyEquiv.refl 𝒟⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- **Deformation Invariance of Isomorphism Classes**: along any continuous map from a
preconnected parameter space `T` into the discrete space of Delaney–Dress isomorphism classes,
all fibers represent isomorphic Delaney–Dress symbols. -/
theorem DelaneySymbol.nonempty_delaneyEquiv_of_continuous_family
    [TopologicalSpace (Quotient (DelaneySymbol.isoSetoid D))]
    [DiscreteTopology (Quotient (DelaneySymbol.isoSetoid D))]
    {f : T → DelaneySymbol D}
    (hf : Continuous fun t ↦ (Quotient.mk (DelaneySymbol.isoSetoid D) (f t))) (t₁ t₂ : T) :
    Nonempty (DelaneyEquiv (f t₁) (f t₂)) :=
  Quotient.exact (constant_of_continuous_discrete hf t₁ t₂)

end DeformationInvariance

/-! ### Invertible GLUE and SPLIT operations -/

namespace ChamberComplex

section GlueSplit

variable {D : Type*}

/-- Removing `s₂`-links along an `{s₀, s₂}`-invariant chamber set `E` (turning chambers in `E`
into mirror/boundary chambers): the `GLUE` operation on a chamber complex. -/
@[expose] noncomputable def glue (C : ChamberComplex D) (E : Set D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) : ChamberComplex D := by
  classical
  have hinv : Function.Involutive fun d ↦ if d ∈ E then d else C.s₂ d := by
    intro d
    dsimp only
    by_cases hd : d ∈ E
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    · have hnd : C.s₂ d ∉ E := fun h ↦ hd (C.s₂_apply_s₂ d ▸ hE₂ _ h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hnd,
        C.s₂_apply_s₂]
  refine
    { s₀ := C.s₀
      s₁ := C.s₁
      s₂ := ⟨fun d ↦ if d ∈ E then d else C.s₂ d, fun d ↦ if d ∈ E then d else C.s₂ d, hinv, hinv⟩
      s₀_involutive := C.s₀_involutive
      s₁_involutive := C.s₁_involutive
      s₂_involutive := hinv
      s₀_s₂_involutive := fun d ↦ ?_ }
  change C.s₀ (if C.s₀ (if d ∈ E then d else C.s₂ d) ∈ E
      then C.s₀ (if d ∈ E then d else C.s₂ d) else C.s₂ (C.s₀ (if d ∈ E then d else C.s₂ d))) = d
  by_cases hd : d ∈ E
  · have hsd : C.s₀ d ∈ E := hE₀ d hd
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      ite_eq_left_iff.mpr fun h ↦ absurd hsd h, C.s₀_apply_s₀]
  · have hnd₂ : C.s₂ d ∉ E := fun h ↦ hd (C.s₂_apply_s₂ d ▸ hE₂ _ h)
    have hns : C.s₀ (C.s₂ d) ∉ E := fun h ↦ hnd₂ (C.s₀_apply_s₀ (C.s₂ d) ▸ hE₀ _ h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      C.s₀_s₂_apply, C.s₀_apply_s₀, C.s₂_apply_s₂]

@[simp, grind =]
theorem glue_s₀ (C : ChamberComplex D) (E : Set D) (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E)
    (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) : (C.glue E hE₀ hE₂).s₀ = C.s₀ := rfl

@[simp, grind =]
theorem glue_s₁ (C : ChamberComplex D) (E : Set D) (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E)
    (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) : (C.glue E hE₀ hE₂).s₁ = C.s₁ := rfl

theorem glue_s₂_of_mem (C : ChamberComplex D) {E : Set D} (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E)
    (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) {d : D} (hd : d ∈ E) : (C.glue E hE₀ hE₂).s₂ d = d := by
  classical
  change (if d ∈ E then d else C.s₂ d) = d
  exact ite_eq_left_iff.mpr fun h ↦ absurd hd h

theorem glue_s₂_of_notMem (C : ChamberComplex D) {E : Set D} (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E)
    (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) {d : D} (hd : d ∉ E) : (C.glue E hE₀ hE₂).s₂ d = C.s₂ d := by
  classical
  change (if d ∈ E then d else C.s₂ d) = C.s₂ d
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd

/-- The restriction of `C.s₂` to an `s₂`-invariant set `E` (acting as `C.s₂` on `E` and identity
outside `E`), supplying the inverse involution data for `split`. -/
@[expose] noncomputable def restrictS₂ (C : ChamberComplex D) (E : Set D)
    (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) : Equiv.Perm D := by
  classical
  have hinv : Function.Involutive fun d ↦ if d ∈ E then C.s₂ d else d := by
    intro d
    dsimp only
    by_cases hd : d ∈ E
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hE₂ d hd) h, C.s₂_apply_s₂]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
  exact ⟨fun d ↦ if d ∈ E then C.s₂ d else d, fun d ↦ if d ∈ E then C.s₂ d else d, hinv, hinv⟩

theorem restrictS₂_of_mem (C : ChamberComplex D) {E : Set D} (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E)
    {d : D} (hd : d ∈ E) : C.restrictS₂ E hE₂ d = C.s₂ d := by
  classical
  change (if d ∈ E then C.s₂ d else d) = C.s₂ d
  exact ite_eq_left_iff.mpr fun h ↦ absurd hd h

theorem restrictS₂_of_notMem (C : ChamberComplex D) {E : Set D} (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E)
    {d : D} (hd : d ∉ E) : C.restrictS₂ E hE₂ d = d := by
  classical
  change (if d ∈ E then C.s₂ d else d) = d
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd

theorem restrictS₂_involutive (C : ChamberComplex D) (E : Set D) (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) :
    Function.Involutive (C.restrictS₂ E hE₂) := by
  intro d
  by_cases hd : d ∈ E
  · rw [C.restrictS₂_of_mem hE₂ hd, C.restrictS₂_of_mem hE₂ (hE₂ d hd), C.s₂_apply_s₂]
  · rw [C.restrictS₂_of_notMem hE₂ hd, C.restrictS₂_of_notMem hE₂ hd]

theorem restrictS₂_comm_s₀ (C : ChamberComplex D) (E : Set D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) :
    C.s₀ * C.restrictS₂ E hE₂ = C.restrictS₂ E hE₂ * C.s₀ := by
  ext d
  change C.s₀ (C.restrictS₂ E hE₂ d) = C.restrictS₂ E hE₂ (C.s₀ d)
  by_cases hd : d ∈ E
  · rw [C.restrictS₂_of_mem hE₂ hd, C.restrictS₂_of_mem hE₂ (hE₀ d hd), C.s₀_s₂_apply]
  · have hnd : C.s₀ d ∉ E := fun h ↦ hd (C.s₀_apply_s₀ d ▸ hE₀ _ h)
    rw [C.restrictS₂_of_notMem hE₂ hd, C.restrictS₂_of_notMem hE₂ hnd]

/-- Restoring `s₂`-links on an `s₀`-invariant mirror set `E` (`∀ d ∈ E, C.s₂ d = d`) via an
`s₀`-commuting involution `τ` supported on `E`: the `SPLIT` operation on a chamber complex. -/
@[expose] noncomputable def split (C : ChamberComplex D) (E : Set D) (τ : Equiv.Perm D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) : ChamberComplex D := by
  classical
  have hτ_mem : ∀ d ∈ E, τ d ∈ E := fun d hd ↦ by
    by_contra hnt
    have h1 := hτ_supp (τ d) hnt
    rw [hτ_inv d] at h1
    exact hnt (h1 ▸ hd)
  have hs₂_nmem : ∀ d, d ∉ E → C.s₂ d ∉ E := fun d hd hmem ↦ by
    have h1 := hfix (C.s₂ d) hmem
    rw [C.s₂_apply_s₂] at h1
    exact hd (h1 ▸ hmem)
  have hinv : Function.Involutive fun d ↦ if d ∈ E then τ d else C.s₂ d := by
    intro d
    dsimp only
    by_cases hd : d ∈ E
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hτ_mem d hd) h, hτ_inv d]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd,
        ite_eq_right_iff.mpr fun h ↦ absurd h (hs₂_nmem d hd), C.s₂_apply_s₂]
  refine
    { s₀ := C.s₀
      s₁ := C.s₁
      s₂ := ⟨fun d ↦ if d ∈ E then τ d else C.s₂ d, fun d ↦ if d ∈ E then τ d else C.s₂ d,
        hinv, hinv⟩
      s₀_involutive := C.s₀_involutive
      s₁_involutive := C.s₁_involutive
      s₂_involutive := hinv
      s₀_s₂_involutive := fun d ↦ ?_ }
  change C.s₀ (if C.s₀ (if d ∈ E then τ d else C.s₂ d) ∈ E
      then τ (C.s₀ (if d ∈ E then τ d else C.s₂ d))
      else C.s₂ (C.s₀ (if d ∈ E then τ d else C.s₂ d))) = d
  have hcomm : ∀ x, C.s₀ (τ x) = τ (C.s₀ x) := fun x ↦
    congrArg (fun σ : Equiv.Perm D ↦ σ x) hτ_comm
  by_cases hd : d ∈ E
  · have hsτ : C.s₀ (τ d) ∈ E := hE₀ (τ d) (hτ_mem d hd)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h,
      ite_eq_left_iff.mpr fun h ↦ absurd hsτ h, ← hcomm, hτ_inv, C.s₀_apply_s₀]
  · have hns : C.s₀ (C.s₂ d) ∉ E := fun h ↦
      hs₂_nmem d hd (C.s₀_apply_s₀ (C.s₂ d) ▸ hE₀ _ h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hns,
      C.s₀_s₂_apply, C.s₀_apply_s₀, C.s₂_apply_s₂]

@[simp, grind =]
theorem split_s₀ (C : ChamberComplex D) (E : Set D) (τ : Equiv.Perm D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) :
    (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp).s₀ = C.s₀ := rfl

@[simp, grind =]
theorem split_s₁ (C : ChamberComplex D) (E : Set D) (τ : Equiv.Perm D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) :
    (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp).s₁ = C.s₁ := rfl

theorem split_s₂_of_mem (C : ChamberComplex D) {E : Set D} {τ : Equiv.Perm D}
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) {d : D} (hd : d ∈ E) :
    (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp).s₂ d = τ d := by
  classical
  change (if d ∈ E then τ d else C.s₂ d) = τ d
  simp only [hd, ↓reduceIte]

theorem split_s₂_of_notMem (C : ChamberComplex D) {E : Set D} {τ : Equiv.Perm D}
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) {d : D} (hd : d ∉ E) :
    (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp).s₂ d = C.s₂ d := by
  classical
  change (if d ∈ E then τ d else C.s₂ d) = C.s₂ d
  simp only [hd, ↓reduceIte]

/-- **Left Invertibility (`SPLIT ∘ GLUE = id`)**: splitting `C.glue E` with the restricted
involution `C.restrictS₂ E` recovers `C` identically. -/
theorem split_glue (C : ChamberComplex D) (E : Set D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hE₂ : ∀ d ∈ E, C.s₂ d ∈ E) :
    (C.glue E hE₀ hE₂).split E (C.restrictS₂ E hE₂) hE₀
      (fun _ hd ↦ C.glue_s₂_of_mem hE₀ hE₂ hd)
      (C.restrictS₂_involutive E hE₂) (C.restrictS₂_comm_s₀ E hE₀ hE₂)
      (fun _ hd ↦ C.restrictS₂_of_notMem hE₂ hd) = C := by
  ext d
  · rfl
  · rfl
  · by_cases hd : d ∈ E
    · exact (split_s₂_of_mem (C.glue E hE₀ hE₂) hE₀ (fun _ h ↦ C.glue_s₂_of_mem hE₀ hE₂ h)
        (C.restrictS₂_involutive E hE₂) (C.restrictS₂_comm_s₀ E hE₀ hE₂)
        (fun _ h ↦ C.restrictS₂_of_notMem hE₂ h) hd).trans (C.restrictS₂_of_mem hE₂ hd)
    · exact (split_s₂_of_notMem (C.glue E hE₀ hE₂) hE₀ (fun _ h ↦ C.glue_s₂_of_mem hE₀ hE₂ h)
        (C.restrictS₂_involutive E hE₂) (C.restrictS₂_comm_s₀ E hE₀ hE₂)
        (fun _ h ↦ C.restrictS₂_of_notMem hE₂ h) hd).trans (C.glue_s₂_of_notMem hE₀ hE₂ hd)

/-- **Right Invertibility (`GLUE ∘ SPLIT = id`)**: gluing `C.split E τ` back along `E` recovers
`C` identically. -/
theorem glue_split (C : ChamberComplex D) (E : Set D) (τ : Equiv.Perm D)
    (hE₀ : ∀ d ∈ E, C.s₀ d ∈ E) (hfix : ∀ d ∈ E, C.s₂ d = d)
    (hτ_inv : Function.Involutive τ) (hτ_comm : C.s₀ * τ = τ * C.s₀)
    (hτ_supp : ∀ d, d ∉ E → τ d = d) :
    (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp).glue E hE₀
      (fun d hd ↦ by
        rw [C.split_s₂_of_mem hE₀ hfix hτ_inv hτ_comm hτ_supp hd]
        by_contra hnt
        have h1 := hτ_supp (τ d) hnt
        rw [hτ_inv d] at h1
        exact hnt (h1 ▸ hd)) = C := by
  ext d
  · rfl
  · rfl
  · by_cases hd : d ∈ E
    · exact (glue_s₂_of_mem (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp) hE₀ _ hd).trans
        (hfix d hd).symm
    · exact (glue_s₂_of_notMem (C.split E τ hE₀ hfix hτ_inv hτ_comm hτ_supp) hE₀ _ hd).trans
        (C.split_s₂_of_notMem hE₀ hfix hτ_inv hτ_comm hτ_supp hd)

/-- Any chamber equivalence `e : ChamberEquiv C₁ C₂` induces a chamber equivalence between
`C₁.glue E₁` and `C₂.glue (e '' E₁)`. -/
@[expose] noncomputable def glueEquiv {D₁ D₂ : Type*} {C₁ : ChamberComplex D₁}
    {C₂ : ChamberComplex D₂} (e : ChamberEquiv C₁ C₂) (E₁ : Set D₁)
    (hE₀ : ∀ d ∈ E₁, C₁.s₀ d ∈ E₁) (hE₂ : ∀ d ∈ E₁, C₁.s₂ d ∈ E₁) :
    ChamberEquiv (C₁.glue E₁ hE₀ hE₂)
      (C₂.glue (e '' E₁)
        (by rintro _ ⟨d, hd, rfl⟩; exact ⟨C₁.s₀ d, hE₀ d hd, e.map_s₀ d⟩)
        (by rintro _ ⟨d, hd, rfl⟩; exact ⟨C₁.s₂ d, hE₂ d hd, e.map_s₂ d⟩)) where
  toEquiv := e.toEquiv
  map_s₀' := e.map_s₀
  map_s₁' := e.map_s₁
  map_s₂' d := by
    by_cases hd : d ∈ E₁
    · have hed : e d ∈ e '' E₁ := ⟨d, hd, rfl⟩
      change e ((C₁.glue E₁ hE₀ hE₂).s₂ d) = (C₂.glue (e '' E₁) _ _).s₂ (e d)
      rw [C₁.glue_s₂_of_mem hE₀ hE₂ hd, C₂.glue_s₂_of_mem _ _ hed]
    · have hed : e d ∉ e '' E₁ := fun ⟨x, hx, hxe⟩ ↦ hd (e.injective hxe ▸ hx)
      change e ((C₁.glue E₁ hE₀ hE₂).s₂ d) = (C₂.glue (e '' E₁) _ _).s₂ (e d)
      rw [C₁.glue_s₂_of_notMem hE₀ hE₂ hd, C₂.glue_s₂_of_notMem _ _ hed, e.map_s₂]

/-- **Isomorphism Preservation & Reflection for `GLUE`**: given a chamber bijection `e : D₁ ≃ D₂`
mapping `E₁` onto `E₂` and intertwining the `s₂`-involutions on `E₁`/`E₂`, `e` defines a
`ChamberEquiv C₁ C₂` if and only if it defines a `ChamberEquiv (C₁.glue E₁) (C₂.glue E₂)`. -/
theorem equiv_iff_glue_equiv {D₁ D₂ : Type*} {C₁ : ChamberComplex D₁} {C₂ : ChamberComplex D₂}
    {E₁ : Set D₁} {E₂ : Set D₂}
    (hE₁₀ : ∀ d ∈ E₁, C₁.s₀ d ∈ E₁) (hE₁₂ : ∀ d ∈ E₁, C₁.s₂ d ∈ E₁)
    (hE₂₀ : ∀ d ∈ E₂, C₂.s₀ d ∈ E₂) (hE₂₂ : ∀ d ∈ E₂, C₂.s₂ d ∈ E₂)
    (e : D₁ ≃ D₂) (himg : ∀ d, d ∈ E₁ ↔ e d ∈ E₂)
    (hE_s₂ : ∀ d ∈ E₁, e (C₁.s₂ d) = C₂.s₂ (e d)) :
    (∃ f : ChamberEquiv C₁ C₂, f.toEquiv = e) ↔
      ∃ g : ChamberEquiv (C₁.glue E₁ hE₁₀ hE₁₂) (C₂.glue E₂ hE₂₀ hE₂₂), g.toEquiv = e := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨{
      toEquiv := f.toEquiv
      map_s₀' := f.map_s₀
      map_s₁' := f.map_s₁
      map_s₂' := fun d ↦ by
        change f ((C₁.glue E₁ hE₁₀ hE₁₂).s₂ d) = (C₂.glue E₂ hE₂₀ hE₂₂).s₂ (f d)
        by_cases hd : d ∈ E₁
        · have hed : f d ∈ E₂ := (himg d).mp hd
          rw [C₁.glue_s₂_of_mem hE₁₀ hE₁₂ hd, C₂.glue_s₂_of_mem hE₂₀ hE₂₂ hed]
        · have hed : f d ∉ E₂ := fun h ↦ hd ((himg d).mpr h)
          rw [C₁.glue_s₂_of_notMem hE₁₀ hE₁₂ hd, C₂.glue_s₂_of_notMem hE₂₀ hE₂₂ hed, f.map_s₂]
    }, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨{
      toEquiv := g.toEquiv
      map_s₀' := g.map_s₀
      map_s₁' := g.map_s₁
      map_s₂' := fun d ↦ by
        change g (C₁.s₂ d) = C₂.s₂ (g d)
        by_cases hd : d ∈ E₁
        · exact hE_s₂ d hd
        · have hed : g d ∉ E₂ := fun h ↦ hd ((himg d).mpr h)
          have hgs₂ := g.map_s₂ d
          rwa [C₁.glue_s₂_of_notMem hE₁₀ hE₁₂ hd, C₂.glue_s₂_of_notMem hE₂₀ hE₂₂ hed] at hgs₂
    }, rfl⟩

/-- **Isomorphism Preservation & Reflection for `SPLIT`**: given a chamber bijection `e : D₁ ≃ D₂`
mapping `E₁` onto `E₂` and intertwining the splitting involutions `τ₁` and `τ₂`, `e` defines a
`ChamberEquiv C₁ C₂` if and only if it defines a `ChamberEquiv (C₁.split E₁ τ₁) (C₂.split E₂ τ₂)`.
-/
theorem equiv_iff_split_equiv {D₁ D₂ : Type*} {C₁ : ChamberComplex D₁} {C₂ : ChamberComplex D₂}
    {E₁ : Set D₁} {E₂ : Set D₂} {τ₁ : Equiv.Perm D₁} {τ₂ : Equiv.Perm D₂}
    (hE₁₀ : ∀ d ∈ E₁, C₁.s₀ d ∈ E₁) (hfix₁ : ∀ d ∈ E₁, C₁.s₂ d = d)
    (hτ₁_inv : Function.Involutive τ₁) (hτ₁_comm : C₁.s₀ * τ₁ = τ₁ * C₁.s₀)
    (hτ₁_supp : ∀ d, d ∉ E₁ → τ₁ d = d)
    (hE₂₀ : ∀ d ∈ E₂, C₂.s₀ d ∈ E₂) (hfix₂ : ∀ d ∈ E₂, C₂.s₂ d = d)
    (hτ₂_inv : Function.Involutive τ₂) (hτ₂_comm : C₂.s₀ * τ₂ = τ₂ * C₂.s₀)
    (hτ₂_supp : ∀ d, d ∉ E₂ → τ₂ d = d)
    (e : D₁ ≃ D₂) (himg : ∀ d, d ∈ E₁ ↔ e d ∈ E₂)
    (hτ : ∀ d ∈ E₁, e (τ₁ d) = τ₂ (e d)) :
    (∃ f : ChamberEquiv C₁ C₂, f.toEquiv = e) ↔
      ∃ g : ChamberEquiv (C₁.split E₁ τ₁ hE₁₀ hfix₁ hτ₁_inv hτ₁_comm hτ₁_supp)
        (C₂.split E₂ τ₂ hE₂₀ hfix₂ hτ₂_inv hτ₂_comm hτ₂_supp), g.toEquiv = e := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨{
      toEquiv := f.toEquiv
      map_s₀' := f.map_s₀
      map_s₁' := f.map_s₁
      map_s₂' := fun d ↦ by
        change f ((C₁.split E₁ τ₁ _ _ _ _ _).s₂ d) = (C₂.split E₂ τ₂ _ _ _ _ _).s₂ (f d)
        by_cases hd : d ∈ E₁
        · have hed : f d ∈ E₂ := (himg d).mp hd
          rw [C₁.split_s₂_of_mem _ _ _ _ _ hd, C₂.split_s₂_of_mem _ _ _ _ _ hed]
          exact hτ d hd
        · have hed : f d ∉ E₂ := fun h ↦ hd ((himg d).mpr h)
          rw [C₁.split_s₂_of_notMem _ _ _ _ _ hd, C₂.split_s₂_of_notMem _ _ _ _ _ hed, f.map_s₂]
    }, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨{
      toEquiv := g.toEquiv
      map_s₀' := g.map_s₀
      map_s₁' := g.map_s₁
      map_s₂' := fun d ↦ by
        change g (C₁.s₂ d) = C₂.s₂ (g d)
        by_cases hd : d ∈ E₁
        · rw [hfix₁ d hd, hfix₂ (g d) ((himg d).mp hd)]
        · have hed : g d ∉ E₂ := fun h ↦ hd ((himg d).mpr h)
          have hgs₂ := g.map_s₂ d
          rwa [C₁.split_s₂_of_notMem _ _ _ _ _ hd, C₂.split_s₂_of_notMem _ _ _ _ _ hed] at hgs₂
    }, rfl⟩

end GlueSplit

/-! ### Concrete finite nontrivial witnesses -/

section Witnesses

/-- Edge-flip involution `(i, b) ↦ (i, !b)` on the polygonal chamber set `ZMod n × Bool`. -/
@[expose] def polyS₀ (n : ℕ) : Equiv.Perm (ZMod n × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl

/-- Corner-step involution on `ZMod n × Bool` swapping `(i, true) ↔ (i + 1, false)`. -/
@[expose] def polyS₁ (n : ℕ) : Equiv.Perm (ZMod n × Bool) where
  toFun p := if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
  invFun p := if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
  left_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp
  right_inv := fun ⟨i, b⟩ ↦ by cases b <;> simp

/-- The chamber complex on `ZMod n × Bool` of an `n`-gon with self-paired edges (`s₂ = s₀`). -/
@[expose] def polygonChamberComplex (n : ℕ) : ChamberComplex (ZMod n × Bool) where
  s₀ := polyS₀ n
  s₁ := polyS₁ n
  s₂ := polyS₀ n
  s₀_involutive := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  s₁_involutive := fun ⟨i, b⟩ ↦ by cases b <;> simp [polyS₁]
  s₂_involutive := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  s₀_s₂_involutive := fun ⟨_, b⟩ ↦ by cases b <;> rfl

/-- The mirror-boundary `n`-gon chamber complex on `ZMod n × Bool` (`s₂ = 1`), obtained from
`polygonChamberComplex n` by applying `glue` to `Set.univ`. -/
@[expose] def mirrorPolygonChamberComplex (n : ℕ) : ChamberComplex (ZMod n × Bool) where
  s₀ := polyS₀ n
  s₁ := polyS₁ n
  s₂ := 1
  s₀_involutive := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  s₁_involutive := fun ⟨i, b⟩ ↦ by cases b <;> simp [polyS₁]
  s₂_involutive _ := rfl
  s₀_s₂_involutive := fun ⟨_, b⟩ ↦ by cases b <;> rfl

/-- Applying `glue` to `Set.univ` transforms `polygonChamberComplex n` into
`mirrorPolygonChamberComplex n`. -/
theorem glue_univ_polygonChamberComplex (n : ℕ) :
    (polygonChamberComplex n).glue Set.univ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) =
      mirrorPolygonChamberComplex n :=
  ChamberComplex.ext rfl rfl (Equiv.ext fun p ↦
    (polygonChamberComplex n).glue_s₂_of_mem (E := Set.univ) (fun _ _ ↦ trivial)
      (fun _ _ ↦ trivial) (Set.mem_univ p))

private theorem poly_s₀_mul_s₁_pow (n k : ℕ) (i : ZMod n) :
    (((polygonChamberComplex n).s₀ * (polygonChamberComplex n).s₁) ^ k) (i, true) =
      (i + (k : ZMod n), true) ∧
    (((polygonChamberComplex n).s₀ * (polygonChamberComplex n).s₁) ^ k) (i, false) =
      (i - (k : ZMod n), false) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    constructor
    · change (polygonChamberComplex n).s₀ ((polygonChamberComplex n).s₁
        ((((polygonChamberComplex n).s₀ * (polygonChamberComplex n).s₁) ^ k) (i, true))) = _
      rw [(ih i).1]; change (i + (k : ZMod n) + 1, true) = _; push_cast; ring_nf
    · change (polygonChamberComplex n).s₀ ((polygonChamberComplex n).s₁
        ((((polygonChamberComplex n).s₀ * (polygonChamberComplex n).s₁) ^ k) (i, false))) = _
      rw [(ih i).2]; change (i - (k : ZMod n) - 1, false) = _; push_cast; ring_nf

private theorem poly_s₁_mul_s₂_pow (n k : ℕ) (i : ZMod n) :
    (((polygonChamberComplex n).s₁ * (polygonChamberComplex n).s₂) ^ k) (i, true) =
      (i - (k : ZMod n), true) ∧
    (((polygonChamberComplex n).s₁ * (polygonChamberComplex n).s₂) ^ k) (i, false) =
      (i + (k : ZMod n), false) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    constructor
    · change (polygonChamberComplex n).s₁ ((polygonChamberComplex n).s₂
        ((((polygonChamberComplex n).s₁ * (polygonChamberComplex n).s₂) ^ k) (i, true))) = _
      rw [(ih i).1]; change (i - (k : ZMod n) - 1, true) = _; push_cast; ring_nf
    · change (polygonChamberComplex n).s₁ ((polygonChamberComplex n).s₂
        ((((polygonChamberComplex n).s₁ * (polygonChamberComplex n).s₂) ^ k) (i, false))) = _
      rw [(ih i).2]; change (i + (k : ZMod n) + 1, false) = _; push_cast; ring_nf

/-- For every `n ≥ 1`, `polygonChamberComplex n` is connected on the nontrivial chamber set
`ZMod n × Bool`. -/
theorem isConnected_polygonChamberComplex (n : ℕ) [NeZero n] :
    (polygonChamberComplex n).IsConnected := by
  rw [isConnected_iff]
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  have hs₀ : (polygonChamberComplex n).s₀ ∈ (polygonChamberComplex n).monodromyGroup :=
    Subgroup.subset_closure (by simp)
  have hs₁ : (polygonChamberComplex n).s₁ ∈ (polygonChamberComplex n).monodromyGroup :=
    Subgroup.subset_closure (by simp)
  let r : Equiv.Perm (ZMod n × Bool) := (polygonChamberComplex n).s₀ * (polygonChamberComplex n).s₁
  have hr : r ∈ (polygonChamberComplex n).monodromyGroup := Subgroup.mul_mem _ hs₀ hs₁
  let k : ℕ := (i₂ - i₁).val
  have hk : (k : ZMod n) = i₂ - i₁ := ZMod.natCast_zmod_val (i₂ - i₁)
  cases b₁ <;> cases b₂
  · refine ⟨(polygonChamberComplex n).s₀ * (r ^ k * (polygonChamberComplex n).s₀),
      Subgroup.mul_mem _ hs₀ (Subgroup.mul_mem _ (Subgroup.pow_mem _ hr k) hs₀), ?_⟩
    change (polygonChamberComplex n).s₀ ((r ^ k) (i₁, true)) = (i₂, false)
    rw [(poly_s₀_mul_s₁_pow n k i₁).1, hk]; simp [polygonChamberComplex, polyS₀]
  · refine ⟨r ^ k * (polygonChamberComplex n).s₀,
      Subgroup.mul_mem _ (Subgroup.pow_mem _ hr k) hs₀, ?_⟩
    change (r ^ k) (i₁, true) = (i₂, true)
    rw [(poly_s₀_mul_s₁_pow n k i₁).1, hk]; simp
  · refine ⟨(polygonChamberComplex n).s₀ * r ^ k,
      Subgroup.mul_mem _ hs₀ (Subgroup.pow_mem _ hr k), ?_⟩
    change (polygonChamberComplex n).s₀ ((r ^ k) (i₁, true)) = (i₂, false)
    rw [(poly_s₀_mul_s₁_pow n k i₁).1, hk]; simp [polygonChamberComplex, polyS₀]
  · refine ⟨r ^ k, Subgroup.pow_mem _ hr k, ?_⟩
    rw [(poly_s₀_mul_s₁_pow n k i₁).1, hk]; simp

/-- The trivial chamber complex (`s₀ = s₁ = s₂ = 1`) on `Bool`, providing a nontrivial
disconnected witness. -/
@[expose] def trivialBoolChamberComplex : ChamberComplex Bool where
  s₀ := 1
  s₁ := 1
  s₂ := 1
  s₀_involutive _ := rfl
  s₁_involutive _ := rfl
  s₂_involutive _ := rfl
  s₀_s₂_involutive _ := rfl

/-- `trivialBoolChamberComplex` is not connected on `Bool`. -/
theorem not_isConnected_trivialBoolChamberComplex : ¬ trivialBoolChamberComplex.IsConnected := by
  rw [isConnected_iff]
  push Not
  refine ⟨false, true, fun g hg ↦ ?_⟩
  have hone : g = 1 := by
    refine Subgroup.closure_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, mul_one])
      (fun _ _ ha ↦ by rw [ha, inv_one]) hg
    rintro σ (rfl | rfl | rfl) <;> rfl
  rw [hone]; decide

end Witnesses

end ChamberComplex

namespace DelaneySymbol

section Witnesses

/-- The canonical Delaney–Dress symbol of a closed `n`-gon with constant degrees `m₀₁ = m₁₂ = n`
on `ZMod n × Bool`. -/
@[expose] def polygonDelaneySymbol (n : ℕ) : DelaneySymbol (ZMod n × Bool) where
  toChamberComplex := ChamberComplex.polygonChamberComplex n
  m₀₁ _ := n
  m₁₂ _ := n
  m₀₁_s₀ _ := rfl
  m₀₁_s₁ _ := rfl
  m₁₂_s₁ _ := rfl
  m₁₂_s₂ _ := rfl
  pow_m₀₁_s₀_mul_s₁ := fun ⟨i, b⟩ ↦ by
    cases b
    · rw [(ChamberComplex.poly_s₀_mul_s₁_pow n n i).2]; simp
    · rw [(ChamberComplex.poly_s₀_mul_s₁_pow n n i).1]; simp
  pow_m₁₂_s₁_mul_s₂ := fun ⟨i, b⟩ ↦ by
    cases b
    · rw [(ChamberComplex.poly_s₁_mul_s₂_pow n n i).2]; simp
    · rw [(ChamberComplex.poly_s₁_mul_s₂_pow n n i).1]; simp

/-- The cusped `n`-gon Delaney–Dress symbol on `ZMod n × Bool` with `m₀₁ = n` and ideal cusp
vertex `m₁₂ = 0`. -/
@[expose] def cuspPolygonDelaneySymbol (n : ℕ) : DelaneySymbol (ZMod n × Bool) where
  toChamberComplex := ChamberComplex.polygonChamberComplex n
  m₀₁ _ := n
  m₁₂ _ := 0
  m₀₁_s₀ _ := rfl
  m₀₁_s₁ _ := rfl
  m₁₂_s₁ _ := rfl
  m₁₂_s₂ _ := rfl
  pow_m₀₁_s₀_mul_s₁ := (polygonDelaneySymbol n).pow_m₀₁_s₀_mul_s₁
  pow_m₁₂_s₁_mul_s₂ _ := rfl

/-- Curvature of the closed `n`-gon symbol: $\kappa = 2 - n / 2$ for every `n ≠ 0`. -/
theorem curvature_polygonDelaneySymbol (n : ℕ) [NeZero n] :
    (polygonDelaneySymbol n).curvature = 2 - (n : ℚ) / 2 := by
  have hn : n ≠ 0 := NeZero.ne n
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [curvature_def]
  simp only [polygonDelaneySymbol, degreeTerm_of_ne_zero hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hnq]; ring

/-- Curvature of the cusped `n`-gon symbol: $\kappa = 1 - n / 2$ for every `n ≠ 0`. -/
theorem curvature_cuspPolygonDelaneySymbol (n : ℕ) [NeZero n] :
    (cuspPolygonDelaneySymbol n).curvature = 1 - (n : ℚ) / 2 := by
  have hn : n ≠ 0 := NeZero.ne n
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [curvature_def]
  simp only [cuspPolygonDelaneySymbol, degreeTerm_of_ne_zero hn, degreeTerm_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hnq]; ring

/-- **Non-isomorphic Delaney–Dress symbols witness**: on the finite nontrivial chamber carrier
`ZMod 4 × Bool`, `polygonDelaneySymbol 4` (curvature `0`) and `cuspPolygonDelaneySymbol 4`
(curvature `-1`) are not isomorphic. -/
theorem isEmpty_delaneyEquiv_polygon_cusp :
    IsEmpty (DelaneyEquiv (polygonDelaneySymbol 4) (cuspPolygonDelaneySymbol 4)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcurv := e.curvature_eq
  rw [curvature_polygonDelaneySymbol 4, curvature_cuspPolygonDelaneySymbol 4] at hcurv
  norm_num at hcurv

end Witnesses

end DelaneySymbol

end PaperLib

end
