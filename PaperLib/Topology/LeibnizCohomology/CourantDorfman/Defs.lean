module

public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Courant–Dorfman Carrier, Symmetric Pairing, `2`-Form Graphs, and `B`-Field Shears

This module defines the algebraic carrier and linear-algebraic structures underlying Courant–Dorfman
algebras over an arbitrary commutative ring `R`:

1. **Dorfman carrier and symmetric pairing**:
   on `DorfmanAlgebra R G A := G × (G →ₗ[R] A)`, we provide constructors, projections, module
   structure, and the symmetric `A`-valued pairing `DorfmanAlgebra.pairing`.
2. **Strongly isotropic submodules and Dirac carrier**:
   we define `DorfmanAlgebra.IsStronglyIsotropic`, prove characteristic-free vanishing of
   `DorfmanAlgebra.pairing` on strongly isotropic submodules, and introduce the type synonym
   `DorfmanAlgebra.DiracSubalgebra`.
3. **Interior contractions, `2`-form graphs, and `B`-field shears**:
   we construct `DorfmanAlgebra.twoFormInterior`, `DorfmanAlgebra.graphEmbedding`, the strongly
   isotropic `2`-form graph `DorfmanAlgebra.twoFormGraph`, double contraction
   `DorfmanAlgebra.threeCochainInterior`, and the pairing-preserving `B`-field shear automorphism
   `DorfmanAlgebra.bFieldShear`.

## Main declarations

- `DorfmanAlgebra`, `DorfmanAlgebra.mk`, `DorfmanAlgebra.fst`, `DorfmanAlgebra.snd`,
  `DorfmanAlgebra.pairing`, `DorfmanAlgebra.pairing_symm`: Dorfman carrier and symmetric pairing.
- `DorfmanAlgebra.IsStronglyIsotropic`, `DorfmanAlgebra.DiracSubalgebra`: strong isotropy and
  Dirac subalgebra carrier.
- `DorfmanAlgebra.twoFormInterior`, `DorfmanAlgebra.graphEmbedding`, `DorfmanAlgebra.twoFormGraph`,
  `DorfmanAlgebra.isStronglyIsotropic_twoFormGraph`, `DorfmanAlgebra.threeCochainInterior`,
  `DorfmanAlgebra.bFieldShear`, `DorfmanAlgebra.pairing_bFieldShear`: interior contractions,
  `2`-form graphs, and pairing-preserving `B`-field shears.

## Source correspondence

- `def:lc_dorfman_algebra`: `DorfmanAlgebra`, `DorfmanAlgebra.pairing`,
  `DorfmanAlgebra.pairing_symm`, `DorfmanAlgebra.IsStronglyIsotropic`,
  `DorfmanAlgebra.twoFormInterior`, `DorfmanAlgebra.twoFormGraph`.
- `thm:lc_dorfman_leibniz_and_dirac`: `DorfmanAlgebra.DiracSubalgebra`,
  `DorfmanAlgebra.isStronglyIsotropic_twoFormGraph`.
- `thm:lc_severa_twisted_dorfman`: `DorfmanAlgebra.bFieldShear`,
  `DorfmanAlgebra.pairing_bFieldShear`.
-/

@[expose] public section

universe u v w

/-- The Courant–Dorfman carrier `G × (G →ₗ[R] A)` attached to modules `G` and `A` over a
commutative ring `R`, defined as a dedicated type so that its Dorfman bracket and left Leibniz
algebra instances do not pollute `Prod`. -/
def DorfmanAlgebra (R : Type u) (G : Type v) (A : Type w) [CommRing R]
    [AddCommGroup G] [Module R G] [AddCommGroup A] [Module R A] : Type (max v w) :=
  G × (G →ₗ[R] A)

namespace DorfmanAlgebra

section CarrierPairAndForms

variable {R : Type u} {G : Type v} {A : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup A] [Module R A]

/-- Pair constructor on `DorfmanAlgebra R G A`. -/
def mk (X : G) (α : G →ₗ[R] A) : DorfmanAlgebra R G A := (X, α)

/-- First-coordinate (`G`-valued anchor) projection on `DorfmanAlgebra R G A`. -/
def fst (u : DorfmanAlgebra R G A) : G := Prod.fst u

/-- Second-coordinate (`1`-cochain `G →ₗ[R] A`) projection on `DorfmanAlgebra R G A`. -/
def snd (u : DorfmanAlgebra R G A) : G →ₗ[R] A := Prod.snd u

/-- Definitional characterization of `DorfmanAlgebra.mk`. -/
theorem mk_def (X : G) (α : G →ₗ[R] A) : (mk X α : G × (G →ₗ[R] A)) = (X, α) := rfl

/-- Definitional characterization of `DorfmanAlgebra.fst`. -/
theorem fst_def (u : DorfmanAlgebra R G A) : u.fst = Prod.fst u := rfl

/-- Definitional characterization of `DorfmanAlgebra.snd`. -/
theorem snd_def (u : DorfmanAlgebra R G A) : u.snd = Prod.snd u := rfl

@[simp, grind =]
theorem fst_mk (X : G) (α : G →ₗ[R] A) : (mk X α : DorfmanAlgebra R G A).fst = X := rfl

@[simp, grind =]
theorem snd_mk (X : G) (α : G →ₗ[R] A) : (mk X α : DorfmanAlgebra R G A).snd = α := rfl

@[simp]
theorem mk_fst_snd (u : DorfmanAlgebra R G A) : mk u.fst u.snd = u := rfl

/-- Extensionality for `DorfmanAlgebra`: two pairs are equal if their `fst` and `snd` coordinates
agree. -/
@[ext]
theorem ext {u v : DorfmanAlgebra R G A} (hfst : u.fst = v.fst) (hsnd : u.snd = v.snd) :
    u = v :=
  Prod.ext hfst hsnd

/-- Zero element of `DorfmanAlgebra R G A`. -/
instance instZero : Zero (DorfmanAlgebra R G A) :=
  inferInstanceAs (Zero (G × (G →ₗ[R] A)))

/-- `DorfmanAlgebra R G A` is inhabited by `0`. -/
instance instInhabited : Inhabited (DorfmanAlgebra R G A) := ⟨0⟩

/-- Additive commutative group structure on `DorfmanAlgebra R G A`. -/
instance instAddCommGroup : AddCommGroup (DorfmanAlgebra R G A) :=
  inferInstanceAs (AddCommGroup (G × (G →ₗ[R] A)))

/-- Direct-product `R`-module structure on `DorfmanAlgebra R G A`. -/
instance instModule : Module R (DorfmanAlgebra R G A) :=
  inferInstanceAs (Module R (G × (G →ₗ[R] A)))

/-- `DorfmanAlgebra R G A` is nontrivial whenever the anchor module `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (DorfmanAlgebra R G A) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne G
  ⟨⟨mk x 0, mk y 0, fun h ↦ hxy (congrArg fst h)⟩⟩

/-- `DorfmanAlgebra R G A` is nontrivial if and only if the anchor module `G` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (DorfmanAlgebra R G A) ↔ Nontrivial G := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hG
  rw [not_nontrivial_iff_subsingleton] at hG
  exact huv (ext (Subsingleton.elim _ _) (LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, map_zero]))

@[simp, grind =]
theorem fst_zero : (0 : DorfmanAlgebra R G A).fst = 0 := rfl

@[simp, grind =]
theorem snd_zero : (0 : DorfmanAlgebra R G A).snd = 0 := rfl

@[simp]
theorem mk_zero_zero : (mk 0 0 : DorfmanAlgebra R G A) = 0 := rfl

@[simp, grind =]
theorem fst_add (u v : DorfmanAlgebra R G A) : (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =]
theorem snd_add (u v : DorfmanAlgebra R G A) : (u + v).snd = u.snd + v.snd := rfl

@[simp]
theorem mk_add_mk (X Y : G) (α β : G →ₗ[R] A) :
    (mk X α + mk Y β : DorfmanAlgebra R G A) = mk (X + Y) (α + β) := rfl

@[simp, grind =]
theorem fst_neg (u : DorfmanAlgebra R G A) : (-u).fst = -u.fst := rfl

@[simp, grind =]
theorem snd_neg (u : DorfmanAlgebra R G A) : (-u).snd = -u.snd := rfl

@[simp]
theorem neg_mk (X : G) (α : G →ₗ[R] A) : (-mk X α : DorfmanAlgebra R G A) = mk (-X) (-α) := rfl

@[simp, grind =]
theorem fst_sub (u v : DorfmanAlgebra R G A) : (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =]
theorem snd_sub (u v : DorfmanAlgebra R G A) : (u - v).snd = u.snd - v.snd := rfl

@[simp]
theorem mk_sub_mk (X Y : G) (α β : G →ₗ[R] A) :
    (mk X α - mk Y β : DorfmanAlgebra R G A) = mk (X - Y) (α - β) := rfl

@[simp, grind =]
theorem fst_smul (r : R) (u : DorfmanAlgebra R G A) : (r • u).fst = r • u.fst := rfl

@[simp, grind =]
theorem snd_smul (r : R) (u : DorfmanAlgebra R G A) : (r • u).snd = r • u.snd := rfl

@[simp]
theorem smul_mk (r : R) (X : G) (α : G →ₗ[R] A) :
    (r • mk X α : DorfmanAlgebra R G A) = mk (r • X) (r • α) := rfl

/-- First-coordinate projection bundled as an `R`-linear map `DorfmanAlgebra R G A →ₗ[R] G`. -/
def fstLinearMap : DorfmanAlgebra R G A →ₗ[R] G :=
  LinearMap.fst R G (G →ₗ[R] A)

/-- Definitional characterization of `DorfmanAlgebra.fstLinearMap`. -/
theorem fstLinearMap_def :
    (fstLinearMap : DorfmanAlgebra R G A →ₗ[R] G) = LinearMap.fst R G (G →ₗ[R] A) := rfl

@[simp, grind =]
theorem fstLinearMap_apply (u : DorfmanAlgebra R G A) : fstLinearMap u = u.fst := rfl

/-- Second-coordinate embedding `α ↦ mk 0 α` as an `R`-linear map `(G →ₗ[R] A) →ₗ[R]
DorfmanAlgebra R G A`. -/
def inrLinearMap : (G →ₗ[R] A) →ₗ[R] DorfmanAlgebra R G A :=
  LinearMap.inr R G (G →ₗ[R] A)

/-- Definitional characterization of `DorfmanAlgebra.inrLinearMap`. -/
theorem inrLinearMap_def :
    (inrLinearMap : (G →ₗ[R] A) →ₗ[R] DorfmanAlgebra R G A) = LinearMap.inr R G (G →ₗ[R] A) := rfl

@[simp, grind =]
theorem inrLinearMap_apply (α : G →ₗ[R] A) : inrLinearMap α = mk (0 : G) α := rfl

/-- Symmetric `A`-valued `R`-bilinear pairing `⟨(X, α), (Y, β)⟩ = α(Y) + β(X)` on
`DorfmanAlgebra R G A`. -/
def pairing : DorfmanAlgebra R G A →ₗ[R] DorfmanAlgebra R G A →ₗ[R] A :=
  LinearMap.mk₂ R (fun u v ↦ u.snd v.fst + v.snd u.fst)
    (fun u₁ u₂ v ↦ by simp only [fst_add, snd_add, LinearMap.add_apply, map_add]; abel)
    (fun r u v ↦ by simp only [fst_smul, snd_smul, LinearMap.smul_apply, map_smul, smul_add])
    (fun u v₁ v₂ ↦ by simp only [fst_add, snd_add, LinearMap.add_apply, map_add]; abel)
    (fun r u v ↦ by simp only [fst_smul, snd_smul, LinearMap.smul_apply, map_smul, smul_add])

/-- Definitional formula for `DorfmanAlgebra.pairing`. -/
@[simp, grind =]
theorem pairing_apply (u v : DorfmanAlgebra R G A) :
    pairing u v = u.snd v.fst + v.snd u.fst := rfl

/-- Symmetry of the `A`-valued Courant–Dorfman pairing: `⟨u, v⟩ = ⟨v, u⟩`. -/
theorem pairing_symm (u v : DorfmanAlgebra R G A) : pairing u v = pairing v u :=
  add_comm (u.snd v.fst) (v.snd u.fst)

/-- An `R`-submodule `D` of `DorfmanAlgebra R G A` is strongly isotropic if `u.snd u.fst = 0` for
every `u ∈ D` (unconditionally implying `pairing u v = 0` on `D`). -/
def IsStronglyIsotropic (D : Submodule R (DorfmanAlgebra R G A)) : Prop :=
  ∀ u ∈ D, u.snd u.fst = 0

/-- Definitional characterization of `DorfmanAlgebra.IsStronglyIsotropic`. -/
@[simp, grind =]
theorem isStronglyIsotropic_iff (D : Submodule R (DorfmanAlgebra R G A)) :
    IsStronglyIsotropic D ↔ ∀ u ∈ D, u.snd u.fst = 0 := Iff.rfl

/-- Strong isotropy implies vanishing of the symmetric pairing `pairing u v = 0` for all
`u, v ∈ D`, without any invertibility assumption on `2`. -/
theorem pairing_eq_zero_of_isStronglyIsotropic {D : Submodule R (DorfmanAlgebra R G A)}
    (hD : IsStronglyIsotropic D) {u v : DorfmanAlgebra R G A} (hu : u ∈ D) (hv : v ∈ D) :
    pairing u v = 0 := by
  have huv : (u + v).snd (u + v).fst = 0 := hD (u + v) (D.add_mem hu hv)
  have hu0 : u.snd u.fst = 0 := hD u hu
  have hv0 : v.snd v.fst = 0 := hD v hv
  simp only [fst_add, snd_add, LinearMap.add_apply, map_add, hu0, hv0, zero_add, add_zero] at huv
  rw [pairing_apply, add_comm]
  exact huv

/-- Carrier type synonym for a strongly isotropic Dorfman-involutive submodule `D`, carrying its
induced `LieRing` and `LieAlgebra R` structures. -/
def DiracSubalgebra (D : Submodule R (DorfmanAlgebra R G A)) : Type (max v w) := D

namespace DiracSubalgebra

/-- Coercion from `DiracSubalgebra D` to the ambient `DorfmanAlgebra R G A`. -/
instance instCoeOut (D : Submodule R (DorfmanAlgebra R G A)) :
    CoeOut (DiracSubalgebra D) (DorfmanAlgebra R G A) :=
  ⟨Subtype.val⟩

/-- Extensionality for `DiracSubalgebra D` via coercion to `DorfmanAlgebra R G A`. -/
@[ext]
theorem ext {D : Submodule R (DorfmanAlgebra R G A)} {x y : DiracSubalgebra D}
    (h : (x : DorfmanAlgebra R G A) = y) : x = y :=
  Subtype.ext h

/-- Additive commutative group structure on `DiracSubalgebra D`. -/
instance instAddCommGroup (D : Submodule R (DorfmanAlgebra R G A)) :
    AddCommGroup (DiracSubalgebra D) :=
  inferInstanceAs (AddCommGroup D)

/-- `R`-module structure on `DiracSubalgebra D`. -/
instance instModule (D : Submodule R (DorfmanAlgebra R G A)) :
    Module R (DiracSubalgebra D) :=
  inferInstanceAs (Module R D)

@[simp]
theorem coe_zero (D : Submodule R (DorfmanAlgebra R G A)) :
    ((0 : DiracSubalgebra D) : DorfmanAlgebra R G A) = 0 := rfl

@[simp]
theorem coe_add {D : Submodule R (DorfmanAlgebra R G A)} (x y : DiracSubalgebra D) :
    ((x + y : DiracSubalgebra D) : DorfmanAlgebra R G A) = x + y := rfl

@[simp]
theorem coe_neg {D : Submodule R (DorfmanAlgebra R G A)} (x : DiracSubalgebra D) :
    ((-x : DiracSubalgebra D) : DorfmanAlgebra R G A) = -x := rfl

@[simp]
theorem coe_sub {D : Submodule R (DorfmanAlgebra R G A)} (x y : DiracSubalgebra D) :
    ((x - y : DiracSubalgebra D) : DorfmanAlgebra R G A) = x - y := rfl

@[simp]
theorem coe_smul {D : Submodule R (DorfmanAlgebra R G A)} (r : R) (x : DiracSubalgebra D) :
    ((r • x : DiracSubalgebra D) : DorfmanAlgebra R G A) = r • (x : DorfmanAlgebra R G A) := rfl

end DiracSubalgebra

/-- Left interior contraction `ι_X ω : G →ₗ[R] A` of an alternating `2`-cochain
`ω : AlternatingMap R G A (Fin 2)` given by `(ι_X ω)(Z) = ω ![X, Z]`. -/
def twoFormInterior (ω : AlternatingMap R G A (Fin 2)) : G →ₗ[R] (G →ₗ[R] A) where
  toFun X :=
    { toFun := fun Z ↦ ω ![X, Z]
      map_add' := fun Z₁ Z₂ ↦ by
        have hupd : (![X, Z₁ + Z₂] : Fin 2 → G) = Function.update ![X, Z₁] 1 (Z₁ + Z₂) := by
          ext i; fin_cases i <;> rfl
        have hu1 : Function.update (![X, Z₁] : Fin 2 → G) 1 Z₁ = ![X, Z₁] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update (![X, Z₁] : Fin 2 → G) 1 Z₂ = ![X, Z₂] := by
          ext i; fin_cases i <;> rfl
        rw [hupd, ω.map_update_add, hu1, hu2]
      map_smul' := fun r Z ↦ by
        have hupd : (![X, r • Z] : Fin 2 → G) = Function.update ![X, Z] 1 (r • Z) := by
          ext i; fin_cases i <;> rfl
        have hu : Function.update (![X, Z] : Fin 2 → G) 1 Z = ![X, Z] := by
          ext i; fin_cases i <;> rfl
        rw [hupd, ω.map_update_smul, hu, RingHom.id_apply] }
  map_add' X₁ X₂ := by
    ext Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hupd : (![X₁ + X₂, Z] : Fin 2 → G) = Function.update ![X₁, Z] 0 (X₁ + X₂) := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update (![X₁, Z] : Fin 2 → G) 0 X₁ = ![X₁, Z] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update (![X₁, Z] : Fin 2 → G) 0 X₂ = ![X₂, Z] := by
      ext i; fin_cases i <;> rfl
    rw [hupd, ω.map_update_add, hu1, hu2]
  map_smul' r X := by
    ext Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    have hupd : (![r • X, Z] : Fin 2 → G) = Function.update ![X, Z] 0 (r • X) := by
      ext i; fin_cases i <;> rfl
    have hu : Function.update (![X, Z] : Fin 2 → G) 0 X = ![X, Z] := by
      ext i; fin_cases i <;> rfl
    rw [hupd, ω.map_update_smul, hu]

/-- Definitional formula for `DorfmanAlgebra.twoFormInterior`. -/
@[simp, grind =]
theorem twoFormInterior_apply (ω : AlternatingMap R G A (Fin 2)) (X Z : G) :
    twoFormInterior ω X Z = ω ![X, Z] := rfl

@[simp]
theorem twoFormInterior_zero : twoFormInterior (0 : AlternatingMap R G A (Fin 2)) = 0 := by
  ext X Z; rfl

@[simp]
theorem twoFormInterior_add (ω₁ ω₂ : AlternatingMap R G A (Fin 2)) :
    twoFormInterior (ω₁ + ω₂) = twoFormInterior ω₁ + twoFormInterior ω₂ := by
  ext X Z; rfl

@[simp]
theorem twoFormInterior_neg (ω : AlternatingMap R G A (Fin 2)) :
    twoFormInterior (-ω) = -twoFormInterior ω := by
  ext X Z; rfl

@[simp]
theorem twoFormInterior_sub (ω₁ ω₂ : AlternatingMap R G A (Fin 2)) :
    twoFormInterior (ω₁ - ω₂) = twoFormInterior ω₁ - twoFormInterior ω₂ := by
  ext X Z; rfl

/-- Evaluating `twoFormInterior ω X` on `X` itself vanishes by alternation. -/
theorem twoFormInterior_self (ω : AlternatingMap R G A (Fin 2)) (X : G) :
    twoFormInterior ω X X = 0 :=
  ω.map_eq_zero_of_eq (![X, X]) (i := 0) (j := 1) rfl Fin.zero_ne_one

/-- Skew-symmetry of `twoFormInterior ω`: `ι_X ω Y + ι_Y ω X = 0`. -/
theorem twoFormInterior_swap_add (ω : AlternatingMap R G A (Fin 2)) (X Y : G) :
    twoFormInterior ω X Y + twoFormInterior ω Y X = 0 := by
  rw [twoFormInterior_apply, twoFormInterior_apply]
  have hsw : (![Y, X] : Fin 2 → G) = (![X, Y]) ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [hsw]
  exact ω.map_add_swap (![X, Y]) Fin.zero_ne_one

/-- Graph embedding `X ↦ (X, ι_X ω)` of an alternating `2`-cochain `ω` into
`DorfmanAlgebra R G A`. -/
def graphEmbedding (ω : AlternatingMap R G A (Fin 2)) : G →ₗ[R] DorfmanAlgebra R G A where
  toFun X := mk X (twoFormInterior ω X)
  map_add' X Y := by simp [map_add]
  map_smul' r X := by simp [map_smul]

/-- Definitional formula for `DorfmanAlgebra.graphEmbedding`. -/
@[simp, grind =]
theorem graphEmbedding_apply (ω : AlternatingMap R G A (Fin 2)) (X : G) :
    graphEmbedding ω X = mk X (twoFormInterior ω X) := rfl

/-- The `2`-form graph `R`-submodule `Γ_ω := {(X, ι_X ω) | X ∈ G} ≤ DorfmanAlgebra R G A`. -/
def twoFormGraph (ω : AlternatingMap R G A (Fin 2)) : Submodule R (DorfmanAlgebra R G A) :=
  LinearMap.range (graphEmbedding ω)

/-- Definitional characterization of `DorfmanAlgebra.twoFormGraph`. -/
theorem twoFormGraph_def (ω : AlternatingMap R G A (Fin 2)) :
    twoFormGraph ω = LinearMap.range (graphEmbedding ω) := rfl

@[simp, grind =]
theorem mem_twoFormGraph_iff (ω : AlternatingMap R G A (Fin 2)) (u : DorfmanAlgebra R G A) :
    u ∈ twoFormGraph ω ↔ u.snd = twoFormInterior ω u.fst := by
  rw [twoFormGraph_def, LinearMap.mem_range]
  constructor
  · rintro ⟨X, rfl⟩
    rfl
  · intro hu
    exact ⟨u.fst, ext rfl hu.symm⟩

/-- Every `2`-form graph `twoFormGraph ω` is strongly isotropic in `DorfmanAlgebra R G A`. -/
theorem isStronglyIsotropic_twoFormGraph (ω : AlternatingMap R G A (Fin 2)) :
    IsStronglyIsotropic (twoFormGraph ω) := by
  intro u hu
  rw [mem_twoFormGraph_iff] at hu
  rw [hu, twoFormInterior_self]

/-- Double interior contraction `ι_Y (ι_X Ω) : G →ₗ[R] A` of a degree-`3` multilinear cochain
`Ω : MultilinearMap R (fun _ : Fin 3 ↦ G) A`, sending `Z ↦ Ω ![X, Y, Z]`. -/
def threeCochainInterior (Ω : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (X Y : G) : G →ₗ[R] A where
  toFun Z := Ω ![X, Y, Z]
  map_add' Z₁ Z₂ := by
    have hupd : (![X, Y, Z₁ + Z₂] : Fin 3 → G) = Function.update ![X, Y, Z₁] 2 (Z₁ + Z₂) := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update (![X, Y, Z₁] : Fin 3 → G) 2 Z₁ = ![X, Y, Z₁] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update (![X, Y, Z₁] : Fin 3 → G) 2 Z₂ = ![X, Y, Z₂] := by
      ext i; fin_cases i <;> rfl
    rw [hupd, Ω.map_update_add, hu1, hu2]
  map_smul' r Z := by
    have hupd : (![X, Y, r • Z] : Fin 3 → G) = Function.update ![X, Y, Z] 2 (r • Z) := by
      ext i; fin_cases i <;> rfl
    have hu : Function.update (![X, Y, Z] : Fin 3 → G) 2 Z = ![X, Y, Z] := by
      ext i; fin_cases i <;> rfl
    rw [hupd, Ω.map_update_smul, hu, RingHom.id_apply]

/-- Definitional formula for `DorfmanAlgebra.threeCochainInterior`. -/
@[simp, grind =]
theorem threeCochainInterior_apply (Ω : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (X Y Z : G) : threeCochainInterior Ω X Y Z = Ω ![X, Y, Z] := rfl

@[simp]
theorem threeCochainInterior_zero_left (Ω : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (Y : G) : threeCochainInterior Ω 0 Y = 0 := by
  ext Z
  have h0 : (![(0 : G), Y, Z] : Fin 3 → G) = Function.update ![0, Y, Z] 0 0 := by
    ext i; fin_cases i <;> rfl
  rw [threeCochainInterior_apply, LinearMap.zero_apply, h0, Ω.map_update_zero]

@[simp]
theorem threeCochainInterior_zero_right (Ω : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ G) A)
    (X : G) : threeCochainInterior Ω X 0 = 0 := by
  ext Z
  have h0 : (![X, (0 : G), Z] : Fin 3 → G) = Function.update ![X, 0, Z] 1 0 := by
    ext i; fin_cases i <;> rfl
  rw [threeCochainInterior_apply, LinearMap.zero_apply, h0, Ω.map_update_zero]

/-- The `B`-field shear `R`-linear automorphism `e_B(X, α) = (X, α + ι_X B)` of
`DorfmanAlgebra R G A` associated to an alternating `2`-cochain `B : AlternatingMap R G A (Fin 2)`.
-/
def bFieldShear (B : AlternatingMap R G A (Fin 2)) :
    DorfmanAlgebra R G A ≃ₗ[R] DorfmanAlgebra R G A where
  toFun u := mk u.fst (u.snd + twoFormInterior B u.fst)
  map_add' u v := ext rfl (by simp only [snd_mk, snd_add, fst_add, map_add]; abel)
  map_smul' r u :=
    ext rfl (by simp only [snd_mk, snd_smul, fst_smul, map_smul, smul_add, RingHom.id_apply])
  invFun u := mk u.fst (u.snd - twoFormInterior B u.fst)
  left_inv u := ext rfl (by simp)
  right_inv u := ext rfl (by simp)

/-- Definitional formula for `DorfmanAlgebra.bFieldShear`. -/
theorem bFieldShear_def (B : AlternatingMap R G A (Fin 2)) (u : DorfmanAlgebra R G A) :
    bFieldShear B u = mk u.fst (u.snd + twoFormInterior B u.fst) := rfl

@[simp, grind =]
theorem fst_bFieldShear (B : AlternatingMap R G A (Fin 2)) (u : DorfmanAlgebra R G A) :
    (bFieldShear B u).fst = u.fst := rfl

@[simp, grind =]
theorem snd_bFieldShear (B : AlternatingMap R G A (Fin 2)) (u : DorfmanAlgebra R G A) :
    (bFieldShear B u).snd = u.snd + twoFormInterior B u.fst := rfl

/-- Explicit pointwise formula for the inverse `B`-field shear `(bFieldShear B).symm`. -/
theorem bFieldShear_symm_apply (B : AlternatingMap R G A (Fin 2)) (u : DorfmanAlgebra R G A) :
    (bFieldShear B).symm u = mk u.fst (u.snd - twoFormInterior B u.fst) := rfl

@[simp]
theorem bFieldShear_symm (B : AlternatingMap R G A (Fin 2)) :
    (bFieldShear B).symm = bFieldShear (-B) := by
  ext u : 1
  exact ext rfl (by simp [bFieldShear_symm_apply, sub_eq_add_neg])

@[simp]
theorem bFieldShear_zero :
    bFieldShear (0 : AlternatingMap R G A (Fin 2)) = LinearEquiv.refl R (DorfmanAlgebra R G A) := by
  ext u : 1
  exact ext rfl (by simp)

@[simp]
theorem bFieldShear_trans (B₁ B₂ : AlternatingMap R G A (Fin 2)) :
    (bFieldShear B₁).trans (bFieldShear B₂) = bFieldShear (B₁ + B₂) := by
  ext u : 1
  exact ext rfl (by simp [add_assoc])

/-- Every `B`-field shear `bFieldShear B` preserves the symmetric pairing `DorfmanAlgebra.pairing`
in arbitrary characteristic. -/
theorem pairing_bFieldShear (B : AlternatingMap R G A (Fin 2)) (u v : DorfmanAlgebra R G A) :
    pairing (bFieldShear B u) (bFieldShear B v) = pairing u v := by
  simp only [pairing_apply, fst_bFieldShear, snd_bFieldShear, LinearMap.add_apply]
  have hskew : twoFormInterior B u.fst v.fst + twoFormInterior B v.fst u.fst = 0 :=
    twoFormInterior_swap_add B u.fst v.fst
  calc
    u.snd v.fst + twoFormInterior B u.fst v.fst + (v.snd u.fst + twoFormInterior B v.fst u.fst) =
      (u.snd v.fst + v.snd u.fst) +
        (twoFormInterior B u.fst v.fst + twoFormInterior B v.fst u.fst) := by abel
    _ = u.snd v.fst + v.snd u.fst := by rw [hskew, add_zero]

end CarrierPairAndForms

end DorfmanAlgebra
