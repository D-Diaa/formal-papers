module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Gluing Linear Maps on Sums of Submodules

For submodules `U, W` of an `R`-module `X` (where `R` is a `Ring` and `X, T` are `AddCommGroup`s
with `Module R X` and `Module R T`), two `R`-linear maps `f : U →ₗ[R] T` and `g : W →ₗ[R] T`
admit a unique `R`-linear extension `↥(U ⊔ W) →ₗ[R] T` restricting to `f` on `U` and `g` on `W`
if and only if `f` and `g` agree on the intersection `U ⊓ W`. When this compatibility holds, the
glued map `PaperLib.Submodule.glueSup U W f g hagree` sends any decomposition `u + w` (`u ∈ U`,
`w ∈ W`) to `f ⟨u, hu⟩ + g ⟨w, hw⟩`, independently of the choice of decomposition.

## Main definitions

* `PaperLib.Submodule.glueSup`: the glued `R`-linear map `↥(U ⊔ W) →ₗ[R] T` induced by
  `f : U →ₗ[R] T` and `g : W →ₗ[R] T` agreeing on `U ⊓ W`.

## Main results

* `PaperLib.Submodule.glueSup_def`: definitional formula for `PaperLib.Submodule.glueSup` via
  `Submodule.mem_sup`.
* `PaperLib.Submodule.glueSup_apply_of_add_eq`, `PaperLib.Submodule.glueSup_add`: representation
  independence of `PaperLib.Submodule.glueSup` on arbitrary decompositions `u + w` with `u ∈ U`
  and `w ∈ W`.
* `PaperLib.Submodule.glueSup_apply_left`, `PaperLib.Submodule.glueSup_apply_right`: restriction
  evaluations on `U` and `W` along `Submodule.inclusion`.
* `PaperLib.Submodule.glueSup_comp_inclusion_left`,
  `PaperLib.Submodule.glueSup_comp_inclusion_right`: composition identities
  `(PaperLib.Submodule.glueSup U W f g hagree).comp (Submodule.inclusion _) = _`.
* `PaperLib.Submodule.eq_glueSup_iff`, `PaperLib.Submodule.eq_glueSup_iff_comp`: uniqueness
  characterizations of `PaperLib.Submodule.glueSup`.
* `PaperLib.Submodule.existsUnique_linearMap_sup_iff`,
  `PaperLib.Submodule.existsUnique_linearMap_sup_comp_iff`,
  `PaperLib.Submodule.exists_linearMap_sup_iff`: necessary and sufficient overlap-agreement
  criterion for unique linear gluing on `U ⊔ W`.
* `PaperLib.Submodule.existsUnique_linearMap_sup_of_disjoint`: automatic unique gluing when
  `Disjoint U W`.
* `PaperLib.Submodule.glueSup_comp`, `PaperLib.Submodule.glueSup_zero`: naturality under
  post-composition and vanishing on zero maps.

## References

* Serge Lang, *Algebra*, Springer, 2002, `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib.Submodule

open _root_.Submodule (add_mem_sup disjoint_def inclusion mem_bot mem_sup)

section Gluing

variable {R X T : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup T] [Module R T]

/-- Independence of decomposition: if `u₁ + w₁ = u₂ + w₂` with `u₁, u₂ ∈ U` and `w₁, w₂ ∈ W`,
and `f` and `g` agree on `U ⊓ W`, then `f ⟨u₁, hu₁⟩ + g ⟨w₁, hw₁⟩ = f ⟨u₂, hu₂⟩ + g ⟨w₂, hw₂⟩`. -/
private lemma add_map_eq_of_add_eq {U W : _root_.Submodule R X} {f : U →ₗ[R] T} {g : W →ₗ[R] T}
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    {u₁ u₂ w₁ w₂ : X} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (hsum : u₁ + w₁ = u₂ + w₂) :
    f ⟨u₁, hu₁⟩ + g ⟨w₁, hw₁⟩ = f ⟨u₂, hu₂⟩ + g ⟨w₂, hw₂⟩ := by
  have hd : u₁ - u₂ = w₂ - w₁ := by
    calc u₁ - u₂ = (u₁ + w₁) - u₂ - w₁ := by abel
      _ = (u₂ + w₂) - u₂ - w₁ := by rw [hsum]
      _ = w₂ - w₁ := by abel
  have hdU : u₁ - u₂ ∈ U := U.sub_mem hu₁ hu₂
  have hdW : u₁ - u₂ ∈ W := hd ▸ W.sub_mem hw₂ hw₁
  have hfg : f ⟨u₁ - u₂, hdU⟩ = g ⟨u₁ - u₂, hdW⟩ := hagree (u₁ - u₂) hdU hdW
  have hf : f ⟨u₁ - u₂, hdU⟩ = f ⟨u₁, hu₁⟩ - f ⟨u₂, hu₂⟩ := by
    rw [← map_sub f ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩]
    rfl
  have hg : g ⟨u₁ - u₂, hdW⟩ = g ⟨w₂, hw₂⟩ - g ⟨w₁, hw₁⟩ := by
    rw [← map_sub g ⟨w₂, hw₂⟩ ⟨w₁, hw₁⟩]
    exact congrArg g (Subtype.ext hd)
  have hsub : f ⟨u₁, hu₁⟩ - f ⟨u₂, hu₂⟩ = g ⟨w₂, hw₂⟩ - g ⟨w₁, hw₁⟩ := by
    rw [← hf, ← hg, hfg]
  calc f ⟨u₁, hu₁⟩ + g ⟨w₁, hw₁⟩
      = (f ⟨u₁, hu₁⟩ - f ⟨u₂, hu₂⟩) + f ⟨u₂, hu₂⟩ + g ⟨w₁, hw₁⟩ := by abel
    _ = (g ⟨w₂, hw₂⟩ - g ⟨w₁, hw₁⟩) + f ⟨u₂, hu₂⟩ + g ⟨w₁, hw₁⟩ := by rw [hsub]
    _ = f ⟨u₂, hu₂⟩ + g ⟨w₂, hw₂⟩ := by abel

/-- Given submodules `U, W : Submodule R X` and `R`-linear maps `f : U →ₗ[R] T` and
`g : W →ₗ[R] T` that agree on `U ⊓ W`, `PaperLib.Submodule.glueSup U W f g hagree` is the unique
`R`-linear map `↥(U ⊔ W) →ₗ[R] T` extending both `f` and `g`. -/
noncomputable def glueSup (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) :
    ↥(U ⊔ W) →ₗ[R] T where
  toFun x :=
    have hx : ∃ u ∈ U, ∃ w ∈ W, u + w = (x : X) := mem_sup.mp x.2
    f ⟨hx.choose, hx.choose_spec.1⟩ +
      g ⟨hx.choose_spec.2.choose, hx.choose_spec.2.choose_spec.1⟩
  map_add' x y := by
    have hx := mem_sup.mp x.2
    have hy := mem_sup.mp y.2
    have hxy := mem_sup.mp (x + y).2
    have hsum :
        (hx.choose + hy.choose) + (hx.choose_spec.2.choose + hy.choose_spec.2.choose) =
          hxy.choose + hxy.choose_spec.2.choose := by
      calc (hx.choose + hy.choose) + (hx.choose_spec.2.choose + hy.choose_spec.2.choose)
          = (hx.choose + hx.choose_spec.2.choose) + (hy.choose + hy.choose_spec.2.choose) := by
            abel
        _ = (x : X) + y := by
          rw [hx.choose_spec.2.choose_spec.2, hy.choose_spec.2.choose_spec.2]
        _ = ((x + y : ↥(U ⊔ W)) : X) := rfl
        _ = hxy.choose + hxy.choose_spec.2.choose := hxy.choose_spec.2.choose_spec.2.symm
    have heq := add_map_eq_of_add_eq hagree
      hxy.choose_spec.1 (U.add_mem hx.choose_spec.1 hy.choose_spec.1)
      hxy.choose_spec.2.choose_spec.1
      (W.add_mem hx.choose_spec.2.choose_spec.1 hy.choose_spec.2.choose_spec.1) hsum.symm
    have haddU :
        (⟨hx.choose + hy.choose, U.add_mem hx.choose_spec.1 hy.choose_spec.1⟩ : U) =
          ⟨hx.choose, hx.choose_spec.1⟩ + ⟨hy.choose, hy.choose_spec.1⟩ := rfl
    have haddW :
        (⟨hx.choose_spec.2.choose + hy.choose_spec.2.choose,
            W.add_mem hx.choose_spec.2.choose_spec.1 hy.choose_spec.2.choose_spec.1⟩ : W) =
          ⟨hx.choose_spec.2.choose, hx.choose_spec.2.choose_spec.1⟩ +
            ⟨hy.choose_spec.2.choose, hy.choose_spec.2.choose_spec.1⟩ := rfl
    rw [heq, haddU, haddW, map_add, map_add, add_add_add_comm]
  map_smul' r x := by
    have hx := mem_sup.mp x.2
    have hrx := mem_sup.mp (r • x).2
    have hsum : r • hx.choose + r • hx.choose_spec.2.choose =
        hrx.choose + hrx.choose_spec.2.choose := by
      calc r • hx.choose + r • hx.choose_spec.2.choose
          = r • (hx.choose + hx.choose_spec.2.choose) := (smul_add r _ _).symm
        _ = r • (x : X) := by rw [hx.choose_spec.2.choose_spec.2]
        _ = ((r • x : ↥(U ⊔ W)) : X) := rfl
        _ = hrx.choose + hrx.choose_spec.2.choose := hrx.choose_spec.2.choose_spec.2.symm
    have heq := add_map_eq_of_add_eq hagree
      hrx.choose_spec.1 (U.smul_mem r hx.choose_spec.1)
      hrx.choose_spec.2.choose_spec.1
      (W.smul_mem r hx.choose_spec.2.choose_spec.1) hsum.symm
    have hsmulU : (⟨r • hx.choose, U.smul_mem r hx.choose_spec.1⟩ : U) =
        r • ⟨hx.choose, hx.choose_spec.1⟩ := rfl
    have hsmulW :
        (⟨r • hx.choose_spec.2.choose, W.smul_mem r hx.choose_spec.2.choose_spec.1⟩ : W) =
          r • ⟨hx.choose_spec.2.choose, hx.choose_spec.2.choose_spec.1⟩ := rfl
    rw [RingHom.id_apply, heq, hsmulU, hsmulW, map_smul, map_smul, smul_add]

/-- Definitional formula for `PaperLib.Submodule.glueSup` in terms of `Classical.choose` on
`Submodule.mem_sup`. -/
theorem glueSup_def (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    (x : ↥(U ⊔ W)) :
    glueSup U W f g hagree x =
      have hx : ∃ u ∈ U, ∃ w ∈ W, u + w = (x : X) := mem_sup.mp x.2
      f ⟨hx.choose, hx.choose_spec.1⟩ +
        g ⟨hx.choose_spec.2.choose, hx.choose_spec.2.choose_spec.1⟩ := by
  rfl

/-- Representation independence of `PaperLib.Submodule.glueSup`: for any `x : ↥(U ⊔ W)` and any
decomposition `u + w = x` with `u ∈ U` and `w ∈ W`, `glueSup U W f g hagree x` equals
`f ⟨u, hu⟩ + g ⟨w, hw⟩`. -/
theorem glueSup_apply_of_add_eq (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    {x : ↥(U ⊔ W)} {u w : X} (hu : u ∈ U) (hw : w ∈ W) (hx : u + w = x) :
    glueSup U W f g hagree x = f ⟨u, hu⟩ + g ⟨w, hw⟩ := by
  rw [glueSup_def]
  have hmem := mem_sup.mp x.2
  exact add_map_eq_of_add_eq hagree hmem.choose_spec.1 hu
    hmem.choose_spec.2.choose_spec.1 hw (hmem.choose_spec.2.choose_spec.2.trans hx.symm)

/-- Evaluation of `PaperLib.Submodule.glueSup` on a sum `u + w` with `u ∈ U` and `w ∈ W`. -/
theorem glueSup_add (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    {u w : X} (hu : u ∈ U) (hw : w ∈ W) :
    glueSup U W f g hagree ⟨u + w, add_mem_sup hu hw⟩ = f ⟨u, hu⟩ + g ⟨w, hw⟩ :=
  glueSup_apply_of_add_eq U W f g hagree hu hw rfl

/-- `PaperLib.Submodule.glueSup` restricts to `f` along `Submodule.inclusion le_sup_left`. -/
@[simp, grind =]
theorem glueSup_apply_left (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) (u : U) :
    glueSup U W f g hagree (inclusion le_sup_left u) = f u := by
  rw [glueSup_apply_of_add_eq U W f g hagree u.2 W.zero_mem (add_zero (u : X))]
  have hz : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [hz, map_zero, add_zero]

/-- `PaperLib.Submodule.glueSup` restricts to `g` along `Submodule.inclusion le_sup_right`. -/
@[simp, grind =]
theorem glueSup_apply_right (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) (w : W) :
    glueSup U W f g hagree (inclusion le_sup_right w) = g w := by
  rw [glueSup_apply_of_add_eq U W f g hagree U.zero_mem w.2 (zero_add (w : X))]
  have hz : (⟨0, U.zero_mem⟩ : U) = 0 := rfl
  rw [hz, map_zero, zero_add]

/-- Composition of `PaperLib.Submodule.glueSup` with `Submodule.inclusion le_sup_left`
equals `f`. -/
@[simp, grind =]
theorem glueSup_comp_inclusion_left (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) :
    (glueSup U W f g hagree).comp (inclusion le_sup_left) = f := by
  ext u
  exact glueSup_apply_left U W f g hagree u

/-- Composition of `PaperLib.Submodule.glueSup` with `Submodule.inclusion le_sup_right`
equals `g`. -/
@[simp, grind =]
theorem glueSup_comp_inclusion_right (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) :
    (glueSup U W f g hagree).comp (inclusion le_sup_right) = g := by
  ext w
  exact glueSup_apply_right U W f g hagree w

/-- Characterization of when a linear map `h : ↥(U ⊔ W) →ₗ[R] T` equals
`PaperLib.Submodule.glueSup U W f g hagree`. -/
theorem eq_glueSup_iff (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    (h : ↥(U ⊔ W) →ₗ[R] T) :
    h = glueSup U W f g hagree ↔
      (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
        (∀ w : W, h (inclusion le_sup_right w) = g w) := by
  constructor
  · rintro rfl
    exact ⟨glueSup_apply_left U W f g hagree, glueSup_apply_right U W f g hagree⟩
  · rintro ⟨hL, hR⟩
    ext ⟨x, hx⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp hx
    have hsplit :
        (⟨u + w, hx⟩ : ↥(U ⊔ W)) =
          inclusion le_sup_left ⟨u, hu⟩ + inclusion le_sup_right ⟨w, hw⟩ :=
      Subtype.ext rfl
    rw [hsplit, map_add, hL ⟨u, hu⟩, hR ⟨w, hw⟩]
    exact (glueSup_add U W f g hagree hu hw).symm

/-- Composition-level characterization of when a linear map `h : ↥(U ⊔ W) →ₗ[R] T` equals
`PaperLib.Submodule.glueSup U W f g hagree`. -/
theorem eq_glueSup_iff_comp (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩)
    (h : ↥(U ⊔ W) →ₗ[R] T) :
    h = glueSup U W f g hagree ↔
      h.comp (inclusion le_sup_left) = f ∧ h.comp (inclusion le_sup_right) = g := by
  rw [eq_glueSup_iff U W f g hagree h, LinearMap.ext_iff, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply]

/-- **Gluing lemma for linear maps on a sum of submodules**: two linear maps `f : U →ₗ[R] T` and
`g : W →ₗ[R] T` extend (uniquely) to a linear map `↥(U ⊔ W) →ₗ[R] T` if and only if they agree on
every element of `U ⊓ W`. -/
theorem existsUnique_linearMap_sup_iff (U W : _root_.Submodule R X) (f : U →ₗ[R] T)
    (g : W →ₗ[R] T) :
    (∃! h : ↥(U ⊔ W) →ₗ[R] T,
      (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
        (∀ w : W, h (inclusion le_sup_right w) = g w)) ↔
      ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩ := by
  constructor
  · rintro ⟨h, ⟨hL, hR⟩, -⟩ x hxU hxW
    have hincl :
        (inclusion le_sup_left ⟨x, hxU⟩ : ↥(U ⊔ W)) = inclusion le_sup_right ⟨x, hxW⟩ :=
      Subtype.ext rfl
    rw [← hL ⟨x, hxU⟩, ← hR ⟨x, hxW⟩, hincl]
  · intro hagree
    refine ⟨glueSup U W f g hagree,
      ⟨glueSup_apply_left U W f g hagree, glueSup_apply_right U W f g hagree⟩, ?_⟩
    intro h hh
    exact (eq_glueSup_iff U W f g hagree h).mpr hh

/-- Composition-level version of `PaperLib.Submodule.existsUnique_linearMap_sup_iff`. -/
theorem existsUnique_linearMap_sup_comp_iff (U W : _root_.Submodule R X) (f : U →ₗ[R] T)
    (g : W →ₗ[R] T) :
    (∃! h : ↥(U ⊔ W) →ₗ[R] T,
      h.comp (inclusion le_sup_left) = f ∧ h.comp (inclusion le_sup_right) = g) ↔
      ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩ := by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply]
  exact existsUnique_linearMap_sup_iff U W f g

/-- Existence (without explicit uniqueness) of a linear gluing on `U ⊔ W` is equivalent to
agreement on `U ⊓ W`. -/
theorem exists_linearMap_sup_iff (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T) :
    (∃ h : ↥(U ⊔ W) →ₗ[R] T,
      (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
        (∀ w : W, h (inclusion le_sup_right w) = g w)) ↔
      ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩ := by
  constructor
  · rintro ⟨h, hL, hR⟩ x hxU hxW
    have hincl :
        (inclusion le_sup_left ⟨x, hxU⟩ : ↥(U ⊔ W)) = inclusion le_sup_right ⟨x, hxW⟩ :=
      Subtype.ext rfl
    rw [← hL ⟨x, hxU⟩, ← hR ⟨x, hxW⟩, hincl]
  · intro hagree
    exact ⟨glueSup U W f g hagree,
      glueSup_apply_left U W f g hagree, glueSup_apply_right U W f g hagree⟩

/-- When `U` and `W` are disjoint (`Disjoint U W`), any pair of linear maps `f : U →ₗ[R] T` and
`g : W →ₗ[R] T` admits a unique linear gluing on `↥(U ⊔ W)`. -/
theorem existsUnique_linearMap_sup_of_disjoint {U W : _root_.Submodule R X} (hdisj : Disjoint U W)
    (f : U →ₗ[R] T) (g : W →ₗ[R] T) :
    ∃! h : ↥(U ⊔ W) →ₗ[R] T,
      (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
        (∀ w : W, h (inclusion le_sup_right w) = g w) := by
  refine (existsUnique_linearMap_sup_iff U W f g).mpr fun x hxU hxW ↦ ?_
  have hx0 : x = 0 := disjoint_def.mp hdisj x hxU hxW
  subst hx0
  have hu0 : (⟨0, hxU⟩ : U) = 0 := rfl
  have hw0 : (⟨0, hxW⟩ : W) = 0 := rfl
  rw [hu0, hw0, map_zero, map_zero]

/-- Naturality of `PaperLib.Submodule.glueSup` under post-composition by a linear map
`k : T →ₗ[R] S`. -/
theorem glueSup_comp {S : Type*} [AddCommGroup S] [Module R S] (k : T →ₗ[R] S)
    (U W : _root_.Submodule R X) (f : U →ₗ[R] T) (g : W →ₗ[R] T)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩) :
    k.comp (glueSup U W f g hagree) =
      glueSup U W (k.comp f) (k.comp g) fun x hxU hxW ↦ congrArg k (hagree x hxU hxW) := by
  refine (eq_glueSup_iff U W (k.comp f) (k.comp g) _ _).mpr ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · simp [glueSup_apply_left]
  · simp [glueSup_apply_right]

/-- Gluing two zero linear maps yields the zero linear map. -/
@[simp]
theorem glueSup_zero (U W : _root_.Submodule R X)
    (hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W),
      (0 : U →ₗ[R] T) ⟨x, hxU⟩ = (0 : W →ₗ[R] T) ⟨x, hxW⟩ := fun _ _ _ ↦ rfl) :
    glueSup U W (0 : U →ₗ[R] T) (0 : W →ₗ[R] T) hagree = 0 := by
  symm
  exact (eq_glueSup_iff U W 0 0 hagree 0).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end Gluing

section Witnesses

/-- Positive witness on `Fin 3 → ℝ`: for the `xy`-plane `U = ker (proj 2)` and the `yz`-plane
`W = ker (proj 0)` (having nontrivial overlap `U ⊓ W ≠ ⊥` along the `y`-axis and neither contained
in the other), the linear functionals `x ↦ x 0 + 2 * x 1` on `U` and `x ↦ 2 * x 1 + 3 * x 2` on `W`
agree on `U ⊓ W` and glue uniquely to a linear map `h : ↥(U ⊔ W) →ₗ[ℝ] ℝ`, which sends
`(1, 1, 1)` to `6`. -/
private theorem existsUnique_glueSup_finThree_witness :
    let U : _root_.Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 2)
    let W : _root_.Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 0)
    let f : U →ₗ[ℝ] ℝ :=
      LinearMap.domRestrict (LinearMap.proj 0 + (2 : ℝ) • LinearMap.proj 1) U
    let g : W →ₗ[ℝ] ℝ :=
      LinearMap.domRestrict ((2 : ℝ) • LinearMap.proj 1 + (3 : ℝ) • LinearMap.proj 2) W
    U ⊓ W ≠ ⊥ ∧ ¬ U ≤ W ∧ ¬ W ≤ U ∧
      (∃! h : ↥(U ⊔ W) →ₗ[ℝ] ℝ,
        (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
          (∀ w : W, h (inclusion le_sup_right w) = g w)) ∧
      ∀ h : ↥(U ⊔ W) →ₗ[ℝ] ℝ,
        (∀ u : U, h (inclusion le_sup_left u) = f u) →
        (∀ w : W, h (inclusion le_sup_right w) = g w) →
        ∃ hx : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ U ⊔ W, h ⟨fun _ ↦ 1, hx⟩ = 6 := by
  intro U W f g
  have hy_mem : (fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0) ∈ U ⊓ W := by
    refine ⟨?_, ?_⟩ <;> simp [U, W, LinearMap.mem_ker, LinearMap.proj_apply]
  have hne_bot : U ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, mem_bot] at hy_mem
    have h1 := congrFun hy_mem 1
    simp at h1
  have hnot_UW : ¬ U ≤ W := by
    intro hle
    have hxU : (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0) ∈ U := by
      simp [U, LinearMap.mem_ker, LinearMap.proj_apply]
    have hxW := hle hxU
    simp [W, LinearMap.mem_ker, LinearMap.proj_apply] at hxW
  have hnot_WU : ¬ W ≤ U := by
    intro hle
    have hzW : (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) ∈ W := by
      simp [W, LinearMap.mem_ker, LinearMap.proj_apply]
    have hzU := hle hzW
    simp [U, LinearMap.mem_ker, LinearMap.proj_apply] at hzU
  have hagree : ∀ x (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ = g ⟨x, hxW⟩ := by
    intro x hxU hxW
    have hx2 : x 2 = 0 := by simpa [U, LinearMap.mem_ker, LinearMap.proj_apply] using hxU
    have hx0 : x 0 = 0 := by simpa [W, LinearMap.mem_ker, LinearMap.proj_apply] using hxW
    simp [f, g, LinearMap.domRestrict_apply, LinearMap.proj_apply, hx0, hx2]
  have huniq := (existsUnique_linearMap_sup_iff U W f g).mpr hagree
  have hu_mem : (fun i : Fin 3 ↦ if i = 2 then (0 : ℝ) else 1) ∈ U := by
    simp [U, LinearMap.mem_ker, LinearMap.proj_apply]
  have hw_mem : (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) ∈ W := by
    simp [W, LinearMap.mem_ker, LinearMap.proj_apply]
  have h111_eq : (fun i : Fin 3 ↦ if i = 2 then (0 : ℝ) else 1) +
      (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else 0) = (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;> norm_num
  have h111_mem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ U ⊔ W :=
    h111_eq ▸ add_mem_sup hu_mem hw_mem
  refine ⟨hne_bot, hnot_UW, hnot_WU, huniq, fun h hL hR ↦ ⟨h111_mem, ?_⟩⟩
  have heq : h = glueSup U W f g hagree :=
    (eq_glueSup_iff U W f g hagree h).mpr ⟨hL, hR⟩
  rw [heq, glueSup_apply_of_add_eq U W f g hagree hu_mem hw_mem h111_eq]
  simp only [f, g, LinearMap.domRestrict_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  norm_num

/-- Negative counterwitness on `Fin 3 → ℝ`: for the same planes `U = ker (proj 2)` and
`W = ker (proj 0)` with nontrivial overlap `U ⊓ W ≠ ⊥`, the linear functionals
`x ↦ x 0 + x 1` on `U` and `x ↦ 2 * x 1 + x 2` on `W` disagree at `(0, 1, 0) ∈ U ⊓ W`, and
therefore no linear map `h : ↥(U ⊔ W) →ₗ[ℝ] ℝ` restricts to both `f` and `g`. -/
private theorem not_exists_glueSup_finThree_counterwitness :
    let U : _root_.Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 2)
    let W : _root_.Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj 0)
    let f : U →ₗ[ℝ] ℝ :=
      LinearMap.domRestrict
        ((LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj 1) U
    let g : W →ₗ[ℝ] ℝ :=
      LinearMap.domRestrict
        ((2 : ℝ) • (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj 2) W
    U ⊓ W ≠ ⊥ ∧
      (∃ (x : Fin 3 → ℝ) (hxU : x ∈ U) (hxW : x ∈ W), f ⟨x, hxU⟩ ≠ g ⟨x, hxW⟩) ∧
      ¬ ∃ h : ↥(U ⊔ W) →ₗ[ℝ] ℝ,
        (∀ u : U, h (inclusion le_sup_left u) = f u) ∧
          (∀ w : W, h (inclusion le_sup_right w) = g w) := by
  intro U W f g
  let y : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hyU : y ∈ U := by simp [U, y, LinearMap.mem_ker, LinearMap.proj_apply]
  have hyW : y ∈ W := by simp [W, y, LinearMap.mem_ker, LinearMap.proj_apply]
  have hy_mem : y ∈ U ⊓ W := ⟨hyU, hyW⟩
  have hne_bot : U ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, mem_bot] at hy_mem
    have h1 := congrFun hy_mem 1
    simp [y] at h1
  have hdisagree : f ⟨y, hyU⟩ ≠ g ⟨y, hyW⟩ := by
    simp [f, g, y, LinearMap.domRestrict_apply, LinearMap.proj_apply]
  refine ⟨hne_bot, ⟨y, hyU, hyW, hdisagree⟩, ?_⟩
  rw [exists_linearMap_sup_iff]
  intro hagree
  exact hdisagree (hagree y hyU hyW)

end Witnesses

end PaperLib.Submodule
