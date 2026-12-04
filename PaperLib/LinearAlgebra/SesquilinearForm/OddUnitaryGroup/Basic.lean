module

public import PaperLib.LinearAlgebra.SesquilinearForm.OddUnitaryGroup.Heisenberg
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odd Unitary Groups, ESD Transvections, Hyperbolic Pairs, and Witt Index

This module develops Petrov's odd unitary groups, Eichler--Siegel--Dickson (ESD) transvections,
hyperbolic pairs, the Witt index, and orthogonal hyperbolic direct-sum splittings over an arbitrary
associative unital ring `R` with pseudoinvolution `σ`:

1. **Isometries, parameter preservation, congruence, and `PaperLib.OddUnitary.Group`**:
   `IsIsometry`, `isometryGroup`, `PreservesOddForm` (compatible with `evenScalars` and
   `evenVectors`), `IsCongruentMod` (equivalence relation and
   `IsCongruentMod L f id → PreservesOddForm L L f`),
   `PaperLib.OddUnitary.Group L : Subgroup (V ≃ₗ[Rᵐᵒᵖ] V)`, monotonicity, and
   `Group (OddFormParameter.max hB) = isometryGroup B`.
2. **Eichler--Siegel--Dickson (ESD) transvections**: `esdTransvectionMap`, composition law,
   `esdTransvectionEquiv`, isometry and congruence proofs, `esdTransvectionEquiv_mem_group`
   (Petrov's Lemma 1), `esdTransvection`, inverse, conjugation, and left/right scalar shifts.
3. **Orthogonal complements, hyperbolic pairs, Witt index, and splitting**: `orthogonal`,
   `IsHyperbolicPair`, `IsOrthogonalHyperbolicFamily`, `wittIndex : ℕ∞`, linear independence,
   idempotent `hypProj`, `isCompl_span_hyperbolic_orthogonal`, and Heisenberg decomposition.
4. **Concrete witnesses over `ℤ` and `GaussianInt`**: ESD transvections and nontrivial elements in
   `Group (OddFormParameter.max ...)` for `PaperLib.Matrix.intSymmMatrix` and
   `PaperLib.Matrix.gaussianUnitIAntiHermMatrix`, nontrivial (`≠ 1`) ESD transvections over `ℤ` and
   `GaussianInt`, and a hyperbolic pair witness on `Fin 2 → ℤ` with `[[0, 1], [1, 0]]`.

## Main declarations

* `PaperLib.OddUnitary.IsIsometry`, `PaperLib.OddUnitary.isometryGroup`,
  `PaperLib.OddUnitary.PreservesOddForm`, `PaperLib.OddUnitary.IsCongruentMod`,
  `PaperLib.OddUnitary.Group`, `PaperLib.OddUnitary.group_max_eq_isometryGroup`: isometries,
  congruence modulo an odd form parameter, and Petrov's odd unitary group.
* `PaperLib.OddUnitary.esdTransvectionMap`, `PaperLib.OddUnitary.esdTransvectionEquiv`,
  `PaperLib.OddUnitary.esdTransvectionEquiv_mem_group`, `PaperLib.OddUnitary.esdTransvection`,
  `PaperLib.OddUnitary.conj_esdTransvectionEquiv`,
  `PaperLib.OddUnitary.esdTransvectionMap_smul_left`,
  `PaperLib.OddUnitary.esdTransvectionMap_add_smul_right`: ESD transvections and Petrov's Lemma 1.
* `PaperLib.OddUnitary.orthogonal`, `PaperLib.OddUnitary.IsHyperbolicPair`,
  `PaperLib.OddUnitary.IsOrthogonalHyperbolicFamily`, `PaperLib.OddUnitary.wittIndex`,
  `PaperLib.OddUnitary.hypProj`, `PaperLib.OddUnitary.isCompl_span_hyperbolic_orthogonal`:
  hyperbolic pairs, Witt index, and splitting.

## References

* V. A. Petrov, *Odd Unitary Groups*, Journal of Mathematical Sciences (2005),
  doi:10.1007/s10958-005-0372-z.
* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Grundlehren der
  mathematischen Wissenschaften 291, Springer-Verlag (1989), doi:10.1007/978-3-662-13152-7.
* N. Bourbaki, *Algèbre. Chapitre IX*, Springer-Verlag (2007), ISBN 978-3-540-35338-6.
-/

public section

namespace PaperLib.OddUnitary

/-! ### Private Algebraic Helpers -/

private lemma map_invOne_mul_invOne {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (a : R) :
    σ (σ.invOne * a) * σ.invOne = σ a := by
  rw [σ.map_invOne_mul, mul_assoc, σ.map_one_mul_invOne, mul_one]

private lemma map_one_mul_conj {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (s : R) :
    σ (σ 1 * s) = σ s * σ.invOne := by
  rw [σ.map_mul, σ.involutive, mul_one]

private lemma map_twist_conj {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R) (s x t : R) :
    σ (σ s * σ.invOne * x * t) = σ t * σ.invOne * σ x * s := by
  calc
    σ (σ s * σ.invOne * x * t)
        = σ t * σ.invOne * σ (σ s * σ.invOne * x) := σ.map_mul _ t
    _ = σ t * σ.invOne * (σ x * σ.invOne * σ (σ s * σ.invOne)) := by rw [σ.map_mul _ x]
    _ = σ t * σ.invOne * (σ x * σ.invOne * (σ 1 * s)) := by rw [σ.map_mul_invOne, σ.involutive]
    _ = σ t * σ.invOne * (σ x * (σ.invOne * σ 1) * s) := by simp only [mul_assoc]
    _ = σ t * σ.invOne * σ x * s := by
        rw [σ.invOne_mul_map_one, mul_one]; simp only [mul_assoc]

/-! ### Section 1: Isometries, Odd Form Preservation, Congruence, and `OddUnitary.Group` -/

section IsometryAndCongruence

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V V' V'' : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]
  [AddCommGroup V'] [Module Rᵐᵒᵖ V'] [AddCommGroup V''] [Module Rᵐᵒᵖ V'']

/-- A map `f : V → V'` is an **isometry** from `B : σ.SesqForm V` to `B' : σ.SesqForm V'` if
`B' (f u) (f v) = B u v` for all `u, v : V`. -/
@[expose] def IsIsometry (B : σ.SesqForm V) (B' : σ.SesqForm V') (f : V → V') : Prop :=
  ∀ u v : V, B' (f u) (f v) = B u v

/-- Definitional unfolding of `PaperLib.OddUnitary.IsIsometry`. -/
theorem isIsometry_def (B : σ.SesqForm V) (B' : σ.SesqForm V') (f : V → V') :
    IsIsometry B B' f = ∀ u v : V, B' (f u) (f v) = B u v := rfl

/-- Pointwise characterization of `PaperLib.OddUnitary.IsIsometry`. -/
@[grind =]
theorem isIsometry_iff (B : σ.SesqForm V) (B' : σ.SesqForm V') (f : V → V') :
    IsIsometry B B' f ↔ ∀ u v : V, B' (f u) (f v) = B u v := Iff.rfl

namespace IsIsometry

/-- Evaluating an isometry preserves the sesquilinear pairing. -/
theorem eq {B : σ.SesqForm V} {B' : σ.SesqForm V'} {f : V → V'}
    (hf : IsIsometry B B' f) (u v : V) : B' (f u) (f v) = B u v := hf u v

/-- The identity map is an isometry. -/
theorem id (B : σ.SesqForm V) : IsIsometry B B _root_.id := fun _ _ ↦ rfl

/-- Composition of isometries is an isometry. -/
theorem comp {B : σ.SesqForm V} {B' : σ.SesqForm V'} {B'' : σ.SesqForm V''}
    {f : V → V'} {g : V' → V''} (hg : IsIsometry B' B'' g) (hf : IsIsometry B B' f) :
    IsIsometry B B'' (g ∘ f) := fun u v ↦ by simp only [Function.comp_apply, hg.eq, hf.eq]

/-- The inverse of a bijective isometry is an isometry. -/
theorem symm {B : σ.SesqForm V} {B' : σ.SesqForm V'} (e : V ≃ₗ[Rᵐᵒᵖ] V')
    (he : IsIsometry B B' e) : IsIsometry B' B e.symm := fun u v ↦ by
  rw [← he.eq (e.symm u) (e.symm v), e.apply_symm_apply, e.apply_symm_apply]

end IsIsometry

/-- The **isometry group** `isometryGroup B : Subgroup (V ≃ₗ[Rᵐᵒᵖ] V)` of right `R`-linear
automorphisms preserving `B`. -/
def isometryGroup (B : σ.SesqForm V) : Subgroup (V ≃ₗ[Rᵐᵒᵖ] V) where
  carrier := {f : V ≃ₗ[Rᵐᵒᵖ] V | IsIsometry B B f}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg u v := by
    change B (f (g u)) (f (g v)) = B u v; rw [hf.eq (g u) (g v), hg.eq u v]
  inv_mem' {f} hf := IsIsometry.symm f hf

/-- Definitional unfolding of `PaperLib.OddUnitary.isometryGroup`. -/
theorem isometryGroup_def (B : σ.SesqForm V) :
    (isometryGroup B : Set (V ≃ₗ[Rᵐᵒᵖ] V)) = {f : V ≃ₗ[Rᵐᵒᵖ] V | IsIsometry B B f} := by rfl

/-- Membership characterization for `PaperLib.OddUnitary.isometryGroup`. -/
@[simp, grind =]
theorem mem_isometryGroup_iff (B : σ.SesqForm V) {f : V ≃ₗ[Rᵐᵒᵖ] V} :
    f ∈ isometryGroup B ↔ IsIsometry B B f := Iff.rfl

section OddFormMaps

variable {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
variable {B' : σ.SesqForm V'} {hB' : B'.IsAntiHermitian}
variable {B'' : σ.SesqForm V''} {hB'' : B''.IsAntiHermitian}

/-- A map `f : V → V'` **preserves odd form parameters** from `L` to `L'` if `(f u, r) ∈ L'`
whenever `(u, r) ∈ L`. -/
@[expose] def PreservesOddForm (L : OddFormParameter hB) (L' : OddFormParameter hB') (f : V → V') :
    Prop :=
  ∀ (u : V) (r : R), (⟨u, r⟩ : Heisenberg hB) ∈ L → (⟨f u, r⟩ : Heisenberg hB') ∈ L'

/-- Definitional unfolding of `PaperLib.OddUnitary.PreservesOddForm`. -/
theorem preservesOddForm_def (L : OddFormParameter hB) (L' : OddFormParameter hB') (f : V → V') :
    PreservesOddForm L L' f =
      ∀ (u : V) (r : R), (⟨u, r⟩ : Heisenberg hB) ∈ L → (⟨f u, r⟩ : Heisenberg hB') ∈ L' := rfl

/-- Pointwise characterization of `PaperLib.OddUnitary.PreservesOddForm`. -/
theorem preservesOddForm_iff (L : OddFormParameter hB) (L' : OddFormParameter hB') (f : V → V') :
    PreservesOddForm L L' f ↔
      ∀ (u : V) (r : R), (⟨u, r⟩ : Heisenberg hB) ∈ L → (⟨f u, r⟩ : Heisenberg hB') ∈ L' :=
  Iff.rfl

namespace PreservesOddForm

/-- The identity map preserves every odd form parameter. -/
theorem id (L : OddFormParameter hB) : PreservesOddForm L L _root_.id := fun _ _ h ↦ h

/-- Composition of maps preserving odd form parameters preserves odd form parameters. -/
theorem comp {L : OddFormParameter hB} {L' : OddFormParameter hB'} {L'' : OddFormParameter hB''}
    {f : V → V'} {g : V' → V''} (hg : PreservesOddForm L' L'' g) (hf : PreservesOddForm L L' f) :
    PreservesOddForm L L'' (g ∘ f) := fun u r hu ↦ hg (f u) r (hf u r hu)

/-- A map preserving odd form parameters and sending `0` to `0` maps `L.evenScalars` into
`L'.evenScalars`. -/
theorem evenScalars {L : OddFormParameter hB} {L' : OddFormParameter hB'} {f : V → V'}
    (hf : PreservesOddForm L L' f) (hf0 : f 0 = 0) : L.evenScalars ≤ L'.evenScalars := by
  intro a ha; rw [OddFormParameter.mem_evenScalars_iff] at ha ⊢
  simpa only [hf0] using hf 0 a ha

/-- A map preserving odd form parameters carries `L.evenVectors` into `L'.evenVectors`. -/
theorem evenVectors {L : OddFormParameter hB} {L' : OddFormParameter hB'} {f : V → V'}
    (hf : PreservesOddForm L L' f) {u : V} (hu : u ∈ L.evenVectors) : f u ∈ L'.evenVectors := by
  obtain ⟨a, ha⟩ := (OddFormParameter.mem_evenVectors_iff L).mp hu
  exact (OddFormParameter.mem_evenVectors_iff L').mpr ⟨a, hf u a ha⟩

end PreservesOddForm

section Congruence

variable {V₀ : Type*}

/-- Two maps `f, g : V₀ → V'` are **congruent modulo `L'`** if
`(f v - g v, B' (g v - f v) (g v)) ∈ L'` for all `v : V₀`. -/
@[expose] def IsCongruentMod (L' : OddFormParameter hB') (f g : V₀ → V') : Prop :=
  ∀ v : V₀, (⟨f v - g v, B' (g v - f v) (g v)⟩ : Heisenberg hB') ∈ L'

/-- Definitional unfolding of `PaperLib.OddUnitary.IsCongruentMod`. -/
theorem isCongruentMod_def (L' : OddFormParameter hB') (f g : V₀ → V') :
    IsCongruentMod L' f g =
      ∀ v : V₀, (⟨f v - g v, B' (g v - f v) (g v)⟩ : Heisenberg hB') ∈ L' := rfl

/-- Pointwise characterization of `PaperLib.OddUnitary.IsCongruentMod`. -/
@[grind =]
theorem isCongruentMod_iff (L' : OddFormParameter hB') (f g : V₀ → V') :
    IsCongruentMod L' f g ↔
      ∀ v : V₀, (⟨f v - g v, B' (g v - f v) (g v)⟩ : Heisenberg hB') ∈ L' := Iff.rfl

namespace IsCongruentMod

/-- Congruence modulo `L'` is reflexive. -/
theorem refl (L' : OddFormParameter hB') (f : V₀ → V') : IsCongruentMod L' f f := fun v ↦ by
  have h0 : (⟨f v - f v, B' (f v - f v) (f v)⟩ : Heisenberg hB') = 1 := by ext <;> simp
  rw [h0]; exact one_mem L'

/-- Congruence modulo `L'` is symmetric. -/
theorem symm {L' : OddFormParameter hB'} {f g : V₀ → V'} (hfg : IsCongruentMod L' f g) :
    IsCongruentMod L' g f := fun v ↦ by
  have hinv : (⟨f v - g v, B' (g v - f v) (g v)⟩ : Heisenberg hB')⁻¹ =
      ⟨g v - f v, B' (f v - g v) (f v)⟩ := by
    ext
    · simp only [Heisenberg.inv_vec, neg_sub]
    · simp only [Heisenberg.inv_scalar]
      rw [← neg_sub (g v) (f v), B'.map_neg_left, B'.map_neg_right, neg_neg, ← B'.map_neg_right,
        ← B'.map_add_right]
      have hvec : -g v + (g v - f v) = -f v := by abel
      rw [hvec, B'.map_neg_right, ← B'.map_neg_left, neg_sub]
  rw [← hinv]; exact inv_mem (hfg v)

/-- Congruence modulo `L'` is transitive. -/
theorem trans {L' : OddFormParameter hB'} {f g h : V₀ → V'}
    (hfg : IsCongruentMod L' f g) (hgh : IsCongruentMod L' g h) :
    IsCongruentMod L' f h := fun v ↦ by
  have hmul : (⟨f v - g v, B' (g v - f v) (g v)⟩ : Heisenberg hB') *
      ⟨g v - h v, B' (h v - g v) (h v)⟩ = ⟨f v - h v, B' (h v - f v) (h v)⟩ := by
    ext
    · simp only [Heisenberg.mul_vec]; abel
    · simp only [Heisenberg.mul_scalar]
      rw [← neg_sub (g v) (f v), B'.map_neg_left, ← neg_sub (h v) (g v), B'.map_neg_right,
        neg_neg, add_assoc (B' (g v - f v) (g v)), add_comm (B' (h v - g v) (h v)), ← add_assoc,
        ← B'.map_add_right, add_sub_cancel, ← B'.map_add_left]
      have hvec : g v - f v + (h v - g v) = h v - f v := by abel
      rw [hvec]
  rw [← hmul]; exact mul_mem (hfg v) (hgh v)

/-- Congruence modulo `L'` is preserved by precomposition on the right. -/
theorem comp_right {V₁ : Type*} {L' : OddFormParameter hB'} {f₁ f₂ : V₀ → V'}
    (h : IsCongruentMod L' f₁ f₂) (g : V₁ → V₀) : IsCongruentMod L' (f₁ ∘ g) (f₂ ∘ g) :=
  fun v ↦ h (g v)

end IsCongruentMod

end Congruence

/-- Any map congruent to `_root_.id` modulo `L` preserves `L`. -/
theorem preservesOddForm_of_isCongruentMod_id {L : OddFormParameter hB} {f : V → V}
    (hf : IsCongruentMod L f _root_.id) : PreservesOddForm L L f := fun v r hvr ↦ by
  have hmul : (⟨f v - _root_.id v, B (_root_.id v - f v) (_root_.id v)⟩ : Heisenberg hB) *
      ⟨v, r⟩ = ⟨f v, r⟩ := by
    ext <;> simp only [Heisenberg.mul_vec, Heisenberg.mul_scalar, id_eq]
    · abel
    · rw [← neg_sub (f v) v, B.map_neg_left]; abel
  rw [← hmul]; exact mul_mem (hf v) hvr

/-- Petrov's **odd unitary group** `Group L` (`U(V, q)`) of right `R`-linear automorphisms
preserving `B` and congruent to `_root_.id` modulo `L`. -/
def Group (L : OddFormParameter hB) : Subgroup (V ≃ₗ[Rᵐᵒᵖ] V) where
  carrier := {f : V ≃ₗ[Rᵐᵒᵖ] V | IsIsometry B B f ∧ IsCongruentMod L f _root_.id}
  one_mem' := ⟨IsIsometry.id B, by simpa using IsCongruentMod.refl L _root_.id⟩
  mul_mem' {f g} hf hg := ⟨by simpa [mul_apply_eq_comp] using hf.1.comp hg.1,
    by simpa [mul_apply_eq_comp] using (hf.2.comp_right g).trans hg.2⟩
  inv_mem' {f} hf := ⟨IsIsometry.symm f hf.1, IsCongruentMod.symm
    (by simpa [isCongruentMod_iff, Function.comp_def] using hf.2.comp_right f.symm)⟩

/-- Definitional unfolding of `PaperLib.OddUnitary.Group`. -/
theorem group_def (L : OddFormParameter hB) :
    (Group L : Set (V ≃ₗ[Rᵐᵒᵖ] V)) =
      {f : V ≃ₗ[Rᵐᵒᵖ] V | IsIsometry B B f ∧ IsCongruentMod L f _root_.id} := by rfl

/-- Membership characterization for `PaperLib.OddUnitary.Group`. -/
@[simp, grind =]
theorem mem_group_iff (L : OddFormParameter hB) {f : V ≃ₗ[Rᵐᵒᵖ] V} :
    f ∈ Group L ↔ IsIsometry B B f ∧ IsCongruentMod L f _root_.id := Iff.rfl

/-- Every element of `OddUnitary.Group L` lies in `isometryGroup B`. -/
theorem group_le_isometryGroup (L : OddFormParameter hB) : Group L ≤ isometryGroup B :=
  fun _ hf ↦ hf.1

/-- Every element of `OddUnitary.Group L` is an isometry of `B`. -/
theorem isIsometry_of_mem_group {L : OddFormParameter hB} {f : V ≃ₗ[Rᵐᵒᵖ] V}
    (hf : f ∈ Group L) : IsIsometry B B f := hf.1

/-- Every element of `OddUnitary.Group L` is congruent to `_root_.id` modulo `L`. -/
theorem isCongruentMod_of_mem_group {L : OddFormParameter hB} {f : V ≃ₗ[Rᵐᵒᵖ] V}
    (hf : f ∈ Group L) : IsCongruentMod L f _root_.id := hf.2

/-- Every element of `OddUnitary.Group L` preserves `L`. -/
theorem preservesOddForm_of_mem_group {L : OddFormParameter hB} {f : V ≃ₗ[Rᵐᵒᵖ] V}
    (hf : f ∈ Group L) : PreservesOddForm L L f := preservesOddForm_of_isCongruentMod_id hf.2

/-- `OddUnitary.Group` is monotone with respect to inclusion of odd form parameters. -/
theorem group_mono {L₁ L₂ : OddFormParameter hB} (h : L₁ ≤ L₂) : Group L₁ ≤ Group L₂ :=
  fun _ hf ↦ ⟨hf.1, fun v ↦ h (hf.2 v)⟩

/-- Every isometry `f : V → V` of an anti-Hermitian form `B` is congruent to `_root_.id` modulo
`OddFormParameter.max hB`. -/
theorem isCongruentMod_max_id (hB : B.IsAntiHermitian) {f : V → V} (hf : IsIsometry B B f) :
    IsCongruentMod (OddFormParameter.max hB) f _root_.id := fun v ↦ by
  rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk, id_eq]
  have hswap : -σ (B (v - f v) v) = B v (v - f v) := (hB.eq v (v - f v)).symm
  have hsub : B (f v - v) (f v - v) = B (v - f v) (v - f v) := by
    rw [← neg_sub v (f v), B.map_neg_left, B.map_neg_right, neg_neg]
  rw [sub_eq_add_neg (B (v - f v) v), hswap, hsub, B.map_sub_left, B.map_sub_right,
    B.map_sub_left, B.map_sub_right, B.map_sub_right, hf.eq v v]
  abel

/-- For the maximal odd form parameter `OddFormParameter.max hB`, `Group (max hB)` coincides with
the full bijective isometry group `isometryGroup B`. -/
theorem group_max_eq_isometryGroup (hB : B.IsAntiHermitian) :
    Group (OddFormParameter.max hB) = isometryGroup B :=
  le_antisymm (group_le_isometryGroup _) fun _ hf ↦ ⟨hf, isCongruentMod_max_id hB hf⟩

end OddFormMaps

end IsometryAndCongruence

/-! ### Section 2: Eichler--Siegel--Dickson Transvections -/

section ESDTransvections

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]

/-- The **Eichler--Siegel--Dickson (ESD) transvection** `T_{u, v}(r) : V →ₗ[Rᵐᵒᵖ] V` associated
to vectors `u, v : V` and scalar `r : R`:
`w ↦ w + op (σ.invOne * (B v w + r * B u w)) • u + op (B u w) • v`. -/
def esdTransvectionMap (B : σ.SesqForm V) (u v : V) (r : R) : V →ₗ[Rᵐᵒᵖ] V where
  toFun w := w + MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u +
    MulOpposite.op (B u w) • v
  map_add' w₁ w₂ := by
    simp only [B.map_add_right, mul_add, MulOpposite.op_add, add_smul]
    abel
  map_smul' c w := by
    let a : R := MulOpposite.unop c
    have hc : c = MulOpposite.op a := (MulOpposite.op_unop c).symm
    have h1 : MulOpposite.op (σ.invOne * (B v w * a + r * (B u w * a))) • u =
        c • (MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u) := by
      have hid : σ.invOne * (B v w * a + r * (B u w * a)) =
          (σ.invOne * (B v w + r * B u w)) * a := by simp only [mul_add, add_mul, mul_assoc]
      rw [hid, MulOpposite.op_mul, mul_smul, ← hc]
    have h2 : MulOpposite.op (B u w * a) • v = c • (MulOpposite.op (B u w) • v) := by
      rw [MulOpposite.op_mul, mul_smul, ← hc]
    simp only [RingHom.id_apply, smul_add]
    rw [hc, B.map_smul_right, B.map_smul_right, ← hc, h1, h2]

/-- Definitional unfolding of `PaperLib.OddUnitary.esdTransvectionMap`. -/
theorem esdTransvectionMap_def (B : σ.SesqForm V) (u v : V) (r : R) (w : V) :
    esdTransvectionMap B u v r w =
      w + MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u +
        MulOpposite.op (B u w) • v := by rfl

/-- Evaluation formula for `PaperLib.OddUnitary.esdTransvectionMap`. -/
@[simp, grind =]
theorem esdTransvectionMap_apply (B : σ.SesqForm V) (u v : V) (r : R) (w : V) :
    esdTransvectionMap B u v r w =
      w + MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u +
        MulOpposite.op (B u w) • v := by rfl

/-- Evaluating `esdTransvectionMap` at `v = 0` and `r = 0` yields `LinearMap.id`. -/
@[simp]
theorem esdTransvectionMap_zero_right (B : σ.SesqForm V) (u : V) :
    esdTransvectionMap B u 0 0 = LinearMap.id := by ext w; simp

/-- Composition law for ESD transvections sharing the left vector `u`:
`T_{u, v'}(r') ∘ₗ T_{u, v}(r) = T_{u, v' + v}(r' + r + B v' v)` whenever `B u u = 0`,
`B u v = 0`, and `B v' u = 0`. -/
theorem esdTransvectionMap_comp (B : σ.SesqForm V) {u v v' : V} (r r' : R)
    (huu : B u u = 0) (huv : B u v = 0) (hv'u : B v' u = 0) :
    (esdTransvectionMap B u v' r').comp (esdTransvectionMap B u v r) =
      esdTransvectionMap B u (v' + v) (r' + r + B v' v) := by
  ext w
  rw [LinearMap.comp_apply, esdTransvectionMap_apply, esdTransvectionMap_apply]
  have hBu : B u (w + MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u +
      MulOpposite.op (B u w) • v) = B u w := by
    simp only [B.map_add_right, B.map_smul_right, huu, huv, zero_mul, add_zero]
  have hBv' : B v' (w + MulOpposite.op (σ.invOne * (B v w + r * B u w)) • u +
      MulOpposite.op (B u w) • v) = B v' w + B v' v * B u w := by
    simp only [B.map_add_right, B.map_smul_right, hv'u, zero_mul, add_zero]
  rw [hBu, hBv', esdTransvectionMap_apply, B.map_add_left]
  have hc : σ.invOne * (B v' w + B v' v * B u w + r' * B u w) + σ.invOne * (B v w + r * B u w) =
      σ.invOne * (B v' w + B v w + (r' + r + B v' v) * B u w) := by
    simp only [mul_add, add_mul]; abel
  have hvec : ∀ x y z p q : V, x + y + z + p + q = x + (p + y) + (q + z) := fun _ _ _ _ _ ↦ by
    abel
  rw [hvec, ← add_smul, ← MulOpposite.op_add, hc, ← smul_add]

/-- Composition law for ESD transvections under an anti-Hermitian form `hB : B.IsAntiHermitian`,
taking `B u v' = 0` directly instead of `B v' u = 0`. -/
theorem esdTransvectionMap_comp_of_isAntiHermitian {B : σ.SesqForm V} (hB : B.IsAntiHermitian)
    {u v v' : V} (r r' : R) (huu : B u u = 0) (huv : B u v = 0) (huv' : B u v' = 0) :
    (esdTransvectionMap B u v' r').comp (esdTransvectionMap B u v r) =
      esdTransvectionMap B u (v' + v) (r' + r + B v' v) :=
  esdTransvectionMap_comp B r r' huu huv (hB.isRefl huv')

/-- If `(⟨u, 0⟩ : Heisenberg hB) ∈ L`, then `u` is isotropic (`B u u = 0`). -/
theorem self_eq_zero_of_mem {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u : V} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) : B u u = 0 := by
  have h := L.scalar_sub_conj_of_mem hu; rw [σ.map_zero, sub_zero] at h; exact h.symm

/-- Bundle an ESD transvection as a right `R`-linear automorphism `V ≃ₗ[Rᵐᵒᵖ] V` whenever
`B u u = 0`, `B u v = 0`, and `(⟨v, r⟩ : Heisenberg hB).trace = 0`, with inverse
`esdTransvectionMap B u (-v) (-σ r)`. -/
def esdTransvectionEquiv {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    V ≃ₗ[Rᵐᵒᵖ] V :=
  LinearEquiv.ofLinearMap (esdTransvectionMap B u v r) (esdTransvectionMap B u (-v) (-σ r))
    (by
      rw [esdTransvectionMap_comp B (-σ r) r huu
        (by rw [B.map_neg_right, huv, neg_zero]) (hB.isRefl huv), add_neg_cancel]
      rw [Heisenberg.trace_mk] at htr
      have htr' : r + (-σ r) + B v (-v) = 0 := by
        rw [B.map_neg_right, ← sub_eq_add_neg, ← sub_eq_add_neg, htr]
      rw [htr', esdTransvectionMap_zero_right])
    (by
      rw [esdTransvectionMap_comp B r (-σ r) huu huv
        (by rw [B.map_neg_left, hB.isRefl huv, neg_zero]), neg_add_cancel]
      rw [Heisenberg.trace_mk] at htr
      have htr' : -σ r + r + B (-v) v = 0 := by
        rw [B.map_neg_left, ← sub_eq_add_neg, add_comm (-σ r) r, ← sub_eq_add_neg, htr]
      rw [htr', esdTransvectionMap_zero_right])

/-- Definitional unfolding of `PaperLib.OddUnitary.esdTransvectionEquiv` at its underlying linear
map. -/
theorem esdTransvectionEquiv_def {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) (w : V) :
    esdTransvectionEquiv hB huu huv htr w = esdTransvectionMap B u v r w := by rfl

/-- Underlying right `R`-linear endomorphism of `esdTransvectionEquiv`. -/
theorem esdTransvectionEquiv_toLinearMap {B : σ.SesqForm V} (hB : B.IsAntiHermitian)
    {u v : V} {r : R} (huu : B u u = 0) (huv : B u v = 0)
    (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    (esdTransvectionEquiv hB huu huv htr : V →ₗ[Rᵐᵒᵖ] V) = esdTransvectionMap B u v r := by rfl

/-- Evaluating `PaperLib.OddUnitary.esdTransvectionEquiv` agrees with `esdTransvectionMap`. -/
@[simp, grind =]
theorem esdTransvectionEquiv_apply {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) (w : V) :
    esdTransvectionEquiv hB huu huv htr w = esdTransvectionMap B u v r w := by rfl

/-- Evaluating the inverse of `PaperLib.OddUnitary.esdTransvectionEquiv`. -/
@[simp, grind =]
theorem esdTransvectionEquiv_symm_apply {B : σ.SesqForm V} (hB : B.IsAntiHermitian)
    {u v : V} {r : R} (huu : B u u = 0) (huv : B u v = 0)
    (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) (w : V) :
    (esdTransvectionEquiv hB huu huv htr).symm w = esdTransvectionMap B u (-v) (-σ r) w := by rfl

/-- Group-inverse formula `(esdTransvectionEquiv hB huu huv htr)⁻¹ = T_{u, -v}(-σ r)`. -/
theorem esdTransvectionEquiv_inv {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    (esdTransvectionEquiv hB huu huv htr)⁻¹ =
      esdTransvectionEquiv (v := -v) (r := -σ r) hB huu (by rw [B.map_neg_right, huv, neg_zero])
        (by rw [← OddFormParameter.inv_eq_mk_neg_conj_of_trace_eq_zero htr, Heisenberg.trace_inv,
          htr, neg_zero]) := by ext w; rfl

/-- Composition of `esdTransvectionEquiv`s sharing the left vector `u`. -/
theorem esdTransvectionEquiv_comp {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v v' : V}
    {r r' : R} (huu : B u u = 0) (huv : B u v = 0) (huv' : B u v' = 0)
    (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) (htr' : (⟨v', r'⟩ : Heisenberg hB).trace = 0) :
    esdTransvectionEquiv hB huu huv' htr' * esdTransvectionEquiv hB huu huv htr =
      esdTransvectionEquiv (v := v' + v) (r := r' + r + B v' v) hB huu
        (by rw [B.map_add_right, huv', huv, add_zero])
        (by
          have hmul : (⟨v' + v, r' + r + B v' v⟩ : Heisenberg hB) = ⟨v', r'⟩ * ⟨v, r⟩ := rfl
          rw [hmul, Heisenberg.trace_mul, htr', htr, add_zero]) := by
  ext w; rw [mul_apply_eq_comp]
  exact LinearMap.congr_fun (esdTransvectionMap_comp_of_isAntiHermitian hB r r' huu huv huv') w

/-- Every ESD transvection `esdTransvectionMap B u v r` satisfying `B u u = 0`, `B u v = 0`,
and `(⟨v, r⟩ : Heisenberg hB).trace = 0` is an isometry of `B`. -/
theorem esdTransvection_isIsometry {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    IsIsometry B B (esdTransvectionMap B u v r) := fun x y ↦ by
  let α : R := B u x
  let a : R := B v x + r * α
  have htrace : -r + σ r + B v v = 0 := by
    rw [Heisenberg.trace_mk] at htr
    calc -r + σ r + B v v = -(r - σ r - B v v) := by abel
      _ = 0 := by rw [htr, neg_zero]
  simp only [esdTransvectionMap_apply, B.map_add_left, B.map_add_right, B.map_smul_left,
    B.map_smul_right, huu, huv, hB.isRefl huv, mul_zero, zero_mul, add_zero]
  rw [hB.eq x u, hB.eq x v]
  have hσa_left : σ (σ.invOne * (B v x + r * B u x)) * σ.invOne =
      σ (B v x) + σ α * σ.invOne * σ r := by
    change σ (σ.invOne * a) * σ.invOne = σ (B v x) + σ α * σ.invOne * σ r
    rw [map_invOne_mul_invOne]; simp only [a, map_add, σ.map_mul]
  rw [hσa_left]
  calc B x y + -σ α * (σ.invOne * (B v y + r * B u y)) + -σ (B v x) * B u y +
        (σ (B v x) + σ α * σ.invOne * σ r) * B u y +
        (σ α * σ.invOne * B v y + σ α * σ.invOne * (B v v * B u y))
      = B x y + σ α * σ.invOne * (-r + σ r + B v v) * B u y := by
        simp only [neg_mul, mul_neg, mul_add, add_mul, mul_assoc]; abel
    _ = B x y := by rw [htrace, mul_zero, zero_mul, add_zero]

/-- Every `esdTransvectionEquiv` is an isometry of `B`. -/
theorem esdTransvectionEquiv_isIsometry {B : σ.SesqForm V} (hB : B.IsAntiHermitian)
    {u v : V} {r : R} (huu : B u u = 0) (huv : B u v = 0)
    (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    IsIsometry B B (esdTransvectionEquiv hB huu huv htr) :=
  esdTransvection_isIsometry hB huu huv htr

/-- When `(⟨u, 0⟩ : Heisenberg hB) ∈ L`, `(⟨v, r⟩ : Heisenberg hB) ∈ L`, and `B u v = 0`, the ESD
transvection `esdTransvectionMap B u v r` is congruent to `_root_.id` modulo `L`. -/
theorem esdTransvection_isCongruentMod_id {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v : V} {r : R}
    (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L)
    (huv : B u v = 0) :
    IsCongruentMod L (esdTransvectionMap B u v r) _root_.id := fun w ↦ by
  let α : R := B u w
  let a : R := B v w + r * α
  let y : R := σ α * σ.invOne * B v w
  let z : R := σ α * σ.invOne * r * α
  have h1 : (⟨u, 0⟩ : Heisenberg hB).act (σ.invOne * a) ∈ L := L.act_mem hu (σ.invOne * a)
  have h2 : (⟨v, r⟩ : Heisenberg hB).act α ∈ L := L.act_mem hvr α
  have hprod : ((⟨u, 0⟩ : Heisenberg hB).act (σ.invOne * a)) * ((⟨v, r⟩ : Heisenberg hB).act α) =
      ⟨esdTransvectionMap B u v r w - w, z⟩ := by
    ext
    · simp only [Heisenberg.mul_vec, Heisenberg.act_vec, esdTransvectionMap_apply]; abel
    · simp only [Heisenberg.mul_scalar, Heisenberg.act_scalar, Heisenberg.act_vec,
        B.map_smul_left, B.map_smul_right, huv, mul_zero, zero_mul, add_zero, zero_add]; rfl
  have htotal :
      (((⟨u, 0⟩ : Heisenberg hB).act (σ.invOne * a)) * ((⟨v, r⟩ : Heisenberg hB).act α)) *
          ⟨0, (-y - z) + σ (-y - z)⟩ =
        ⟨esdTransvectionMap B u v r w - _root_.id w,
          B (_root_.id w - esdTransvectionMap B u v r w) (_root_.id w)⟩ := by
    rw [hprod]; ext
    · simp only [Heisenberg.mul_vec, add_zero, id_eq]
    · simp only [Heisenberg.mul_scalar, B.map_zero_right, add_zero, id_eq]
      have hwsub : w - esdTransvectionMap B u v r w =
          -(MulOpposite.op (σ.invOne * a) • u + MulOpposite.op α • v) := by
        simp only [esdTransvectionMap_apply]; abel
      rw [hwsub, B.map_neg_left, B.map_add_left, B.map_smul_left, B.map_smul_left,
        map_invOne_mul_invOne]
      have hσy : σ y = σ (B v w) * α := by
        have h := map_twist_conj σ α (B v w) 1
        rw [mul_one, σ.map_one_mul_invOne, one_mul] at h; exact h
      have hσz : σ z = σ α * σ.invOne * σ r * α := map_twist_conj σ α r α
      have hσa_exp : σ a * α = σ (B v w) * α + σ α * σ.invOne * σ r * α := by
        simp only [a, map_add, σ.map_mul, add_mul]
      rw [hσa_exp, ← hσy, ← hσz]; simp only [map_sub, map_neg]; abel
  rw [← htotal]
  exact mul_mem (mul_mem h1 h2)
    (L.mem_of_mem_Lmin (mk_zero_add_conj_mem_Lmin hB (-y - z)))

/-- **Petrov's Lemma 1**: every ESD transvection `esdTransvectionEquiv hB huu huv htr` with
`(⟨u, 0⟩ : Heisenberg hB) ∈ L` and `(⟨v, r⟩ : Heisenberg hB) ∈ L` belongs to `OddUnitary.Group L`.
-/
theorem esdTransvectionEquiv_mem_group {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v : V} {r : R}
    (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L)
    (huv : B u v = 0) :
    esdTransvectionEquiv hB (self_eq_zero_of_mem L hu) huv (L.trace_eq_zero_of_mem hvr) ∈
      Group L :=
  ⟨esdTransvectionEquiv_isIsometry hB (self_eq_zero_of_mem L hu) huv (L.trace_eq_zero_of_mem hvr),
    esdTransvection_isCongruentMod_id L hu hvr huv⟩

/-- An ESD transvection bundled directly as an element of `PaperLib.OddUnitary.Group L`. -/
def esdTransvection {B : σ.SesqForm V} {hB : B.IsAntiHermitian} (L : OddFormParameter hB)
    {u v : V} {r : R} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L)
    (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) : Group L :=
  ⟨esdTransvectionEquiv hB (self_eq_zero_of_mem L hu) huv (L.trace_eq_zero_of_mem hvr),
    esdTransvectionEquiv_mem_group L hu hvr huv⟩

/-- Definitional unfolding of `PaperLib.OddUnitary.esdTransvection`. -/
theorem esdTransvection_def {B : σ.SesqForm V} {hB : B.IsAntiHermitian} (L : OddFormParameter hB)
    {u v : V} {r : R} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L)
    (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) :
    esdTransvection L hu hvr huv =
      ⟨esdTransvectionEquiv hB (self_eq_zero_of_mem L hu) huv (L.trace_eq_zero_of_mem hvr),
        esdTransvectionEquiv_mem_group L hu hvr huv⟩ := by rfl

/-- Coercion of `esdTransvection L hu hvr huv` to `V ≃ₗ[Rᵐᵒᵖ] V`. -/
@[simp, grind =]
theorem coe_esdTransvection {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v : V} {r : R} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L)
    (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) :
    ((esdTransvection L hu hvr huv : Group L) : V ≃ₗ[Rᵐᵒᵖ] V) =
      esdTransvectionEquiv hB (self_eq_zero_of_mem L hu) huv (L.trace_eq_zero_of_mem hvr) := by rfl

/-- Pointwise evaluation of `PaperLib.OddUnitary.esdTransvection`. -/
theorem esdTransvection_apply {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v : V} {r : R} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L)
    (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) (w : V) :
    ((esdTransvection L hu hvr huv : Group L) : V ≃ₗ[Rᵐᵒᵖ] V) w =
      esdTransvectionMap B u v r w := by rfl

/-- Inverse of `OddUnitary.esdTransvection` in `OddUnitary.Group L`. -/
theorem esdTransvection_inv {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v : V} {r : R} (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L)
    (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) :
    (esdTransvection L hu hvr huv)⁻¹ =
      esdTransvection (v := -v) (r := -σ r) L hu (L.inv_scalar_of_mem hvr)
        (by rw [B.map_neg_right, huv, neg_zero]) := by ext w; rfl

/-- Composition of `OddUnitary.esdTransvection`s in `OddUnitary.Group L` sharing `u`. -/
theorem esdTransvection_comp {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v v' : V} {r r' : R}
    (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L)
    (hv'r' : (⟨v', r'⟩ : Heisenberg hB) ∈ L) (huv : B u v = 0) (huv' : B u v' = 0) :
    esdTransvection L hu hv'r' huv' * esdTransvection L hu hvr huv =
      esdTransvection (v := v' + v) (r := r' + r + B v' v) L hu
        (by
          have hmul : (⟨v' + v, r' + r + B v' v⟩ : Heisenberg hB) = ⟨v', r'⟩ * ⟨v, r⟩ := rfl
          rw [hmul]; exact mul_mem hv'r' hvr)
        (by rw [B.map_add_right, huv', huv, add_zero]) := by
  ext w; rw [Subgroup.coe_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun (esdTransvectionMap_comp_of_isAntiHermitian hB r r'
    (self_eq_zero_of_mem L hu) huv huv') w

/-- Conjugation of `esdTransvectionEquiv` by a bijective isometry `g : V ≃ₗ[Rᵐᵒᵖ] V'`. -/
theorem conj_esdTransvectionEquiv {V' : Type*} [AddCommGroup V'] [Module Rᵐᵒᵖ V']
    {B : σ.SesqForm V} (hB : B.IsAntiHermitian) {B' : σ.SesqForm V'} (hB' : B'.IsAntiHermitian)
    (g : V ≃ₗ[Rᵐᵒᵖ] V') (hg : IsIsometry B B' g) {u v : V} {r : R}
    (huu : B u u = 0) (huv : B u v = 0) (htr : (⟨v, r⟩ : Heisenberg hB).trace = 0) :
    g.symm.trans ((esdTransvectionEquiv hB huu huv htr).trans g) =
      esdTransvectionEquiv (u := g u) (v := g v) (r := r) hB'
        (by rw [hg.eq u u, huu]) (by rw [hg.eq u v, huv])
        (by simpa [Heisenberg.trace_mk, hg.eq v v] using htr) := by
  ext w'
  simp only [LinearEquiv.trans_apply, esdTransvectionEquiv_apply, esdTransvectionMap_apply,
    map_add, map_smul]
  have hBw : ∀ x : V, B x (g.symm w') = B' (g x) w' := fun x ↦ by
    rw [← hg.eq x (g.symm w'), g.apply_symm_apply]
  rw [g.apply_symm_apply, hBw v, hBw u]

/-- Conjugation of `esdTransvection` by a bijective morphism `g : V ≃ₗ[Rᵐᵒᵖ] V'` preserving both
the sesquilinear forms and the odd form parameters. -/
theorem conj_esdTransvection {V' : Type*} [AddCommGroup V'] [Module Rᵐᵒᵖ V']
    {B : σ.SesqForm V} {hB : B.IsAntiHermitian} {B' : σ.SesqForm V'} {hB' : B'.IsAntiHermitian}
    (L : OddFormParameter hB) (L' : OddFormParameter hB') (g : V ≃ₗ[Rᵐᵒᵖ] V')
    (hg : IsIsometry B B' g) (hgL : PreservesOddForm L L' g) {u v : V} {r : R}
    (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) (hvr : (⟨v, r⟩ : Heisenberg hB) ∈ L)
    (huv : B u v = 0) :
    g.symm.trans (((esdTransvection L hu hvr huv : Group L) : V ≃ₗ[Rᵐᵒᵖ] V).trans g) =
      ((esdTransvection (u := g u) (v := g v) (r := r) L' (hgL u 0 hu) (hgL v r hvr)
        (by rw [hg.eq u v, huv]) : Group L') : V' ≃ₗ[Rᵐᵒᵖ] V') := by
  rw [coe_esdTransvection, coe_esdTransvection]
  exact conj_esdTransvectionEquiv hB hB' g hg (self_eq_zero_of_mem L hu) huv
    (L.trace_eq_zero_of_mem hvr)

/-- Left scalar-shift identity for ESD transvections:
`T_{u s, v}(r) = T_{u, v t}(σ t * σ.invOne * r * t)` where `t = σ s * σ.invOne`. -/
theorem esdTransvectionMap_smul_left (B : σ.SesqForm V) (u v : V) (s r : R) :
    esdTransvectionMap B (MulOpposite.op s • u) v r =
      esdTransvectionMap B u (MulOpposite.op (σ s * σ.invOne) • v)
        (σ (σ s * σ.invOne) * σ.invOne * r * (σ s * σ.invOne)) := by
  ext w
  let t : R := σ s * σ.invOne
  have hσt : σ t = σ 1 * s := by dsimp only [t]; rw [σ.map_mul_invOne, σ.involutive]
  have hsm : ∀ (a b : R) (x : V), MulOpposite.op b • (MulOpposite.op a • x) =
      MulOpposite.op (a * b) • x := fun _ _ _ ↦ by rw [← mul_smul, ← MulOpposite.op_mul]
  simp only [esdTransvectionMap_apply, B.map_smul_left]
  rw [hsm, hsm, hσt]
  have hcoef : s * (σ.invOne * (B v w + r * (σ s * σ.invOne * B u w))) =
      σ.invOne * (σ 1 * s * σ.invOne * B v w +
        σ 1 * s * σ.invOne * r * (σ s * σ.invOne) * B u w) := by
    calc s * (σ.invOne * (B v w + r * (σ s * σ.invOne * B u w)))
        = (σ.invOne * σ 1) * (s * (σ.invOne * (B v w + r * (σ s * σ.invOne * B u w)))) := by
          rw [σ.invOne_mul_map_one, one_mul]
      _ = σ.invOne * (σ 1 * s * σ.invOne * B v w +
            σ 1 * s * σ.invOne * r * (σ s * σ.invOne) * B u w) := by
          simp only [mul_add, mul_assoc]
  change w + MulOpposite.op (s * (σ.invOne * (B v w + r * (t * B u w)))) • u +
      MulOpposite.op (t * B u w) • v =
    w + MulOpposite.op (σ.invOne * (σ 1 * s * σ.invOne * B v w +
        σ 1 * s * σ.invOne * r * t * B u w)) • u + MulOpposite.op (t * B u w) • v
  rw [hcoef]

/-- Right scalar-shift identity for ESD transvections:
`T_{u, v' + u s}(r) = T_{u, v'}(r + σ 1 * s + σ (σ 1 * s))`. -/
theorem esdTransvectionMap_add_smul_right (B : σ.SesqForm V) (u v' : V) (s r : R) :
    esdTransvectionMap B u (v' + MulOpposite.op s • u) r =
      esdTransvectionMap B u v' (r + σ 1 * s + σ (σ 1 * s)) := by
  ext w
  simp only [esdTransvectionMap_apply, B.map_add_left, B.map_smul_left, smul_add]
  have h1 : MulOpposite.op (B u w) • (MulOpposite.op s • u) =
      MulOpposite.op (s * B u w) • u := by rw [← mul_smul, ← MulOpposite.op_mul]
  have hre : ∀ x y z p : V, x + y + (z + p) = x + (y + p) + z := fun _ _ _ _ ↦ by abel
  rw [h1, hre, ← add_smul, ← MulOpposite.op_add]
  have hcoef : σ.invOne * (B v' w + σ s * σ.invOne * B u w + r * B u w) + s * B u w =
      σ.invOne * (B v' w + (r + σ 1 * s + σ (σ 1 * s)) * B u w) := by
    rw [map_one_mul_conj σ s]; simp only [mul_add, add_mul, mul_assoc]
    rw [← mul_assoc σ.invOne (σ 1), σ.invOne_mul_map_one, one_mul]; abel
  rw [hcoef]

/-- Bundled right scalar-shift identity for `esdTransvection` in `OddUnitary.Group L`. -/
theorem esdTransvection_add_smul_right {B : σ.SesqForm V} {hB : B.IsAntiHermitian}
    (L : OddFormParameter hB) {u v' : V} (s r : R)
    (hu : (⟨u, 0⟩ : Heisenberg hB) ∈ L) (hv'r : (⟨v', r⟩ : Heisenberg hB) ∈ L)
    (huv' : B u v' = 0) :
    esdTransvection (v := v' + MulOpposite.op s • u) (r := r) L hu
        (by
          have hmul : (⟨v', r⟩ : Heisenberg hB) * ((⟨u, 0⟩ : Heisenberg hB).act s) =
              ⟨v' + MulOpposite.op s • u, r⟩ := by
            ext
            · simp only [Heisenberg.mul_vec, Heisenberg.act_vec]
            · simp only [Heisenberg.mul_scalar, Heisenberg.act_scalar, Heisenberg.act_vec,
                B.map_smul_right, hB.isRefl huv', mul_zero, zero_mul, add_zero]
          rw [← hmul]; exact mul_mem hv'r (L.act_mem hu s))
        (by rw [B.map_add_right, huv', B.map_smul_right, self_eq_zero_of_mem L hu, zero_mul,
          add_zero]) =
      esdTransvection (v := v') (r := r + σ 1 * s + σ (σ 1 * s)) L hu
        (by
          have hmul : (⟨v', r⟩ : Heisenberg hB) * ⟨0, σ 1 * s + σ (σ 1 * s)⟩ =
              ⟨v', r + σ 1 * s + σ (σ 1 * s)⟩ := by
            ext
            · simp only [Heisenberg.mul_vec, add_zero]
            · simp only [Heisenberg.mul_scalar, B.map_zero_right, add_zero, add_assoc]
          rw [← hmul]
          exact mul_mem hv'r (L.mem_of_mem_Lmin (mk_zero_add_conj_mem_Lmin hB (σ 1 * s))))
        huv' := by
  ext w; exact LinearMap.congr_fun (esdTransvectionMap_add_smul_right B u v' s r) w

end ESDTransvections

private lemma eq_zero_of_neg_map_one_mul {R : Type*} [Ring R] (σ : Ring.Pseudoinvolution R)
    {a : R} (h : -σ 1 * a = 0) : a = 0 := by
  have hmul := congrArg (fun t : R ↦ σ.invOne * t) h
  rw [neg_mul, mul_neg, ← mul_assoc, σ.invOne_mul_map_one, one_mul, mul_zero, neg_eq_zero] at hmul
  exact hmul

private lemma sesq_smul_unop {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
    {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V] (B : σ.SesqForm V) (u v : V) (c : Rᵐᵒᵖ) :
    B u (c • v) = B u v * MulOpposite.unop c := by
  have hc : c • v = MulOpposite.op (MulOpposite.unop c) • v := by rw [MulOpposite.op_unop]
  rw [hc, B.map_smul_right]

/-! ### Section 3: Orthogonal Complements, Hyperbolic Pairs, Witt Index, and Splitting -/

section Hyperbolic

variable {R : Type*} [Ring R] {σ : Ring.Pseudoinvolution R}
variable {V : Type*} [AddCommGroup V] [Module Rᵐᵒᵖ V]

/-- The **orthogonal complement** `S^\perp` of a subset `S : Set V` with respect to `B`,
forming a right `R`-submodule `{w : V | ∀ u ∈ S, B u w = 0}`. -/
def orthogonal (B : σ.SesqForm V) (S : Set V) : Submodule Rᵐᵒᵖ V where
  carrier := {w : V | ∀ u ∈ S, B u w = 0}
  zero_mem' u _ := B.map_zero_right u
  add_mem' {w₁ w₂} hw₁ hw₂ u hu := by rw [B.map_add_right, hw₁ u hu, hw₂ u hu, add_zero]
  smul_mem' s {w} hw u hu := by
    change B u (MulOpposite.op (MulOpposite.unop s) • w) = 0
    rw [B.map_smul_right, hw u hu, zero_mul]

/-- Definitional unfolding of `PaperLib.OddUnitary.orthogonal`. -/
theorem orthogonal_def (B : σ.SesqForm V) (S : Set V) :
    (orthogonal B S : Set V) = {w : V | ∀ u ∈ S, B u w = 0} := by rfl

/-- Membership characterization for `PaperLib.OddUnitary.orthogonal`. -/
@[grind =]
theorem mem_orthogonal_iff (B : σ.SesqForm V) (S : Set V) {w : V} :
    w ∈ orthogonal B S ↔ ∀ u ∈ S, B u w = 0 := Iff.rfl

/-- `orthogonal B` is antitone in the subset `S`. -/
theorem orthogonal_anti (B : σ.SesqForm V) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    orthogonal B S₂ ≤ orthogonal B S₁ := fun _ hw u hu ↦ hw u (h hu)

/-- The orthogonal complement of the span of `S` coincides with the orthogonal complement of `S`.
-/
@[simp, grind =]
theorem orthogonal_span (B : σ.SesqForm V) (S : Set V) :
    orthogonal B (Submodule.span Rᵐᵒᵖ S : Set V) = orthogonal B S := by
  refine le_antisymm (orthogonal_anti B Submodule.subset_span) fun w hw u hu ↦ ?_
  induction hu using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => exact B.map_zero_left w
  | add x y _ _ hx hy => rw [B.map_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    change B (MulOpposite.op (MulOpposite.unop c) • x) w = 0
    rw [B.map_smul_left, hx, mul_zero]

/-- Membership characterization for `orthogonal B (Submodule.span Rᵐᵒᵖ S : Set V)`. -/
theorem mem_orthogonal_span_iff (B : σ.SesqForm V) (S : Set V) {w : V} :
    w ∈ orthogonal B (Submodule.span Rᵐᵒᵖ S : Set V) ↔ ∀ u ∈ S, B u w = 0 := by
  rw [orthogonal_span, mem_orthogonal_iff]

/-- The **hyperbolic projection** `hypProj B u v : V →ₗ[Rᵐᵒᵖ] V` onto the span of a finite
family `(u, v)` along its orthogonal complement:
`w ↦ ∑ i, (op (-σ.invOne * B (v i) w) • u i + op (B (u i) w) • v i)`. -/
def hypProj (B : σ.SesqForm V) {ι : Type*} [Fintype ι] (u v : ι → V) : V →ₗ[Rᵐᵒᵖ] V where
  toFun w := ∑ i : ι, (MulOpposite.op (-σ.invOne * B (v i) w) • u i +
    MulOpposite.op (B (u i) w) • v i)
  map_add' w₁ w₂ := by
    simp only [B.map_add_right, mul_add, MulOpposite.op_add, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by abel
  map_smul' c w := by
    let a : R := MulOpposite.unop c
    have hc : c = MulOpposite.op a := (MulOpposite.op_unop c).symm
    simp only [RingHom.id_apply, Finset.smul_sum, smul_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : MulOpposite.op (-σ.invOne * B (v i) (c • w)) • u i =
        c • (MulOpposite.op (-σ.invOne * B (v i) w) • u i) := by
      rw [hc, B.map_smul_right, ← mul_assoc, MulOpposite.op_mul, mul_smul, ← hc]
    have h2 : MulOpposite.op (B (u i) (c • w)) • v i =
        c • (MulOpposite.op (B (u i) w) • v i) := by
      rw [hc, B.map_smul_right, MulOpposite.op_mul, mul_smul, ← hc]
    rw [h1, h2]

/-- Definitional unfolding of `PaperLib.OddUnitary.hypProj`. -/
theorem hypProj_def (B : σ.SesqForm V) {ι : Type*} [Fintype ι] (u v : ι → V) (w : V) :
    hypProj B u v w = ∑ i : ι, (MulOpposite.op (-σ.invOne * B (v i) w) • u i +
      MulOpposite.op (B (u i) w) • v i) := by rfl

/-- Evaluation formula for `PaperLib.OddUnitary.hypProj`. -/
@[simp, grind =]
theorem hypProj_apply (B : σ.SesqForm V) {ι : Type*} [Fintype ι] (u v : ι → V) (w : V) :
    hypProj B u v w = ∑ i : ι, (MulOpposite.op (-σ.invOne * B (v i) w) • u i +
      MulOpposite.op (B (u i) w) • v i) := by rfl

variable {B : σ.SesqForm V} {hB : B.IsAntiHermitian}

/-- A pair `(u, v) : V × V` is a **hyperbolic pair** in `(V, (B, L))` if `B u v = 1`,
`(u, 0) ∈ L`, and `(v, 0) ∈ L`. -/
@[expose] def IsHyperbolicPair (L : OddFormParameter hB) (u v : V) : Prop :=
  B u v = 1 ∧ (⟨u, 0⟩ : Heisenberg hB) ∈ L ∧ (⟨v, 0⟩ : Heisenberg hB) ∈ L

/-- Definitional unfolding of `PaperLib.OddUnitary.IsHyperbolicPair`. -/
theorem isHyperbolicPair_def (L : OddFormParameter hB) (u v : V) :
    IsHyperbolicPair L u v =
      (B u v = 1 ∧ (⟨u, 0⟩ : Heisenberg hB) ∈ L ∧ (⟨v, 0⟩ : Heisenberg hB) ∈ L) := rfl

/-- Characterization of `PaperLib.OddUnitary.IsHyperbolicPair`. -/
@[grind =]
theorem isHyperbolicPair_iff (L : OddFormParameter hB) (u v : V) :
    IsHyperbolicPair L u v ↔
      B u v = 1 ∧ (⟨u, 0⟩ : Heisenberg hB) ∈ L ∧ (⟨v, 0⟩ : Heisenberg hB) ∈ L := Iff.rfl

namespace IsHyperbolicPair

/-- Pairing identity `B u v = 1` for a hyperbolic pair `(u, v)`. -/
theorem pair_uv {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    B u v = 1 := h.1

/-- Membership `(⟨u, 0⟩ : Heisenberg hB) ∈ L` for a hyperbolic pair `(u, v)`. -/
theorem fst_mem {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    (⟨u, 0⟩ : Heisenberg hB) ∈ L := h.2.1

/-- Membership `(⟨v, 0⟩ : Heisenberg hB) ∈ L` for a hyperbolic pair `(u, v)`. -/
theorem snd_mem {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    (⟨v, 0⟩ : Heisenberg hB) ∈ L := h.2.2

/-- Both vectors of a hyperbolic pair are isotropic: `B u u = 0 ∧ B v v = 0`. -/
theorem self_eq_zero {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    B u u = 0 ∧ B v v = 0 :=
  ⟨self_eq_zero_of_mem L h.fst_mem, self_eq_zero_of_mem L h.snd_mem⟩

/-- Left isotropic identity `B u u = 0` for a hyperbolic pair `(u, v)`. -/
theorem self_eq_zero_left {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    B u u = 0 := h.self_eq_zero.1

/-- Right isotropic identity `B v v = 0` for a hyperbolic pair `(u, v)`. -/
theorem self_eq_zero_right {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    B v v = 0 := h.self_eq_zero.2

/-- Reverse pairing `B v u = -σ 1` for a hyperbolic pair `(u, v)`. -/
theorem pair_vu {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    B v u = -σ 1 := by rw [hB.eq v u, h.pair_uv]

/-- Swapped hyperbolic pair `(v, u (-σ.invOne))` associated to `(u, v)`. -/
theorem swap {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    IsHyperbolicPair L v (MulOpposite.op (-σ.invOne) • u) := by
  refine ⟨?_, h.snd_mem, ?_⟩
  · rw [B.map_smul_right, h.pair_vu, neg_mul_neg, σ.map_one_mul_invOne]
  · simpa [Heisenberg.act_def] using L.act_mem h.fst_mem (-σ.invOne)

/-- Left-scaled swapped hyperbolic pair `(v (-σ 1), u)` associated to `(u, v)`. -/
theorem swap_left {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    IsHyperbolicPair L (MulOpposite.op (-σ 1) • v) u := by
  refine ⟨?_, ?_, h.fst_mem⟩
  · rw [B.map_smul_left, h.pair_vu, map_neg, σ.involutive, neg_mul, neg_mul_neg,
      one_mul, σ.invOne_mul_map_one]
  · simpa [Heisenberg.act_def] using L.act_mem h.snd_mem (-σ 1)

/-- Any hyperbolic pair `(u, v)` is linearly independent over `Rᵐᵒᵖ`. -/
theorem linearIndependent {L : OddFormParameter hB} {u v : V} (h : IsHyperbolicPair L u v) :
    LinearIndependent Rᵐᵒᵖ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
  have h01 : MulOpposite.unop (g 1) = 0 := by
    have hBu := congrArg (B u) hsum
    rw [B.map_zero_right, B.map_add_right, sesq_smul_unop, sesq_smul_unop,
      h.self_eq_zero_left, h.pair_uv, zero_mul, one_mul, zero_add] at hBu
    exact hBu
  have h00 : MulOpposite.unop (g 0) = 0 := by
    have hBv := congrArg (B v) hsum
    rw [B.map_zero_right, B.map_add_right, sesq_smul_unop, sesq_smul_unop, h.pair_vu,
      h.self_eq_zero_right, zero_mul, add_zero] at hBv
    exact eq_zero_of_neg_map_one_mul σ hBv
  intro i; fin_cases i
  · exact MulOpposite.unop_injective h00
  · exact MulOpposite.unop_injective h01

/-- Transport of a hyperbolic pair along a morphism preserving `B` and `L`. -/
theorem map {V' : Type*} [AddCommGroup V'] [Module Rᵐᵒᵖ V'] {B' : σ.SesqForm V'}
    {hB' : B'.IsAntiHermitian} {L : OddFormParameter hB} {L' : OddFormParameter hB'}
    (f : V → V') (hfB : IsIsometry B B' f) (hfL : PreservesOddForm L L' f)
    {u v : V} (h : IsHyperbolicPair L u v) : IsHyperbolicPair L' (f u) (f v) :=
  ⟨(hfB.eq u v).trans h.pair_uv, hfL u 0 h.fst_mem, hfL v 0 h.snd_mem⟩

end IsHyperbolicPair

/-- An indexed family `(u, v) : (ι → V) × (ι → V)` is an **orthogonal hyperbolic family** in
`(V, (B, L))` if each `(u i, v i)` is a hyperbolic pair, `B (u i) (u j) = 0` and
`B (v i) (v j) = 0` for all `i, j`, and `B (u i) (v j) = 0` for all `i ≠ j`. -/
@[expose] def IsOrthogonalHyperbolicFamily (L : OddFormParameter hB) {ι : Type*} (u v : ι → V) :
    Prop :=
  (∀ i : ι, IsHyperbolicPair L (u i) (v i)) ∧
    (∀ i j : ι, B (u i) (u j) = 0) ∧
    (∀ i j : ι, B (v i) (v j) = 0) ∧
    (∀ i j : ι, i ≠ j → B (u i) (v j) = 0)

/-- Definitional unfolding of `PaperLib.OddUnitary.IsOrthogonalHyperbolicFamily`. -/
theorem isOrthogonalHyperbolicFamily_def (L : OddFormParameter hB) {ι : Type*} (u v : ι → V) :
    IsOrthogonalHyperbolicFamily L u v =
      ((∀ i : ι, IsHyperbolicPair L (u i) (v i)) ∧
        (∀ i j : ι, B (u i) (u j) = 0) ∧
        (∀ i j : ι, B (v i) (v j) = 0) ∧
        (∀ i j : ι, i ≠ j → B (u i) (v j) = 0)) := rfl

/-- Characterization of `PaperLib.OddUnitary.IsOrthogonalHyperbolicFamily`. -/
theorem isOrthogonalHyperbolicFamily_iff (L : OddFormParameter hB) {ι : Type*} (u v : ι → V) :
    IsOrthogonalHyperbolicFamily L u v ↔
      (∀ i : ι, IsHyperbolicPair L (u i) (v i)) ∧
        (∀ i j : ι, B (u i) (u j) = 0) ∧
        (∀ i j : ι, B (v i) (v j) = 0) ∧
        (∀ i j : ι, i ≠ j → B (u i) (v j) = 0) := Iff.rfl

namespace IsOrthogonalHyperbolicFamily

/-- Each index `i` gives a hyperbolic pair `(u i, v i)`. -/
theorem pair {L : OddFormParameter hB} {ι : Type*} {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (i : ι) : IsHyperbolicPair L (u i) (v i) :=
  hfam.1 i

/-- All `u`-vectors are pairwise orthogonal: `B (u i) (u j) = 0`. -/
theorem pair_uu {L : OddFormParameter hB} {ι : Type*} {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (i j : ι) : B (u i) (u j) = 0 := hfam.2.1 i j

/-- All `v`-vectors are pairwise orthogonal: `B (v i) (v j) = 0`. -/
theorem pair_vv {L : OddFormParameter hB} {ι : Type*} {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (i j : ι) : B (v i) (v j) = 0 := hfam.2.2.1 i j

/-- Kronecker-delta pairing `B (u i) (v j) = if i = j then 1 else 0`. -/
theorem pair_uv {L : OddFormParameter hB} {ι : Type*} {u v : ι → V} [DecidableEq ι]
    (hfam : IsOrthogonalHyperbolicFamily L u v) (i j : ι) :
    B (u i) (v j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [(hfam.pair i).pair_uv]
  · simp [hij, hfam.2.2.2 i j hij]

/-- Reverse Kronecker pairing `B (v i) (u j) = if i = j then -σ 1 else 0`. -/
theorem pair_vu {L : OddFormParameter hB} {ι : Type*} {u v : ι → V} [DecidableEq ι]
    (hfam : IsOrthogonalHyperbolicFamily L u v) (i j : ι) :
    B (v i) (u j) = if i = j then -σ 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [(hfam.pair i).pair_vu]
  · simp [hij, hB.isRefl (hfam.2.2.2 j i (Ne.symm hij))]

/-- Restricting an orthogonal hyperbolic family along an embedding `e : ι' ↪ ι`. -/
theorem comp_embedding {L : OddFormParameter hB} {ι ι' : Type*} {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (e : ι' ↪ ι) :
    IsOrthogonalHyperbolicFamily L (u ∘ e) (v ∘ e) :=
  ⟨fun i ↦ hfam.pair (e i), fun i j ↦ hfam.pair_uu (e i) (e j),
    fun i j ↦ hfam.pair_vv (e i) (e j), fun _ _ hij ↦ hfam.2.2.2 _ _ (e.injective.ne hij)⟩

/-- Every orthogonal hyperbolic family `(u, v)` has `Sum.elim u v` linearly independent over
`Rᵐᵒᵖ`. -/
theorem linearIndependent {L : OddFormParameter hB} {ι : Type*} {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) : LinearIndependent Rᵐᵒᵖ (Sum.elim u v) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum x hx
  rcases x with j | j
  · have hBv := congrArg (B (v j)) hsum
    rw [B.map_zero_right, B.map_sum_right] at hBv
    have hterm : ∀ y ∈ s, B (v j) (g y • Sum.elim u v y) =
        if y = Sum.inl j then -σ 1 * MulOpposite.unop (g y) else 0 := fun y _ ↦ by
      rw [sesq_smul_unop]
      rcases y with k | k
      · simp only [Sum.elim_inl, hfam.pair_vu, Sum.inl.injEq]
        by_cases hjk : j = k <;> simp [hjk, Ne.symm]
      · simp [hfam.pair_vv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hBv
    simp only [hx, ↓reduceIte] at hBv
    exact MulOpposite.unop_injective (eq_zero_of_neg_map_one_mul σ hBv)
  · have hBu := congrArg (B (u j)) hsum
    rw [B.map_zero_right, B.map_sum_right] at hBu
    have hterm : ∀ y ∈ s, B (u j) (g y • Sum.elim u v y) =
        if y = Sum.inr j then MulOpposite.unop (g y) else 0 := fun y _ ↦ by
      rw [sesq_smul_unop]
      rcases y with k | k
      · simp [hfam.pair_uu]
      · simp only [Sum.elim_inr, hfam.pair_uv, Sum.inr.injEq]
        by_cases hjk : j = k <;> simp [hjk, Ne.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hBu
    simp only [hx, ↓reduceIte] at hBu
    exact MulOpposite.unop_injective hBu

end IsOrthogonalHyperbolicFamily

/-- The **Witt index** `wittIndex L : ℕ∞` is the supremum of `n : ℕ` for which there exists an
orthogonal family of `n` hyperbolic pairs in `(V, (B, L))`. -/
noncomputable def wittIndex (L : OddFormParameter hB) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ u v : Fin n → V, IsOrthogonalHyperbolicFamily L u v), (n : ℕ∞)

/-- Definitional unfolding of `PaperLib.OddUnitary.wittIndex`. -/
theorem wittIndex_def (L : OddFormParameter hB) :
    wittIndex L =
      ⨆ (n : ℕ) (_ : ∃ u v : Fin n → V, IsOrthogonalHyperbolicFamily L u v), (n : ℕ∞) := by rfl

/-- Any orthogonal hyperbolic family of size `n` witnesses `(n : ℕ∞) ≤ wittIndex L`. -/
theorem le_wittIndex_of_exists {L : OddFormParameter hB} {n : ℕ}
    (h : ∃ u v : Fin n → V, IsOrthogonalHyperbolicFamily L u v) : (n : ℕ∞) ≤ wittIndex L :=
  le_iSup₂ (f := fun (m : ℕ) (_ : ∃ u v : Fin m → V, IsOrthogonalHyperbolicFamily L u v) ↦
    (m : ℕ∞)) n h

/-- Characterization of upper bounds `wittIndex L ≤ k`. -/
theorem wittIndex_le_iff {L : OddFormParameter hB} {k : ℕ∞} :
    wittIndex L ≤ k ↔
      ∀ n : ℕ, (∃ u v : Fin n → V, IsOrthogonalHyperbolicFamily L u v) → (n : ℕ∞) ≤ k :=
  iSup₂_le_iff

/-- `wittIndex` is monotone with respect to inclusion of odd form parameters. -/
theorem wittIndex_mono {L₁ L₂ : OddFormParameter hB} (h : L₁ ≤ L₂) :
    wittIndex L₁ ≤ wittIndex L₂ :=
  wittIndex_le_iff.mpr fun _ ⟨u, v, hfam⟩ ↦
    le_wittIndex_of_exists ⟨u, v, fun i ↦ ⟨(hfam.pair i).pair_uv, h (hfam.pair i).fst_mem,
      h (hfam.pair i).snd_mem⟩, hfam.2.1, hfam.2.2.1, hfam.2.2.2⟩

/-- `(1 : ℕ∞) ≤ wittIndex L` if and only if `(V, (B, L))` contains a hyperbolic pair. -/
theorem one_le_wittIndex_iff (L : OddFormParameter hB) :
    (1 : ℕ∞) ≤ wittIndex L ↔ ∃ u v : V, IsHyperbolicPair L u v := by
  constructor
  · intro h; by_contra hno
    have hle : wittIndex L ≤ 0 := wittIndex_le_iff.mpr fun n ⟨u, v, hfam⟩ ↦ by
      cases n with | zero => simp | succ k => exact (hno ⟨u 0, v 0, hfam.pair 0⟩).elim
    have h10 : (1 : ℕ∞) ≤ 0 := h.trans hle
    simp at h10
  · rintro ⟨u, v, huv⟩
    exact le_wittIndex_of_exists ⟨fun _ : Fin 1 ↦ u, fun _ : Fin 1 ↦ v,
      fun _ ↦ huv, fun _ _ ↦ huv.self_eq_zero_left, fun _ _ ↦ huv.self_eq_zero_right,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- `wittIndex L = 0` if and only if `(V, (B, L))` contains no hyperbolic pair. -/
theorem wittIndex_eq_zero_iff (L : OddFormParameter hB) :
    wittIndex L = 0 ↔ ¬ ∃ u v : V, IsHyperbolicPair L u v := by
  rw [← one_le_wittIndex_iff L]
  exact ⟨fun h0 h1 ↦ by simp [h0] at h1, fun hnot ↦ by
    by_contra hne; exact hnot (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))⟩

/-- For every `n : ℕ`, `(n : ℕ∞) ≤ wittIndex L` holds if and only if an orthogonal family of `n`
hyperbolic pairs exists in `(V, (B, L))`. -/
theorem natCast_le_wittIndex_iff (L : OddFormParameter hB) (n : ℕ) :
    (n : ℕ∞) ≤ wittIndex L ↔ ∃ u v : Fin n → V, IsOrthogonalHyperbolicFamily L u v := by
  refine ⟨fun h ↦ ?_, le_wittIndex_of_exists⟩
  cases n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k =>
    by_contra hno
    have hle : wittIndex L ≤ (k : ℕ∞) := wittIndex_le_iff.mpr fun m ⟨u, v, hfam⟩ ↦ by
      by_cases hmn : k + 1 ≤ m
      · exact (hno ⟨_, _, hfam.comp_embedding (Fin.castLEEmb hmn)⟩).elim
      · exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hmn))
    have hbad : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := h.trans hle
    rw [Nat.cast_le] at hbad; omega

/-- `hypProj B u v` fixes every `u j` in an orthogonal hyperbolic family. -/
theorem hypProj_fst {L : OddFormParameter hB} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (j : ι) : hypProj B u v (u j) = u j := by
  classical
  rw [hypProj_apply]
  have hterm : ∀ i : ι, (MulOpposite.op (-σ.invOne * B (v i) (u j)) • u i +
      MulOpposite.op (B (u i) (u j)) • v i) = if i = j then u j else 0 := fun i ↦ by
    rw [hfam.pair_vu i j, hfam.pair_uu i j, MulOpposite.op_zero, zero_smul, add_zero]
    split_ifs with hij
    · subst hij; rw [neg_mul_neg, σ.invOne_mul_map_one, MulOpposite.op_one, one_smul]
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- `hypProj B u v` fixes every `v j` in an orthogonal hyperbolic family. -/
theorem hypProj_snd {L : OddFormParameter hB} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) (j : ι) : hypProj B u v (v j) = v j := by
  classical
  rw [hypProj_apply]
  have hterm : ∀ i : ι, (MulOpposite.op (-σ.invOne * B (v i) (v j)) • u i +
      MulOpposite.op (B (u i) (v j)) • v i) = if i = j then v j else 0 := fun i ↦ by
    rw [hfam.pair_vv i j, hfam.pair_uv i j, mul_zero, MulOpposite.op_zero, zero_smul, zero_add]
    split_ifs with hij
    · subst hij; simp
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The hyperbolic projection `hypProj B u v` is idempotent. -/
theorem hypProj_idempotent {L : OddFormParameter hB} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) : IsIdempotentElem (hypProj B u v) := by
  ext w; rw [mul_apply_eq_comp]; conv_lhs => arg 2; rw [hypProj_apply]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, hypProj_fst hfam i, hypProj_snd hfam i]

/-- The range of `hypProj B u v` equals `Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v)`. -/
theorem range_hypProj {L : OddFormParameter hB} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) :
    LinearMap.range (hypProj B u v) = Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩; rw [hypProj_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_left _
        (Set.mem_range_self i))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_union_right _
        (Set.mem_range_self i))))
  · rw [Submodule.span_le]; rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨u i, hypProj_fst hfam i⟩
    · exact ⟨v i, hypProj_snd hfam i⟩

/-- The kernel of `hypProj B u v` equals the orthogonal complement of
`Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v)`. -/
theorem ker_hypProj {L : OddFormParameter hB} {ι : Type*} [Fintype ι] {u v : ι → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) :
    LinearMap.ker (hypProj B u v) =
      orthogonal B (Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v) : Set V) := by
  classical
  ext w; rw [LinearMap.mem_ker, mem_orthogonal_span_iff]
  constructor
  · intro hw x hx
    have hcoeff : ∀ j : ι, B (u j) w = 0 ∧ B (v j) w = 0 := fun j ↦ by
      have hu : B (u j) (hypProj B u v w) = 0 := by rw [hw, B.map_zero_right]
      have hv : B (v j) (hypProj B u v w) = 0 := by rw [hw, B.map_zero_right]
      rw [hypProj_apply, B.map_sum_right] at hu hv
      have hu' : ∀ i : ι, B (u j) (MulOpposite.op (-σ.invOne * B (v i) w) • u i +
          MulOpposite.op (B (u i) w) • v i) = if j = i then B (u j) w else 0 := fun i ↦ by
        rw [B.map_add_right, B.map_smul_right, B.map_smul_right, hfam.pair_uu j i,
          hfam.pair_uv j i, zero_mul, zero_add]
        by_cases hij : j = i <;> simp [hij]
      have hv' : ∀ i : ι, B (v j) (MulOpposite.op (-σ.invOne * B (v i) w) • u i +
          MulOpposite.op (B (u i) w) • v i) = if j = i then B (v j) w else 0 := fun i ↦ by
        rw [B.map_add_right, B.map_smul_right, B.map_smul_right, hfam.pair_vu j i,
          hfam.pair_vv j i, zero_mul, add_zero]
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, neg_mul_neg, ← mul_assoc, σ.map_one_mul_invOne, one_mul]
        · simp [hij]
      rw [Finset.sum_congr rfl fun i _ ↦ hu' i, Finset.sum_ite_eq] at hu
      rw [Finset.sum_congr rfl fun i _ ↦ hv' i, Finset.sum_ite_eq] at hv
      simpa using And.intro hu hv
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hcoeff j).1
    · exact (hcoeff j).2
  · intro hw; rw [hypProj_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [hw (v i) (Set.mem_union_right _ (Set.mem_range_self i)),
      hw (u i) (Set.mem_union_left _ (Set.mem_range_self i))]

/-- **Hyperbolic orthogonal splitting**: for any finite orthogonal family of hyperbolic pairs
`u v : Fin n → V`, their span and its orthogonal complement split `V` as a direct sum
`Submodule.IsCompl`. -/
theorem isCompl_span_hyperbolic_orthogonal {L : OddFormParameter hB} {n : ℕ} {u v : Fin n → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) :
    IsCompl (Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v))
      (orthogonal B (Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v) : Set V)) := by
  have hc := LinearMap.IsIdempotentElem.isCompl (hypProj_idempotent hfam)
  rwa [range_hypProj hfam, ker_hypProj hfam] at hc

/-- **Heisenberg orthogonal decomposition**: every `ζ ∈ L` decomposes as `η * ⟨v₀, s⟩` with
`η` generated in `L` from the hyperbolic basis `(u, v)` and `v₀ ∈ (span(u, v))^\perp`. -/
theorem exists_hyperbolic_decomp_of_mem {L : OddFormParameter hB} {n : ℕ} {u v : Fin n → V}
    (hfam : IsOrthogonalHyperbolicFamily L u v) {ζ : Heisenberg hB} (hζ : ζ ∈ L) :
    ∃ (v₀ : V) (s : R),
      v₀ ∈ orthogonal B (Submodule.span Rᵐᵒᵖ (Set.range u ∪ Set.range v) : Set V) ∧
        (⟨v₀, s⟩ : Heisenberg hB) ∈ L ∧ ζ.vec = hypProj B u v ζ.vec + v₀ := by
  let x : Fin n → R := fun i ↦ -σ.invOne * B (v i) ζ.vec
  let y : Fin n → R := fun i ↦ B (u i) ζ.vec
  have hsum_mem : ∀ s : Finset (Fin n),
      (⟨∑ i ∈ s, (MulOpposite.op (x i) • u i + MulOpposite.op (y i) • v i),
          ∑ i ∈ s, σ (x i) * σ.invOne * y i⟩ : Heisenberg hB) ∈ L := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; change (1 : Heisenberg hB) ∈ L; exact one_mem L
    | @insert a s ha ih =>
      have ha_mem : (⟨MulOpposite.op (x a) • u a + MulOpposite.op (y a) • v a,
          σ (x a) * σ.invOne * y a⟩ : Heisenberg hB) ∈ L := by
        have hmul : ((⟨u a, 0⟩ : Heisenberg hB).act (x a)) *
            ((⟨v a, 0⟩ : Heisenberg hB).act (y a)) =
              ⟨MulOpposite.op (x a) • u a + MulOpposite.op (y a) • v a,
                σ (x a) * σ.invOne * y a⟩ := by
          ext
          · simp only [Heisenberg.mul_vec, Heisenberg.act_vec]
          · simp only [Heisenberg.mul_scalar, Heisenberg.act_scalar, Heisenberg.act_vec,
              mul_zero, zero_mul, add_zero, zero_add, B.map_smul_left, B.map_smul_right,
              (hfam.pair a).pair_uv]; rw [one_mul]
        rw [← hmul]
        exact mul_mem (L.act_mem (hfam.pair a).fst_mem (x a))
          (L.act_mem (hfam.pair a).snd_mem (y a))
      have hB_orth : B (MulOpposite.op (x a) • u a + MulOpposite.op (y a) • v a)
          (∑ i ∈ s, (MulOpposite.op (x i) • u i + MulOpposite.op (y i) • v i)) = 0 := by
        rw [B.map_sum_right]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
        simp only [B.map_add_left, B.map_add_right, B.map_smul_left, B.map_smul_right,
          hfam.pair_uu, hfam.pair_vv, hfam.2.2.2 a i hne, hB.isRefl (hfam.2.2.2 i a hne.symm),
          mul_zero, zero_mul, add_zero]
      have hmul : (⟨MulOpposite.op (x a) • u a + MulOpposite.op (y a) • v a,
            σ (x a) * σ.invOne * y a⟩ : Heisenberg hB) *
          ⟨∑ i ∈ s, (MulOpposite.op (x i) • u i + MulOpposite.op (y i) • v i),
            ∑ i ∈ s, σ (x i) * σ.invOne * y i⟩ =
          ⟨∑ i ∈ insert a s, (MulOpposite.op (x i) • u i + MulOpposite.op (y i) • v i),
            ∑ i ∈ insert a s, σ (x i) * σ.invOne * y i⟩ := by
        ext <;> simp only [Heisenberg.mul_vec, Heisenberg.mul_scalar, Finset.sum_insert ha,
          hB_orth, add_zero]
      rw [← hmul]; exact mul_mem ha_mem ih
  let η : Heisenberg hB := ⟨hypProj B u v ζ.vec, ∑ i : Fin n, σ (x i) * σ.invOne * y i⟩
  have hη : η ∈ L := by simpa [η, hypProj_apply, x, y] using hsum_mem Finset.univ
  refine ⟨ζ.vec - hypProj B u v ζ.vec, (η⁻¹ * ζ).scalar, ?_, ?_, (add_sub_cancel _ _).symm⟩
  · rw [← ker_hypProj hfam, LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp,
      (hypProj_idempotent hfam).eq, sub_self]
  · have hvec : (η⁻¹ * ζ).vec = ζ.vec - hypProj B u v ζ.vec := by
      simp only [Heisenberg.mul_vec, Heisenberg.inv_vec, η, sub_eq_add_neg, add_comm]
    rw [← hvec]; exact mul_mem (inv_mem hη) hζ

end Hyperbolic

/-! ### Section 4: Concrete Witnesses over `ℤ` and `GaussianInt` -/

section Witnesses

private lemma intSymmMatrix_entry (i j : Fin 2) :
    PaperLib.Matrix.intSymmMatrix i j =
      match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := rfl

private lemma gaussianUnitIAntiHermMatrix_entry (i j : Fin 2) :
    PaperLib.Matrix.gaussianUnitIAntiHermMatrix i j = match i, j with
      | 0, 0 => ⟨1, -1⟩ | 0, 1 => ⟨2, 3⟩ | 1, 0 => ⟨-3, -2⟩ | 1, 1 => ⟨-1, 1⟩ := rfl

/-- Explicit ESD transvection in `Group (OddFormParameter.max ...)` for
`PaperLib.Matrix.intSymmMatrix` over `ℤ`. -/
noncomputable def intSymmEsdTransvection :
    Group (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix) :=
  esdTransvection (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix) (u := 0)
    (v := Pi.single 0 1) (r := 1) (one_mem _)
    (by
      rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
        PaperLib.Matrix.toPseudoinvSesqForm_single, intSymmMatrix_entry 0 0,
        Ring.Pseudoinvolution.neg_apply]; ring)
    (Ring.Pseudoinvolution.SesqForm.map_zero_left _ _)

/-- `Group (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix)` contains a
nontrivial non-scalar element `g` (`g ≠ 1` and `(g : (Fin 2 → ℤ) →ₗ[ℤᵐᵒᵖ] (Fin 2 → ℤ)) ≠ -1`). -/
theorem exists_nontrivial_mem_group_max_intSymmMatrix :
    ∃ g : (Fin 2 → ℤ) ≃ₗ[ℤᵐᵒᵖ] (Fin 2 → ℤ),
      g ∈ Group (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_intSymmMatrix) ∧
        g ≠ 1 ∧ (g : (Fin 2 → ℤ) →ₗ[ℤᵐᵒᵖ] (Fin 2 → ℤ)) ≠ -1 := by
  let S : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
    _root_.Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0
  have hS2 : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  let g : (Fin 2 → ℤ) ≃ₗ[ℤᵐᵒᵖ] (Fin 2 → ℤ) :=
    { toFun := S.mulVec, invFun := S.mulVec
      left_inv := fun x ↦ by rw [_root_.Matrix.mulVec_mulVec, hS2, _root_.Matrix.one_mulVec]
      right_inv := fun x ↦ by rw [_root_.Matrix.mulVec_mulVec, hS2, _root_.Matrix.one_mulVec]
      map_add' := fun x y ↦ _root_.Matrix.mulVec_add S x y
      map_smul' := fun c x ↦ by
        ext i; simp only [RingHom.id_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
          _root_.Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hiso : IsIsometry
      (PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
        PaperLib.Matrix.intSymmMatrix)
      (PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
        PaperLib.Matrix.intSymmMatrix) g := by
    intro x y
    change (PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
      PaperLib.Matrix.intSymmMatrix) (S.mulVec x) (S.mulVec y) = _
    rw [PaperLib.Matrix.toPseudoinvSesqForm_mulVec]
    have hm : (Ring.Pseudoinvolution.neg ℤ).invOne •
        (_root_.Matrix.transpose (S.map (Ring.Pseudoinvolution.neg ℤ)) *
          PaperLib.Matrix.intSymmMatrix * S) = PaperLib.Matrix.intSymmMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, intSymmMatrix_entry, _root_.Matrix.mul_apply, Fin.sum_univ_two,
          Ring.Pseudoinvolution.neg_apply, Ring.Pseudoinvolution.invOne_neg]
    rw [hm]
  refine ⟨g, (group_max_eq_isometryGroup
    PaperLib.Matrix.isAntiHermitian_intSymmMatrix).symm ▸ hiso, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 0; simp [g, S] at hv
  · have hv := congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0; simp [g, S] at hv

/-- Explicit ESD transvection in `Group (OddFormParameter.max ...)` for
`PaperLib.Matrix.gaussianUnitIAntiHermMatrix` over `GaussianInt`. -/
noncomputable def gaussianUnitIEsdTransvection :
    Group (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix) :=
  esdTransvection
    (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix)
    (u := 0) (v := Pi.single 0 1) (r := 1) (one_mem _)
    (by
      rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
        PaperLib.Matrix.toPseudoinvSesqForm_single, gaussianUnitIAntiHermMatrix_entry 0 0,
        Ring.Pseudoinvolution.gaussianUnitI_apply]; apply Zsqrtd.ext <;> simp)
    (Ring.Pseudoinvolution.SesqForm.map_zero_left _ _)

/-- `Group (OddFormParameter.max PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix)`
contains a nontrivial non-scalar element `g` (`g ≠ 1` and linear map `g ≠ -1`). -/
theorem exists_nontrivial_mem_group_max_gaussianUnitIAntiHermMatrix :
    ∃ g : (Fin 2 → GaussianInt) ≃ₗ[GaussianIntᵐᵒᵖ] (Fin 2 → GaussianInt),
      g ∈ Group (OddFormParameter.max
          PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix) ∧
        g ≠ 1 ∧
        (g : (Fin 2 → GaussianInt) →ₗ[GaussianIntᵐᵒᵖ] (Fin 2 → GaussianInt)) ≠ -1 := by
  let i : GaussianInt := ⟨0, 1⟩
  let negI : GaussianInt := ⟨0, -1⟩
  have hii : i * negI = 1 := by apply Zsqrtd.ext <;> simp [i, negI]
  let g : (Fin 2 → GaussianInt) ≃ₗ[GaussianIntᵐᵒᵖ] (Fin 2 → GaussianInt) :=
    { toFun := fun x ↦ MulOpposite.op i • x, invFun := fun x ↦ MulOpposite.op negI • x
      left_inv := fun x ↦ by
        dsimp only; rw [← mul_smul, ← MulOpposite.op_mul, hii, MulOpposite.op_one, one_smul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_smul, ← MulOpposite.op_mul, mul_comm, hii, MulOpposite.op_one, one_smul]
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]; rw [← mul_smul, ← mul_smul, mul_comm] }
  have hiso : IsIsometry
      (PaperLib.Matrix.toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
        PaperLib.Matrix.gaussianUnitIAntiHermMatrix)
      (PaperLib.Matrix.toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
        PaperLib.Matrix.gaussianUnitIAntiHermMatrix) g := fun x y ↦ by
    change (PaperLib.Matrix.toPseudoinvSesqForm Ring.Pseudoinvolution.gaussianUnitI
        PaperLib.Matrix.gaussianUnitIAntiHermMatrix)
        (MulOpposite.op i • x) (MulOpposite.op i • y) = _
    rw [Ring.Pseudoinvolution.SesqForm.map_smul_left,
      Ring.Pseudoinvolution.SesqForm.map_smul_right]
    have hc : Ring.Pseudoinvolution.gaussianUnitI i *
        Ring.Pseudoinvolution.gaussianUnitI.invOne * i = 1 := by
      rw [Ring.Pseudoinvolution.gaussianUnitI_apply, Ring.Pseudoinvolution.invOne_gaussianUnitI]
      apply Zsqrtd.ext <;> simp [i]
    rw [mul_comm (PaperLib.Matrix.toPseudoinvSesqForm _
      PaperLib.Matrix.gaussianUnitIAntiHermMatrix x y) i, ← mul_assoc, hc, one_mul]
  refine ⟨g, (group_max_eq_isometryGroup
    PaperLib.Matrix.isAntiHermitian_gaussianUnitIAntiHermMatrix).symm ▸ hiso,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Zsqrtd.re (congrFun (DFunLike.congr_fun h (Pi.single 0 1)) 0)
    simp [g, i] at hv
  · have hv := congrArg Zsqrtd.re (congrFun (LinearMap.congr_fun h (Pi.single 0 1)) 0)
    simp [g, i] at hv

/-- The hyperbolic `2 × 2` matrix `[[0, 1], [1, 0]]` over `ℤ`. -/
@[expose] def intHyperbolicMatrix : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

private lemma intHyperbolicMatrix_entry (i j : Fin 2) :
    intHyperbolicMatrix i j =
      match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := rfl

/-- `intHyperbolicMatrix` induces an anti-Hermitian sesquilinear form under
`PaperLib.Ring.Pseudoinvolution.neg ℤ`. -/
theorem isAntiHermitian_intHyperbolicMatrix :
    (PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ)
      intHyperbolicMatrix).IsAntiHermitian := by
  rw [PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_neg_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [intHyperbolicMatrix_entry]

/-- Concrete nontrivial hyperbolic pair `(Pi.single 0 1, Pi.single 1 1)` on `Fin 2 → ℤ` with
`intHyperbolicMatrix` (`[[0, 1], [1, 0]]`). -/
theorem isHyperbolicPair_intHyperbolicMatrix :
    IsHyperbolicPair (OddFormParameter.max isAntiHermitian_intHyperbolicMatrix)
      (Pi.single 0 (1 : ℤ)) (Pi.single 1 (1 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PaperLib.Matrix.toPseudoinvSesqForm_single, intHyperbolicMatrix_entry 0 1]
  · rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      PaperLib.Matrix.toPseudoinvSesqForm_single, intHyperbolicMatrix_entry 0 0]; simp
  · rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      PaperLib.Matrix.toPseudoinvSesqForm_single, intHyperbolicMatrix_entry 1 1]; simp

/-- The Witt index of `OddFormParameter.max isAntiHermitian_intHyperbolicMatrix` is at least `1`.
-/
theorem one_le_wittIndex_intHyperbolicMatrix :
    (1 : ℕ∞) ≤ wittIndex (OddFormParameter.max isAntiHermitian_intHyperbolicMatrix) :=
  (one_le_wittIndex_iff _).mpr ⟨_, _, isHyperbolicPair_intHyperbolicMatrix⟩

/-- Explicit non-identity (`≠ 1`) ESD transvection in `Group (OddFormParameter.max ...)` on the
rank-3 integral space `diag([[0, 1], [1, 0]], 1)` over `ℤ`. -/
theorem exists_nontrivial_esdTransvection_int :
    ∃ (Φ : _root_.Matrix (Fin 3) (Fin 3) ℤ)
      (hΦ : (PaperLib.Matrix.toPseudoinvSesqForm
        (Ring.Pseudoinvolution.neg ℤ) Φ).IsAntiHermitian)
      (g : Group (OddFormParameter.max hΦ)), (g : (Fin 3 → ℤ) ≃ₗ[ℤᵐᵒᵖ] (Fin 3 → ℤ)) ≠ 1 := by
  let Φ : _root_.Matrix (Fin 3) (Fin 3) ℤ := _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 0 => 1 | 2, 2 => 1 | _, _ => 0
  have hΦ : (PaperLib.Matrix.toPseudoinvSesqForm
      (Ring.Pseudoinvolution.neg ℤ) Φ).IsAntiHermitian := by
    rw [PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_neg_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ]
  let u : Fin 3 → ℤ := Pi.single 0 1
  let v : Fin 3 → ℤ := (2 : ℤ) • Pi.single 2 1
  have hu : (⟨u, 0⟩ : Heisenberg hΦ) ∈ OddFormParameter.max hΦ := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      PaperLib.Matrix.toPseudoinvSesqForm_single]; simp [Φ]
  have hv : (⟨v, 2⟩ : Heisenberg hΦ) ∈ OddFormParameter.max hΦ := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_neg,
      Fin.sum_univ_three]
    simp [v, Φ, Fin.sum_univ_three]
  have huv : PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) Φ u v = 0 := by
    rw [PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_neg,
      Fin.sum_univ_three]
    simp [u, v, Φ, Fin.sum_univ_three]
  refine ⟨Φ, hΦ, esdTransvection (OddFormParameter.max hΦ) hu hv huv, fun h1 ↦ ?_⟩
  have hw := congrFun (DFunLike.congr_fun h1 (Pi.single 1 1)) 2
  have hT : ((esdTransvection (OddFormParameter.max hΦ) hu hv huv :
      Group (OddFormParameter.max hΦ)) : (Fin 3 → ℤ) ≃ₗ[ℤᵐᵒᵖ] (Fin 3 → ℤ))
      (Pi.single 1 1) 2 = 2 := by
    rw [esdTransvection_apply, esdTransvectionMap_apply, PaperLib.Matrix.toPseudoinvSesqForm_single]
    have hvu : PaperLib.Matrix.toPseudoinvSesqForm (Ring.Pseudoinvolution.neg ℤ) Φ v
        (Pi.single 1 1) = 0 := by
      rw [PaperLib.Matrix.toPseudoinvSesqForm_apply, Ring.Pseudoinvolution.invOne_neg,
        Fin.sum_univ_three]
      simp [v, Φ, Fin.sum_univ_three]
    rw [hvu]; simp [u, v, Φ]
  rw [hw] at hT; simp at hT

/-- Explicit non-identity (`≠ 1`) ESD transvection in `Group (OddFormParameter.max ...)` on the
twisted Gaussian-integer hyperbolic plane `[[0, 1], [-i, 0]]` over `GaussianInt`. -/
theorem exists_nontrivial_esdTransvection_gaussianInt :
    ∃ (Φ : _root_.Matrix (Fin 2) (Fin 2) GaussianInt)
      (hΦ : (PaperLib.Matrix.toPseudoinvSesqForm
        Ring.Pseudoinvolution.gaussianUnitI Φ).IsAntiHermitian)
      (g : Group (OddFormParameter.max hΦ)),
      (g : (Fin 2 → GaussianInt) ≃ₗ[GaussianIntᵐᵒᵖ] (Fin 2 → GaussianInt)) ≠ 1 := by
  let Φ : _root_.Matrix (Fin 2) (Fin 2) GaussianInt := _root_.Matrix.of fun i j ↦ match i, j with
    | 0, 1 => 1 | 1, 0 => ⟨0, -1⟩ | _, _ => 0
  have hΦ : (PaperLib.Matrix.toPseudoinvSesqForm
      Ring.Pseudoinvolution.gaussianUnitI Φ).IsAntiHermitian := by
    rw [PaperLib.Matrix.isAntiHermitian_toPseudoinvSesqForm_iff]
    refine _root_.Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (apply Zsqrtd.ext <;> simp [Φ, Ring.Pseudoinvolution.gaussianUnitI_apply])
  let u : Fin 2 → GaussianInt := Pi.single 0 1
  have hu : (⟨u, 0⟩ : Heisenberg hΦ) ∈ OddFormParameter.max hΦ := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      PaperLib.Matrix.toPseudoinvSesqForm_single]; simp [Φ]
  have h0r : (⟨(0 : Fin 2 → GaussianInt), (⟨1, 1⟩ : GaussianInt)⟩ : Heisenberg hΦ) ∈
      OddFormParameter.max hΦ := by
    rw [OddFormParameter.mem_max_iff, mem_Lmax_iff, Heisenberg.trace_mk,
      Ring.Pseudoinvolution.SesqForm.map_zero_left]
    apply Zsqrtd.ext <;> simp [Ring.Pseudoinvolution.gaussianUnitI_apply]
  refine ⟨Φ, hΦ, esdTransvection (OddFormParameter.max hΦ) hu h0r
    (Ring.Pseudoinvolution.SesqForm.map_zero_right _ u), fun h1 ↦ ?_⟩
  have hw := congrArg Zsqrtd.re (congrFun (DFunLike.congr_fun h1 (Pi.single 1 1)) 0)
  have hT : ((esdTransvection (OddFormParameter.max hΦ) hu h0r
      (Ring.Pseudoinvolution.SesqForm.map_zero_right _ u) : Group (OddFormParameter.max hΦ)) :
      (Fin 2 → GaussianInt) ≃ₗ[GaussianIntᵐᵒᵖ] (Fin 2 → GaussianInt))
      (Pi.single 1 1) 0 = ⟨1, -1⟩ := by
    rw [esdTransvection_apply, esdTransvectionMap_apply, PaperLib.Matrix.toPseudoinvSesqForm_single,
      Ring.Pseudoinvolution.SesqForm.map_zero_left, Ring.Pseudoinvolution.invOne_gaussianUnitI]
    apply Zsqrtd.ext <;> simp [u, Φ]
  rw [hT] at hw; simp at hw

end Witnesses

end PaperLib.OddUnitary
