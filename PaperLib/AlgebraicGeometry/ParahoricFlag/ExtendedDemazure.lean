module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.RichardsonSpringer
public import PaperLib.Geometry.Building.ZeroHecke
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.SemidirectProduct

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Extended Coxeter Semidirect Products, Extended Demazure Monoids, and Twisted Double Cosets

Let `M : CoxeterMatrix B`, `cs : CoxeterSystem M W`, and `α : Ω →* Equiv.Perm B` with
`hα : ∀ ω, M.IsDiagramAutomorphism (α ω)`. This module develops the extended Coxeter group
`W ⋊[diagramAutHom cs α hα] Ω` directly on Mathlib's `SemidirectProduct`:

1. **Diagram-automorphism homomorphism (`diagramAutHom`)**: lifts `α` to `Ω →* MulAut W` via
   `ω ↦ cs.diagramAut (hα ω)`, preserving Coxeter length, descents, Bruhat order, Demazure
   multiplication, and mapping `cs.parabolic I` onto `cs.parabolic (α ω '' I)`.
2. **Extended length and Bruhat partial order (`extendedLength`, `ExtendedBruhatLE`)**:
   $\ell(w \omega) = \ell(w)$ and $u \le v \iff u.\mathrm{right} = v.\mathrm{right} \land
   u.\mathrm{left} \le v.\mathrm{left}$, with $\Omega$-invariance, inversion invariance,
   subadditivity, `extendedBruhatPartialOrder`, and length monotonicity.
3. **Extended Demazure ($0$-Hecke) monoid (`extendedDemazureMul`)**:
   $(u_1, \omega_1) * (u_2, \omega_2) = (u_1 * \omega_1(u_2), \omega_1 \omega_2)$, proving the
   monoid laws, reversal anti-involution, factor and group-product Bruhat bounds
   `u * v ≤ extendedDemazureMul u v`, and two-sided Bruhat monotonicity.
4. **Twisted parahoric double cosets (`extendedParabolicSubgroup`, `ParahoricDoubleCosetRel`)**:
   embeds standard parabolics `W_I` into `W ⋊ Ω`, proves `inr ω`-conjugation intertwines
   `extendedParabolicSubgroup I` with `extendedParabolicSubgroup (α ω '' I)`, and characterizes
   `ParahoricDoubleCosetRel` via twisted `(I, α w₁.right '' J)`-double cosets in `W`.
5. **Concrete type-$A_2$ witness**: realizes `Multiplicative (ZMod 2)` acting on `CoxeterMatrix.A 2`
   by `Fin.revPerm`, witnessing nontrivial `diagramAutHom`, $\Omega$-invariance of `extendedLength`,
   the strict Demazure gap at `s₀`, and twisted double-coset separation swapping `{0}` to `{1}`.

## Main declarations

* `AlgebraicGeometry.Parahoric.diagramAutHom`, `AlgebraicGeometry.Parahoric.diagramAutHom_simple`,
  `AlgebraicGeometry.Parahoric.length_diagramAutHom`,
  `AlgebraicGeometry.Parahoric.bruhatLE_diagramAutHom_iff`,
  `AlgebraicGeometry.Parahoric.diagramAutHom_demazureMul`,
  `AlgebraicGeometry.Parahoric.diagramAutHom_map_parabolic`: lifted diagram-automorphism action.
* `AlgebraicGeometry.Parahoric.extendedLength`,
  `AlgebraicGeometry.Parahoric.extendedLength_mul_inr`,
  `AlgebraicGeometry.Parahoric.extendedLength_inr_mul`,
  `AlgebraicGeometry.Parahoric.extendedLength_inv`,
  `AlgebraicGeometry.Parahoric.extendedLength_mul_le`: extended Coxeter length on `W ⋊ Ω`.
* `AlgebraicGeometry.Parahoric.ExtendedBruhatLE`,
  `AlgebraicGeometry.Parahoric.extendedBruhatPartialOrder`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_mul_inr_iff`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_inr_mul_iff`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_one_iff`,
  `AlgebraicGeometry.Parahoric.extendedLength_le_of_extendedBruhatLE`: extended Bruhat order.
* `AlgebraicGeometry.Parahoric.extendedDemazureMul`,
  `AlgebraicGeometry.Parahoric.extendedDemazureMul_assoc`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_extendedDemazureMul_left`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_extendedDemazureMul_right`,
  `AlgebraicGeometry.Parahoric.extendedBruhatLE_mul_extendedDemazureMul`,
  `AlgebraicGeometry.Parahoric.extendedDemazureMul_mono`: extended Demazure monoid laws and order.
* `AlgebraicGeometry.Parahoric.extendedParabolicSubgroup`,
  `AlgebraicGeometry.Parahoric.conj_inr_map_extendedParabolicSubgroup`,
  `AlgebraicGeometry.Parahoric.ParahoricDoubleCosetRel`,
  `AlgebraicGeometry.Parahoric.equivalence_parahoricDoubleCosetRel`,
  `AlgebraicGeometry.Parahoric.parahoricDoubleCosetRel_iff_twisted`: twisted parahoric cosets.
* `AlgebraicGeometry.Parahoric.aTwoDiagramAct`,
  `AlgebraicGeometry.Parahoric.isDiagramAutomorphism_aTwoDiagramAct`,
  `AlgebraicGeometry.Parahoric.exists_nontrivial_extendedDemazure_aTwo`,
  `AlgebraicGeometry.Parahoric.exists_nontrivial_twistedDoubleCoset_aTwo`: concrete $A_2$ witnesses.
-/

public section

namespace AlgebraicGeometry.Parahoric

section ExtendedCoxeter

variable {B W Ω : Type*} [Group W] [Group Ω] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (α : Ω →* Equiv.Perm B)
  (hα : ∀ ω, M.IsDiagramAutomorphism (α ω))

/-! ### Diagram-automorphism homomorphism on a Coxeter group -/

/-- The canonical group homomorphism `Ω →* MulAut W` lifting a diagram-automorphism action
`α : Ω →* Equiv.Perm B` via `ω ↦ cs.diagramAut (hα ω)`. -/
def diagramAutHom : Ω →* MulAut W where
  toFun ω := cs.diagramAut (hα ω)
  map_one' := MulEquiv.toMonoidHom_injective <| cs.ext_simple fun i ↦ by
    change cs.diagramAut (hα 1) (cs.simple i) = cs.simple i
    rw [cs.diagramAut_apply_simple, map_one, Equiv.Perm.one_apply]
  map_mul' ω₁ ω₂ := MulEquiv.toMonoidHom_injective <| cs.ext_simple fun i ↦ by
    change cs.diagramAut (hα (ω₁ * ω₂)) (cs.simple i) =
      cs.diagramAut (hα ω₁) (cs.diagramAut (hα ω₂) (cs.simple i))
    rw [cs.diagramAut_apply_simple, cs.diagramAut_apply_simple, cs.diagramAut_apply_simple,
      map_mul, Equiv.Perm.mul_apply]

/-- Unfolding lemma for `diagramAutHom`: `diagramAutHom cs α hα ω` equals
`cs.diagramAut (hα ω)`. -/
theorem diagramAutHom_def (ω : Ω) : diagramAutHom cs α hα ω = cs.diagramAut (hα ω) := (rfl)

/-- Pointwise evaluation of `diagramAutHom cs α hα ω` on an element `w : W`. -/
theorem diagramAutHom_apply (ω : Ω) (w : W) :
    diagramAutHom cs α hα ω w = cs.diagramAut (hα ω) w := (rfl)

/-- Action of `diagramAutHom` on a simple reflection `cs.simple i`. -/
@[simp, grind =] theorem diagramAutHom_simple (ω : Ω) (i : B) :
    diagramAutHom cs α hα ω (cs.simple i) = cs.simple (α ω i) :=
  cs.diagramAut_apply_simple (hα ω) i

/-- Action of `diagramAutHom cs α hα ω` on a Coxeter word product `cs.wordProd l`. -/
@[simp, grind =] theorem diagramAutHom_wordProd (ω : Ω) (l : List B) :
    diagramAutHom cs α hα ω (cs.wordProd l) = cs.wordProd (l.map (α ω)) :=
  cs.diagramAut_wordProd (hα ω) l

/-- `diagramAutHom` preserves Coxeter length. -/
@[simp, grind =] theorem length_diagramAutHom (ω : Ω) (w : W) :
    cs.length (diagramAutHom cs α hα ω w) = cs.length w :=
  cs.length_diagramAut (hα ω) w

/-- `diagramAutHom cs α hα ω` transports left descents along `α ω`. -/
@[simp, grind =] theorem isLeftDescent_diagramAutHom_iff (ω : Ω) {w : W} {i : B} :
    cs.IsLeftDescent (diagramAutHom cs α hα ω w) (α ω i) ↔ cs.IsLeftDescent w i :=
  cs.isLeftDescent_diagramAut_iff (hα ω)

/-- `diagramAutHom` is an order automorphism of `cs.BruhatLE`. -/
@[simp, grind =] theorem bruhatLE_diagramAutHom_iff (ω : Ω) {u v : W} :
    cs.BruhatLE (diagramAutHom cs α hα ω u) (diagramAutHom cs α hα ω v) ↔ cs.BruhatLE u v :=
  cs.bruhatLE_diagramAut_iff (hα ω)

private lemma diagramAutHom_apply_inv_cancel (ω : Ω) (w : W) :
    diagramAutHom cs α hα ω (diagramAutHom cs α hα ω⁻¹ w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

private lemma diagramAutHom_inv_apply_cancel (ω : Ω) (w : W) :
    diagramAutHom cs α hα ω⁻¹ (diagramAutHom cs α hα ω w) = w := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

include hα in
private lemma isReduced_map_diagramAutHom (ω : Ω) {l : List B} (hl : cs.IsReduced l) :
    cs.IsReduced (l.map (α ω)) := by
  rw [CoxeterSystem.IsReduced, ← diagramAutHom_wordProd cs α hα ω l,
    length_diagramAutHom cs α hα ω, hl.eq, List.length_map]

/-- `diagramAutHom` commutes with word-level Demazure products `cs.demazureProd`. -/
@[simp, grind =] theorem diagramAutHom_demazureProd (ω : Ω) (l : List B) :
    diagramAutHom cs α hα ω (cs.demazureProd l) = cs.demazureProd (l.map (α ω)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons]
    by_cases h : cs.IsLeftDescent (cs.demazureProd l) i
    · have h' : cs.IsLeftDescent (cs.demazureProd (l.map (α ω))) (α ω i) := by
        rw [← ih]; exact (isLeftDescent_diagramAutHom_iff cs α hα ω).mpr h
      rw [cs.demazureProd_cons_of_isLeftDescent h, cs.demazureProd_cons_of_isLeftDescent h', ih]
    · have h' : ¬ cs.IsLeftDescent (cs.demazureProd (l.map (α ω))) (α ω i) := by
        rw [← ih]; exact mt (isLeftDescent_diagramAutHom_iff cs α hα ω).mp h
      rw [cs.demazureProd_cons_of_not_isLeftDescent h,
        cs.demazureProd_cons_of_not_isLeftDescent h', map_mul, diagramAutHom_simple, ih]

/-- `diagramAutHom` is equivariant for the binary $0$-Hecke multiplication `cs.demazureMul`. -/
@[simp, grind =] theorem diagramAutHom_demazureMul (ω : Ω) (u v : W) :
    diagramAutHom cs α hα ω (cs.demazureMul u v) =
      cs.demazureMul (diagramAutHom cs α hα ω u) (diagramAutHom cs α hα ω v) := by
  obtain ⟨l₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨l₂, h₂, rfl⟩ := cs.exists_isReduced v
  have h₁' := isReduced_map_diagramAutHom cs α hα ω h₁
  have h₂' := isReduced_map_diagramAutHom cs α hα ω h₂
  rw [← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂,
    ← cs.demazureProd_append, diagramAutHom_demazureProd, List.map_append,
    cs.demazureProd_append, cs.demazureProd_eq_wordProd_of_isReduced h₁',
    cs.demazureProd_eq_wordProd_of_isReduced h₂',
    ← diagramAutHom_wordProd cs α hα ω l₁, ← diagramAutHom_wordProd cs α hα ω l₂,
    cs.demazureProd_eq_wordProd_of_isReduced h₁, cs.demazureProd_eq_wordProd_of_isReduced h₂]

/-- Applying `diagramAutHom cs α hα ω` maps `cs.parabolic I` onto `cs.parabolic (α ω '' I)`. -/
@[simp, grind =] theorem diagramAutHom_map_parabolic (ω : Ω) (I : Set B) :
    (cs.parabolic I).map ↑(diagramAutHom cs α hα ω) = cs.parabolic (α ω '' I) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, cs.parabolic_le_iff]
    intro i hi
    change diagramAutHom cs α hα ω (cs.simple i) ∈ cs.parabolic (α ω '' I)
    rw [diagramAutHom_simple]
    exact cs.simple_mem_parabolic ⟨i, hi, rfl⟩
  · rw [cs.parabolic_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨cs.simple i, cs.simple_mem_parabolic hi, diagramAutHom_simple cs α hα ω i⟩

/-- Membership in the twisted parabolic subgroup `cs.parabolic (α ω '' I)` under
`diagramAutHom cs α hα ω` is equivalent to membership in `cs.parabolic I`. -/
theorem diagramAutHom_mem_parabolic_image_iff (ω : Ω) (I : Set B) (x : W) :
    diagramAutHom cs α hα ω x ∈ cs.parabolic (α ω '' I) ↔ x ∈ cs.parabolic I := by
  rw [← diagramAutHom_map_parabolic cs α hα ω I, ← MulEquiv.toMonoidHom_eq_coe,
    Subgroup.mem_map_equiv]
  simp

/-! ### Extended length and Bruhat partial order on `W ⋊ Ω` -/

/-- Extended Coxeter length $\ell(w \omega) = \ell(w)$ on `W ⋊[diagramAutHom cs α hα] Ω`. -/
noncomputable def extendedLength (w : W ⋊[diagramAutHom cs α hα] Ω) : ℕ :=
  cs.length w.left

/-- Definitional unfolding of `extendedLength` as the Coxeter length of the left component. -/
theorem extendedLength_def (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα w = cs.length w.left := (rfl)

/-- The identity element of `W ⋊[diagramAutHom cs α hα] Ω` has extended length `0`. -/
@[simp, grind =] theorem extendedLength_one : extendedLength cs α hα 1 = 0 := by
  rw [extendedLength_def, SemidirectProduct.one_left, cs.length_one]

/-- On `SemidirectProduct.inl u`, `extendedLength` agrees with `cs.length u`. -/
@[simp, grind =] theorem extendedLength_inl (u : W) :
    extendedLength cs α hα (SemidirectProduct.inl u) = cs.length u := (rfl)

/-- Every pure diagram-automorphism element `SemidirectProduct.inr ω` has extended length `0`. -/
@[simp, grind =] theorem extendedLength_inr (ω : Ω) :
    extendedLength cs α hα (SemidirectProduct.inr ω) = 0 := by
  rw [extendedLength_def, SemidirectProduct.left_inr, cs.length_one]

/-- Extended length is invariant under group inversion: $\ell(w^{-1}) = \ell(w)$. -/
@[simp, grind =] theorem extendedLength_inv (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα w⁻¹ = extendedLength cs α hα w := by
  rw [extendedLength_def, extendedLength_def, SemidirectProduct.inv_left,
    length_diagramAutHom, cs.length_inv]

/-- Right-invariance of `extendedLength` under `SemidirectProduct.inr ω`. -/
@[simp, grind =] theorem extendedLength_mul_inr (w : W ⋊[diagramAutHom cs α hα] Ω) (ω : Ω) :
    extendedLength cs α hα (w * SemidirectProduct.inr ω) = extendedLength cs α hα w := by
  rw [extendedLength_def, extendedLength_def, SemidirectProduct.mul_left,
    SemidirectProduct.left_inr, map_one, mul_one]

/-- Left-invariance of `extendedLength` under `SemidirectProduct.inr ω`. -/
@[simp, grind =] theorem extendedLength_inr_mul (ω : Ω) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα (SemidirectProduct.inr ω * w) = extendedLength cs α hα w := by
  rw [extendedLength_def, extendedLength_def, SemidirectProduct.mul_left,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, length_diagramAutHom]

/-- Subadditivity of `extendedLength`: $\ell(u v) \le \ell(u) + \ell(v)$. -/
theorem extendedLength_mul_le (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα (u * v) ≤ extendedLength cs α hα u + extendedLength cs α hα v := by
  rw [extendedLength_def, extendedLength_def, extendedLength_def, SemidirectProduct.mul_left]
  calc
    cs.length (u.left * diagramAutHom cs α hα u.right v.left)
        ≤ cs.length u.left + cs.length (diagramAutHom cs α hα u.right v.left) :=
          cs.length_mul_le _ _
    _ = cs.length u.left + cs.length v.left := by rw [length_diagramAutHom]

/-- An element has extended length `0` if and only if its Coxeter component is `1`. -/
theorem extendedLength_eq_zero_iff (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedLength cs α hα w = 0 ↔ w.left = 1 :=
  cs.length_eq_zero_iff

/-- Extended Bruhat partial order on `W ⋊[diagramAutHom cs α hα] Ω`:
`u ≤ v` if and only if `u.right = v.right` and `cs.BruhatLE u.left v.left`. -/
def ExtendedBruhatLE (u v : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  u.right = v.right ∧ cs.BruhatLE u.left v.left

/-- Definitional unfolding of `ExtendedBruhatLE` into componentwise equality on `Ω` and
`cs.BruhatLE` on `W`. -/
theorem extendedBruhatLE_def (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLE cs α hα u v = (u.right = v.right ∧ cs.BruhatLE u.left v.left) := (rfl)

/-- Componentwise characterization of `ExtendedBruhatLE`: equal `Ω`-components and `cs.BruhatLE` on
the `W`-components. -/
@[grind =] theorem extendedBruhatLE_iff {u v : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLE cs α hα u v ↔ u.right = v.right ∧ cs.BruhatLE u.left v.left := Iff.rfl

/-- Reflexivity of `ExtendedBruhatLE`. -/
@[refl] theorem extendedBruhatLE_refl (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLE cs α hα w w :=
  ⟨rfl, cs.bruhatLE_refl w.left⟩

/-- Transitivity of `ExtendedBruhatLE`. -/
@[trans] theorem extendedBruhatLE_trans {u v w : W ⋊[diagramAutHom cs α hα] Ω}
    (huv : ExtendedBruhatLE cs α hα u v) (hvw : ExtendedBruhatLE cs α hα v w) :
    ExtendedBruhatLE cs α hα u w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

/-- Antisymmetry of `ExtendedBruhatLE`. -/
theorem extendedBruhatLE_antisymm {u v : W ⋊[diagramAutHom cs α hα] Ω}
    (huv : ExtendedBruhatLE cs α hα u v) (hvu : ExtendedBruhatLE cs α hα v u) : u = v :=
  SemidirectProduct.ext (huv.2.antisymm hvu.2) huv.1

/-- Bundled `PartialOrder` on `W ⋊[diagramAutHom cs α hα] Ω` induced by `ExtendedBruhatLE`. -/
@[instance_reducible]
def extendedBruhatPartialOrder : PartialOrder (W ⋊[diagramAutHom cs α hα] Ω) where
  le := ExtendedBruhatLE cs α hα
  le_refl := extendedBruhatLE_refl cs α hα
  le_trans _ _ _ := extendedBruhatLE_trans cs α hα
  le_antisymm _ _ := extendedBruhatLE_antisymm cs α hα

/-- The order relation of `extendedBruhatPartialOrder` is `ExtendedBruhatLE`. -/
@[simp] theorem extendedBruhatPartialOrder_le :
    (extendedBruhatPartialOrder cs α hα).le = ExtendedBruhatLE cs α hα := (rfl)

/-- On `SemidirectProduct.inl`, `ExtendedBruhatLE` restricts to `cs.BruhatLE`. -/
@[simp, grind =] theorem extendedBruhatLE_inl_iff {u v : W} :
    ExtendedBruhatLE cs α hα (SemidirectProduct.inl u) (SemidirectProduct.inl v) ↔
      cs.BruhatLE u v := by simp [extendedBruhatLE_iff]

/-- Right multiplication by `SemidirectProduct.inr ω` preserves and reflects `ExtendedBruhatLE`. -/
@[simp, grind =] theorem extendedBruhatLE_mul_inr_iff {u v : W ⋊[diagramAutHom cs α hα] Ω} (ω : Ω) :
    ExtendedBruhatLE cs α hα (u * SemidirectProduct.inr ω) (v * SemidirectProduct.inr ω) ↔
      ExtendedBruhatLE cs α hα u v := by simp [extendedBruhatLE_iff]

/-- Left multiplication by `SemidirectProduct.inr ω` preserves and reflects `ExtendedBruhatLE`. -/
@[simp, grind =] theorem extendedBruhatLE_inr_mul_iff (ω : Ω) {u v : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLE cs α hα (SemidirectProduct.inr ω * u) (SemidirectProduct.inr ω * v) ↔
      ExtendedBruhatLE cs α hα u v := by simp [extendedBruhatLE_iff]

/-- Group inversion is an order automorphism of `ExtendedBruhatLE`. -/
@[simp, grind =] theorem extendedBruhatLE_inv_iff {u v : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLE cs α hα u⁻¹ v⁻¹ ↔ ExtendedBruhatLE cs α hα u v := by
  constructor
  · rintro ⟨hr, hl⟩
    have hreq : u.right = v.right := inv_injective (by simpa using hr)
    refine ⟨hreq, ?_⟩
    rwa [SemidirectProduct.inv_left, SemidirectProduct.inv_left, hreq,
      bruhatLE_diagramAutHom_iff, cs.bruhatLE_inv_iff] at hl
  · rintro ⟨hr, hl⟩
    refine ⟨by simp [hr], ?_⟩
    rwa [SemidirectProduct.inv_left, SemidirectProduct.inv_left, hr,
      bruhatLE_diagramAutHom_iff, cs.bruhatLE_inv_iff]

/-- `extendedLength` is monotone along `ExtendedBruhatLE`. -/
theorem extendedLength_le_of_extendedBruhatLE {u v : W ⋊[diagramAutHom cs α hα] Ω}
    (h : ExtendedBruhatLE cs α hα u v) :
    extendedLength cs α hα u ≤ extendedLength cs α hα v :=
  h.2.length_le

/-- `1 ≤ w` in `ExtendedBruhatLE` holds if and only if `w.right = 1`. -/
@[simp, grind =] theorem extendedBruhatLE_one_iff {w : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLE cs α hα 1 w ↔ w.right = 1 := by
  simp [extendedBruhatLE_iff, eq_comm]

/-- An element `w` satisfies `w ≤ 1` in `ExtendedBruhatLE` if and only if `w = 1`. -/
@[simp, grind =] theorem extendedBruhatLE_right_one_iff {w : W ⋊[diagramAutHom cs α hα] Ω} :
    ExtendedBruhatLE cs α hα w 1 ↔ w = 1 := by
  simp [extendedBruhatLE_iff, SemidirectProduct.ext_iff, and_comm]

/-! ### Extended Demazure ($0$-Hecke) monoid multiplication -/

private lemma bruhatLE_demazureMul_left_aux (u v : W) : cs.BruhatLE u (cs.demazureMul u v) := by
  obtain ⟨l₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨l₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂, ← cs.demazureProd_append]
  exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_left l₁ l₂)

private lemma bruhatLE_demazureMul_right_aux (u v : W) : cs.BruhatLE v (cs.demazureMul u v) := by
  obtain ⟨l₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨l₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂, ← cs.demazureProd_append]
  exact cs.bruhatLE_demazureProd_of_sublist (List.sublist_append_right l₁ l₂)

private lemma bruhatLE_mul_demazureMul_aux (u v : W) :
    cs.BruhatLE (u * v) (cs.demazureMul u v) := by
  obtain ⟨l₁, h₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨l₂, h₂, rfl⟩ := cs.exists_isReduced v
  rw [← cs.wordProd_append, ← cs.demazureProd_eq_wordProd_of_isReduced h₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced h₂, ← cs.demazureProd_append]
  exact cs.bruhatLE_wordProd_demazureProd (l₁ ++ l₂)

private lemma demazureMul_mono_aux {u₁ u₂ v₁ v₂ : W}
    (hu : cs.BruhatLE u₁ u₂) (hv : cs.BruhatLE v₁ v₂) :
    cs.BruhatLE (cs.demazureMul u₁ v₁) (cs.demazureMul u₂ v₂) := by
  obtain ⟨l₂, hl₂, rfl⟩ := cs.exists_isReduced u₂
  obtain ⟨r₂, hr₂, rfl⟩ := cs.exists_isReduced v₂
  obtain ⟨l₁, hl₁sub, rfl, hl₁len⟩ := hu.exists_sublist_wordProd_eq_length_eq l₂ rfl
  obtain ⟨r₁, hr₁sub, rfl, hr₁len⟩ := hv.exists_sublist_wordProd_eq_length_eq r₂ rfl
  have hl₁ : cs.IsReduced l₁ := hl₁len.symm
  have hr₁ : cs.IsReduced r₁ := hr₁len.symm
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hl₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced hr₁,
    ← cs.demazureProd_eq_wordProd_of_isReduced hl₂,
    ← cs.demazureProd_eq_wordProd_of_isReduced hr₂,
    ← cs.demazureProd_append, ← cs.demazureProd_append]
  exact cs.bruhatLE_demazureProd_of_sublist (hl₁sub.append hr₁sub)

/-- Extended Demazure ($0$-Hecke) multiplication on `W ⋊[diagramAutHom cs α hα] Ω`:
`⟨u₁, ω₁⟩ * ⟨u₂, ω₂⟩ = ⟨cs.demazureMul u₁ (diagramAutHom cs α hα ω₁ u₂), ω₁ * ω₂⟩`. -/
noncomputable def extendedDemazureMul (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    W ⋊[diagramAutHom cs α hα] Ω :=
  ⟨cs.demazureMul u.left (diagramAutHom cs α hα u.right v.left), u.right * v.right⟩

/-- Definitional unfolding of `extendedDemazureMul` in semidirect-product coordinates. -/
theorem extendedDemazureMul_def (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedDemazureMul cs α hα u v =
      ⟨cs.demazureMul u.left (diagramAutHom cs α hα u.right v.left), u.right * v.right⟩ := (rfl)

/-- The `W`-component of `extendedDemazureMul cs α hα u v`. -/
@[simp, grind =] theorem extendedDemazureMul_left (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    (extendedDemazureMul cs α hα u v).left =
      cs.demazureMul u.left (diagramAutHom cs α hα u.right v.left) := (rfl)

/-- The `Ω`-component of `extendedDemazureMul cs α hα u v` is `u.right * v.right`. -/
@[simp, grind =] theorem extendedDemazureMul_right (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    (extendedDemazureMul cs α hα u v).right = u.right * v.right := (rfl)

/-- Left identity law `extendedDemazureMul cs α hα 1 w = w`. -/
@[simp, grind =] theorem one_extendedDemazureMul (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedDemazureMul cs α hα 1 w = w := by ext <;> simp

/-- Right identity law `extendedDemazureMul cs α hα w 1 = w`. -/
@[simp, grind =] theorem extendedDemazureMul_one (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedDemazureMul cs α hα w 1 = w := by ext <;> simp

/-- Associativity of `extendedDemazureMul` on `W ⋊[diagramAutHom cs α hα] Ω`. -/
theorem extendedDemazureMul_assoc (u v w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedDemazureMul cs α hα (extendedDemazureMul cs α hα u v) w =
      extendedDemazureMul cs α hα u (extendedDemazureMul cs α hα v w) := by
  ext
  · simp [map_mul, cs.demazureMul_assoc]
  · simp [mul_assoc]

/-- On `SemidirectProduct.inl`, `extendedDemazureMul` restricts to `cs.demazureMul`. -/
@[simp, grind =] theorem extendedDemazureMul_inl (u v : W) :
    extendedDemazureMul cs α hα (SemidirectProduct.inl u) (SemidirectProduct.inl v) =
      SemidirectProduct.inl (cs.demazureMul u v) := by ext <;> simp

/-- Right `extendedDemazureMul` by `SemidirectProduct.inr ω` agrees with group multiplication. -/
@[simp, grind =] theorem extendedDemazureMul_inr (w : W ⋊[diagramAutHom cs α hα] Ω) (ω : Ω) :
    extendedDemazureMul cs α hα w (SemidirectProduct.inr ω) = w * SemidirectProduct.inr ω := by
  ext <;> simp

/-- Left `extendedDemazureMul` by `SemidirectProduct.inr ω` agrees with group multiplication. -/
@[simp, grind =] theorem inr_extendedDemazureMul (ω : Ω) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    extendedDemazureMul cs α hα (SemidirectProduct.inr ω) w = SemidirectProduct.inr ω * w := by
  ext <;> simp

/-- Reversal anti-involution `(u * v)⁻¹ = v⁻¹ * u⁻¹` for `extendedDemazureMul`. -/
@[simp, grind =] theorem inv_extendedDemazureMul (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    (extendedDemazureMul cs α hα u v)⁻¹ = extendedDemazureMul cs α hα v⁻¹ u⁻¹ := by
  ext
  · rw [SemidirectProduct.inv_left, extendedDemazureMul_left, extendedDemazureMul_right,
      cs.inv_demazureMul, mul_inv_rev, map_mul, MulAut.mul_apply,
      diagramAutHom_demazureMul, diagramAutHom_demazureMul,
      map_inv (diagramAutHom cs α hα u.right⁻¹), diagramAutHom_inv_apply_cancel,
      extendedDemazureMul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right]
  · simp [mul_inv_rev]

/-- Left-factor lower bound in `ExtendedBruhatLE`: `u * inr v.right ≤ extendedDemazureMul u v`. -/
theorem extendedBruhatLE_extendedDemazureMul_left (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLE cs α hα (u * SemidirectProduct.inr v.right)
      (extendedDemazureMul cs α hα u v) := by
  refine ⟨by simp, ?_⟩
  simpa using bruhatLE_demazureMul_left_aux cs u.left (diagramAutHom cs α hα u.right v.left)

/-- Right-factor lower bound in `ExtendedBruhatLE`: `inr u.right * v ≤ extendedDemazureMul u v`. -/
theorem extendedBruhatLE_extendedDemazureMul_right (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLE cs α hα (SemidirectProduct.inr u.right * v)
      (extendedDemazureMul cs α hα u v) := by
  refine ⟨by simp, ?_⟩
  simpa using bruhatLE_demazureMul_right_aux cs u.left (diagramAutHom cs α hα u.right v.left)

/-- Ordinary group multiplication lies below extended Demazure multiplication in `ExtendedBruhatLE`:
`u * v ≤ extendedDemazureMul cs α hα u v`. -/
theorem extendedBruhatLE_mul_extendedDemazureMul (u v : W ⋊[diagramAutHom cs α hα] Ω) :
    ExtendedBruhatLE cs α hα (u * v) (extendedDemazureMul cs α hα u v) :=
  ⟨rfl, bruhatLE_mul_demazureMul_aux cs u.left (diagramAutHom cs α hα u.right v.left)⟩

/-- Two-sided Bruhat monotonicity of `extendedDemazureMul`. -/
theorem extendedDemazureMul_mono {u₁ u₂ v₁ v₂ : W ⋊[diagramAutHom cs α hα] Ω}
    (hu : ExtendedBruhatLE cs α hα u₁ u₂) (hv : ExtendedBruhatLE cs α hα v₁ v₂) :
    ExtendedBruhatLE cs α hα (extendedDemazureMul cs α hα u₁ v₁)
      (extendedDemazureMul cs α hα u₂ v₂) := by
  refine ⟨by simp [hu.1, hv.1], ?_⟩
  rw [extendedDemazureMul_left, extendedDemazureMul_left, hu.1]
  exact demazureMul_mono_aux cs hu.2 ((bruhatLE_diagramAutHom_iff cs α hα u₂.right).mpr hv.2)

/-- When extended lengths add, `extendedDemazureMul` agrees with group multiplication. -/
theorem extendedDemazureMul_eq_mul_of_extendedLength_add {u v : W ⋊[diagramAutHom cs α hα] Ω}
    (h : extendedLength cs α hα (u * v) =
      extendedLength cs α hα u + extendedLength cs α hα v) :
    extendedDemazureMul cs α hα u v = u * v := by
  ext
  · rw [extendedDemazureMul_left, SemidirectProduct.mul_left]
    rw [extendedLength_def, extendedLength_def, extendedLength_def,
      SemidirectProduct.mul_left] at h
    obtain ⟨l₁, h₁, hu⟩ := cs.exists_isReduced u.left
    obtain ⟨l₂, h₂, hv⟩ := cs.exists_isReduced (diagramAutHom cs α hα u.right v.left)
    have hred : cs.IsReduced (l₁ ++ l₂) := by
      rw [CoxeterSystem.IsReduced, cs.wordProd_append, ← hu, ← hv, List.length_append,
        ← h₁.eq, ← h₂.eq, ← hu, ← hv, length_diagramAutHom, h]
    rw [hu, hv, ← cs.demazureProd_eq_wordProd_of_isReduced h₁,
      ← cs.demazureProd_eq_wordProd_of_isReduced h₂, ← cs.demazureProd_append,
      cs.demazureProd_eq_wordProd_of_isReduced hred, cs.wordProd_append,
      cs.demazureProd_eq_wordProd_of_isReduced h₁, cs.demazureProd_eq_wordProd_of_isReduced h₂]
  · rfl

/-! ### Twisted parabolic subgroups and parahoric double cosets -/

/-- The standard parabolic subgroup `W_I` embedded inside `W ⋊[diagramAutHom cs α hα] Ω` via
`SemidirectProduct.inl`. -/
def extendedParabolicSubgroup (I : Set B) : Subgroup (W ⋊[diagramAutHom cs α hα] Ω) :=
  (cs.parabolic I).map SemidirectProduct.inl

/-- Definitional unfolding of `extendedParabolicSubgroup cs α hα I` as the image of
`cs.parabolic I` under `SemidirectProduct.inl`. -/
theorem extendedParabolicSubgroup_def (I : Set B) :
    extendedParabolicSubgroup cs α hα I = (cs.parabolic I).map SemidirectProduct.inl := (rfl)

/-- Membership in `extendedParabolicSubgroup cs α hα I`: trivial `Ω`-component and left factor in
`cs.parabolic I`. -/
@[simp, grind =] theorem mem_extendedParabolicSubgroup_iff {I : Set B}
    {w : W ⋊[diagramAutHom cs α hα] Ω} :
    w ∈ extendedParabolicSubgroup cs α hα I ↔ w.right = 1 ∧ w.left ∈ cs.parabolic I := by
  rw [extendedParabolicSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
  · rintro ⟨hr, hl⟩; exact ⟨w.left, hl, SemidirectProduct.ext rfl hr.symm⟩

/-- An embedded element `SemidirectProduct.inl x` lies in `extendedParabolicSubgroup cs α hα I`
if and only if `x ∈ cs.parabolic I`. -/
theorem inl_mem_extendedParabolicSubgroup_iff {I : Set B} {x : W} :
    (SemidirectProduct.inl x : W ⋊[diagramAutHom cs α hα] Ω) ∈
      extendedParabolicSubgroup cs α hα I ↔ x ∈ cs.parabolic I := by simp

/-- Closure description of `extendedParabolicSubgroup cs α hα I` in terms of simple reflections. -/
theorem extendedParabolicSubgroup_eq_closure (I : Set B) :
    extendedParabolicSubgroup cs α hα I =
      Subgroup.closure ((SemidirectProduct.inl : W →* _) '' (cs.simple '' I)) := by
  refine le_antisymm ?_ ?_
  · rw [extendedParabolicSubgroup_def, Subgroup.map_le_iff_le_comap, cs.parabolic_le_iff]
    intro i hi; exact Subgroup.subset_closure ⟨cs.simple i, ⟨i, hi, rfl⟩, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨cs.simple i, cs.simple_mem_parabolic hi, rfl⟩

/-- Monotonicity of `extendedParabolicSubgroup` in the simple-reflection index subset `I`. -/
theorem extendedParabolicSubgroup_mono {I J : Set B} (hIJ : I ⊆ J) :
    extendedParabolicSubgroup cs α hα I ≤ extendedParabolicSubgroup cs α hα J :=
  Subgroup.map_mono (cs.parabolic_mono hIJ)

/-- The extended parabolic subgroup indexed by `∅` is the trivial subgroup `⊥`. -/
@[simp] theorem extendedParabolicSubgroup_empty :
    extendedParabolicSubgroup cs α hα (∅ : Set B) = ⊥ := by
  rw [extendedParabolicSubgroup_def, cs.parabolic_empty, Subgroup.map_bot]

/-- The extended parabolic subgroup indexed by `Set.univ` is the range of
`SemidirectProduct.inl`. -/
theorem extendedParabolicSubgroup_univ :
    extendedParabolicSubgroup cs α hα (Set.univ : Set B) = SemidirectProduct.inl.range := by
  rw [extendedParabolicSubgroup_def, cs.parabolic_univ, Subgroup.map_top]

/-- Conjugation by `SemidirectProduct.inr ω` sends `extendedParabolicSubgroup cs α hα I` onto
`extendedParabolicSubgroup cs α hα (α ω '' I)`. -/
@[simp, grind =] theorem conj_inr_map_extendedParabolicSubgroup (ω : Ω) (I : Set B) :
    (extendedParabolicSubgroup cs α hα I).map
        (↑(MulAut.conj (SemidirectProduct.inr ω : W ⋊[diagramAutHom cs α hα] Ω)) :
          (W ⋊[diagramAutHom cs α hα] Ω) →* (W ⋊[diagramAutHom cs α hα] Ω)) =
      extendedParabolicSubgroup cs α hα (α ω '' I) := by
  have hcomp :
      (↑(MulAut.conj (SemidirectProduct.inr ω : W ⋊[diagramAutHom cs α hα] Ω)) :
          (W ⋊[diagramAutHom cs α hα] Ω) →* (W ⋊[diagramAutHom cs α hα] Ω)).comp
          SemidirectProduct.inl =
      SemidirectProduct.inl.comp (↑(diagramAutHom cs α hα ω) : W →* W) :=
    MonoidHom.ext fun x ↦ by simp [SemidirectProduct.inl_aut]
  rw [extendedParabolicSubgroup_def, Subgroup.map_map, hcomp, ← Subgroup.map_map,
    diagramAutHom_map_parabolic, extendedParabolicSubgroup_def]

/-- Pointwise conjugation equivariance of `extendedParabolicSubgroup` under
`SemidirectProduct.inr ω`. -/
theorem inr_mul_mem_extendedParabolicSubgroup_iff (ω : Ω) (I : Set B)
    (w : W ⋊[diagramAutHom cs α hα] Ω) :
    SemidirectProduct.inr ω * w * (SemidirectProduct.inr ω)⁻¹ ∈
        extendedParabolicSubgroup cs α hα (α ω '' I) ↔
      w ∈ extendedParabolicSubgroup cs α hα I := by
  rw [← conj_inr_map_extendedParabolicSubgroup cs α hα ω I, ← MulEquiv.toMonoidHom_eq_coe,
    Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hc : (SemidirectProduct.inr ω : W ⋊[diagramAutHom cs α hα] Ω)⁻¹ *
      (SemidirectProduct.inr ω * w * (SemidirectProduct.inr ω)⁻¹) * SemidirectProduct.inr ω = w :=
    by group
  rw [hc]

/-- Parahoric double-coset equivalence relation on `W ⋊[diagramAutHom cs α hα] Ω` for parabolic
index sets `I, J : Set B`: `w₂ ∈ W_I · w₁ · W_J`. -/
def ParahoricDoubleCosetRel (I J : Set B) (w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω) : Prop :=
  ∃ x ∈ extendedParabolicSubgroup cs α hα I,
    ∃ y ∈ extendedParabolicSubgroup cs α hα J, x * w₁ * y = w₂

/-- Definitional unfolding of `ParahoricDoubleCosetRel`. -/
theorem parahoricDoubleCosetRel_def (I J : Set B) (w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω) :
    ParahoricDoubleCosetRel cs α hα I J w₁ w₂ =
      (∃ x ∈ extendedParabolicSubgroup cs α hα I,
        ∃ y ∈ extendedParabolicSubgroup cs α hα J, x * w₁ * y = w₂) := (rfl)

/-- Existential characterization of `ParahoricDoubleCosetRel`. -/
@[grind =] theorem parahoricDoubleCosetRel_iff {I J : Set B}
    {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω} :
    ParahoricDoubleCosetRel cs α hα I J w₁ w₂ ↔
      ∃ x ∈ extendedParabolicSubgroup cs α hα I,
        ∃ y ∈ extendedParabolicSubgroup cs α hα J, x * w₁ * y = w₂ := Iff.rfl

/-- `ParahoricDoubleCosetRel` agrees with membership in Mathlib's `DoubleCoset.doubleCoset`. -/
theorem parahoricDoubleCosetRel_iff_mem_doubleCoset {I J : Set B}
    {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω} :
    ParahoricDoubleCosetRel cs α hα I J w₁ w₂ ↔
      w₂ ∈ DoubleCoset.doubleCoset w₁
        (extendedParabolicSubgroup cs α hα I) (extendedParabolicSubgroup cs α hα J) := by
  rw [parahoricDoubleCosetRel_iff, DoubleCoset.mem_doubleCoset]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩

/-- Reflexivity of `ParahoricDoubleCosetRel`. -/
@[refl] theorem parahoricDoubleCosetRel_refl (I J : Set B) (w : W ⋊[diagramAutHom cs α hα] Ω) :
    ParahoricDoubleCosetRel cs α hα I J w w :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Symmetry of `ParahoricDoubleCosetRel`. -/
theorem parahoricDoubleCosetRel_symm {I J : Set B} {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω}
    (h : ParahoricDoubleCosetRel cs α hα I J w₁ w₂) :
    ParahoricDoubleCosetRel cs α hα I J w₂ w₁ := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨x⁻¹, inv_mem hx, y⁻¹, inv_mem hy, by group⟩

/-- Transitivity of `ParahoricDoubleCosetRel`. -/
@[trans] theorem parahoricDoubleCosetRel_trans {I J : Set B}
    {w₁ w₂ w₃ : W ⋊[diagramAutHom cs α hα] Ω}
    (h₁₂ : ParahoricDoubleCosetRel cs α hα I J w₁ w₂)
    (h₂₃ : ParahoricDoubleCosetRel cs α hα I J w₂ w₃) :
    ParahoricDoubleCosetRel cs α hα I J w₁ w₃ := by
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := h₁₂
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := h₂₃
  exact ⟨x₂ * x₁, mul_mem hx₂ hx₁, y₁ * y₂, mul_mem hy₁ hy₂, by group⟩

/-- `ParahoricDoubleCosetRel cs α hα I J` is an equivalence relation on `W ⋊ Ω`. -/
theorem equivalence_parahoricDoubleCosetRel (I J : Set B) :
    Equivalence (ParahoricDoubleCosetRel cs α hα I J) :=
  ⟨parahoricDoubleCosetRel_refl cs α hα I J,
    fun h ↦ parahoricDoubleCosetRel_symm cs α hα h,
    fun h₁ h₂ ↦ parahoricDoubleCosetRel_trans cs α hα h₁ h₂⟩

/-- **Twisted parahoric double-coset characterization**: two elements `w₁, w₂ ∈ W ⋊ Ω` lie in the
same `(W_I, W_J)`-double coset if and only if they have the same `Ω`-component `ω = w₁.right` and
their Coxeter parts lie in the twisted `(W_I, W_{α ω '' J})`-double coset in `W`. -/
theorem parahoricDoubleCosetRel_iff_twisted {I J : Set B} {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω} :
    ParahoricDoubleCosetRel cs α hα I J w₁ w₂ ↔
      w₁.right = w₂.right ∧
        ∃ u ∈ cs.parabolic I, ∃ v ∈ cs.parabolic (α w₁.right '' J),
          u * w₁.left * v = w₂.left := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_extendedParabolicSubgroup_iff] at hx hy
    refine ⟨by simp [hx.1, hy.1], x.left, hx.2, diagramAutHom cs α hα w₁.right y.left,
      (diagramAutHom_mem_parabolic_image_iff cs α hα w₁.right J y.left).mpr hy.2, ?_⟩
    simp [hx.1, mul_assoc]
  · rintro ⟨hright, u, hu, v, hv, hmul⟩
    have hv' : diagramAutHom cs α hα w₁.right⁻¹ v ∈ cs.parabolic J := by
      rw [← diagramAutHom_mem_parabolic_image_iff cs α hα w₁.right J,
        diagramAutHom_apply_inv_cancel]
      exact hv
    refine ⟨SemidirectProduct.inl u, (inl_mem_extendedParabolicSubgroup_iff cs α hα).mpr hu,
      SemidirectProduct.inl (diagramAutHom cs α hα w₁.right⁻¹ v),
      (inl_mem_extendedParabolicSubgroup_iff cs α hα).mpr hv', ?_⟩
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, SemidirectProduct.mul_right,
        one_mul]
      rw [diagramAutHom_apply_inv_cancel, hmul]
    · simp [hright]

/-- Right translation by `SemidirectProduct.inr ω` twists the right parabolic subset by `α ω`. -/
theorem parahoricDoubleCosetRel_mul_inr_iff {I J : Set B} (ω : Ω)
    {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω} :
    ParahoricDoubleCosetRel cs α hα I J
        (w₁ * SemidirectProduct.inr ω) (w₂ * SemidirectProduct.inr ω) ↔
      ParahoricDoubleCosetRel cs α hα I (α ω '' J) w₁ w₂ := by
  rw [parahoricDoubleCosetRel_iff_twisted, parahoricDoubleCosetRel_iff_twisted]
  have himg : α (w₁.right * ω) '' J = α w₁.right '' (α ω '' J) := by
    rw [map_mul, ← Set.image_comp]; rfl
  rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
    mul_left_inj, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
    SemidirectProduct.left_inr, map_one, mul_one, map_one, mul_one, himg]

/-- Left translation by `SemidirectProduct.inr ω` twists the left parabolic subset by `α ω`. -/
theorem parahoricDoubleCosetRel_inr_mul_iff {I J : Set B} (ω : Ω)
    {w₁ w₂ : W ⋊[diagramAutHom cs α hα] Ω} :
    ParahoricDoubleCosetRel cs α hα (α ω '' I) J
        (SemidirectProduct.inr ω * w₁) (SemidirectProduct.inr ω * w₂) ↔
      ParahoricDoubleCosetRel cs α hα I J w₁ w₂ := by
  constructor
  · rintro ⟨x, hx, y, hy, hmul⟩
    rw [← conj_inr_map_extendedParabolicSubgroup cs α hα ω I, Subgroup.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    refine ⟨x', hx', y, hy, mul_left_cancel (a := SemidirectProduct.inr ω) ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using hmul
  · rintro ⟨x, hx, y, hy, hmul⟩
    refine ⟨SemidirectProduct.inr ω * x * (SemidirectProduct.inr ω)⁻¹,
      (inr_mul_mem_extendedParabolicSubgroup_iff cs α hα ω I x).mpr hx, y, hy, ?_⟩
    calc
      SemidirectProduct.inr ω * x * (SemidirectProduct.inr ω)⁻¹ *
          (SemidirectProduct.inr ω * w₁) * y
          = SemidirectProduct.inr ω * (x * w₁ * y) := by group
      _ = SemidirectProduct.inr ω * w₂ := congrArg _ hmul

end ExtendedCoxeter

/-! ### Concrete witness under standard Lean axioms on type $A_2$ with nontrivial diagram
involution -/

section ConcreteWitnessATwo

/-- The nontrivial order-two diagram action of `Multiplicative (ZMod 2)` on `Fin 2`, sending
`Multiplicative.ofAdd 1` to `Fin.revPerm` (`0 ↔ 1`). -/
def aTwoDiagramAct : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 2) where
  toFun ω := if ω.toAdd = 0 then 1 else Fin.revPerm
  map_one' := by simp
  map_mul' ω₁ ω₂ := by
    change (if ω₁.toAdd + ω₂.toAdd = 0 then (1 : Equiv.Perm (Fin 2)) else Fin.revPerm) =
      (if ω₁.toAdd = 0 then 1 else Fin.revPerm) * (if ω₂.toAdd = 0 then 1 else Fin.revPerm)
    generalize ω₁.toAdd = a
    generalize ω₂.toAdd = b
    fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;> decide

/-- Definitional unfolding of `aTwoDiagramAct` on an element `ω : Multiplicative (ZMod 2)`. -/
theorem aTwoDiagramAct_def (ω : Multiplicative (ZMod 2)) :
    aTwoDiagramAct ω = if ω.toAdd = 0 then 1 else Fin.revPerm := (rfl)

/-- The nontrivial generator `Multiplicative.ofAdd 1` acts as `Fin.revPerm` under
`aTwoDiagramAct`. -/
@[simp, grind =] theorem aTwoDiagramAct_ofAdd_one :
    aTwoDiagramAct (Multiplicative.ofAdd (1 : ZMod 2)) = Fin.revPerm := by
  rw [aTwoDiagramAct_def, toAdd_ofAdd]; decide

/-- Every element of `Multiplicative (ZMod 2)` acts by a diagram automorphism of
`CoxeterMatrix.A 2`. -/
theorem isDiagramAutomorphism_aTwoDiagramAct (ω : Multiplicative (ZMod 2)) :
    (CoxeterMatrix.A 2).IsDiagramAutomorphism (aTwoDiagramAct ω) := by
  rw [aTwoDiagramAct_def]
  split_ifs
  · exact CoxeterMatrix.isDiagramAutomorphism_refl (CoxeterMatrix.A 2)
  · exact CoxeterMatrix.isDiagramAutomorphism_A_two_revPerm

/-- Concrete witness under standard Lean axioms on type $A_2$ (`CoxeterMatrix.A 2`, where `M 0 1 =
3`) with
`Ω = Multiplicative (ZMod 2)` acting via `aTwoDiagramAct`: nontriviality of the semidirect product
and `diagramAutHom` (`s₀ ↦ s₁ ≠ s₀`), $\Omega$-invariance of `extendedLength`, strict Bruhat gap
`w * w < extendedDemazureMul w w` at `w = inl s₀`, and incomparability of `1` and `inr ω₁`. -/
theorem exists_nontrivial_extendedDemazure_aTwo :
    let cs := (CoxeterMatrix.A 2).toCoxeterSystem
    let hα := isDiagramAutomorphism_aTwoDiagramAct
    let ω₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let w : (CoxeterMatrix.A 2).Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2) :=
      SemidirectProduct.inl (cs.simple 0)
    (CoxeterMatrix.A 2) 0 1 = 3 ∧
      Nontrivial ((CoxeterMatrix.A 2).Group ⋊[diagramAutHom cs aTwoDiagramAct hα]
        Multiplicative (ZMod 2)) ∧
      ω₁ ≠ 1 ∧
      diagramAutHom cs aTwoDiagramAct hα ω₁ (cs.simple 0) = cs.simple 1 ∧
      cs.simple 1 ≠ cs.simple 0 ∧
      extendedLength cs aTwoDiagramAct hα (SemidirectProduct.inr ω₁) = 0 ∧
      extendedLength cs aTwoDiagramAct hα w = 1 ∧
      extendedLength cs aTwoDiagramAct hα (w * SemidirectProduct.inr ω₁) = 1 ∧
      extendedLength cs aTwoDiagramAct hα (SemidirectProduct.inr ω₁ * w) = 1 ∧
      ExtendedBruhatLE cs aTwoDiagramAct hα (w * w)
        (extendedDemazureMul cs aTwoDiagramAct hα w w) ∧
      w * w ≠ extendedDemazureMul cs aTwoDiagramAct hα w w ∧
      ¬ ExtendedBruhatLE cs aTwoDiagramAct hα 1 (SemidirectProduct.inr ω₁) := by
  intro cs hα ω₁ w
  have hω₁ : ω₁ ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hsne : cs.simple 1 ≠ cs.simple 0 := cs.simple_injective.ne (by decide)
  have hs0ne1 : cs.simple 0 ≠ 1 := fun h ↦ by
    have hl := congrArg cs.length h; simp at hl
  have hrev0 : aTwoDiagramAct ω₁ 0 = 1 := by rw [aTwoDiagramAct_ofAdd_one]; decide
  refine ⟨by decide, ⟨w, 1, fun h ↦ hs0ne1 (SemidirectProduct.inl_injective h)⟩, hω₁,
    by rw [diagramAutHom_simple, hrev0], hsne, extendedLength_inr cs aTwoDiagramAct hα ω₁,
    by simp [w], by simp [w], by simp [w],
    extendedBruhatLE_mul_extendedDemazureMul cs aTwoDiagramAct hα w w, ?_, ?_⟩
  · intro heq
    have hl := congrArg SemidirectProduct.left heq
    simp [w] at hl
    exact hs0ne1 hl.symm
  · intro hle
    exact hω₁ hle.1.symm

/-- Concrete twisted double-coset witness on type $A_2$ with `Ω = Multiplicative (ZMod 2)`:
conjugation by `inr ω₁` swaps `extendedParabolicSubgroup {0}` to `extendedParabolicSubgroup {1}`;
thus `inr ω₁` and `inl s₁ * inr ω₁` lie in the same `(∅, {0})`-double coset, whereas `1` and
`inl s₁` do not, `inr ω₁` and `inl s₀ * inr ω₁` do not, and `1` and `inr ω₁` lie in distinct
`(Set.univ, Set.univ)`-double cosets. -/
theorem exists_nontrivial_twistedDoubleCoset_aTwo :
    let cs := (CoxeterMatrix.A 2).toCoxeterSystem
    let hα := isDiagramAutomorphism_aTwoDiagramAct
    let ω₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    (extendedParabolicSubgroup cs aTwoDiagramAct hα ({0} : Set (Fin 2))).map
        (↑(MulAut.conj (SemidirectProduct.inr ω₁ :
            (CoxeterMatrix.A 2).Group ⋊[diagramAutHom cs aTwoDiagramAct hα] _)) :
          ((CoxeterMatrix.A 2).Group ⋊[diagramAutHom cs aTwoDiagramAct hα] _) →* _) =
      extendedParabolicSubgroup cs aTwoDiagramAct hα ({1} : Set (Fin 2)) ∧
      ParahoricDoubleCosetRel cs aTwoDiagramAct hα (∅ : Set (Fin 2)) ({0} : Set (Fin 2))
        (SemidirectProduct.inr ω₁)
        (SemidirectProduct.inl (cs.simple 1) * SemidirectProduct.inr ω₁) ∧
      ¬ ParahoricDoubleCosetRel cs aTwoDiagramAct hα (∅ : Set (Fin 2)) ({0} : Set (Fin 2))
        1 (SemidirectProduct.inl (cs.simple 1)) ∧
      ¬ ParahoricDoubleCosetRel cs aTwoDiagramAct hα (∅ : Set (Fin 2)) ({0} : Set (Fin 2))
        (SemidirectProduct.inr ω₁)
        (SemidirectProduct.inl (cs.simple 0) * SemidirectProduct.inr ω₁) ∧
      ¬ ParahoricDoubleCosetRel cs aTwoDiagramAct hα Set.univ Set.univ
        1 (SemidirectProduct.inr ω₁) := by
  intro cs hα ω₁
  have hω₁ : ω₁ ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have himg0 : aTwoDiagramAct ω₁ '' ({0} : Set (Fin 2)) = {1} := by
    ext i
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    fin_cases i <;> decide
  refine ⟨by rw [conj_inr_map_extendedParabolicSubgroup, himg0], ?_, ?_, ?_, ?_⟩
  · rw [parahoricDoubleCosetRel_iff_twisted]
    refine ⟨by simp, 1, one_mem _, cs.simple 1, ?_, by simp⟩
    simp [himg0, cs.simple_mem_parabolic]
  · rw [parahoricDoubleCosetRel_iff_twisted]
    rintro ⟨_, u, hu, v, hv, hmul⟩
    rw [cs.parabolic_empty, Subgroup.mem_bot] at hu
    subst hu
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, one_mul,
      SemidirectProduct.left_inl, map_one] at hv hmul
    rw [hmul, cs.simple_mem_parabolic_iff] at hv
    simp only [Set.mem_image, Set.mem_singleton_iff, Equiv.Perm.one_apply, exists_eq_left] at hv
    exact absurd hv (by decide)
  · rw [parahoricDoubleCosetRel_iff_twisted]
    rintro ⟨_, u, hu, v, hv, hmul⟩
    rw [cs.parabolic_empty, Subgroup.mem_bot] at hu
    subst hu
    simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul,
      SemidirectProduct.mul_left, SemidirectProduct.left_inl, map_one, mul_one, himg0] at hv hmul
    rw [hmul, cs.simple_mem_parabolic_iff] at hv
    exact absurd hv (by decide)
  · rw [parahoricDoubleCosetRel_iff_twisted]
    rintro ⟨hright, -⟩
    exact hω₁ hright.symm

end ConcreteWitnessATwo

end AlgebraicGeometry.Parahoric

end
