module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.Topology.Surface.SurfaceGroup
public import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.Group

/-!
# Algebraic Symplectic Representation of Closed Orientable Surface Groups

This module constructs the canonical surjective integral symplectic representation on the
orientation-preserving outer automorphism group of the closed orientable surface group
$S^+(g, 0) = \langle a_1, b_1, \dots, a_g, b_g \mid \prod_{i=1}^g [a_i, b_i] = 1 \rangle$ for
every genus $g \ge 1$, under standard Lean axioms:

1. **Abelianization and 2-step nilpotent central extension**: Identifying
   $S^+(g, 0)^{\mathrm{ab}} \simeq \mathbb{Z}^{2g}$ (`abelianizationFinMulEquiv`,
   `abelianizationFinAddEquiv`, transported from `Orientable.abelianizationMulEquiv`) and mapping
   $S^+(g, 0)$ into the $2$-step nilpotent quotient group
   $H_g = \mathbb{Z}^{2g} \times (\mathrm{Mat}_{2g}(\mathbb{Z}) / \mathbb{Z} \cdot J_g)$
   shows that the abelianization matrix $M \in \mathrm{GL}_{2g}(\mathbb{Z})$ of every outer
   automorphism $x \in \mathrm{Out}(S^+(g, 0))$ satisfies
   $M J_g M^{\mathsf{T}} = \varepsilon(x) J_g$ and $M^{\mathsf{T}} J_g M = \varepsilon(x) J_g$
   for a unique unit $\varepsilon(x) \in \mathbb{Z}^\times$ (`surfaceGroupSymplecticSign`).
2. **Oriented outer subgroup and surjectivity onto $\mathrm{Sp}_{2g}(\mathbb{Z})$**: The
   orientation-preserving subgroup `surfaceGroupOrientedOutSubgroup g hg := ker ε` carries a
   homomorphism `surfaceGroupSymplecticRep g hg` into `TauCeti.GLSymplecticFin g ℤ`. Explicit
   single-handle twists, adjacent handle swaps, and a two-handle mixing automorphism realize all
   elementary symplectic transvections, yielding `surjective_surfaceGroupSymplecticRep`.

## Main declarations

- `TauCeti.SurfaceGroup.Orientable.abHom`,
  `TauCeti.SurfaceGroup.Orientable.abelianizationFinMulEquiv`,
  `TauCeti.SurfaceGroup.Orientable.abelianizationFinAddEquiv`,
  `TauCeti.SurfaceGroup.Orientable.abEnd`,
  `TauCeti.SurfaceGroup.Orientable.surfaceGroupAutMatrixHom`,
  `TauCeti.SurfaceGroup.Orientable.surfaceGroupAbMatrixHom`
- `TauCeti.SurfaceGroup.Orientable.surfaceGroupSymplecticSign`,
  `TauCeti.SurfaceGroup.Orientable.surfaceGroupAbMatrixHom_mul_JFin_mul_transpose`,
  `TauCeti.SurfaceGroup.Orientable.surfaceGroupSymplecticSign_eq_iff`,
  `TauCeti.SurfaceGroup.Orientable.transpose_mul_JFin_mul_surfaceGroupAbMatrixHom`
- `TauCeti.SurfaceGroup.Orientable.surfaceGroupOrientedOutSubgroup`,
  `TauCeti.SurfaceGroup.Orientable.surfaceGroupSymplecticRep`,
  `TauCeti.SurfaceGroup.Orientable.surjective_surfaceGroupSymplecticRep`,
  `TauCeti.SurfaceGroup.Orientable.nontrivial_surfaceGroupOrientedOutSubgroup`

## Source correspondence

(`\label{subsec:smc-symplectic-rep}`, `\label{prop:smc-surface-group-symplectic-rep}`).
-/

public section

open Matrix Finset

namespace TauCeti.SurfaceGroup.Orientable

/-! ### 1. Abelianization and Matrix Action on `MulAut.OutAut (Orientable g 0)` -/

section AbelianizationAndNilpotent

private lemma orientableWord_a_b_elim0 (g : ℕ) :
    orientableWord (a g 0) (b g 0) Fin.elim0 = 1 := by
  rw [show (Fin.elim0 : Fin 0 → Orientable g 0) = peripheral g 0 from funext fun x ↦ x.elim0]
  exact orientableWord_a_b_peripheral g 0

/-- The canonical abelianization homomorphism
`Orientable g 0 →* Multiplicative (Fin (g + g) → ℤ)` sending `a i ↦ e_i` and `b i ↦ f_i`. -/
def abHom (g : ℕ) : Orientable g 0 →* Multiplicative (Fin (g + g) → ℤ) :=
  Orientable.lift
    (fun i ↦ Multiplicative.ofAdd (Pi.single (finSumFinEquiv (Sum.inl i)) 1))
    (fun i ↦ Multiplicative.ofAdd (Pi.single (finSumFinEquiv (Sum.inr i)) 1))
    Fin.elim0 (by
      rw [orientableWord_def, List.prod_eq_one, List.prod_eq_one, one_mul]
      · rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨j, _⟩; exact j.elim0
      · rintro _ hx; rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
        rw [mul_comm _ (Multiplicative.ofAdd _)⁻¹, mul_assoc, mul_assoc,
          ← mul_assoc _ (Multiplicative.ofAdd _), inv_mul_cancel, one_mul, inv_mul_cancel])

/-- `abHom g` sends `a g 0 i` to the `i`-th upper standard basis vector. -/
@[simp, grind =]
theorem abHom_a (g : ℕ) (i : Fin g) :
    abHom g (a g 0 i) = Multiplicative.ofAdd (Pi.single (finSumFinEquiv (Sum.inl i)) 1) :=
  lift_a _ _ _ _ i

/-- `abHom g` sends `b g 0 i` to the `i`-th lower standard basis vector. -/
@[simp, grind =]
theorem abHom_b (g : ℕ) (i : Fin g) :
    abHom g (b g 0 i) = Multiplicative.ofAdd (Pi.single (finSumFinEquiv (Sum.inr i)) 1) :=
  lift_b _ _ _ _ i

/-- Canonical `Fin (g + g)`-indexed isomorphism
`Abelianization (Orientable g 0) ≃* Multiplicative (Fin (g + g) → ℤ)`, obtained by transporting
`TauCeti.SurfaceGroup.Orientable.abelianizationMulEquiv` along `finSumFinEquiv`. -/
def abelianizationFinMulEquiv (g : ℕ) :
    Group.Abelianization (Orientable g 0) ≃* Multiplicative (Fin (g + g) → ℤ) :=
  (abelianizationMulEquiv g).trans
    { toFun := fun v ↦ Multiplicative.ofAdd (v.toAdd ∘ finSumFinEquiv.symm)
      invFun := fun w ↦ Multiplicative.ofAdd (w.toAdd ∘ finSumFinEquiv)
      left_inv := fun v ↦ by apply Multiplicative.toAdd.injective; ext s; simp
      right_inv := fun w ↦ by apply Multiplicative.toAdd.injective; ext k; simp
      map_mul' := fun _ _ ↦ rfl }

/-- Evaluation of `abelianizationFinMulEquiv g` on `Abelianization.of x`. -/
@[simp, grind =]
theorem abelianizationFinMulEquiv_of (g : ℕ) (x : Orientable g 0) :
    abelianizationFinMulEquiv g (Group.Abelianization.of x) = abHom g x := by
  let lhs : Orientable g 0 →* Multiplicative (Fin (g + g) → ℤ) :=
    (abelianizationFinMulEquiv g).toMonoidHom.comp Group.Abelianization.of
  have heq : lhs = abHom g :=
    Orientable.hom_ext
      (fun i ↦ by
        apply Multiplicative.toAdd.injective; ext k
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        simp only [lhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, abelianizationFinMulEquiv,
          MulEquiv.trans_apply, abelianizationMulEquiv_of_a, abHom_a, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply, toAdd_ofAdd,
          Pi.single_apply, EmbeddingLike.apply_eq_iff_eq])
      (fun i ↦ by
        apply Multiplicative.toAdd.injective; ext k
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        simp only [lhs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, abelianizationFinMulEquiv,
          MulEquiv.trans_apply, abelianizationMulEquiv_of_b, abHom_b, MulEquiv.coe_mk,
          Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply, toAdd_ofAdd,
          Pi.single_apply, EmbeddingLike.apply_eq_iff_eq])
      (fun j ↦ j.elim0)
  exact DFunLike.congr_fun heq x

/-- Additive abelianization isomorphism
`Additive (Abelianization (Orientable g 0)) ≃+ (Fin (g + g) → ℤ)`. -/
def abelianizationFinAddEquiv (g : ℕ) :
    Additive (Group.Abelianization (Orientable g 0)) ≃+ (Fin (g + g) → ℤ) where
  toFun x := (abelianizationFinMulEquiv g x.toMul).toAdd
  invFun v := Additive.ofMul ((abelianizationFinMulEquiv g).symm (Multiplicative.ofAdd v))
  left_inv x := by simp
  right_inv v := by simp
  map_add' x y := by simp

/-- Evaluation of `abelianizationFinAddEquiv g` on `Additive.ofMul (Abelianization.of x)`. -/
@[simp, grind =]
theorem abelianizationFinAddEquiv_ofMul_of (g : ℕ) (x : Orientable g 0) :
    abelianizationFinAddEquiv g (Additive.ofMul (Group.Abelianization.of x)) =
      (abHom g x).toAdd := by
  change (abelianizationFinMulEquiv g (Group.Abelianization.of x)).toAdd = (abHom g x).toAdd
  rw [abelianizationFinMulEquiv_of]

/-- The `ℤ`-linear endomorphism of `Fin (g + g) → ℤ` induced by `φ : MulAut (Orientable g 0)`. -/
def abEnd (g : ℕ) (φ : MulAut (Orientable g 0)) : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) where
  toFun v :=
    ∑ k : Fin (g + g),
      v k • (abHom g (φ (Sum.elim (a g 0) (b g 0) (finSumFinEquiv.symm k)))).toAdd
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

/-- Evaluation of `abEnd g φ` on the `i`-th upper standard basis vector. -/
@[grind =]
theorem abEnd_single_inl (g : ℕ) (φ : MulAut (Orientable g 0)) (i : Fin g) :
    abEnd g φ (Pi.single (finSumFinEquiv (Sum.inl i)) 1) = (abHom g (φ (a g 0 i))).toAdd := by
  simp only [abEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, Sum.elim_inl]

/-- Evaluation of `abEnd g φ` on the `i`-th lower standard basis vector. -/
@[grind =]
theorem abEnd_single_inr (g : ℕ) (φ : MulAut (Orientable g 0)) (i : Fin g) :
    abEnd g φ (Pi.single (finSumFinEquiv (Sum.inr i)) 1) = (abHom g (φ (b g 0 i))).toAdd := by
  simp only [abEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, Sum.elim_inr]

/-- `abEnd g φ` intertwines `abHom g` with `φ`. -/
theorem abEnd_apply_toAdd (g : ℕ) (φ : MulAut (Orientable g 0)) (x : Orientable g 0) :
    abEnd g φ (abHom g x).toAdd = (abHom g (φ x)).toAdd := by
  let lhs : Orientable g 0 →* Multiplicative (Fin (g + g) → ℤ) :=
    (abEnd g φ).toAddMonoidHom.toMultiplicative.comp (abHom g)
  have hhom : lhs = (abHom g).comp φ.toMonoidHom :=
    Orientable.hom_ext
      (fun i ↦ by
        change Multiplicative.ofAdd (abEnd g φ (abHom g (a g 0 i)).toAdd) = abHom g (φ (a g 0 i))
        rw [abHom_a, toAdd_ofAdd, abEnd_single_inl, ofAdd_toAdd])
      (fun i ↦ by
        change Multiplicative.ofAdd (abEnd g φ (abHom g (b g 0 i)).toAdd) = abHom g (φ (b g 0 i))
        rw [abHom_b, toAdd_ofAdd, abEnd_single_inr, ofAdd_toAdd])
      (fun j ↦ j.elim0)
  simpa [lhs] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hhom x)

/-- `abEnd g 1` is the identity linear map. -/
@[simp]
theorem abEnd_one (g : ℕ) : abEnd g 1 = LinearMap.id := by
  ext k j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.id_apply]
  rcases s with i | i <;> [rw [abEnd_single_inl]; rw [abEnd_single_inr]] <;> simp

/-- Inner automorphisms induce the identity on abelianization. -/
@[simp]
theorem abEnd_conj (g : ℕ) (c : Orientable g 0) : abEnd g (MulAut.conj c) = LinearMap.id := by
  ext k j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.id_apply]
  rcases s with i | i <;> [rw [abEnd_single_inl]; rw [abEnd_single_inr]] <;>
    simp [MulAut.conj_apply, mul_comm (abHom g c), mul_assoc]

/-- Multiplicativity of `abEnd g`. -/
theorem abEnd_mul (g : ℕ) (φ ψ : MulAut (Orientable g 0)) :
    abEnd g (φ * ψ) = (abEnd g φ).comp (abEnd g ψ) := by
  ext k j; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  simp only [LinearMap.comp_apply, LinearMap.single_apply]
  rcases s with i | i <;>
    [rw [abEnd_single_inl, abEnd_single_inl, abEnd_apply_toAdd];
     rw [abEnd_single_inr, abEnd_single_inr, abEnd_apply_toAdd]] <;> rfl

/-- Matrix representation `MulAut (Orientable g 0) →* GL (Fin (g + g)) ℤ` on abelianization. -/
def surfaceGroupAutMatrixHom (g : ℕ) : MulAut (Orientable g 0) →* GL (Fin (g + g)) ℤ where
  toFun φ :=
    { val := LinearMap.toMatrix' (abEnd g φ)
      inv := LinearMap.toMatrix' (abEnd g φ⁻¹)
      val_inv := by
        rw [← LinearMap.toMatrix'_comp, ← abEnd_mul, mul_inv_cancel, abEnd_one,
          LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp, ← abEnd_mul, inv_mul_cancel, abEnd_one,
          LinearMap.toMatrix'_id] }
  map_one' := Units.ext <| by
    change LinearMap.toMatrix' (abEnd g 1) = 1; rw [abEnd_one, LinearMap.toMatrix'_id]
  map_mul' φ ψ := Units.ext <| by
    change LinearMap.toMatrix' (abEnd g (φ * ψ)) =
      LinearMap.toMatrix' (abEnd g φ) * LinearMap.toMatrix' (abEnd g ψ)
    rw [abEnd_mul, LinearMap.toMatrix'_comp]

/-- Underlying matrix of `surfaceGroupAutMatrixHom g φ`. -/
@[simp, grind =]
theorem coe_surfaceGroupAutMatrixHom (g : ℕ) (φ : MulAut (Orientable g 0)) :
    (surfaceGroupAutMatrixHom g φ).val = LinearMap.toMatrix' (abEnd g φ) := by rfl

/-- Canonical abelianization matrix representation
`MulAut.OutAut (Orientable g 0) →* GL (Fin (g + g)) ℤ`. -/
def surfaceGroupAbMatrixHom (g : ℕ) :
    MulAut.OutAut (Orientable g 0) →* GL (Fin (g + g)) ℤ :=
  QuotientGroup.lift (MulAut.innerAut (Orientable g 0)) (surfaceGroupAutMatrixHom g) <| by
    intro φ hφ; rcases MulAut.mem_innerAut_iff.mp hφ with ⟨c, rfl⟩
    refine Units.ext ?_
    change LinearMap.toMatrix' (abEnd g (MulAut.conj c)) = 1
    rw [abEnd_conj, LinearMap.toMatrix'_id]

/-- Underlying matrix of `surfaceGroupAbMatrixHom g (outAutMk _ φ)`. -/
@[grind =]
theorem coe_surfaceGroupAbMatrixHom_outAutMk (g : ℕ) (φ : MulAut (Orientable g 0)) :
    (surfaceGroupAbMatrixHom g (MulAut.outAutMk (Orientable g 0) φ)).val =
      LinearMap.toMatrix' (abEnd g φ) := by rfl

/-- Action of `surfaceGroupAbMatrixHom g (outAutMk _ φ)` on vectors agrees with `abEnd g φ`. -/
theorem surfaceGroupAbMatrixHom_outAutMk_mulVec (g : ℕ) (φ : MulAut (Orientable g 0))
    (v : Fin (g + g) → ℤ) :
    (surfaceGroupAbMatrixHom g (MulAut.outAutMk (Orientable g 0) φ)).val *ᵥ v = abEnd g φ v := by
  rw [coe_surfaceGroupAbMatrixHom_outAutMk, LinearMap.toMatrix'_mulVec]

/-! #### 2-step nilpotent central extension `HeisMod g` -/

private abbrev MatModJ (g : ℕ) : Type :=
  Matrix (Fin (g + g)) (Fin (g + g)) ℤ ⧸ Submodule.span ℤ {JFin g ℤ}

private structure HeisMod (g : ℕ) where
  vec : Fin (g + g) → ℤ
  mat : MatModJ g

private lemma HeisMod.ext {g : ℕ} {x y : HeisMod g} (h1 : x.vec = y.vec) (h2 : x.mat = y.mat) :
    x = y := by cases x; cases y; congr

private instance instGroupHeisMod (g : ℕ) : Group (HeisMod g) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.vec + y.vec, x.mat + y.mat + Submodule.Quotient.mk (vecMulVec x.vec y.vec)⟩
  inv x := ⟨-x.vec, -x.mat + Submodule.Quotient.mk (vecMulVec x.vec x.vec)⟩
  mul_assoc x y z := by
    refine HeisMod.ext (add_assoc _ _ _) ?_
    have h1 : vecMulVec (x.vec + y.vec) z.vec = vecMulVec x.vec z.vec + vecMulVec y.vec z.vec := by
      ext i j; simp [vecMulVec_apply, add_mul]
    have h2 : vecMulVec x.vec (y.vec + z.vec) = vecMulVec x.vec y.vec + vecMulVec x.vec z.vec := by
      ext i j; simp [vecMulVec_apply, mul_add]
    change x.mat + y.mat + Submodule.Quotient.mk (vecMulVec x.vec y.vec) + z.mat +
        Submodule.Quotient.mk (vecMulVec (x.vec + y.vec) z.vec) =
      x.mat + (y.mat + z.mat + Submodule.Quotient.mk (vecMulVec y.vec z.vec)) +
        Submodule.Quotient.mk (vecMulVec x.vec (y.vec + z.vec))
    rw [h1, h2, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]; abel
  one_mul x := HeisMod.ext (zero_add _) <| by
    change 0 + x.mat + Submodule.Quotient.mk (vecMulVec 0 x.vec) = x.mat
    rw [show vecMulVec (0 : Fin (g + g) → ℤ) x.vec = 0 by ext; simp [vecMulVec_apply],
      Submodule.Quotient.mk_zero, zero_add, add_zero]
  mul_one x := HeisMod.ext (add_zero _) <| by
    change x.mat + 0 + Submodule.Quotient.mk (vecMulVec x.vec 0) = x.mat
    rw [show vecMulVec x.vec (0 : Fin (g + g) → ℤ) = 0 by ext; simp [vecMulVec_apply],
      Submodule.Quotient.mk_zero, add_zero, add_zero]
  inv_mul_cancel x := HeisMod.ext (neg_add_cancel _) <| by
    change -x.mat + Submodule.Quotient.mk (vecMulVec x.vec x.vec) + x.mat +
        Submodule.Quotient.mk (vecMulVec (-x.vec) x.vec) = 0
    rw [show vecMulVec (-x.vec) x.vec = -vecMulVec x.vec x.vec by ext; simp [vecMulVec_apply],
      Submodule.Quotient.mk_neg]; abel

private lemma heisMod_comm {g : ℕ} (x y : HeisMod g) :
    x⁻¹ * y⁻¹ * x * y =
      ⟨0, Submodule.Quotient.mk (vecMulVec x.vec y.vec - vecMulVec y.vec x.vec)⟩ := by
  refine HeisMod.ext (by change -x.vec + -y.vec + x.vec + y.vec = 0; abel) ?_
  change -x.mat + Submodule.Quotient.mk (vecMulVec x.vec x.vec) +
      (-y.mat + Submodule.Quotient.mk (vecMulVec y.vec y.vec)) +
      Submodule.Quotient.mk (vecMulVec (-x.vec) (-y.vec)) +
      x.mat + Submodule.Quotient.mk (vecMulVec (-x.vec + -y.vec) x.vec) +
      y.mat + Submodule.Quotient.mk (vecMulVec (-x.vec + -y.vec + x.vec) y.vec) =
    Submodule.Quotient.mk (vecMulVec x.vec y.vec - vecMulVec y.vec x.vec)
  have h1 : vecMulVec (-x.vec) (-y.vec) = vecMulVec x.vec y.vec := by ext; simp [vecMulVec_apply]
  have h2 : vecMulVec (-x.vec + -y.vec) x.vec = -vecMulVec x.vec x.vec - vecMulVec y.vec x.vec := by
    ext; simp [vecMulVec_apply]; ring
  have h3 : vecMulVec (-x.vec + -y.vec + x.vec) y.vec = -vecMulVec y.vec y.vec := by
    ext; simp [vecMulVec_apply]
  rw [h1, h2, h3, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_neg, Submodule.Quotient.mk_neg]; abel

private lemma heisMod_prod_zero {g : ℕ} (l : List (MatModJ g)) :
    (l.map fun m ↦ (⟨0, m⟩ : HeisMod g)).prod = ⟨0, l.sum⟩ := by
  induction l with
  | nil => rfl
  | cons m t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons]
    refine HeisMod.ext (add_zero _) ?_
    change m + t.sum + Submodule.Quotient.mk (vecMulVec 0 0) = m + t.sum
    rw [show vecMulVec (0 : Fin (g + g) → ℤ) (0 : Fin (g + g) → ℤ) = 0 by
      ext; simp [vecMulVec_apply], Submodule.Quotient.mk_zero, add_zero]

private lemma heisMod_orientableWord {g : ℕ} (α β : Fin g → HeisMod g) :
    orientableWord α β Fin.elim0 =
      ⟨0, Submodule.Quotient.mk
        (∑ i : Fin g, (vecMulVec (α i).vec (β i).vec - vecMulVec (β i).vec (α i).vec))⟩ := by
  rw [orientableWord_def, show (List.ofFn (Fin.elim0 : Fin 0 → HeisMod g)).prod = 1 from rfl,
    mul_one]
  have hfn : (List.ofFn fun i : Fin g ↦ (α i)⁻¹ * (β i)⁻¹ * α i * β i) =
      (List.ofFn fun i : Fin g ↦
        (Submodule.Quotient.mk (vecMulVec (α i).vec (β i).vec - vecMulVec (β i).vec (α i).vec) :
          MatModJ g)).map fun m ↦ (⟨0, m⟩ : HeisMod g) := by
    rw [List.map_ofFn]; exact List.ofFn_inj.mpr (funext fun i ↦ heisMod_comm (α i) (β i))
  rw [hfn, heisMod_prod_zero, List.sum_ofFn]
  congr 1; exact (map_sum (Submodule.mkQ (Submodule.span ℤ {JFin g ℤ})) _ _).symm

private lemma sum_vecMulVec_std_eq_neg_JFin (g : ℕ) :
    (∑ i : Fin g,
      (vecMulVec (Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℤ))
          (Pi.single (finSumFinEquiv (Sum.inr i)) 1) -
        vecMulVec (Pi.single (finSumFinEquiv (Sum.inr i)) (1 : ℤ))
          (Pi.single (finSumFinEquiv (Sum.inl i)) 1))) = -JFin g ℤ := by
  ext a b
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a; obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
  rw [Matrix.sum_apply, Matrix.neg_apply, JFin_eq_submatrix, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [Matrix.sub_apply, vecMulVec_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases sa with ia | ia <;> rcases sb with ib | ib
  · simp [Matrix.J, Matrix.fromBlocks]
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, sub_zero,
      Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply, neg_neg]
    rw [Finset.sum_eq_single ia]
    · by_cases h : ia = ib <;> simp [h, eq_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hia; exact absurd (Finset.mem_univ ia) hia
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, zero_sub,
      Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply]
    rw [Finset.sum_eq_single ia]
    · by_cases h : ia = ib <;> simp [h, eq_comm]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hia; exact absurd (Finset.mem_univ ia) hia
  · simp [Matrix.J, Matrix.fromBlocks]

private def toHeisMod (g : ℕ) : Orientable g 0 →* HeisMod g :=
  Orientable.lift
    (fun i ↦ ⟨Pi.single (finSumFinEquiv (Sum.inl i)) 1, 0⟩)
    (fun i ↦ ⟨Pi.single (finSumFinEquiv (Sum.inr i)) 1, 0⟩)
    Fin.elim0 (by
      rw [heisMod_orientableWord]; refine HeisMod.ext rfl ?_
      change Submodule.Quotient.mk _ = (0 : MatModJ g)
      rw [sum_vecMulVec_std_eq_neg_JFin g, Submodule.Quotient.mk_eq_zero]
      exact neg_mem (Submodule.subset_span (Set.mem_singleton _)))

private lemma toHeisMod_vec (g : ℕ) (x : Orientable g 0) :
    (toHeisMod g x).vec = (abHom g x).toAdd := by
  let proj : HeisMod g →* Multiplicative (Fin (g + g) → ℤ) :=
    { toFun := fun h ↦ Multiplicative.ofAdd h.vec, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hcomp : proj.comp (toHeisMod g) = abHom g :=
    Orientable.hom_ext (fun _ ↦ by simp [proj, toHeisMod]) (fun _ ↦ by simp [proj, toHeisMod])
      (fun j ↦ j.elim0)
  simpa [proj] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hcomp x)

private lemma mul_vecMulVec_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (u v : Fin n → ℤ) : vecMulVec (M *ᵥ u) (M *ᵥ v) = M * vecMulVec u v * Mᵀ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma exists_mul_JFin_mul_transpose_eq_smul (g : ℕ) (φ : MulAut (Orientable g 0)) :
    ∃ c : ℤ,
      (surfaceGroupAutMatrixHom g φ).val * JFin g ℤ * (surfaceGroupAutMatrixHom g φ).valᵀ =
        c • JFin g ℤ := by
  let M : Matrix (Fin (g + g)) (Fin (g + g)) ℤ := (surfaceGroupAutMatrixHom g φ).val
  have h1 : toHeisMod g (φ (orientableWord (a g 0) (b g 0) Fin.elim0)) = 1 := by
    rw [orientableWord_a_b_elim0, map_one, map_one]
  have h0 : (fun j : Fin 0 ↦ φ j.elim0) = Fin.elim0 := funext fun j ↦ j.elim0
  have hφ : φ (orientableWord (a g 0) (b g 0) Fin.elim0) =
      orientableWord (fun i ↦ φ (a g 0 i)) (fun i ↦ φ (b g 0 i)) Fin.elim0 := by
    simpa [h0] using map_orientableWord φ.toMonoidHom (a g 0) (b g 0) Fin.elim0
  rw [hφ, map_orientableWord, show (fun j : Fin 0 ↦ toHeisMod g j.elim0) = Fin.elim0 from
    funext fun j ↦ j.elim0, heisMod_orientableWord] at h1
  have hmat : Submodule.Quotient.mk
      (∑ i : Fin g,
        (vecMulVec (toHeisMod g (φ (a g 0 i))).vec (toHeisMod g (φ (b g 0 i))).vec -
          vecMulVec (toHeisMod g (φ (b g 0 i))).vec (toHeisMod g (φ (a g 0 i))).vec)) =
      (0 : MatModJ g) := congrArg HeisMod.mat h1
  have ha (i : Fin g) :
      (toHeisMod g (φ (a g 0 i))).vec = M *ᵥ Pi.single (finSumFinEquiv (Sum.inl i)) 1 := by
    rw [toHeisMod_vec, ← abEnd_single_inl, ← LinearMap.toMatrix'_mulVec]; rfl
  have hb (i : Fin g) :
      (toHeisMod g (φ (b g 0 i))).vec = M *ᵥ Pi.single (finSumFinEquiv (Sum.inr i)) 1 := by
    rw [toHeisMod_vec, ← abEnd_single_inr, ← LinearMap.toMatrix'_mulVec]; rfl
  have hsum :
      (∑ i : Fin g,
        (vecMulVec (toHeisMod g (φ (a g 0 i))).vec (toHeisMod g (φ (b g 0 i))).vec -
          vecMulVec (toHeisMod g (φ (b g 0 i))).vec (toHeisMod g (φ (a g 0 i))).vec)) =
      -(M * JFin g ℤ * Mᵀ) := by
    simp only [ha, hb, mul_vecMulVec_mul_transpose, ← Matrix.mul_sub, ← Matrix.sub_mul,
      ← Matrix.mul_sum, ← Matrix.sum_mul, sum_vecMulVec_std_eq_neg_JFin, Matrix.mul_neg,
      Matrix.neg_mul]
  rw [hsum, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hmat
  rcases hmat with ⟨c, hc⟩
  exact ⟨-c, by rw [neg_smul, hc, neg_neg]⟩

private lemma JFin_ne_zero {g : ℕ} (hg : 1 ≤ g) : JFin g ℤ ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h (finSumFinEquiv (Sum.inl ⟨0, hg⟩)))
    (finSumFinEquiv (Sum.inr ⟨0, hg⟩))
  rw [JFin_eq_submatrix, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h0
  simp [Matrix.J, Matrix.fromBlocks] at h0

private lemma exists_unit_mul_JFin_mul_transpose {g : ℕ} (hg : 1 ≤ g)
    (φ : MulAut (Orientable g 0)) :
    ∃! ε : ℤˣ,
      (surfaceGroupAutMatrixHom g φ).val * JFin g ℤ * (surfaceGroupAutMatrixHom g φ).valᵀ =
        (ε : ℤ) • JFin g ℤ := by
  let M := (surfaceGroupAutMatrixHom g φ).val; let N := (surfaceGroupAutMatrixHom g φ⁻¹).val
  obtain ⟨c, hc⟩ := exists_mul_JFin_mul_transpose_eq_smul g φ
  obtain ⟨d, hd⟩ := exists_mul_JFin_mul_transpose_eq_smul g φ⁻¹
  have hc' : M * JFin g ℤ * Mᵀ = c • JFin g ℤ := hc
  have hd' : N * JFin g ℤ * Nᵀ = d • JFin g ℤ := hd
  have hMN : M * N = 1 := by
    have h1 := congrArg Units.val (map_mul (surfaceGroupAutMatrixHom g) φ φ⁻¹)
    rw [mul_inv_cancel, map_one] at h1; exact h1.symm
  have hdc : (d * c) • JFin g ℤ = JFin g ℤ := by
    calc (d * c) • JFin g ℤ = M * (N * JFin g ℤ * Nᵀ) * Mᵀ := by
          rw [hd', Matrix.mul_smul, Matrix.smul_mul, hc', mul_smul]
      _ = (M * N) * JFin g ℤ * (M * N)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = JFin g ℤ := by rw [hMN, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hJ0 : JFin g ℤ ≠ 0 := JFin_ne_zero hg
  have hcd1 : c * d = 1 := by
    rcases smul_eq_zero.mp (show (d * c - 1) • JFin g ℤ = 0 by
      rw [sub_smul, one_smul, hdc, sub_self]) with h0 | h0
    · linarith
    · exact absurd h0 hJ0
  refine ⟨⟨c, d, hcd1, mul_comm c d ▸ hcd1⟩, hc, fun ε' hε' ↦ Units.ext ?_⟩
  rcases smul_eq_zero.mp (show ((ε' : ℤ) - c) • JFin g ℤ = 0 by
    rw [sub_smul, ← hε', ← hc, sub_self]) with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hJ0

/-- The **algebraic symplectic orientation character**
$\varepsilon : \mathrm{Out}(S^+(g, 0)) \to \{\pm 1\}$ (`g ≥ 1`), sending an outer automorphism
with abelianization matrix $M$ to the unique unit $\varepsilon \in \mathbb{Z}^\times$ satisfying
$M J_g M^{\mathsf{T}} = \varepsilon J_g$. -/
noncomputable def surfaceGroupSymplecticSign (g : ℕ) (hg : 1 ≤ g) :
    MulAut.OutAut (Orientable g 0) →* ℤˣ :=
  QuotientGroup.lift (MulAut.innerAut (Orientable g 0))
    { toFun := fun φ ↦ (exists_unit_mul_JFin_mul_transpose hg φ).choose
      map_one' := (exists_unit_mul_JFin_mul_transpose hg 1).unique
        (exists_unit_mul_JFin_mul_transpose hg 1).choose_spec.1 (by simp)
      map_mul' := fun φ ψ ↦ by
        refine (exists_unit_mul_JFin_mul_transpose hg (φ * ψ)).unique
          (exists_unit_mul_JFin_mul_transpose hg (φ * ψ)).choose_spec.1 ?_
        have h1 := (exists_unit_mul_JFin_mul_transpose hg φ).choose_spec.1
        have h2 := (exists_unit_mul_JFin_mul_transpose hg ψ).choose_spec.1
        calc (surfaceGroupAutMatrixHom g (φ * ψ)).val * JFin g ℤ *
              (surfaceGroupAutMatrixHom g (φ * ψ)).valᵀ
            = (surfaceGroupAutMatrixHom g φ).val *
                ((surfaceGroupAutMatrixHom g ψ).val * JFin g ℤ *
                  (surfaceGroupAutMatrixHom g ψ).valᵀ) *
                (surfaceGroupAutMatrixHom g φ).valᵀ := by
              rw [map_mul, Units.val_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = (((exists_unit_mul_JFin_mul_transpose hg φ).choose *
                (exists_unit_mul_JFin_mul_transpose hg ψ).choose : ℤˣ) : ℤ) • JFin g ℤ := by
              conv_lhs => rw [h2, Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul, mul_comm]
              rw [Units.val_mul] }
    (by
      intro φ hφ; rcases MulAut.mem_innerAut_iff.mp hφ with ⟨c, rfl⟩
      refine (exists_unit_mul_JFin_mul_transpose hg (MulAut.conj c)).unique
        (exists_unit_mul_JFin_mul_transpose hg (MulAut.conj c)).choose_spec.1 ?_
      have h1 : (surfaceGroupAutMatrixHom g (MulAut.conj c)).val = 1 := by
        change LinearMap.toMatrix' (abEnd g (MulAut.conj c)) = 1
        rw [abEnd_conj, LinearMap.toMatrix'_id]
      rw [h1]; simp)

/-- Defining matrix identity for `surfaceGroupSymplecticSign`: for every
$x \in \mathrm{Out}(S^+(g, 0))$ with abelianization matrix $M$,
$M J_g M^{\mathsf{T}} = \varepsilon(x) J_g$. -/
theorem surfaceGroupAbMatrixHom_mul_JFin_mul_transpose {g : ℕ} (hg : 1 ≤ g)
    (x : MulAut.OutAut (Orientable g 0)) :
    (surfaceGroupAbMatrixHom g x).val * JFin g ℤ * (surfaceGroupAbMatrixHom g x).valᵀ =
      ((surfaceGroupSymplecticSign g hg x : ℤˣ) : ℤ) • JFin g ℤ := by
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (Orientable g 0) x
  exact (exists_unit_mul_JFin_mul_transpose hg φ).choose_spec.1

/-- Uniqueness characterization of `surfaceGroupSymplecticSign`. -/
theorem surfaceGroupSymplecticSign_eq_iff {g : ℕ} (hg : 1 ≤ g)
    (x : MulAut.OutAut (Orientable g 0)) (ε : ℤˣ) :
    surfaceGroupSymplecticSign g hg x = ε ↔
      (surfaceGroupAbMatrixHom g x).val * JFin g ℤ * (surfaceGroupAbMatrixHom g x).valᵀ =
        (ε : ℤ) • JFin g ℤ := by
  refine ⟨fun h ↦ h ▸ surfaceGroupAbMatrixHom_mul_JFin_mul_transpose hg x, fun h ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := MulAut.outAutMk_surjective (Orientable g 0) x
  exact (exists_unit_mul_JFin_mul_transpose hg φ).unique
    (exists_unit_mul_JFin_mul_transpose hg φ).choose_spec.1 h

/-- Transposed form of the symplectic identity:
$M^{\mathsf{T}} J_g M = \varepsilon(x) J_g$. -/
theorem transpose_mul_JFin_mul_surfaceGroupAbMatrixHom {g : ℕ} (hg : 1 ≤ g)
    (x : MulAut.OutAut (Orientable g 0)) :
    (surfaceGroupAbMatrixHom g x).valᵀ * JFin g ℤ * (surfaceGroupAbMatrixHom g x).val =
      ((surfaceGroupSymplecticSign g hg x : ℤˣ) : ℤ) • JFin g ℤ := by
  let M := (surfaceGroupAbMatrixHom g x).val; let N := (surfaceGroupAbMatrixHom g x⁻¹).val
  let ε : ℤ := (surfaceGroupSymplecticSign g hg x : ℤˣ)
  have hM : M * JFin g ℤ * Mᵀ = ε • JFin g ℤ :=
    surfaceGroupAbMatrixHom_mul_JFin_mul_transpose hg x
  have hNM : N * M = 1 := by
    have h1 := congrArg Units.val (map_mul (surfaceGroupAbMatrixHom g) x⁻¹ x)
    rw [inv_mul_cancel, map_one] at h1; exact h1.symm
  have hJ2 : JFin g ℤ * JFin g ℤ = -1 := JFin_mul_self g ℤ
  have h3 : JFin g ℤ * Mᵀ * JFin g ℤ = -ε • N := by
    calc JFin g ℤ * Mᵀ * JFin g ℤ
        = N * ((M * JFin g ℤ * Mᵀ) * (JFin g ℤ * N)) * M := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc N M, hNM, Matrix.one_mul, Matrix.mul_one]
      _ = -ε • N := by
          rw [hM, Matrix.smul_mul, ← Matrix.mul_assoc (JFin g ℤ), hJ2, Matrix.neg_mul,
            Matrix.one_mul, smul_neg, ← neg_smul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc, hNM, Matrix.mul_one]
  exact neg_injective <| by
    calc -(Mᵀ * JFin g ℤ * M)
        = JFin g ℤ * (JFin g ℤ * Mᵀ * JFin g ℤ) * M := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (JFin g ℤ) (JFin g ℤ), hJ2,
            Matrix.neg_mul, Matrix.one_mul]
      _ = -(ε • JFin g ℤ) := by
          rw [h3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hNM, Matrix.mul_one, neg_smul]

/-- The orientation-preserving outer automorphism subgroup
$\mathrm{Out}^+(S^+(g, 0)) = \ker(\varepsilon) \le \mathrm{Out}(S^+(g, 0))$. -/
noncomputable def surfaceGroupOrientedOutSubgroup (g : ℕ) (hg : 1 ≤ g) :
    Subgroup (MulAut.OutAut (Orientable g 0)) :=
  (surfaceGroupSymplecticSign g hg).ker

/-- Definitional unfolding of `surfaceGroupOrientedOutSubgroup`. -/
theorem surfaceGroupOrientedOutSubgroup_def (g : ℕ) (hg : 1 ≤ g) :
    surfaceGroupOrientedOutSubgroup g hg = (surfaceGroupSymplecticSign g hg).ker := by rfl

/-- Membership criterion for `surfaceGroupOrientedOutSubgroup`. -/
@[simp, grind =]
theorem mem_surfaceGroupOrientedOutSubgroup_iff {g : ℕ} (hg : 1 ≤ g)
    {x : MulAut.OutAut (Orientable g 0)} :
    x ∈ surfaceGroupOrientedOutSubgroup g hg ↔ surfaceGroupSymplecticSign g hg x = 1 := by rfl

/-- Canonical algebraic symplectic representation
$\mathrm{Out}^+(S^+(g, 0)) \to^* \mathrm{Sp}_{2g}(\mathbb{Z})$. -/
noncomputable def surfaceGroupSymplecticRep (g : ℕ) (hg : 1 ≤ g) :
    surfaceGroupOrientedOutSubgroup g hg →* TauCeti.GLSymplecticFin g ℤ where
  toFun x :=
    ⟨surfaceGroupAbMatrixHom g x.1, GLSymplecticFin.mem_iff.mpr <| by
      have h1 : surfaceGroupSymplecticSign g hg x.1 = 1 := x.2
      simpa [h1] using surfaceGroupAbMatrixHom_mul_JFin_mul_transpose hg x.1⟩
  map_one' := Subtype.ext (map_one (surfaceGroupAbMatrixHom g))
  map_mul' x y := Subtype.ext (map_mul (surfaceGroupAbMatrixHom g) x.1 y.1)

/-- Underlying `GL (Fin (g + g)) ℤ` element of `surfaceGroupSymplecticRep g hg x`. -/
@[simp, grind =]
theorem coe_surfaceGroupSymplecticRep (g : ℕ) (hg : 1 ≤ g)
    (x : surfaceGroupOrientedOutSubgroup g hg) :
    (surfaceGroupSymplecticRep g hg x : GL (Fin (g + g)) ℤ) =
      surfaceGroupAbMatrixHom g x.1 := by rfl

end AbelianizationAndNilpotent

/-! ### 2. Explicit Surface-Group Automorphisms and Surjectivity onto `Sp(2g, ℤ)` -/

section Surjectivity

private def mulAutOfHomInv {G : Type*} [Group G] (f h : G →* G)
    (hfh : f.comp h = .id G) (hhf : h.comp f = .id G) : MulAut G where
  toFun := f; invFun := h
  left_inv x := DFunLike.congr_fun hhf x
  right_inv x := DFunLike.congr_fun hfh x
  map_mul' := map_mul f

private lemma orientableWord_eq_of_handle_pair {g : ℕ} (α β α' β' : Fin g → Orientable g 0)
    (k : Fin g) (hk : k.val + 1 < g)
    (hother : ∀ i : Fin g, i ≠ k → i ≠ ⟨k.val + 1, hk⟩ → α' i = α i ∧ β' i = β i)
    (hpair :
      ((α' k)⁻¹ * (β' k)⁻¹ * α' k * β' k) *
        ((α' ⟨k.val + 1, hk⟩)⁻¹ * (β' ⟨k.val + 1, hk⟩)⁻¹ *
          α' ⟨k.val + 1, hk⟩ * β' ⟨k.val + 1, hk⟩) =
      ((α k)⁻¹ * (β k)⁻¹ * α k * β k) *
        ((α ⟨k.val + 1, hk⟩)⁻¹ * (β ⟨k.val + 1, hk⟩)⁻¹ *
          α ⟨k.val + 1, hk⟩ * β ⟨k.val + 1, hk⟩)) :
    orientableWord α' β' Fin.elim0 = orientableWord α β Fin.elim0 := by
  rw [orientableWord_def, orientableWord_def]; congr 1
  let f (i : Fin g) := (α i)⁻¹ * (β i)⁻¹ * α i * β i
  let f' (i : Fin g) := (α' i)⁻¹ * (β' i)⁻¹ * α' i * β' i
  have hrec : ∀ n : ℕ, (hn : n ≤ g) → (n ≤ k.val ∨ k.val + 2 ≤ n) →
      (List.ofFn fun i : Fin n ↦ f' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).prod =
        (List.ofFn fun i : Fin n ↦ f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩).prod := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hcase; cases n with
      | zero => simp
      | succ m =>
        by_cases hm : m = k.val + 1
        · subst hm
          have hprev := ih k.val (by omega) (by omega) (Or.inl le_rfl)
          rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat,
            List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
          simp only [Fin.val_castSucc, Fin.val_last]
          conv_lhs => rw [mul_assoc]
          conv_rhs => rw [mul_assoc]
          rw [hprev]; congr 1
        · have hprev := ih m (by omega) (by omega) (by omega)
          rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
          simp only [Fin.val_castSucc, Fin.val_last]
          rcases hother ⟨m, by omega⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) with ⟨ha, hb⟩
          rw [hprev]; dsimp only [f, f']; rw [ha, hb]
  simpa [f, f'] using hrec g le_rfl (Or.inr (by omega))

private def tauEAut (g : ℕ) (i : Fin g) : MulAut (Orientable g 0) :=
  let mk (c : ℤ) : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift (a g 0)
      (fun j ↦ if j = i then (a g 0 i) ^ c * b g 0 i else b g 0 j) Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g, orientableWord_def, orientableWord_def]
        congr 2; refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
        by_cases hji : j = i <;> [ (subst hji; simp only [↓reduceIte]; group); simp [hji] ])
  mulAutOfHomInv (mk (-1)) (mk 1)
    (Orientable.hom_ext (fun _ ↦ by simp [mk]) (fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mk, lift_b, ↓reduceIte,
          map_mul, map_zpow, lift_a]; group
      · simp [mk, hji]) (fun j ↦ j.elim0))
    (Orientable.hom_ext (fun _ ↦ by simp [mk]) (fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mk, lift_b, ↓reduceIte,
          map_mul, map_zpow, lift_a]; group
      · simp [mk, hji]) (fun j ↦ j.elim0))

private def tauFAut (g : ℕ) (i : Fin g) : MulAut (Orientable g 0) :=
  let mk (c : ℤ) : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift (fun j ↦ if j = i then (b g 0 i) ^ c * a g 0 i else a g 0 j)
      (b g 0) Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g, orientableWord_def, orientableWord_def]
        congr 2; refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
        by_cases hji : j = i <;> [ (subst hji; simp only [↓reduceIte]; group); simp [hji] ])
  mulAutOfHomInv (mk 1) (mk (-1))
    (Orientable.hom_ext (fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mk, lift_a, ↓reduceIte,
          map_mul, map_zpow, lift_b]; group
      · simp [mk, hji]) (fun _ ↦ by simp [mk]) (fun j ↦ j.elim0))
    (Orientable.hom_ext (fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, mk, lift_a, ↓reduceIte,
          map_mul, map_zpow, lift_b]; group
      · simp [mk, hji]) (fun _ ↦ by simp [mk]) (fun j ↦ j.elim0))

private def handleSwapAut (g : ℕ) (k : Fin g) (hk : k.val + 1 < g) :
    MulAut (Orientable g 0) :=
  let k1 : Fin g := ⟨k.val + 1, hk⟩
  have hkne : k ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k1] at this
  let ck := (a g 0 k)⁻¹ * (b g 0 k)⁻¹ * a g 0 k * b g 0 k
  let ck1 := (a g 0 k1)⁻¹ * (b g 0 k1)⁻¹ * a g 0 k1 * b g 0 k1
  let fwd : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift
      (fun j ↦ if j = k then ck * a g 0 k1 * ck⁻¹ else if j = k1 then a g 0 k else a g 0 j)
      (fun j ↦ if j = k then ck * b g 0 k1 * ck⁻¹ else if j = k1 then b g 0 k else b g 0 j)
      Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g]
        refine orientableWord_eq_of_handle_pair _ _ _ _ k hk
          (fun i h1 h2 ↦ by simp [h1, h2, k1]) ?_
        rw [show (⟨k.val + 1, hk⟩ : Fin g) = k1 from rfl]
        simp only [↓reduceIte, hkne.symm]; dsimp only [ck, ck1]; group)
  let inv : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift
      (fun j ↦ if j = k then a g 0 k1 else if j = k1 then ck1⁻¹ * a g 0 k * ck1 else a g 0 j)
      (fun j ↦ if j = k then b g 0 k1 else if j = k1 then ck1⁻¹ * b g 0 k * ck1 else b g 0 j)
      Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g]
        refine orientableWord_eq_of_handle_pair _ _ _ _ k hk
          (fun i h1 h2 ↦ by simp [h1, h2, k1]) ?_
        rw [show (⟨k.val + 1, hk⟩ : Fin g) = k1 from rfl]
        simp only [↓reduceIte, hkne.symm]; dsimp only [ck, ck1]; group)
  have hfwd_ck1 : fwd ck1 = ck := by
    simp only [fwd, ck1, ck, map_mul, map_inv, lift_a, lift_b, hkne.symm, ↓reduceIte]
  have hinv_ck : inv ck = ck1 := by
    simp only [inv, ck, ck1, map_mul, map_inv, lift_a, lift_b, ↓reduceIte]
  mulAutOfHomInv fwd inv
    (Orientable.hom_ext
      (fun j ↦ by
        by_cases h1 : j = k
        · subst h1; simp [fwd, inv, hkne.symm]
        · by_cases h2 : j = k1
          · subst h2; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, inv, lift_a, h1,
              ↓reduceIte, map_mul, map_inv, hfwd_ck1]; simp [fwd]; group
          · simp [fwd, inv, h1, h2])
      (fun j ↦ by
        by_cases h1 : j = k
        · subst h1; simp [fwd, inv, hkne.symm]
        · by_cases h2 : j = k1
          · subst h2; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, inv, lift_b, h1,
              ↓reduceIte, map_mul, map_inv, hfwd_ck1]; simp [fwd]; group
          · simp [fwd, inv, h1, h2]) (fun j ↦ j.elim0))
    (Orientable.hom_ext
      (fun j ↦ by
        by_cases h1 : j = k
        · subst h1; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, lift_a, ↓reduceIte,
            map_mul, map_inv, hinv_ck]; simp [inv, hkne.symm]; group
        · by_cases h2 : j = k1
          · subst h2; simp [fwd, inv, h1]
          · simp [fwd, inv, h1, h2])
      (fun j ↦ by
        by_cases h1 : j = k
        · subst h1; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, lift_b, ↓reduceIte,
            map_mul, map_inv, hinv_ck]; simp [inv, hkne.symm]; group
        · by_cases h2 : j = k1
          · subst h2; simp [fwd, inv, h1]
          · simp [fwd, inv, h1, h2]) (fun j ↦ j.elim0))

private def twoHandleMixAut (g : ℕ) (hg2 : 2 ≤ g) : MulAut (Orientable g 0) :=
  let i0 : Fin g := ⟨0, by omega⟩; let i1 : Fin g := ⟨1, by omega⟩
  have hi01 : i0.val + 1 < g := by simp [i0]; omega
  have hi1 : (⟨i0.val + 1, hi01⟩ : Fin g) = i1 := rfl
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let x := a g 0 i0; let y := b g 0 i0; let u := a g 0 i1; let v := b g 0 i1
  let A := y⁻¹ * x * y; let B := u⁻¹ * v⁻¹ * u
  let fwd : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift (fun j ↦ if j = i1 then u * A * B else a g 0 j)
      (fun j ↦ if j = i0 then y * B else b g 0 j) Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g]
        refine orientableWord_eq_of_handle_pair _ _ _ _ i0 hi01
          (fun j h1 h2 ↦ by rw [hi1] at h2; simp [h1, h2]) ?_
        rw [hi1]; simp only [↓reduceIte, h01, h01.symm]; dsimp only [x, y, u, v, A, B]; group)
  let inv : Orientable g 0 →* Orientable g 0 :=
    Orientable.lift (fun j ↦ if j = i1 then u * B⁻¹ * A⁻¹ else a g 0 j)
      (fun j ↦ if j = i0 then y * A * B⁻¹ * A⁻¹ else b g 0 j) Fin.elim0 (by
        rw [← orientableWord_a_b_elim0 g]
        refine orientableWord_eq_of_handle_pair _ _ _ _ i0 hi01
          (fun j h1 h2 ↦ by rw [hi1] at h2; simp [h1, h2]) ?_
        rw [hi1]; simp only [↓reduceIte, h01, h01.symm]; dsimp only [x, y, u, v, A, B]; group)
  mulAutOfHomInv fwd inv
    (Orientable.hom_ext
      (fun j ↦ by
        by_cases h2 : j = i1
        · subst h2; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv, lift_a,
            ↓reduceIte, map_mul, map_inv, lift_b, h01, h01.symm, x, y, u, v, A, B]; group
        · simp [fwd, inv, h2])
      (fun j ↦ by
        by_cases h1 : j = i0
        · subst h1; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv, lift_b,
            ↓reduceIte, map_mul, map_inv, lift_a, h01, h01.symm, x, y, u, v, A, B]; group
        · simp [fwd, inv, h1]) (fun j ↦ j.elim0))
    (Orientable.hom_ext
      (fun j ↦ by
        by_cases h2 : j = i1
        · subst h2; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv, lift_a,
            ↓reduceIte, map_mul, map_inv, lift_b, h01, h01.symm, x, y, u, v, A, B]; group
        · simp [fwd, inv, h2])
      (fun j ↦ by
        by_cases h1 : j = i0
        · subst h1; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fwd, inv, lift_b,
            ↓reduceIte, map_mul, map_inv, lift_a, h01.symm, x, y, u, v, A, B]; group
        · simp [fwd, inv, h1]) (fun j ↦ j.elim0))

private lemma mem_range_symplecticRep_of_eq {g : ℕ} (hg : 1 ≤ g)
    (φ : MulAut (Orientable g 0)) (S : GLSymplecticFin g ℤ)
    (h : ∀ k : Fin (g + g), abEnd g φ (Pi.single k 1) = S.1.val *ᵥ Pi.single k 1) :
    S ∈ (surfaceGroupSymplecticRep g hg).range := by
  let x := MulAut.outAutMk (Orientable g 0) φ
  have hmat : surfaceGroupAbMatrixHom g x = (S : GL (Fin (g + g)) ℤ) := by
    apply Units.ext; ext i j
    have hv := congrFun (h j) i
    rw [← surfaceGroupAbMatrixHom_outAutMk_mulVec] at hv
    simpa [x, Matrix.mulVec_single] using hv
  have hsign : surfaceGroupSymplecticSign g hg x = 1 := by
    rw [surfaceGroupSymplecticSign_eq_iff, hmat, Units.val_one, one_smul]
    exact GLSymplecticFin.mem_iff.mp S.2
  exact ⟨⟨x, hsign⟩, Subtype.ext hmat⟩

private lemma dotProduct_JFin_single_inl {g : ℕ} (i : Fin g) (x : Fin (g + g) → ℤ) :
    Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ x) =
      -x (finSumFinEquiv (Sum.inr i)) := by
  rw [Matrix.dotProduct_mulVec]
  have hrow : Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℤ) ᵥ* JFin g ℤ =
      -Pi.single (finSumFinEquiv (Sum.inr i)) 1 := by
    ext b; obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
    simp only [Matrix.single_one_vecMul, Matrix.row_apply, JFin_eq_submatrix, submatrix_apply,
      Equiv.symm_apply_apply, Pi.neg_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
    cases sb <;> simp [Matrix.J, Matrix.one_apply, eq_comm]
  rw [hrow, neg_dotProduct, single_dotProduct, one_mul]

private lemma dotProduct_JFin_single_inr {g : ℕ} (i : Fin g) (x : Fin (g + g) → ℤ) :
    Pi.single (finSumFinEquiv (Sum.inr i)) (1 : ℤ) ⬝ᵥ (JFin g ℤ *ᵥ x) =
      x (finSumFinEquiv (Sum.inl i)) := by
  rw [Matrix.dotProduct_mulVec]
  have hrow : Pi.single (finSumFinEquiv (Sum.inr i)) (1 : ℤ) ᵥ* JFin g ℤ =
      Pi.single (finSumFinEquiv (Sum.inl i)) 1 := by
    ext b; obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
    simp only [Matrix.single_one_vecMul, Matrix.row_apply, JFin_eq_submatrix, submatrix_apply,
      Equiv.symm_apply_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
    cases sb <;> simp [Matrix.J, Matrix.one_apply, eq_comm]
  rw [hrow, single_dotProduct, one_mul]

private lemma tauE_mem_range {g : ℕ} (hg : 1 ≤ g) (i : Fin g) :
    GLSymplecticFin.symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℤ)) 1 ∈
      (surfaceGroupSymplecticRep g hg).range := by
  refine mem_range_symplecticRep_of_eq hg (tauEAut g i) _ fun k ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rw [GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inl, one_mul]
  rcases s with j | j
  · rw [abEnd_single_inl, show tauEAut g i (a g 0 j) = a g 0 j by simp [tauEAut, mulAutOfHomInv]]
    simp only [abHom_a, toAdd_ofAdd, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq,
      ↓reduceIte, neg_zero, zero_smul, add_zero]
  · rw [abEnd_single_inr, show tauEAut g i (b g 0 j) =
        if j = i then (a g 0 i)⁻¹ * b g 0 i else b g 0 j by simp [tauEAut, mulAutOfHomInv]]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, map_mul, map_inv, abHom_a, abHom_b, toAdd_mul, toAdd_inv,
        toAdd_ofAdd, Pi.single_eq_same, neg_smul, one_smul]; abel
    · simp [hji, Ne.symm hji]

private lemma tauF_mem_range {g : ℕ} (hg : 1 ≤ g) (i : Fin g) :
    GLSymplecticFin.symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inr i)) (1 : ℤ)) 1 ∈
      (surfaceGroupSymplecticRep g hg).range := by
  refine mem_range_symplecticRep_of_eq hg (tauFAut g i) _ fun k ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
  rw [GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inr, one_mul]
  rcases s with j | j
  · rw [abEnd_single_inl, show tauFAut g i (a g 0 j) =
        if j = i then b g 0 i * a g 0 i else a g 0 j by simp [tauFAut, mulAutOfHomInv]]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, map_mul, abHom_a, abHom_b, toAdd_mul, toAdd_ofAdd,
        Pi.single_eq_same, one_smul]; abel
    · simp [hji, Ne.symm hji]
  · rw [abEnd_single_inr, show tauFAut g i (b g 0 j) = b g 0 j by simp [tauFAut, mulAutOfHomInv]]
    simp only [abHom_b, toAdd_ofAdd, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq,
      ↓reduceIte, zero_smul, add_zero]

private def handlePermSp {g : ℕ} (σ : Equiv.Perm (Fin g)) : GLSymplecticFin g ℤ :=
  let π : Equiv.Perm (Fin (g + g)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σ σ)).trans finSumFinEquiv
  let P : GL (Fin (g + g)) ℤ :=
    { val := Matrix.of fun i j ↦ if i = π j then (1 : ℤ) else 0
      inv := Matrix.of fun i j ↦ if i = π.symm j then (1 : ℤ) else 0
      val_inv := by
        ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (π.symm i)]
        · simp
        · intro k _ hk
          simp [show i ≠ π k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
        · intro h; exact absurd (Finset.mem_univ _) h
      inv_val := by
        ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (π i)]
        · simp
        · intro k _ hk
          simp [show i ≠ π.symm k from fun h ↦ hk (by rw [h, Equiv.apply_symm_apply])]
        · intro h; exact absurd (Finset.mem_univ _) h }
  ⟨P, GLSymplecticFin.mem_iff.mpr <| by
    ext i j; simp only [P, Matrix.mul_apply, Matrix.of_apply, transpose_apply]
    rw [Finset.sum_eq_single (π.symm j)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (π.symm i)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
        have hπs (s : Fin g ⊕ Fin g) :
            π.symm (finSumFinEquiv s) = finSumFinEquiv (Equiv.sumCongr σ.symm σ.symm s) := by
          simp [π]
        rw [hπs, hπs, JFin_eq_submatrix, submatrix_apply, submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        rcases si with a | a <;> rcases sj with b | b <;>
          simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
      · intro k _ hk; simp [show i ≠ π k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [show j ≠ π k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma handlePermSp_mulVec_inl {g : ℕ} (σ : Equiv.Perm (Fin g)) (i : Fin g) :
    (handlePermSp σ).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℤ) =
      Pi.single (finSumFinEquiv (Sum.inl (σ i))) 1 := by
  ext a
  simp only [handlePermSp, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]

private lemma handlePermSp_mulVec_inr {g : ℕ} (σ : Equiv.Perm (Fin g)) (i : Fin g) :
    (handlePermSp σ).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inr i)) (1 : ℤ) =
      Pi.single (finSumFinEquiv (Sum.inr (σ i))) 1 := by
  ext a
  simp only [handlePermSp, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]

private lemma handlePermSp_mul {g : ℕ} (σ τ : Equiv.Perm (Fin g)) :
    handlePermSp (σ * τ) = handlePermSp σ * handlePermSp τ := by
  apply Subtype.ext; apply Units.ext; ext a b
  obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
  rcases sb with i | i
  · have hv : (handlePermSp (σ * τ)).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inl i)) 1 =
        (handlePermSp σ * handlePermSp τ).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inl i)) 1 := by
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, handlePermSp_mulVec_inl,
        handlePermSp_mulVec_inl, handlePermSp_mulVec_inl, Equiv.Perm.mul_apply]
    simpa [Matrix.mulVec_single] using congrFun hv a
  · have hv : (handlePermSp (σ * τ)).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inr i)) 1 =
        (handlePermSp σ * handlePermSp τ).1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inr i)) 1 := by
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, handlePermSp_mulVec_inr,
        handlePermSp_mulVec_inr, handlePermSp_mulVec_inr, Equiv.Perm.mul_apply]
    simpa [Matrix.mulVec_single] using congrFun hv a

private lemma handleSwap_mem_range {g : ℕ} (hg : 1 ≤ g) (k : Fin g) (hk : k.val + 1 < g) :
    handlePermSp (Equiv.swap k ⟨k.val + 1, hk⟩) ∈ (surfaceGroupSymplecticRep g hg).range := by
  set k1 : Fin g := ⟨k.val + 1, hk⟩
  refine mem_range_symplecticRep_of_eq hg (handleSwapAut g k hk) _ fun m ↦ ?_
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective m
  rcases s with j | j
  · rw [abEnd_single_inl, handlePermSp_mulVec_inl,
      show handleSwapAut g k hk (a g 0 j) =
        if j = k then ((a g 0 k)⁻¹ * (b g 0 k)⁻¹ * a g 0 k * b g 0 k) * a g 0 k1 *
            ((a g 0 k)⁻¹ * (b g 0 k)⁻¹ * a g 0 k * b g 0 k)⁻¹
        else if j = k1 then a g 0 k else a g 0 j by simp [handleSwapAut, mulAutOfHomInv, k1]]
    by_cases h1 : j = k
    · subst h1; simp only [↓reduceIte, Equiv.swap_apply_left, map_mul, map_inv, abHom_a, abHom_b,
        toAdd_mul, toAdd_inv, toAdd_ofAdd]; abel
    · by_cases h2 : j = k1
      · subst h2; simp [h1, Equiv.swap_apply_right]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [abEnd_single_inr, handlePermSp_mulVec_inr,
      show handleSwapAut g k hk (b g 0 j) =
        if j = k then ((a g 0 k)⁻¹ * (b g 0 k)⁻¹ * a g 0 k * b g 0 k) * b g 0 k1 *
            ((a g 0 k)⁻¹ * (b g 0 k)⁻¹ * a g 0 k * b g 0 k)⁻¹
        else if j = k1 then b g 0 k else b g 0 j by simp [handleSwapAut, mulAutOfHomInv, k1]]
    by_cases h1 : j = k
    · subst h1; simp only [↓reduceIte, Equiv.swap_apply_left, map_mul, map_inv, abHom_a, abHom_b,
        toAdd_mul, toAdd_inv, toAdd_ofAdd]; abel
    · by_cases h2 : j = k1
      · subst h2; simp [h1, Equiv.swap_apply_right]
      · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma handlePermSp_swap_mem_range {g : ℕ} (hg : 1 ≤ g) (a b : Fin g) :
    handlePermSp (Equiv.swap a b) ∈ (surfaceGroupSymplecticRep g hg).range := by
  have hlt : ∀ d : ℕ, ∀ x y : Fin g, x.val + d = y.val →
      handlePermSp (Equiv.swap x y) ∈ (surfaceGroupSymplecticRep g hg).range := by
    intro d; induction d with
    | zero =>
      intro x y hxy; have : x = y := Fin.ext (by omega)
      subst this; rw [Equiv.swap_self]
      have h1 : handlePermSp (1 : Equiv.Perm (Fin g)) = 1 := by
        apply Subtype.ext; apply Units.ext; ext i j; simp [handlePermSp, Matrix.one_apply]
      change handlePermSp (1 : Equiv.Perm (Fin g)) ∈ _; rw [h1]; exact one_mem _
    | succ m ih =>
      intro x y hxy
      by_cases hm : m = 0
      · subst hm; have hx1 : x.val + 1 < g := by omega
        rw [show y = ⟨x.val + 1, hx1⟩ from Fin.ext (by dsimp; omega)]
        exact handleSwap_mem_range hg x hx1
      · have hx1 : x.val + 1 < g := by omega
        let z : Fin g := ⟨x.val + 1, hx1⟩
        have hxz : x ≠ z := fun h ↦ by have := congrArg Fin.val h; simp [z] at this
        have hzy : z ≠ y := fun h ↦ by have := congrArg Fin.val h; simp [z] at this; omega
        have hxyne : x ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
        have hswap : Equiv.swap x y = Equiv.swap x z * Equiv.swap z y * Equiv.swap x z := by
          ext t
          by_cases ht1 : t = x
          · subst ht1
            simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxyne.symm hzy.symm]
          · by_cases ht2 : t = y
            · subst ht2
              simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxyne.symm hzy.symm]
            · by_cases ht3 : t = z
              · subst ht3
                simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hxz hxyne, Equiv.swap_apply_of_ne_of_ne hxz.symm hzy]
              · simp [Equiv.swap_apply_of_ne_of_ne ht1 ht2, Equiv.swap_apply_of_ne_of_ne ht1 ht3,
                  Equiv.swap_apply_of_ne_of_ne ht3 ht2]
        rw [hswap, handlePermSp_mul, handlePermSp_mul]
        exact mul_mem (mul_mem (handleSwap_mem_range hg x hx1)
          (ih z y (by simp [z]; omega))) (handleSwap_mem_range hg x hx1)
  rcases le_total a.val b.val with h | h
  · exact hlt (b.val - a.val) a b (by omega)
  · rw [Equiv.swap_comm]; exact hlt (a.val - b.val) b a (by omega)

private lemma tau_e0_add_f1_mem_range {g : ℕ} (hg2 : 2 ≤ g) :
    GLSymplecticFin.symplecticTransvection
      (Pi.single (finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin g))) (1 : ℤ) +
        Pi.single (finSumFinEquiv (Sum.inr (⟨1, by omega⟩ : Fin g))) 1) 1 ∈
      (surfaceGroupSymplecticRep g (by omega)).range := by
  have hg : 1 ≤ g := by omega
  let i0 : Fin g := ⟨0, by omega⟩; let i1 : Fin g := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let e0 : Fin (g + g) → ℤ := Pi.single (finSumFinEquiv (Sum.inl i0)) 1
  let f1 : Fin (g + g) → ℤ := Pi.single (finSumFinEquiv (Sum.inr i1)) 1
  let S : GLSymplecticFin g ℤ :=
    GLSymplecticFin.symplecticTransvection e0 1 *
      GLSymplecticFin.symplecticTransvection (e0 - f1) (-1)
  have hS_mem : S ∈ (surfaceGroupSymplecticRep g hg).range := by
    refine mem_range_symplecticRep_of_eq hg (twoHandleMixAut g hg2) S fun k ↦ ?_
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    have hact (v : Fin (g + g) → ℤ) : S.1.val *ᵥ v =
        (GLSymplecticFin.symplecticTransvection e0 1).1.val *ᵥ
          ((GLSymplecticFin.symplecticTransvection (e0 - f1) (-1)).1.val *ᵥ v) := by
      simp [S, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
    rw [hact, GLSymplecticFin.coe_symplecticTransvection_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec]
    have hdot (v : Fin (g + g) → ℤ) :
        (e0 - f1) ⬝ᵥ (JFin g ℤ *ᵥ v) =
          -v (finSumFinEquiv (Sum.inr i0)) - v (finSumFinEquiv (Sum.inl i1)) := by
      rw [sub_dotProduct, dotProduct_JFin_single_inl, dotProduct_JFin_single_inr]
    rcases s with j | j
    · rw [abEnd_single_inl, show twoHandleMixAut g hg2 (a g 0 j) =
          if j = i1 then a g 0 i1 * ((b g 0 i0)⁻¹ * a g 0 i0 * b g 0 i0) *
            ((a g 0 i1)⁻¹ * (b g 0 i1)⁻¹ * a g 0 i1) else a g 0 j by
          simp [twoHandleMixAut, mulAutOfHomInv, i0, i1], hdot, dotProduct_JFin_single_inl]
      by_cases hj1 : j = i1
      · subst hj1
        simp only [↓reduceIte, map_mul, map_inv, abHom_a, abHom_b, toAdd_mul, toAdd_inv,
          toAdd_ofAdd, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, zero_sub,
          neg_mul, one_mul, neg_neg, one_smul, Pi.add_apply, Pi.sub_apply, e0, f1, Sum.inr.injEq,
          h01, neg_zero, zero_smul, add_zero]; abel
      · simp only [hj1, ↓reduceIte, abHom_a, toAdd_ofAdd, Pi.single_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inl.injEq, Ne.symm hj1, neg_zero,
          sub_self, mul_zero, zero_smul, add_zero]
    · rw [abEnd_single_inr, show twoHandleMixAut g hg2 (b g 0 j) =
          if j = i0 then b g 0 i0 * ((a g 0 i1)⁻¹ * (b g 0 i1)⁻¹ * a g 0 i1) else b g 0 j by
          simp [twoHandleMixAut, mulAutOfHomInv, i0, i1], hdot, dotProduct_JFin_single_inl]
      by_cases hj0 : j = i0
      · subst hj0
        simp only [↓reduceIte, map_mul, map_inv, abHom_a, abHom_b, toAdd_mul, toAdd_inv,
          toAdd_ofAdd, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, sub_zero,
          neg_mul, one_mul, neg_neg, one_smul, Pi.add_apply, Pi.sub_apply, e0, f1, Sum.inr.injEq,
          h01, neg_smul]; abel
      · simp only [hj0, ↓reduceIte, abHom_b, toAdd_ofAdd, Pi.single_apply,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inr.injEq, Ne.symm hj0, neg_zero,
          sub_self, mul_zero, zero_smul, add_zero]
  have hsub_mem : GLSymplecticFin.symplecticTransvection (e0 - f1) 1 ∈
      (surfaceGroupSymplecticRep g hg).range := by
    rw [show GLSymplecticFin.symplecticTransvection (e0 - f1) 1 =
        S⁻¹ * GLSymplecticFin.symplecticTransvection e0 1 by
      rw [show S = _ from rfl, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
        GLSymplecticFin.symplecticTransvection_inv, neg_neg]]
    exact mul_mem (inv_mem hS_mem) (tauE_mem_range hg i0)
  let W : GLSymplecticFin g ℤ :=
    GLSymplecticFin.symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i1)) (1 : ℤ)) 1 *
      GLSymplecticFin.symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inr i1)) (1 : ℤ)) 1 *
      GLSymplecticFin.symplecticTransvection (Pi.single (finSumFinEquiv (Sum.inl i1)) (1 : ℤ)) 1
  have hW_mem : W ∈ (surfaceGroupSymplecticRep g hg).range :=
    mul_mem (mul_mem (tauE_mem_range hg i1) (tauF_mem_range hg i1)) (tauE_mem_range hg i1)
  have hW_e0 : W.1.val *ᵥ e0 = e0 := by
    simp only [W, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inl,
      dotProduct_JFin_single_inr, e0, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq, Sum.inl.injEq, h01.symm, ↓reduceIte, neg_zero, mul_zero, zero_smul, add_zero]
  have hW_f1 : W.1.val *ᵥ f1 = -Pi.single (finSumFinEquiv (Sum.inl i1)) 1 := by
    simp only [W, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inl,
      dotProduct_JFin_single_inr, f1, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq, ↓reduceIte, one_mul, neg_smul, one_smul, Pi.add_apply, Pi.neg_apply,
      zero_add, neg_zero, add_zero]; abel
  have hW_e1 : W.1.val *ᵥ Pi.single (finSumFinEquiv (Sum.inl i1)) 1 = f1 := by
    simp only [W, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inl,
      dotProduct_JFin_single_inr, f1, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq, ↓reduceIte, one_mul, neg_smul, one_smul, Pi.add_apply, zero_add, neg_zero,
      mul_zero, zero_smul, add_zero]; abel
  have hconj := GLSymplecticFin.mul_symplecticTransvection_mul_inv (W * W) (e0 - f1) 1
  rw [show (W * W).1.val *ᵥ (e0 - f1) = e0 + f1 by
    rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
      hW_e0, hW_f1, Matrix.mulVec_sub, hW_e0, Matrix.mulVec_neg, hW_e1, sub_neg_eq_add]] at hconj
  rw [← hconj]
  exact mul_mem (mul_mem (mul_mem hW_mem hW_mem) hsub_mem) (inv_mem (mul_mem hW_mem hW_mem))

/-- **Under standard Lean axioms, surjectivity of the algebraic symplectic representation**
$\mathrm{Out}^+(S^+(g, 0)) \twoheadrightarrow \mathrm{Sp}_{2g}(\mathbb{Z})$ for every genus
$g \ge 1$. -/
theorem surjective_surfaceGroupSymplecticRep (g : ℕ) (hg : 1 ≤ g) :
    Function.Surjective (surfaceGroupSymplecticRep g hg) := by
  rw [GLSymplecticFin.surjective_iff_elementaryTransvectionSet_subset_range, ← MonoidHom.coe_range]
  intro A hA
  rw [GLSymplecticFin.mem_elementaryTransvectionSet_iff] at hA
  rcases hA with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact tauE_mem_range hg i
  · exact tauF_mem_range hg i
  · have hg2 : 2 ≤ g := by
      by_contra hlt; have : g = 1 := by omega
      subst this; exact hij (Subsingleton.elim i j)
    let i0 : Fin g := ⟨0, by omega⟩; let i1 : Fin g := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    let σ₁ : Equiv.Perm (Fin g) := Equiv.swap i0 i
    let σ₂ : Equiv.Perm (Fin g) := Equiv.swap (σ₁ i1) j
    let σ : Equiv.Perm (Fin g) := σ₂ * σ₁
    have hσ0 : σ i0 = i := by
      simp only [σ, Equiv.Perm.mul_apply, σ₁, Equiv.swap_apply_left, σ₂]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h01 (σ₁.injective (by rw [← h]; simp [σ₁]))) hij
    have hσ1 : σ i1 = j := by simp only [σ, Equiv.Perm.mul_apply, σ₂, Equiv.swap_apply_left]
    have hP_mem : handlePermSp σ ∈ (surfaceGroupSymplecticRep g hg).range := by
      rw [show σ = σ₂ * σ₁ from rfl, handlePermSp_mul]
      exact mul_mem (handlePermSp_swap_mem_range hg _ _) (handlePermSp_swap_mem_range hg _ _)
    have hconj := GLSymplecticFin.mul_symplecticTransvection_mul_inv (handlePermSp σ)
      (Pi.single (finSumFinEquiv (Sum.inl i0)) (1 : ℤ) +
        Pi.single (finSumFinEquiv (Sum.inr i1)) 1) 1
    rw [Matrix.mulVec_add, handlePermSp_mulVec_inl, handlePermSp_mulVec_inr, hσ0, hσ1] at hconj
    rw [← hconj]
    exact mul_mem (mul_mem hP_mem (tau_e0_add_f1_mem_range hg2)) (inv_mem hP_mem)

/-- Non-vacuity witness: for every genus $g \ge 1$, the orientation-preserving outer automorphism
subgroup $\mathrm{Out}^+(S^+(g, 0))$ is nontrivial (since it surjects onto
$\mathrm{Sp}_{2g}(\mathbb{Z})$, where the elementary transvection $\tau_{e_0, 1}$ is nontrivial). -/
theorem nontrivial_surfaceGroupOrientedOutSubgroup (g : ℕ) (hg : 1 ≤ g) :
    Nontrivial (surfaceGroupOrientedOutSubgroup g hg) := by
  let i0 : Fin g := ⟨0, hg⟩
  let e0 : Fin (g + g) → ℤ := Pi.single (finSumFinEquiv (Sum.inl i0)) 1
  let f0 : Fin (g + g) → ℤ := Pi.single (finSumFinEquiv (Sum.inr i0)) 1
  obtain ⟨x, hx⟩ := surjective_surfaceGroupSymplecticRep g hg
    (GLSymplecticFin.symplecticTransvection e0 1)
  refine ⟨⟨x, 1, fun h ↦ ?_⟩⟩
  have h1 :
      (GLSymplecticFin.symplecticTransvection e0 1).1.val *ᵥ f0 = (1 : Matrix _ _ ℤ) *ᵥ f0 := by
    rw [← hx, h, map_one]; rfl
  rw [GLSymplecticFin.coe_symplecticTransvection_mulVec, dotProduct_JFin_single_inl,
    Matrix.one_mulVec] at h1
  have hval := congrFun h1 (finSumFinEquiv (Sum.inl i0))
  simp [e0, f0] at hval

end Surjectivity

end TauCeti.SurfaceGroup.Orientable
