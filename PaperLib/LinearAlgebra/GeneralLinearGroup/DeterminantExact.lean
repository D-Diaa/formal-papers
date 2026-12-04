module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent

import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Coordinate-Free Determinant, Special Linear Splittings, and Orientation Subgroups

This module develops the coordinate-free unit-valued determinant on the general linear group
$\mathrm{GL}_R(M) = \mathrm{End}_R(M)^\times$ of an $R$-module $M$ over a commutative ring $R$,
together with its special linear kernel, basis-attached semidirect product decompositions, and
positive-determinant orientation subgroups over strictly linearly ordered commutative rings:

- the group homomorphism `LinearMap.GeneralLinearGroup.det : GeneralLinearGroup R M →* Rˣ`
  induced by `LinearMap.det`, its invariance under inner conjugation and module isomorphisms, its
  compatibility with `Matrix.GeneralLinearGroup.det` along any finite basis, and direct-product
  multiplicativity `det (prodMap g h) = det g * det h` on finitely generated free modules;
- unipotent determinant rigidity `det_eq_one_of_isUnipotent` over reduced commutative rings,
  contrasted with the explicit non-reduced counterexample `zmodFourUnipotentUnit` ($x \mapsto 3x$)
  on $\mathbb{Z}/4\mathbb{Z}$;
- exactness of $1 \to \mathrm{SL}_R(M) \to \mathrm{GL}_R(M) \xrightarrow{\det} R^\times$
  (`range_toGeneralLinearGroup`, `exact_toGeneralLinearGroup_det`, `specialLinearEquivKerDet`),
  the single-coordinate diagonal section `detSection b i₀ : Rˣ →* GeneralLinearGroup R M` attached
  to a finite basis $b$ and distinguished index $i_0$, surjectivity of `det` on modules of positive
  finite rank, and the explicit semidirect product isomorphism
  `semidirectProductEquiv b i₀ : SpecialLinearGroup R M ⋊[detSectionMulAut b i₀] Rˣ ≃*
  GeneralLinearGroup R M`;
- over strictly linearly ordered commutative rings, the normal orientation-preserving subgroup
  `posSubgroup R M`, the determinant-sign homomorphism `signDet` into `SignTypeˣ` with kernel
  `posSubgroup R M`, the exclusive coset dichotomy and quotient isomorphism
  `quotientPosSubgroupEquivSign` (and `quotientPosSubgroupEquivSignOfFinrankPos`), and explicit
  nontrivial positive and negative witnesses on $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `LinearMap.GeneralLinearGroup.det`: unit-valued determinant homomorphism
  `GeneralLinearGroup R M →* Rˣ`.
- `LinearMap.GeneralLinearGroup.det_congrLinearEquiv`, `LinearMap.GeneralLinearGroup.det_conj`,
  `LinearMap.GeneralLinearGroup.det_toLin'`, `LinearMap.GeneralLinearGroup.det_prodMap`:
  isomorphism invariance, conjugation invariance, matrix compatibility, and direct-sum
  multiplicativity.
- `LinearMap.GeneralLinearGroup.det_eq_one_of_isUnipotent`,
  `LinearMap.GeneralLinearGroup.zmodFourUnipotentUnit`: unipotent determinant rigidity over reduced
  rings and sharpness over `ZMod 4`.
- `LinearMap.GeneralLinearGroup.range_toGeneralLinearGroup`,
  `LinearMap.GeneralLinearGroup.exact_toGeneralLinearGroup_det`,
  `LinearMap.GeneralLinearGroup.specialLinearEquivKerDet`: identification of
  `SpecialLinearGroup R M` with `(det (R := R) (M := M)).ker`.
- `LinearMap.GeneralLinearGroup.detSection`, `LinearMap.GeneralLinearGroup.detSectionMulAut`,
  `LinearMap.GeneralLinearGroup.semidirectProductEquiv`: coordinate-free determinant section and
  semidirect product decomposition $\mathrm{SL}_R(M) \rtimes R^\times \simeq \mathrm{GL}_R(M)$.
- `LinearMap.GeneralLinearGroup.posSubgroup`, `LinearMap.GeneralLinearGroup.signDet`,
  `LinearMap.GeneralLinearGroup.quotientPosSubgroupEquivSign`,
  `LinearMap.GeneralLinearGroup.quotientPosSubgroupEquivSignOfFinrankPos`: orientation-preserving
  subgroup and sign quotient isomorphism over strictly linearly ordered commutative rings.
-/

public section

namespace LinearMap.GeneralLinearGroup

/-! ## 1. Coordinate-Free Determinant Homomorphism and Unipotent Rigidity -/

section Det

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The coordinate-free determinant homomorphism $\det_{R, M} : \mathrm{GL}_R(M) \to R^\times$
induced on unit groups by `LinearMap.det : Module.End R M →* R`. -/
noncomputable def det : GeneralLinearGroup R M →* Rˣ :=
  Units.map LinearMap.det

/-- Definitional unfolding of `LinearMap.GeneralLinearGroup.det` as `Units.map LinearMap.det`. -/
theorem det_def : (det : GeneralLinearGroup R M →* Rˣ) = Units.map LinearMap.det := by
  rfl

/-- The underlying ring scalar of `det g` is the endomorphism determinant of `g`. -/
@[simp, grind =]
theorem val_det (g : GeneralLinearGroup R M) :
    ((det g : Rˣ) : R) = LinearMap.det (g : Module.End R M) := by
  rfl

/-- The underlying ring scalar of `(det g)⁻¹` is the endomorphism determinant of `g⁻¹`. -/
@[simp, grind =]
theorem val_det_inv (g : GeneralLinearGroup R M) :
    (((det g)⁻¹ : Rˣ) : R) = LinearMap.det ((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) := by
  rfl

/-- Compatibility of `det` with `ofLinearEquiv`. -/
@[simp, grind =]
theorem det_ofLinearEquiv (e : M ≃ₗ[R] M) : det (ofLinearEquiv e) = e.det :=
  Units.ext <| by rw [val_det, val_ofLinearEquiv, LinearEquiv.coe_det]

/-- Compatibility of `LinearEquiv.det` with `toLinearEquiv`. -/
@[simp, grind =]
theorem det_toLinearEquiv (g : GeneralLinearGroup R M) : g.toLinearEquiv.det = det g := by
  have h : ofLinearEquiv g.toLinearEquiv = g := Units.ext <| LinearMap.ext fun _ ↦ rfl
  rw [← det_ofLinearEquiv, h]

/-- Invariance of the determinant homomorphism under transport along an $R$-linear isomorphism
$e : M \xrightarrow{\sim} N$. -/
@[grind =]
theorem det_congrLinearEquiv (e : M ≃ₗ[R] N) (g : GeneralLinearGroup R M) :
    det (congrLinearEquiv e g) = det g := by
  rw [congrLinearEquiv_apply, det_ofLinearEquiv, ← LinearEquiv.trans_assoc,
    LinearEquiv.det_conj, det_toLinearEquiv]

/-- Conjugation invariance of `det` in `GeneralLinearGroup R M`. -/
@[simp, grind =]
theorem det_conj (g h : GeneralLinearGroup R M) : det (h * g * h⁻¹) = det g := by
  rw [map_mul, map_mul, map_inv, mul_comm (det h), mul_assoc, mul_inv_cancel, mul_one]

/-- Along any finite $R$-basis `b` of `M`, the module determinant agrees with the matrix general
linear determinant `Matrix.GeneralLinearGroup.det`. -/
@[simp]
theorem det_toLin' {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (A : Matrix.GeneralLinearGroup ι R) :
    det (Matrix.GeneralLinearGroup.toLin' b A) = Matrix.GeneralLinearGroup.det A := by
  rw [Matrix.GeneralLinearGroup.toLin', MulEquiv.trans_apply, det_congrLinearEquiv]
  exact Units.ext (LinearMap.det_toLin' (A : Matrix ι ι R))

/-- Direct-product multiplicativity of `det` under `prodMap` on finitely generated free modules. -/
@[simp]
theorem det_prodMap [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (g : GeneralLinearGroup R M) (h : GeneralLinearGroup R N) :
    det (prodMap g h) = det g * det h :=
  Units.ext <| by rw [Units.val_mul, val_det, val_det, val_det, coe_prodMap, LinearMap.det_prodMap]

/-- Over a reduced commutative ring $R$, every unipotent automorphism of a finitely generated free
$R$-module has determinant $1$. -/
theorem det_eq_one_of_isUnipotent [IsReduced R] [Module.Free R M] [Module.Finite R M]
    {g : GeneralLinearGroup R M} (hg : IsUnipotent g) : det g = 1 := by
  nontriviality R
  apply Units.ext
  rw [val_det, Units.val_one]
  have heval := congrArg (Polynomial.eval 0) ((isUnipotent_iff_charpoly g).mp hg)
  rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul R (g : Module.End R M),
    LinearMap.det_smul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, zero_sub] at heval
  have h1 : (-1 : R) ^ Module.finrank R M * (-1 : R) ^ Module.finrank R M = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc LinearMap.det (g : Module.End R M)
    _ = 1 * LinearMap.det (g : Module.End R M) := (one_mul _).symm
    _ = ((-1 : R) ^ Module.finrank R M * (-1 : R) ^ Module.finrank R M) *
          LinearMap.det (g : Module.End R M) := by rw [h1]
    _ = (-1 : R) ^ Module.finrank R M *
          ((-1 : R) ^ Module.finrank R M * LinearMap.det (g : Module.End R M)) := mul_assoc _ _ _
    _ = (-1 : R) ^ Module.finrank R M * (-1 : R) ^ Module.finrank R M := by rw [heval]
    _ = 1 := h1

end Det

section NonReducedCounterexample

/-- The involutive homothety $x \mapsto 3x$ on the free rank-one module $\mathbb{Z}/4\mathbb{Z}$
over the non-reduced commutative ring $\mathbb{Z}/4\mathbb{Z}$. -/
def zmodFourUnipotentUnit : GeneralLinearGroup (ZMod 4) (ZMod 4) :=
  ofLinearEquiv
    { toFun := fun x ↦ 3 * x
      map_add' := fun x y ↦ mul_add 3 x y
      map_smul' := fun r x ↦ by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        exact mul_left_comm 3 r x
      invFun := fun x ↦ 3 * x
      left_inv := fun x ↦ by
        change 3 * (3 * x) = x
        have h9 : (3 * 3 : ZMod 4) = 1 := by decide
        rw [← mul_assoc, h9, one_mul]
      right_inv := fun x ↦ by
        change 3 * (3 * x) = x
        have h9 : (3 * 3 : ZMod 4) = 1 := by decide
        rw [← mul_assoc, h9, one_mul] }

/-- Evaluation of `zmodFourUnipotentUnit` on elements of `ZMod 4`. -/
@[simp, grind =]
theorem zmodFourUnipotentUnit_apply (x : ZMod 4) :
    (zmodFourUnipotentUnit : Module.End (ZMod 4) (ZMod 4)) x = 3 * x := by
  rfl

/-- Over the non-reduced ring $\mathbb{Z}/4\mathbb{Z}$, the homothety `zmodFourUnipotentUnit`
($x \mapsto 3x$) is unipotent because $(3 - 1)^2 = 4 \equiv 0 \pmod{4}$. -/
theorem isUnipotent_zmodFourUnipotentUnit : IsUnipotent zmodFourUnipotentUnit := by
  rw [isUnipotent_def]
  refine ⟨2, LinearMap.ext fun x ↦ ?_⟩
  change ((zmodFourUnipotentUnit : Module.End (ZMod 4) (ZMod 4)) - 1)
    (((zmodFourUnipotentUnit : Module.End (ZMod 4) (ZMod 4)) - 1) x) = 0
  have hx : ∀ y : ZMod 4,
      ((zmodFourUnipotentUnit : Module.End (ZMod 4) (ZMod 4)) - 1) y = 2 * y := fun y ↦ by
    change 3 * y - y = 2 * y
    ring
  rw [hx, hx, ← mul_assoc]
  have h4 : (2 * 2 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul]

/-- The unipotent automorphism `zmodFourUnipotentUnit` on `ZMod 4` has determinant scalar $3$. -/
@[grind =]
theorem val_det_zmodFourUnipotentUnit :
    ((det zmodFourUnipotentUnit : (ZMod 4)ˣ) : ZMod 4) = 3 := by
  rw [val_det, LinearMap.det_ring, zmodFourUnipotentUnit_apply, mul_one]

/-- The unipotent automorphism `zmodFourUnipotentUnit` on `ZMod 4` has determinant $3 \ne 1$,
showing that `[IsReduced R]` in `det_eq_one_of_isUnipotent` cannot be dropped. -/
theorem det_zmodFourUnipotentUnit_ne_one : det zmodFourUnipotentUnit ≠ 1 := by
  intro h
  have hval := congrArg Units.val h
  rw [val_det_zmodFourUnipotentUnit, Units.val_one] at hval
  revert hval
  decide

/-- Existential sharpness witness over `ZMod 4`: there exists a unipotent automorphism of the free
rank-one module `ZMod 4` whose determinant is not `1`. -/
theorem exists_isUnipotent_and_det_ne_one_zmod_four :
    ∃ g : GeneralLinearGroup (ZMod 4) (ZMod 4), IsUnipotent g ∧ det g ≠ 1 :=
  ⟨zmodFourUnipotentUnit, isUnipotent_zmodFourUnipotentUnit, det_zmodFourUnipotentUnit_ne_one⟩

end NonReducedCounterexample

/-! ## 2. Special Linear Exactness, Coordinate-Free Determinant Section, and Semidirect Product -/

section SpecialLinearAndSemidirect

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every element of `SpecialLinearGroup R M` maps to determinant `1` in
`GeneralLinearGroup R M`. -/
@[simp, grind =]
theorem det_toGeneralLinearGroup (s : SpecialLinearGroup R M) :
    det s.toGeneralLinearGroup = 1 := by
  rw [← det_toLinearEquiv, SpecialLinearGroup.toGeneralLinearGroup_toLinearEquiv_apply]
  exact s.prop

/-- An automorphism in `GeneralLinearGroup R M` belongs to the kernel of `det` if and only if its
underlying `LinearEquiv` has determinant `1`. -/
theorem mem_ker_det_iff {g : GeneralLinearGroup R M} :
    g ∈ (det (R := R) (M := M)).ker ↔ g.toLinearEquiv.det = 1 := by
  rw [MonoidHom.mem_ker, det_toLinearEquiv]

/-- The image of the canonical embedding `SpecialLinearGroup.toGeneralLinearGroup` equals the
kernel of `det`. -/
@[simp]
theorem range_toGeneralLinearGroup :
    (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := M)).range =
      (det (R := R) (M := M)).ker := by
  ext g
  rw [MonoidHom.mem_range, mem_ker_det_iff, ← Set.mem_range,
    SpecialLinearGroup.mem_range_toGeneralLinearGroup_iff]

/-- Multiplicative exactness of
$1 \to \mathrm{SL}_R(M) \xrightarrow{\iota_{R, M}} \mathrm{GL}_R(M) \xrightarrow{\det_{R, M}}
R^\times$ at $\mathrm{GL}_R(M)$. -/
theorem exact_toGeneralLinearGroup_det :
    Function.MulExact (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := M))
      (det (R := R) (M := M)) :=
  MonoidHom.mulExact_iff.mpr range_toGeneralLinearGroup.symm

/-- The canonical group isomorphism $\mathrm{SL}_R(M) \xrightarrow{\sim} \ker(\det_{R, M})$
induced by corestricting `SpecialLinearGroup.toGeneralLinearGroup`. -/
def specialLinearEquivKerDet : SpecialLinearGroup R M ≃* (det (R := R) (M := M)).ker where
  toFun s := ⟨s.toGeneralLinearGroup, MonoidHom.mem_ker.mpr (det_toGeneralLinearGroup s)⟩
  invFun g := ⟨g.val.toLinearEquiv, mem_ker_det_iff.mp g.prop⟩
  left_inv s := SpecialLinearGroup.ext _ _ fun x ↦ congrArg (· x) (refl s.val)
  right_inv g := Subtype.ext <| Units.ext <| LinearMap.ext fun x ↦ congrArg (· x) (refl g.val.val)
  map_mul' s₁ s₂ := Subtype.ext <| map_mul SpecialLinearGroup.toGeneralLinearGroup s₁ s₂

@[simp]
theorem specialLinearEquivKerDet_apply (s : SpecialLinearGroup R M) :
    (specialLinearEquivKerDet s : GeneralLinearGroup R M) = s.toGeneralLinearGroup := by
  rfl

@[simp]
theorem specialLinearEquivKerDet_symm_apply (g : (det (R := R) (M := M)).ker) :
    (specialLinearEquivKerDet.symm g : M ≃ₗ[R] M) = g.val.toLinearEquiv := by
  rfl

section BasisSplitting

variable {ι : Type*} [Fintype ι]

/-- The coordinate-free determinant section $s_{b, i_0} : R^\times \to \mathrm{GL}_R(M)$ attached
to a finite $R$-basis $b = (b_i)_{i \in \iota}$ and distinguished index $i_0 \in \iota$, scaling
$b_{i_0}$ by $u$ and fixing $b_j$ for $j \ne i_0$. -/
noncomputable def detSection (b : Module.Basis ι R M) (i₀ : ι) :
    Rˣ →* GeneralLinearGroup R M :=
  let _ := Classical.decEq ι
  (Matrix.GeneralLinearGroup.toLin' b).toMonoidHom.comp
    ((TauCeti.diagGL (k := R) (ι := ι)).comp (MonoidHom.mulSingle (fun _ : ι ↦ Rˣ) i₀))

/-- Representation of `detSection b i₀ u` as `Matrix.toLin b b` of the single-coordinate diagonal
matrix along `b`. -/
theorem detSection_def (b : Module.Basis ι R M) (i₀ : ι) (u : Rˣ) :
    (detSection b i₀ u : Module.End R M) =
      let _ := Classical.decEq ι
      Matrix.toLin b b (Matrix.diagonal fun i ↦ if i = i₀ then (u : R) else 1) := by
  let _ := Classical.decEq ι
  have hdiag :
      (TauCeti.diagGL (k := R) (ι := ι) (MonoidHom.mulSingle (fun _ : ι ↦ Rˣ) i₀ u) :
          Matrix ι ι R) =
        Matrix.diagonal fun i ↦ if i = i₀ then (u : R) else 1 := by
    rw [TauCeti.diagGL_coe]
    congr 1
    ext i
    by_cases hi : i = i₀ <;> simp [hi]
  ext x
  change (Matrix.GeneralLinearGroup.toLin' b (TauCeti.diagGL (k := R) (ι := ι)
      (MonoidHom.mulSingle (fun _ : ι ↦ Rˣ) i₀ u))).toLinearEquiv x =
    Matrix.toLin b b (Matrix.diagonal fun i ↦ if i = i₀ then (u : R) else 1) x
  rw [Matrix.GeneralLinearGroup.toLin'_apply, hdiag, Matrix.toLin_apply,
    Fintype.linearCombination_apply]

/-- `detSection b i₀ u` scales the distinguished basis vector `b i₀` by `u`. -/
@[simp, grind =]
theorem detSection_apply_basis_self (b : Module.Basis ι R M) (i₀ : ι) (u : Rˣ) :
    (detSection b i₀ u : Module.End R M) (b i₀) = (u : R) • b i₀ := by
  rw [detSection_def]
  let _ := Classical.decEq ι
  change Matrix.toLin b b (Matrix.diagonal fun i ↦ if i = i₀ then (u : R) else 1) (b i₀) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal]

/-- `detSection b i₀ u` fixes every basis vector `b j` with `j ≠ i₀`. -/
theorem detSection_apply_basis_ne (b : Module.Basis ι R M) (i₀ : ι) (u : Rˣ)
    {j : ι} (hj : j ≠ i₀) :
    (detSection b i₀ u : Module.End R M) (b j) = b j := by
  rw [detSection_def]
  let _ := Classical.decEq ι
  change Matrix.toLin b b (Matrix.diagonal fun i ↦ if i = i₀ then (u : R) else 1) (b j) = _
  rw [Matrix.toLin_self]
  simp [Matrix.diagonal, hj]

/-- `detSection b i₀` is a right inverse to `det`. -/
@[simp, grind =]
theorem det_detSection (b : Module.Basis ι R M) (i₀ : ι) (u : Rˣ) :
    det (detSection b i₀ u) = u := by
  let _ := Classical.decEq ι
  change det (Matrix.GeneralLinearGroup.toLin' b
    (TauCeti.diagGL (k := R) (ι := ι) (MonoidHom.mulSingle (fun _ : ι ↦ Rˣ) i₀ u))) = u
  rw [det_toLin', MonoidHom.mulSingle_apply, TauCeti.det_diagGL, Fintype.prod_pi_mulSingle']

/-- Monoid-homomorphism splitting identity
$\det_{R, M} \circ s_{b, i_0} = \mathrm{id}_{R^\times}$. -/
@[simp]
theorem det_comp_detSection (b : Module.Basis ι R M) (i₀ : ι) :
    (det (R := R) (M := M)).comp (detSection b i₀) = MonoidHom.id Rˣ :=
  MonoidHom.ext (det_detSection b i₀)

/-- The determinant section `detSection b i₀` is injective. -/
theorem detSection_injective (b : Module.Basis ι R M) (i₀ : ι) :
    Function.Injective (detSection b i₀) :=
  Function.LeftInverse.injective (det_detSection b i₀)

end BasisSplitting

/-- Whenever $M$ admits a nonempty finite $R$-basis, the determinant homomorphism
$\det_{R, M} : \mathrm{GL}_R(M) \to R^\times$ is surjective. -/
theorem det_surjective_of_nonempty_basis {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis ι R M) :
    Function.Surjective (det : GeneralLinearGroup R M →* Rˣ) := by
  cases nonempty_fintype ι
  let ⟨i₀⟩ := ‹Nonempty ι›
  exact Function.LeftInverse.surjective (det_detSection b i₀)

section BasisSemidirect

variable {ι : Type*} [Fintype ι]

/-- The conjugation action $\alpha_{b, i_0} : R^\times \to \mathrm{Aut}(\mathrm{SL}_R(M))$ induced
by `detSection b i₀` on `SpecialLinearGroup R M`. -/
noncomputable def detSectionMulAut (b : Module.Basis ι R M) (i₀ : ι) :
    Rˣ →* MulAut (SpecialLinearGroup R M) :=
  (MulAut.congr specialLinearEquivKerDet.symm).toMonoidHom.comp
    ((MulAut.conjNormal (H := (det (R := R) (M := M)).ker)).comp (detSection b i₀))

/-- Characterization of `detSectionMulAut b i₀` via `SpecialLinearGroup.toGeneralLinearGroup`:
conjugation by `detSection b i₀ u`. -/
@[simp, grind =]
theorem toGeneralLinearGroup_detSectionMulAut (b : Module.Basis ι R M) (i₀ : ι)
    (u : Rˣ) (s : SpecialLinearGroup R M) :
    (detSectionMulAut b i₀ u s).toGeneralLinearGroup =
      detSection b i₀ u * s.toGeneralLinearGroup * (detSection b i₀ u)⁻¹ := by
  rw [← specialLinearEquivKerDet_apply]
  simp only [detSectionMulAut, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_symm, MulEquiv.apply_symm_apply,
    MulAut.conjNormal_apply, specialLinearEquivKerDet_apply]

/-- Explicit semidirect product group isomorphism
$\mathrm{SL}_R(M) \rtimes_{\alpha_{b, i_0}} R^\times \xrightarrow{\sim} \mathrm{GL}_R(M)$
sending $(s, u)$ to $\iota_{R, M}(s) \cdot s_{b, i_0}(u)$ and $g \in \mathrm{GL}_R(M)$ to
$(\iota_{R, M}^{-1}(g \cdot s_{b, i_0}(\det g)^{-1}),\, \det g)$. -/
noncomputable def semidirectProductEquiv (b : Module.Basis ι R M) (i₀ : ι) :
    SpecialLinearGroup R M ⋊[detSectionMulAut b i₀] Rˣ ≃* GeneralLinearGroup R M where
  toFun p := p.left.toGeneralLinearGroup * detSection b i₀ p.right
  invFun g :=
    ⟨specialLinearEquivKerDet.symm
      ⟨g * (detSection b i₀ (det g))⁻¹, MonoidHom.mem_ker.mpr <| by
        rw [map_mul, map_inv, det_detSection, mul_inv_cancel]⟩,
      det g⟩
  left_inv p := by
    ext1
    · apply SpecialLinearGroup.toGeneralLinearGroup_injective
      have hdet : det (p.left.toGeneralLinearGroup * detSection b i₀ p.right) = p.right := by
        rw [map_mul, det_toGeneralLinearGroup, one_mul, det_detSection]
      have hval : (specialLinearEquivKerDet.symm
          ⟨(p.left.toGeneralLinearGroup * detSection b i₀ p.right) *
            (detSection b i₀ (det (p.left.toGeneralLinearGroup * detSection b i₀ p.right)))⁻¹,
            MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, det_detSection, mul_inv_cancel])⟩
            ).toGeneralLinearGroup =
          (p.left.toGeneralLinearGroup * detSection b i₀ p.right) *
            (detSection b i₀ (det (p.left.toGeneralLinearGroup * detSection b i₀ p.right)))⁻¹ :=
        congrArg Subtype.val (specialLinearEquivKerDet.apply_symm_apply _)
      change (specialLinearEquivKerDet.symm _).toGeneralLinearGroup = p.left.toGeneralLinearGroup
      rw [hval, hdet, mul_inv_cancel_right]
    · change det (p.left.toGeneralLinearGroup * detSection b i₀ p.right) = p.right
      rw [map_mul, det_toGeneralLinearGroup, one_mul, det_detSection]
  right_inv g := by
    have hval : (specialLinearEquivKerDet.symm
        ⟨g * (detSection b i₀ (det g))⁻¹, MonoidHom.mem_ker.mpr <| by
          rw [map_mul, map_inv, det_detSection, mul_inv_cancel]⟩).toGeneralLinearGroup =
        g * (detSection b i₀ (det g))⁻¹ :=
      congrArg Subtype.val (specialLinearEquivKerDet.apply_symm_apply _)
    change (specialLinearEquivKerDet.symm _).toGeneralLinearGroup * detSection b i₀ (det g) = g
    rw [hval, inv_mul_cancel_right]
  map_mul' p q := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
      toGeneralLinearGroup_detSectionMulAut, map_mul]
    group

@[simp]
theorem semidirectProductEquiv_apply (b : Module.Basis ι R M) (i₀ : ι)
    (p : SpecialLinearGroup R M ⋊[detSectionMulAut b i₀] Rˣ) :
    semidirectProductEquiv b i₀ p =
      p.left.toGeneralLinearGroup * detSection b i₀ p.right := by
  rfl

/-- `semidirectProductEquiv b i₀` restricts on the normal factor `SpecialLinearGroup R M` to
`SpecialLinearGroup.toGeneralLinearGroup`. -/
theorem semidirectProductEquiv_inl (b : Module.Basis ι R M) (i₀ : ι)
    (s : SpecialLinearGroup R M) :
    semidirectProductEquiv b i₀ (SemidirectProduct.inl s) = s.toGeneralLinearGroup := by
  simp

/-- `semidirectProductEquiv b i₀` restricts on the quotient factor `Rˣ` to `detSection b i₀`. -/
theorem semidirectProductEquiv_inr (b : Module.Basis ι R M) (i₀ : ι) (u : Rˣ) :
    semidirectProductEquiv b i₀ (SemidirectProduct.inr u) = detSection b i₀ u := by
  simp

@[simp]
theorem semidirectProductEquiv_symm_right (b : Module.Basis ι R M) (i₀ : ι)
    (g : GeneralLinearGroup R M) :
    ((semidirectProductEquiv b i₀).symm g).right = det g := by
  rfl

/-- The special-linear factor of `(semidirectProductEquiv b i₀).symm g` embeds into
`GeneralLinearGroup R M` as $g \cdot s_{b, i_0}(\det g)^{-1}$. -/
@[simp]
theorem toGeneralLinearGroup_semidirectProductEquiv_symm_left (b : Module.Basis ι R M) (i₀ : ι)
    (g : GeneralLinearGroup R M) :
    ((semidirectProductEquiv b i₀).symm g).left.toGeneralLinearGroup =
      g * (detSection b i₀ (det g))⁻¹ := by
  exact congrArg Subtype.val (specialLinearEquivKerDet.apply_symm_apply _)

end BasisSemidirect

/-- Whenever $M$ is a finitely generated free $R$-module with `0 < Module.finrank R M`, the
determinant homomorphism $\det_{R, M} : \mathrm{GL}_R(M) \to R^\times$ is surjective. -/
theorem det_surjective_of_finrank_pos [Module.Free R M] [Module.Finite R M]
    (hpos : 0 < Module.finrank R M) :
    Function.Surjective (det : GeneralLinearGroup R M →* Rˣ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fun u ↦ ⟨1, Subsingleton.elim _ _⟩
  · let b := Module.Free.chooseBasis R M
    have hcard : 0 < Fintype.card (Module.Free.ChooseBasisIndex R M) := by
      rwa [← Module.finrank_eq_card_chooseBasisIndex]
    have : Nonempty (Module.Free.ChooseBasisIndex R M) := Fintype.card_pos_iff.mp hcard
    exact det_surjective_of_nonempty_basis b

end SpecialLinearAndSemidirect

/-! ## 3. Positive-Determinant Orientation Subgroup over Strictly Ordered Commutative Rings -/

section PosSubgroup

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M]

variable (R M) in
/-- The positive-determinant (orientation-preserving) subgroup
$\mathrm{GL}_R^+(M) \coloneqq \det_{R, M}^{-1}(R^\times_{>0}) \le \mathrm{GL}_R(M)$ over a
strictly linearly ordered commutative ring $R$. -/
noncomputable def posSubgroup : Subgroup (GeneralLinearGroup R M) :=
  (Units.posSubgroup R).comap det

variable (R M) in
/-- Definitional unfolding of `posSubgroup R M` as the preimage of `Units.posSubgroup R` under
`det`. -/
theorem posSubgroup_def : posSubgroup R M = (Units.posSubgroup R).comap det := by
  rfl

/-- An automorphism $g \in \mathrm{GL}_R(M)$ belongs to `posSubgroup R M` if and only if
$0 < \det(g)$ in $R$. -/
@[simp, grind =]
theorem mem_posSubgroup_iff {g : GeneralLinearGroup R M} :
    g ∈ posSubgroup R M ↔ (0 : R) < (det g : R) := by
  rfl

/-- `posSubgroup R M` is a normal subgroup of `GeneralLinearGroup R M`. -/
instance posSubgroup_normal : (posSubgroup R M).Normal where
  conj_mem g hg h := by rwa [mem_posSubgroup_iff, det_conj]

/-- Every element in the image of `SpecialLinearGroup R M` belongs to `posSubgroup R M`. -/
theorem toGeneralLinearGroup_mem_posSubgroup (s : SpecialLinearGroup R M) :
    s.toGeneralLinearGroup ∈ posSubgroup R M := by
  rw [mem_posSubgroup_iff, det_toGeneralLinearGroup, Units.val_one]
  exact zero_lt_one

/-- The orientation-sign homomorphism $\varepsilon_{R, M} : \mathrm{GL}_R(M) \to \{\pm 1\}$
sending $g$ to the unit sign of $\det(g)$ in `SignTypeˣ`. -/
noncomputable def signDet : GeneralLinearGroup R M →* SignTypeˣ :=
  (Units.map signHom.toMonoidHom).comp det

/-- Definitional unfolding of `signDet` as `(Units.map signHom.toMonoidHom).comp det`. -/
theorem signDet_def :
    (signDet : GeneralLinearGroup R M →* SignTypeˣ) =
      (Units.map signHom.toMonoidHom).comp det := by
  rfl

/-- The underlying `SignType` of `signDet g` is `SignType.sign` of `det g`. -/
@[simp, grind =]
theorem val_signDet (g : GeneralLinearGroup R M) :
    ((signDet g : SignTypeˣ) : SignType) = SignType.sign ((det g : Rˣ) : R) := by
  rfl

/-- The kernel of `signDet` is the positive-determinant subgroup `posSubgroup R M`. -/
@[simp]
theorem ker_signDet : (signDet (R := R) (M := M)).ker = posSubgroup R M := by
  ext g
  rw [MonoidHom.mem_ker, ← Units.val_inj, val_signDet, Units.val_one, sign_eq_one_iff,
    mem_posSubgroup_iff]

/-- Exclusive coset dichotomy: given an orientation-reversing automorphism $r \in \mathrm{GL}_R(M)$
with $\det(r) = -1$, every $g \in \mathrm{GL}_R(M)$ lies either in $\mathrm{GL}_R^+(M)$ or in the
coset $r^{-1}\mathrm{GL}_R^+(M)$ (equivalently $r g \in \mathrm{GL}_R^+(M)$) exclusively. -/
theorem mem_posSubgroup_xor_of_det_eq_neg_one {r : GeneralLinearGroup R M} (hr : det r = -1)
    (g : GeneralLinearGroup R M) :
    (g ∈ posSubgroup R M ∧ r * g ∉ posSubgroup R M) ∨
      (g ∉ posSubgroup R M ∧ r * g ∈ posSubgroup R M) := by
  have hrg : ((det (r * g) : Rˣ) : R) = -((det g : Rˣ) : R) := by
    rw [map_mul, hr, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]
  rcases lt_or_gt_of_ne (det g).ne_zero with hlt | hgt
  · right
    refine ⟨?_, ?_⟩
    · rw [mem_posSubgroup_iff]
      exact not_lt.mpr hlt.le
    · rw [mem_posSubgroup_iff, hrg, neg_pos]
      exact hlt
  · left
    refine ⟨hgt, ?_⟩
    rw [mem_posSubgroup_iff, hrg, neg_pos]
    exact not_lt.mpr hgt.le

private theorem signType_units_eq_one_or_neg_one (u : SignTypeˣ) : u = 1 ∨ u = -1 := by
  rcases SignType.trichotomy (u : SignType) with h | h | h
  · right
    exact Units.ext h
  · exact absurd h u.ne_zero
  · left
    exact Units.ext h

private theorem signDet_eq_neg_one_of_det_eq_neg_one {r : GeneralLinearGroup R M}
    (hr : det r = -1) : signDet r = -1 :=
  Units.ext <| by
    rw [val_signDet, hr, Units.val_neg, Units.val_one, Units.val_neg, Units.val_one]
    exact sign_neg (neg_lt_zero.mpr zero_lt_one)

/-- Whenever there exists $r \in \mathrm{GL}_R(M)$ with $\det(r) = -1$, the orientation-sign
homomorphism `signDet` is surjective onto `SignTypeˣ`. -/
theorem signDet_surjective_of_det_eq_neg_one {r : GeneralLinearGroup R M} (hr : det r = -1) :
    Function.Surjective (signDet : GeneralLinearGroup R M →* SignTypeˣ) := by
  intro u
  rcases signType_units_eq_one_or_neg_one u with rfl | rfl
  · exact ⟨1, map_one signDet⟩
  · exact ⟨r, signDet_eq_neg_one_of_det_eq_neg_one hr⟩

/-- Given an orientation-reversing automorphism $r \in \mathrm{GL}_R(M)$ with $\det(r) = -1$, the
orientation-sign homomorphism descends to a group isomorphism
$\mathrm{GL}_R(M) / \mathrm{GL}_R^+(M) \xrightarrow{\sim} \{\pm 1\}$. -/
noncomputable def quotientPosSubgroupEquivSign {r : GeneralLinearGroup R M} (hr : det r = -1) :
    (GeneralLinearGroup R M ⧸ posSubgroup R M) ≃* SignTypeˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_signDet (R := R) (M := M)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective signDet (signDet_surjective_of_det_eq_neg_one hr))

@[simp, grind =]
theorem quotientPosSubgroupEquivSign_mk {r : GeneralLinearGroup R M} (hr : det r = -1)
    (g : GeneralLinearGroup R M) :
    quotientPosSubgroupEquivSign hr (QuotientGroup.mk g) = signDet g := by
  rfl

@[simp, grind =]
theorem quotientPosSubgroupEquivSign_symm_one {r : GeneralLinearGroup R M} (hr : det r = -1) :
    (quotientPosSubgroupEquivSign hr).symm 1 = 1 :=
  map_one _

@[simp, grind =]
theorem quotientPosSubgroupEquivSign_symm_neg_one {r : GeneralLinearGroup R M} (hr : det r = -1) :
    (quotientPosSubgroupEquivSign hr).symm (-1) = QuotientGroup.mk r := by
  apply (quotientPosSubgroupEquivSign hr).injective
  rw [MulEquiv.apply_symm_apply, quotientPosSubgroupEquivSign_mk,
    signDet_eq_neg_one_of_det_eq_neg_one hr]

/-- For any finitely generated free module $M$ of positive rank over a strictly linearly ordered
commutative ring $R$, the orientation quotient $\mathrm{GL}_R(M) / \mathrm{GL}_R^+(M)$ is
canonically isomorphic to `SignTypeˣ`. -/
noncomputable def quotientPosSubgroupEquivSignOfFinrankPos
    [Module.Free R M] [Module.Finite R M] (hpos : 0 < Module.finrank R M) :
    (GeneralLinearGroup R M ⧸ posSubgroup R M) ≃* SignTypeˣ :=
  quotientPosSubgroupEquivSign (det_surjective_of_finrank_pos hpos (-1)).choose_spec

@[simp]
theorem quotientPosSubgroupEquivSignOfFinrankPos_mk
    [Module.Free R M] [Module.Finite R M] (hpos : 0 < Module.finrank R M)
    (g : GeneralLinearGroup R M) :
    quotientPosSubgroupEquivSignOfFinrankPos hpos (QuotientGroup.mk g) = signDet g := by
  rfl

end PosSubgroup

/-! ## 4. Explicit Nontrivial Positive and Negative Orientation Witnesses on $\mathbb{Z}^2$ -/

section OrientationWitnesses

private def intProdShear : GeneralLinearGroup ℤ (ℤ × ℤ) :=
  ofLinearEquiv
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      map_add' := fun p q ↦ Prod.ext (by dsimp; omega) (rfl)
      map_smul' := fun r p ↦ Prod.ext (by dsimp; ring) (rfl)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun p ↦ Prod.ext (by dsimp; omega) (rfl)
      right_inv := fun p ↦ Prod.ext (by dsimp; omega) (rfl) }

private def intProdSwap : GeneralLinearGroup ℤ (ℤ × ℤ) :=
  ofLinearEquiv (LinearEquiv.prodComm ℤ ℤ ℤ)

private theorem intProdShear_ne_one : intProdShear ≠ 1 := by
  intro h
  have h1 := congrArg
    (fun g : GeneralLinearGroup ℤ (ℤ × ℤ) ↦ (g : Module.End ℤ (ℤ × ℤ)) (0, 1)) h
  change ((1 : ℤ), (1 : ℤ)) = (0, 1) at h1
  revert h1
  decide

private theorem intProdShear_mem_posSubgroup : intProdShear ∈ posSubgroup ℤ (ℤ × ℤ) := by
  rw [mem_posSubgroup_iff, val_det, intProdShear, val_ofLinearEquiv, LinearMap.det_finTwoProd]
  decide

private theorem det_intProdSwap : det intProdSwap = -1 := by
  ext
  rw [val_det, intProdSwap, val_ofLinearEquiv, LinearMap.det_finTwoProd]
  rfl

private theorem intProdSwap_notMem_posSubgroup : intProdSwap ∉ posSubgroup ℤ (ℤ × ℤ) := by
  rw [mem_posSubgroup_iff, det_intProdSwap]
  decide

/-- `posSubgroup ℤ (ℤ × ℤ)` is nontrivial, witnessed by a non-identity shear and `1`. -/
instance instNontrivialPosSubgroupIntProd : Nontrivial (posSubgroup ℤ (ℤ × ℤ)) :=
  ⟨⟨intProdShear, intProdShear_mem_posSubgroup⟩, 1, fun h ↦
    intProdShear_ne_one (congrArg Subtype.val h)⟩

/-- Existential non-vacuity and non-tautology witness for `posSubgroup ℤ (ℤ × ℤ)`: there exist a
non-identity orientation-preserving automorphism and an orientation-reversing automorphism. -/
theorem exists_mem_and_notMem_posSubgroup_int_prod :
    (∃ g : GeneralLinearGroup ℤ (ℤ × ℤ), g ≠ 1 ∧ g ∈ posSubgroup ℤ (ℤ × ℤ)) ∧
      ∃ r : GeneralLinearGroup ℤ (ℤ × ℤ), r ∉ posSubgroup ℤ (ℤ × ℤ) :=
  ⟨⟨intProdShear, intProdShear_ne_one, intProdShear_mem_posSubgroup⟩,
    ⟨intProdSwap, intProdSwap_notMem_posSubgroup⟩⟩

end OrientationWitnesses

end LinearMap.GeneralLinearGroup
