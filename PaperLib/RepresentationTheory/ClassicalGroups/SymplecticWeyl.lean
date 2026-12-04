module

public import TauCeti.RepresentationTheory.ClassicalGroups.BrauerGenerators.Symplectic.Harmonic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Symplectic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.EvenOrthogonal
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.OddOrthogonal
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Symplectic

/-!
# Symplectic Carrier Transport and Low-Rank Classical Weyl Dimension Bridges

This module establishes the group isomorphism and equivariant representation bridges between the
block-sum symplectic group model `Matrix.symplecticGroup (Fin m) k` on `(Fin m ⊕ Fin m) → k` and
the `Fin (m + m)`-indexed general-linear subgroup model `TauCeti.GLSymplecticFin m k` on
`Fin (m + m) → k`, transports symplectic tensor powers and symplectic harmonic tensors into rational
representations of `Sp₂ₘ(ℂ)` with internal hyperoctahedral weight-space decompositions, and proves
the low-rank accidental-isomorphism identities among the classical Type A, B, C, and D Weyl
dimension formulas:

1. **Symplectic model equivalence and rational weight-space transport**:
   - Group isomorphism `TauCeti.symplecticGroupMulEquivGLSymplecticFin` identifying
     `Matrix.symplecticGroup (Fin m) k` with `TauCeti.GLSymplecticFin m k` via conjugation along
     `finSumFinEquiv`, with `@[simp]` matrix-entry characterizations in both directions.
   - Standard representation `TauCeti.stdGLSymplecticFinRep`, equivariant coordinate reindexing
     `TauCeti.stdSymplecticRepEquivGLSymplecticFin` preserving the standard alternating bilinear
     forms (`TauCeti.dotProduct_JFin_mulVec_stdSymplecticRepEquivGLSymplecticFin`), and induced
     `d`-fold tensor-power equivalence `TauCeti.stdSymplecticTensorPowerEquivGLSymplecticFin`.
   - Over `ℂ`, closure of `TauCeti.IsRationalSpRep` under arbitrary subrepresentations
     (`TauCeti.IsRationalSpRep.subrepresentation`), rationality of the transported tensor-power
     and symplectic harmonic representations (`TauCeti.symplecticHarmonicFinSubrep`), internal
     direct-sum decomposition into symplectic torus weight spaces, hyperoctahedral (`Bₘ / Cₘ`
     Weyl-group) invariance of weight multiplicities, and `[Nontrivial]` positive and negative
     witnesses (`TauCeti.isRationalSpRep_stdGLSymplecticFinRep` vs.
     `TauCeti.not_isRationalSpRep_starGLSymplecticFinOneRep`).
2. **Cross-type classical Weyl dimension identities and low-rank accidental isomorphisms**:
   - Rank `1` (`C₁ ≅ A₁` and `B₁ ≅ A₁` adjoint doubling):
     `TauCeti.symplecticWeylDimension_one_eq_weylDimension` and
     `TauCeti.oddOrthogonalWeylDimension_one_eq_weylDimension`.
   - Rank `2` (`D₂ ≅ A₁ × A₁`, `Spin₄ ≅ SL₂ × SL₂`):
     `TauCeti.evenOrthogonalWeylDimension_two_eq_mul_weylDimension`.
   - Rank `2` (`B₂ ≅ C₂`, `SO₅ ↔ Sp₄`): closed-form rank-`2` formulas
     `TauCeti.six_mul_symplecticWeylDimension_two` and
     `TauCeti.six_mul_oddOrthogonalWeylDimension_two`, exact translation
     `TauCeti.oddOrthogonalWeylDimension_two_eq_symplecticWeylDimension_two` via
     `TauCeti.b2ToC2Shape`, and separation `4 ≠ 5` at the vector shape `TauCeti.vectorBoxShape`.
   - Rank `3` (`D₃ ≅ A₃`, `SO₆ ↔ SL₄`): dominant-weight map `TauCeti.d3ToA3DominantWeight`,
     closed-form formula `TauCeti.twelve_mul_evenOrthogonalWeylDimension_three`, exact identity
     `TauCeti.evenOrthogonalWeylDimension_three_eq_weylDimension`, and evaluation `= 6` at
     `TauCeti.vectorBoxShape`.

## Main declarations

* `TauCeti.symplecticGroupMulEquivGLSymplecticFin`, `TauCeti.stdGLSymplecticFinRep`,
  `TauCeti.stdSymplecticRepEquivGLSymplecticFin`,
  `TauCeti.dotProduct_JFin_mulVec_stdSymplecticRepEquivGLSymplecticFin`,
  `TauCeti.stdSymplecticTensorPowerEquivGLSymplecticFin`, `TauCeti.symplecticHarmonicFinSubrep`
* `TauCeti.IsRationalSpRep.subrepresentation`,
  `TauCeti.isRationalSpRep_stdGLSymplecticFinRep_tensorPower`,
  `TauCeti.isRationalSpRep_symplecticHarmonicFinSubrep`,
  `TauCeti.isInternal_symplecticWeightSpace_symplecticHarmonicFinSubrep`,
  `TauCeti.starGLSymplecticFinOneRep`,
  `TauCeti.not_isRationalSpRep_starGLSymplecticFinOneRep`
* `TauCeti.c1ToA1DominantWeight`, `TauCeti.b1ToA1DominantWeight`,
  `TauCeti.symplecticWeylDimension_one_eq_weylDimension`,
  `TauCeti.oddOrthogonalWeylDimension_one_eq_weylDimension`
* `TauCeti.d2LeftDominantWeight`, `TauCeti.d2RightDominantWeight`,
  `TauCeti.evenOrthogonalWeylDimension_two_eq_mul_weylDimension`
* `TauCeti.six_mul_symplecticWeylDimension_two`,
  `TauCeti.six_mul_oddOrthogonalWeylDimension_two`, `TauCeti.b2ToC2Shape`,
  `TauCeti.oddOrthogonalWeylDimension_two_eq_symplecticWeylDimension_two`
* `TauCeti.d3ToA3DominantWeight`, `TauCeti.twelve_mul_evenOrthogonalWeylDimension_three`,
  `TauCeti.evenOrthogonalWeylDimension_three_eq_weylDimension`,
  `TauCeti.vectorBoxShape`, `TauCeti.twoRowColumnShape`
-/

@[expose] public section

open Finset Matrix
open scoped TensorProduct

namespace TauCeti

universe u v

/-! ### Equivariant bridge between block-sum and `GL (Fin (m + m))` symplectic models -/

section SymplecticModelBridge

variable (k : Type u) [CommRing k] (m : ℕ)

/-- Group isomorphism `Matrix.symplecticGroup (Fin m) k ≃* GLSymplecticFin m k` conjugating
block-sum `(Fin m ⊕ Fin m)` symplectic matrices into `Fin (m + m)` coordinates along
`finSumFinEquiv`. -/
def symplecticGroupMulEquivGLSymplecticFin :
    Matrix.symplecticGroup (Fin m) k ≃* GLSymplecticFin m k :=
  (GLSymplectic.mulEquivSymplecticGroup (Fin m) k).symm.trans
    (GLSymplecticFin.mulEquivGLSymplectic m k).symm

/-- Unfolding identity for `TauCeti.symplecticGroupMulEquivGLSymplecticFin`. -/
theorem symplecticGroupMulEquivGLSymplecticFin_def :
    symplecticGroupMulEquivGLSymplecticFin k m =
      (GLSymplectic.mulEquivSymplecticGroup (Fin m) k).symm.trans
        (GLSymplecticFin.mulEquivGLSymplectic m k).symm :=
  rfl

/-- Entrywise matrix formula for `TauCeti.symplecticGroupMulEquivGLSymplecticFin`: reindexing
rows and columns by `finSumFinEquiv.symm`. -/
@[simp, grind =]
theorem coe_symplecticGroupMulEquivGLSymplecticFin_apply
    (g : Matrix.symplecticGroup (Fin m) k) (r s : Fin (m + m)) :
    (((symplecticGroupMulEquivGLSymplecticFin k m g : GLSymplecticFin m k) :
        GL (Fin (m + m)) k) : Matrix (Fin (m + m)) (Fin (m + m)) k) r s =
      (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k)
        (finSumFinEquiv.symm r) (finSumFinEquiv.symm s) := by
  have hgl := GLSymplecticFin.coe_mulEquivGLSymplectic m k
    (symplecticGroupMulEquivGLSymplecticFin k m g)
  rw [symplecticGroupMulEquivGLSymplecticFin_def, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, GLSymplectic.coe_mulEquivSymplecticGroup_symm_apply] at hgl
  have hmat := congrArg (fun M : GL (Fin m ⊕ Fin m) k ↦
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k)
      (finSumFinEquiv.symm r) (finSumFinEquiv.symm s)) hgl.symm
  simpa only [Equiv.coe_reindexGL, Equiv.symm_symm, Matrix.submatrix_apply,
    Equiv.apply_symm_apply, GLSymplectic.coe_ofSymplecticGroup,
    symplecticGroupMulEquivGLSymplecticFin_def, MulEquiv.trans_apply] using hmat

/-- Entrywise matrix formula for the inverse of `TauCeti.symplecticGroupMulEquivGLSymplecticFin`:
reindexing rows and columns by `finSumFinEquiv`. -/
@[simp, grind =]
theorem coe_symplecticGroupMulEquivGLSymplecticFin_symm_apply
    (s : GLSymplecticFin m k) (x y : Fin m ⊕ Fin m) :
    ((symplecticGroupMulEquivGLSymplecticFin k m).symm s :
      Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) x y =
      ((s : GL (Fin (m + m)) k) : Matrix (Fin (m + m)) (Fin (m + m)) k)
        (finSumFinEquiv x) (finSumFinEquiv y) := by
  rw [symplecticGroupMulEquivGLSymplecticFin_def, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.symm_symm]
  have h1 := congrArg (fun M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k ↦ M x y)
    (GLSymplectic.coe_mulEquivSymplecticGroup (Fin m) k
      (GLSymplecticFin.mulEquivGLSymplectic m k s))
  rw [h1, GLSymplecticFin.coe_mulEquivGLSymplectic]
  simp [Equiv.coe_reindexGL]

/-- Ambient standard representation of `GLSymplecticFin m k` on `Fin (m + m) → k`, defined as
the restriction `(stdRep k (m + m)).comp (GLSymplecticFin m k).subtype` of `stdRep`. -/
def stdGLSymplecticFinRep :
    Representation k (GLSymplecticFin m k) (Fin (m + m) → k) :=
  (stdRep k (m + m)).comp (GLSymplecticFin m k).subtype

/-- Unfolding identity for `TauCeti.stdGLSymplecticFinRep`. -/
theorem stdGLSymplecticFinRep_def :
    stdGLSymplecticFinRep k m = (stdRep k (m + m)).comp (GLSymplecticFin m k).subtype :=
  rfl

/-- `TauCeti.stdGLSymplecticFinRep` acts by left multiplication by the underlying matrix of
`s : GLSymplecticFin m k`. -/
@[simp, grind =]
theorem stdGLSymplecticFinRep_apply (s : GLSymplecticFin m k) :
    stdGLSymplecticFinRep k m s =
      Matrix.mulVecLin ((s : GL (Fin (m + m)) k) : Matrix (Fin (m + m)) (Fin (m + m)) k) := by
  rw [stdGLSymplecticFinRep_def, MonoidHom.comp_apply, Subgroup.coe_subtype, stdRep_apply]

/-- Evaluation of `TauCeti.stdGLSymplecticFinRep` on a column vector is matrix-vector
multiplication. -/
theorem stdGLSymplecticFinRep_apply_apply (s : GLSymplecticFin m k) (v : Fin (m + m) → k) :
    stdGLSymplecticFinRep k m s v =
      ((s : GL (Fin (m + m)) k) : Matrix (Fin (m + m)) (Fin (m + m)) k) *ᵥ v :=
  LinearMap.congr_fun (stdGLSymplecticFinRep_apply k m s) v

/-- Equivariant linear isomorphism intertwining `stdSymplecticRep k m` on `(Fin m ⊕ Fin m) → k`
with the pullback of `stdGLSymplecticFinRep k m` along `symplecticGroupMulEquivGLSymplecticFin k m`
by reindexing coordinates along `finSumFinEquiv`. -/
def stdSymplecticRepEquivGLSymplecticFin :
    (stdSymplecticRep k m).Equiv
      ((stdGLSymplecticFinRep k m).comp
        (symplecticGroupMulEquivGLSymplecticFin k m).toMonoidHom) :=
  .mk (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm) fun g ↦ by
    refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      stdSymplecticRep_apply_apply, stdGLSymplecticFinRep_apply_apply, Matrix.mulVec, dotProduct,
      coe_symplecticGroupMulEquivGLSymplecticFin_apply]
    exact (finSumFinEquiv.symm.sum_comp
      fun y ↦ (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) k) (finSumFinEquiv.symm r) y * v y).symm

/-- Underlying `LinearEquiv` of `TauCeti.stdSymplecticRepEquivGLSymplecticFin`. -/
theorem stdSymplecticRepEquivGLSymplecticFin_def :
    (stdSymplecticRepEquivGLSymplecticFin k m).toLinearEquiv =
      LinearEquiv.funCongrLeft k k finSumFinEquiv.symm :=
  rfl

/-- Coordinate evaluation of `TauCeti.stdSymplecticRepEquivGLSymplecticFin`. -/
@[simp, grind =]
theorem stdSymplecticRepEquivGLSymplecticFin_apply
    (v : (Fin m ⊕ Fin m) → k) (r : Fin (m + m)) :
    stdSymplecticRepEquivGLSymplecticFin k m v r = v (finSumFinEquiv.symm r) :=
  rfl

/-- Coordinate evaluation of the inverse of `TauCeti.stdSymplecticRepEquivGLSymplecticFin`. -/
@[simp, grind =]
theorem stdSymplecticRepEquivGLSymplecticFin_symm_apply
    (w : Fin (m + m) → k) (x : Fin m ⊕ Fin m) :
    (stdSymplecticRepEquivGLSymplecticFin k m).symm w x = w (finSumFinEquiv x) := by
  change (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm).symm w x = w (finSumFinEquiv x)
  simp [LinearEquiv.funCongrLeft_symm]

/-- Coordinate reindexing `stdSymplecticRepEquivGLSymplecticFin` preserves the standard alternating
bilinear forms: `(Φ_m v)ᵀ JFin (Φ_m w) = stdSymplecticBilinForm k m v w`. -/
theorem dotProduct_JFin_mulVec_stdSymplecticRepEquivGLSymplecticFin
    (v w : (Fin m ⊕ Fin m) → k) :
    stdSymplecticRepEquivGLSymplecticFin k m v ⬝ᵥ
        (JFin m k *ᵥ stdSymplecticRepEquivGLSymplecticFin k m w) =
      stdSymplecticBilinForm k m v w := by
  rw [stdSymplecticBilinForm_apply, JFin_eq_submatrix]
  have hmul : (J (Fin m) k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ
      stdSymplecticRepEquivGLSymplecticFin k m w =
      fun r ↦ (J (Fin m) k *ᵥ w) (finSumFinEquiv.symm r) := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      stdSymplecticRepEquivGLSymplecticFin_apply]
    exact finSumFinEquiv.symm.sum_comp fun y ↦ J (Fin m) k (finSumFinEquiv.symm r) y * w y
  rw [hmul]
  simp only [dotProduct, stdSymplecticRepEquivGLSymplecticFin_apply]
  exact finSumFinEquiv.symm.sum_comp fun x ↦ v x * (J (Fin m) k *ᵥ w) x

/-- Induced `d`-fold tensor-power equivalence intertwining `(stdSymplecticRep k m).tensorPower d`
with the pullback of `(stdGLSymplecticFinRep k m).tensorPower d` along
`symplecticGroupMulEquivGLSymplecticFin k m`. -/
noncomputable def stdSymplecticTensorPowerEquivGLSymplecticFin (d : ℕ) :
    ((stdSymplecticRep k m).tensorPower d).Equiv
      (((stdGLSymplecticFinRep k m).tensorPower d).comp
        (symplecticGroupMulEquivGLSymplecticFin k m).toMonoidHom) :=
  .mk (PiTensorProduct.congr fun _ : Fin d ↦
      (stdSymplecticRepEquivGLSymplecticFin k m).toLinearEquiv) fun g ↦ by
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Representation.tensorPower_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
    congr 1
    funext i
    exact LinearMap.congr_fun
      ((stdSymplecticRepEquivGLSymplecticFin k m).toIntertwiningMap.isIntertwining' g) (v i)

/-- Underlying `LinearEquiv` of `TauCeti.stdSymplecticTensorPowerEquivGLSymplecticFin`. -/
theorem stdSymplecticTensorPowerEquivGLSymplecticFin_def (d : ℕ) :
    (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toLinearEquiv =
      PiTensorProduct.congr fun _ : Fin d ↦
        (stdSymplecticRepEquivGLSymplecticFin k m).toLinearEquiv :=
  rfl

/-- Evaluation of `TauCeti.stdSymplecticTensorPowerEquivGLSymplecticFin` on a pure tensor. -/
@[simp, grind =]
theorem stdSymplecticTensorPowerEquivGLSymplecticFin_apply_tprod (d : ℕ)
    (v : Fin d → ((Fin m ⊕ Fin m) → k)) :
    stdSymplecticTensorPowerEquivGLSymplecticFin k m d (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k fun i ↦ stdSymplecticRepEquivGLSymplecticFin k m (v i) :=
  PiTensorProduct.congr_tprod (fun _ : Fin d ↦
    (stdSymplecticRepEquivGLSymplecticFin k m).toLinearEquiv) v

/-- Evaluation of the inverse of `TauCeti.stdSymplecticTensorPowerEquivGLSymplecticFin` on a pure
tensor. -/
@[simp, grind =]
theorem stdSymplecticTensorPowerEquivGLSymplecticFin_symm_apply_tprod (d : ℕ)
    (w : Fin d → (Fin (m + m) → k)) :
    (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).symm (PiTensorProduct.tprod k w) =
      PiTensorProduct.tprod k fun i ↦ (stdSymplecticRepEquivGLSymplecticFin k m).symm (w i) :=
  PiTensorProduct.congr_symm_tprod (fun _ : Fin d ↦
    (stdSymplecticRepEquivGLSymplecticFin k m).toLinearEquiv) w

/-- Transported symplectic harmonic subrepresentation inside
`(stdGLSymplecticFinRep k m).tensorPower d`, defined as the image of `symplecticHarmonicTensors`
under `stdSymplecticTensorPowerEquivGLSymplecticFin`. -/
noncomputable def symplecticHarmonicFinSubrep (d : ℕ) :
    Subrepresentation ((stdGLSymplecticFinRep k m).tensorPower d) where
  toSubmodule := (symplecticHarmonicTensors k m d).map
    (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toLinearMap
  apply_mem_toSubmodule s := by
    rintro _ ⟨x, hx, rfl⟩
    let g := (symplecticGroupMulEquivGLSymplecticFin k m).symm s
    refine ⟨(stdSymplecticRep k m).tensorPower d g x,
      tensorPower_mem_symplecticHarmonicTensors g hx, ?_⟩
    have hint := LinearMap.congr_fun
      ((stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toIntertwiningMap.isIntertwining' g) x
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g,
      MulEquiv.apply_symm_apply] at hint
    exact hint

/-- Underlying submodule identity for `TauCeti.symplecticHarmonicFinSubrep`. -/
theorem symplecticHarmonicFinSubrep_def (d : ℕ) :
    (symplecticHarmonicFinSubrep k m d).toSubmodule =
      (symplecticHarmonicTensors k m d).map
        (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toLinearMap :=
  rfl

/-- Membership criterion for `TauCeti.symplecticHarmonicFinSubrep`: a tensor belongs to the
transported harmonic subrepresentation iff its preimage lies in `symplecticHarmonicTensors`. -/
@[simp, grind =]
theorem mem_symplecticHarmonicFinSubrep_iff (d : ℕ)
    (y : ⨂[k]^d (Fin (m + m) → k)) :
    y ∈ symplecticHarmonicFinSubrep k m d ↔
      (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).symm y ∈
        symplecticHarmonicTensors k m d := by
  change y ∈ (symplecticHarmonicTensors k m d).map
      (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toLinearMap ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsymm : (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).symm
        ((stdSymplecticTensorPowerEquivGLSymplecticFin k m d).toLinearMap x) = x :=
      (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).symm_apply_apply x
    rwa [hsymm]
  · intro hy
    exact ⟨(stdSymplecticTensorPowerEquivGLSymplecticFin k m d).symm y, hy,
      (stdSymplecticTensorPowerEquivGLSymplecticFin k m d).apply_symm_apply y⟩

end SymplecticModelBridge

/-! ### Subrepresentation rationality, harmonic weight decomposition, and witnesses over `ℂ` -/

section RationalSymplecticTransport

/-- Every `Sp₂ₘ(ℂ)`-subrepresentation `U` of a rational representation `ρ` of `Sp₂ₘ(ℂ)` is again a
rational representation of `Sp₂ₘ(ℂ)`. -/
theorem IsRationalSpRep.subrepresentation {m : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GLSymplecticFin m ℂ) W} (hρ : IsRationalSpRep ρ)
    (U : Subrepresentation ρ) :
    IsRationalSpRep U.toRepresentation := by
  obtain ⟨bV, PV, hPV⟩ := (isRationalSpRep_iff ρ).mp hρ
  have hfinV : Module.Finite ℂ W := Module.Finite.of_basis bV
  obtain ⟨U', hU'⟩ := U.toSubmodule.exists_isCompl
  let p : W →ₗ[ℂ] U.toSubmodule := U.toSubmodule.projectionOnto U' hU'
  let bU := Module.finBasis ℂ U.toSubmodule
  refine (isRationalSpRep_iff U.toRepresentation).mpr ⟨bU,
    fun i j ↦ ∑ k, ∑ l, MvPolynomial.C (bV.repr (bU j).1 l * bU.repr (p (bV k)) i) * PV k l,
    fun s i j ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, map_sum]
  have hp : p ((U.toRepresentation s (bU j)).1) = U.toRepresentation s (bU j) :=
    Submodule.projectionOnto_apply_left hU' _
  have hcoe : (U.toRepresentation s (bU j)).1 = ρ s (bU j).1 :=
    (Subrepresentation.toRepresentation_apply_coe.mp rfl).symm
  rw [← hp, hcoe]
  conv_lhs => rw [← bV.sum_repr (ρ s (bU j).1)]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : bV.repr (ρ s (bU j).1) k =
      ∑ l, bV.repr (bU j).1 l * LinearMap.toMatrix bV bV (ρ s) k l := by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      (congr_fun (LinearMap.toMatrix_mulVec_repr bV bV (ρ s) (bU j).1) k).symm
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hPV s k l]
  ring

/-- The standard representation `stdGLSymplecticFinRep ℂ m` of `Sp₂ₘ(ℂ)` is rational. -/
theorem isRationalSpRep_stdGLSymplecticFinRep (m : ℕ) :
    IsRationalSpRep (stdGLSymplecticFinRep ℂ m) := by
  rw [stdGLSymplecticFinRep_def]
  exact isRationalSpRep_stdRep

/-- For every `m, d : ℕ`, the `d`-th tensor power `(stdGLSymplecticFinRep ℂ m).tensorPower d` is a
rational representation of `Sp₂ₘ(ℂ)`. -/
theorem isRationalSpRep_stdGLSymplecticFinRep_tensorPower (m d : ℕ) :
    IsRationalSpRep ((stdGLSymplecticFinRep ℂ m).tensorPower d) := by
  have heq : (stdGLSymplecticFinRep ℂ m).tensorPower d =
      ((stdRep ℂ (m + m)).tensorPower d).comp (GLSymplecticFin m ℂ).subtype := by
    ext s x
    simp [stdGLSymplecticFinRep_def]
  rw [heq]
  exact ((isPolynomialRep_stdRep (m + m)).tensorPower d).isRationalRep.isRationalSpRep_comp_subtype

/-- For every `m, d : ℕ`, the transported symplectic harmonic subrepresentation
`(symplecticHarmonicFinSubrep ℂ m d).toRepresentation` is a rational representation of
`Sp₂ₘ(ℂ)`. -/
theorem isRationalSpRep_symplecticHarmonicFinSubrep (m d : ℕ) :
    IsRationalSpRep (symplecticHarmonicFinSubrep ℂ m d).toRepresentation :=
  (isRationalSpRep_stdGLSymplecticFinRep_tensorPower m d).subrepresentation
    (symplecticHarmonicFinSubrep ℂ m d)

/-- The transported symplectic harmonic representation `symplecticHarmonicFinSubrep ℂ m d`
decomposes as the internal direct sum of its symplectic torus weight spaces indexed by
`Fin m → ℤ`. -/
theorem isInternal_symplecticWeightSpace_symplecticHarmonicFinSubrep (m d : ℕ) :
    DirectSum.IsInternal fun l : Fin m → ℤ ↦
      symplecticWeightSpace (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
        (symplecticHarmonicFinSubrep ℂ m d).toRepresentation l :=
  (isRationalSpRep_symplecticHarmonicFinSubrep m d).isInternal_symplecticWeightSpace

/-- Weight multiplicities of the transported symplectic harmonic representation are invariant under
coordinate permutations in `Equiv.Perm (Fin m)`. -/
theorem finrank_symplecticWeightSpace_symplecticHarmonicFinSubrep_comp_perm
    (m d : ℕ) (σ : Equiv.Perm (Fin m)) (l : Fin m → ℤ) :
    Module.finrank ℂ
        (symplecticWeightSpace (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
          (symplecticHarmonicFinSubrep ℂ m d).toRepresentation (l ∘ ⇑σ)) =
      Module.finrank ℂ
        (symplecticWeightSpace (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
          (symplecticHarmonicFinSubrep ℂ m d).toRepresentation l) :=
  finrank_symplecticWeightSpace_comp_perm (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
    (symplecticHarmonicFinSubrep ℂ m d).toRepresentation σ l

/-- Weight multiplicities of the transported symplectic harmonic representation are invariant under
coordinate sign flips `Function.update l i (-l i)`. -/
theorem finrank_symplecticWeightSpace_symplecticHarmonicFinSubrep_update_neg
    (m d : ℕ) (i : Fin m) (l : Fin m → ℤ) :
    Module.finrank ℂ
        (symplecticWeightSpace (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
          (symplecticHarmonicFinSubrep ℂ m d).toRepresentation
          (Function.update l i (-l i))) =
      Module.finrank ℂ
        (symplecticWeightSpace (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
          (symplecticHarmonicFinSubrep ℂ m d).toRepresentation l) :=
  finrank_symplecticWeightSpace_update_neg (W := (symplecticHarmonicFinSubrep ℂ m d).toSubmodule)
    (symplecticHarmonicFinSubrep ℂ m d).toRepresentation i l

/-- Entrywise complex-conjugated standard representation of `GLSymplecticFin 1 ℂ` on
`Fin (1 + 1) → ℂ`, serving as a nontrivial non-rational representation witness. -/
noncomputable def starGLSymplecticFinOneRep :
    Representation ℂ (GLSymplecticFin 1 ℂ) (Fin (1 + 1) → ℂ) :=
  (stdGLSymplecticFinRep ℂ 1).comp (GLSymplecticFin.map 1 ℂ (starRingEnd ℂ))

/-- Unfolding identity for `TauCeti.starGLSymplecticFinOneRep`. -/
theorem starGLSymplecticFinOneRep_def :
    starGLSymplecticFinOneRep =
      (stdGLSymplecticFinRep ℂ 1).comp (GLSymplecticFin.map 1 ℂ (starRingEnd ℂ)) :=
  rfl

/-- `TauCeti.starGLSymplecticFinOneRep` acts by left multiplication by the entrywise complex
conjugate of the matrix of `s : GLSymplecticFin 1 ℂ`. -/
@[simp, grind =]
theorem starGLSymplecticFinOneRep_apply (s : GLSymplecticFin 1 ℂ) :
    starGLSymplecticFinOneRep s =
      Matrix.mulVecLin
        ((((GLSymplecticFin.map 1 ℂ (starRingEnd ℂ) s : GLSymplecticFin 1 ℂ) :
          GL (Fin (1 + 1)) ℂ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)) := by
  rw [starGLSymplecticFinOneRep_def, MonoidHom.comp_apply, stdGLSymplecticFinRep_apply]

/-- Entrywise complex conjugation `starGLSymplecticFinOneRep` on `Fin (1 + 1) → ℂ` is **not** a
rational representation of `GLSymplecticFin 1 ℂ`. -/
theorem not_isRationalSpRep_starGLSymplecticFinOneRep :
    ¬ IsRationalSpRep starGLSymplecticFinOneRep := by
  intro h
  obtain ⟨b, P, hP⟩ := (isRationalSpRep_iff starGLSymplecticFinOneRep).mp h
  let x : Fin (1 + 1) × Fin (1 + 1) → GLSymplecticFin 1 ℂ → ℂ := fun p s ↦
    ((s : GL (Fin (1 + 1)) ℂ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) p.1 p.2
  have hmem01 := Representation.toMatrix_mem_of_toMatrix_mem
    (MvPolynomial.aeval x).range b (Pi.basisFun ℂ (Fin (1 + 1))) starGLSymplecticFinOneRep
    (fun i j ↦ ⟨P i j, funext fun s ↦ by
      rw [hP s i j]
      simpa [MvPolynomial.aeval_eq_eval, x] using
        MvPolynomial.comp_aeval_apply x (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) s) (P i j)⟩)
    0 1
  obtain ⟨Q01, hQ01⟩ := hmem01
  have hinl : finSumFinEquiv (Sum.inl (0 : Fin 1)) = (0 : Fin (1 + 1)) := rfl
  have hinr : finSumFinEquiv (Sum.inr (0 : Fin 1)) = (1 : Fin (1 + 1)) := rfl
  have hval (c : ℂ) :
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin (1 + 1))) (Pi.basisFun ℂ (Fin (1 + 1)))
        (starGLSymplecticFinOneRep
          (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c)) 0 1 = star c := by
    have hentry :
        ((((GLSymplecticFin.map 1 ℂ (starRingEnd ℂ))
          (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c) : GLSymplecticFin 1 ℂ) :
            GL (Fin (1 + 1)) ℂ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) 0 1 = star c := by
      rw [GLSymplecticFin.map_positiveLongRootTransvectionUnit,
        GLSymplecticFin.coe_positiveLongRootTransvectionUnit]
      simp [coe_transvectionUnit, Matrix.transvection, Matrix.single, hinl, hinr]
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    simpa [starGLSymplecticFinOneRep_apply, Matrix.mulVec_single] using hentry
  let φ : Fin (1 + 1) × Fin (1 + 1) → Polynomial ℂ := fun p ↦
    if p = (0, 0) ∨ p = (1, 1) then 1 else if p = (0, 1) then Polynomial.X else 0
  let q : Polynomial ℂ := MvPolynomial.aeval φ Q01
  have hq (c : ℂ) : q.eval c = star c := by
    have h1 : MvPolynomial.aeval x Q01
        (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c) = star c :=
      (congrFun hQ01 (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c)).trans (hval c)
    have hc : Polynomial.aeval c q =
        MvPolynomial.aeval (fun i ↦ Polynomial.aeval c (φ i)) Q01 :=
      MvPolynomial.comp_aeval_apply φ (Polynomial.aeval c) Q01
    have hp : MvPolynomial.aeval x Q01
          (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c) =
        MvPolynomial.aeval
          (fun i ↦ x i (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c)) Q01 :=
      MvPolynomial.comp_aeval_apply x
        (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c)) Q01
    have hfun : (fun i ↦ Polynomial.aeval c (φ i)) =
        (fun i ↦ x i (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c)) := by
      funext p
      rcases p with ⟨i, j⟩
      have hx : x (i, j) (GLSymplecticFin.positiveLongRootTransvectionUnit 0 c) =
          Matrix.transvection (0 : Fin (1 + 1)) (1 : Fin (1 + 1)) c i j := by
        simp [x, coe_transvectionUnit, hinl, hinr]
      rw [hx]
      fin_cases i <;> fin_cases j <;>
        simp [φ, Matrix.transvection, Matrix.single]
    have heval : Polynomial.aeval c q = q.eval c := by simp
    rw [← heval, hc, hfun, ← hp, h1]
  have hq_real (r : ℝ) : (q - Polynomial.X).eval (r : ℂ) = 0 := by
    simp [hq (r : ℂ)]
  have hq_eq : q - Polynomial.X = 0 := by
    by_contra hne
    have hfin : (Set.range (Algebra.ofId ℝ ℂ)).Finite :=
      (Polynomial.roots (q - Polynomial.X)).toFinset.finite_toSet.subset (by
        rintro _ ⟨r, rfl⟩
        simp [Polynomial.mem_roots hne, hq_real r])
    exact Set.infinite_range_of_injective Complex.ofReal_injective hfin
  have hqI : q.eval Complex.I = Complex.I := by
    have := congrArg (Polynomial.eval Complex.I) (sub_eq_zero.mp hq_eq)
    simpa using this
  have hstarI : q.eval Complex.I = -Complex.I := by
    simpa using hq Complex.I
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hstarI - hqI
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

/-- Nontrivial positive and negative witnesses for `TauCeti.IsRationalSpRep` on the `2`-dimensional
complex carrier `Fin (1 + 1) → ℂ`. -/
theorem exists_nontrivial_isRationalSpRep_and_not_isRationalSpRep :
    Nontrivial (Fin (1 + 1) → ℂ) ∧
      (∃ ρ : Representation ℂ (GLSymplecticFin 1 ℂ) (Fin (1 + 1) → ℂ), IsRationalSpRep ρ) ∧
      (∃ ρ : Representation ℂ (GLSymplecticFin 1 ℂ) (Fin (1 + 1) → ℂ), ¬ IsRationalSpRep ρ) :=
  ⟨inferInstance,
    ⟨stdGLSymplecticFinRep ℂ 1, isRationalSpRep_stdGLSymplecticFinRep 1⟩,
    ⟨starGLSymplecticFinOneRep, not_isRationalSpRep_starGLSymplecticFinOneRep⟩⟩

end RationalSymplecticTransport

/-! ### Low-rank accidental isomorphism classical Weyl dimension identities -/

section ClassicalWeylBridges

/-- Dominant weight `(μ₀, 0)` of `GL₂` corresponding to `μ` under `C₁ ≅ A₁` (`Sp₂ = SL₂`). -/
def c1ToA1DominantWeight (μ : YoungDiagram) : DominantWeight 2 :=
  ⟨![(μ.rowLen 0 : ℤ), 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Unfolding identity for `TauCeti.c1ToA1DominantWeight`. -/
theorem c1ToA1DominantWeight_def (μ : YoungDiagram) :
    (c1ToA1DominantWeight μ).1 = ![(μ.rowLen 0 : ℤ), 0] :=
  rfl

/-- The $0$-th coordinate of `TauCeti.c1ToA1DominantWeight μ` is `μ.rowLen 0`. -/
@[simp, grind =]
theorem c1ToA1DominantWeight_zero (μ : YoungDiagram) :
    (c1ToA1DominantWeight μ).1 0 = μ.rowLen 0 :=
  rfl

/-- The $1$-st coordinate of `TauCeti.c1ToA1DominantWeight μ` is `0`. -/
@[simp, grind =]
theorem c1ToA1DominantWeight_one (μ : YoungDiagram) :
    (c1ToA1DominantWeight μ).1 1 = 0 :=
  rfl

/-- Dominant weight `(2 μ₀, 0)` of `GL₂` corresponding to `μ` under the `B₁ ≅ A₁` adjoint
symmetric-square doubling (`SO₃ ≅ PGL₂`). -/
def b1ToA1DominantWeight (μ : YoungDiagram) : DominantWeight 2 :=
  ⟨![2 * (μ.rowLen 0 : ℤ), 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Unfolding identity for `TauCeti.b1ToA1DominantWeight`. -/
theorem b1ToA1DominantWeight_def (μ : YoungDiagram) :
    (b1ToA1DominantWeight μ).1 = ![2 * (μ.rowLen 0 : ℤ), 0] :=
  rfl

/-- The $0$-th coordinate of `TauCeti.b1ToA1DominantWeight μ` is `2 * μ.rowLen 0`. -/
@[simp, grind =]
theorem b1ToA1DominantWeight_zero (μ : YoungDiagram) :
    (b1ToA1DominantWeight μ).1 0 = 2 * (μ.rowLen 0 : ℤ) :=
  rfl

/-- The $1$-st coordinate of `TauCeti.b1ToA1DominantWeight μ` is `0`. -/
@[simp, grind =]
theorem b1ToA1DominantWeight_one (μ : YoungDiagram) :
    (b1ToA1DominantWeight μ).1 1 = 0 :=
  rfl

/-- `C₁ ≅ A₁` Weyl dimension identity: `symplecticWeylDimension 1 μ` equals the `GL₂` Weyl
dimension at `(μ₀, 0)` (`= μ₀ + 1`). -/
theorem symplecticWeylDimension_one_eq_weylDimension (μ : YoungDiagram) :
    symplecticWeylDimension 1 μ = weylDimension (c1ToA1DominantWeight μ) := by
  have h2 := weylDimension_fin_two (c1ToA1DominantWeight μ)
  rw [c1ToA1DominantWeight_zero, c1ToA1DominantWeight_one, sub_zero] at h2
  rw [symplecticWeylDimension_one_eq_rowLen_add_one]
  exact_mod_cast h2.symm

/-- `B₁ ≅ A₁` adjoint-doubling Weyl dimension identity: `oddOrthogonalWeylDimension 1 μ` equals
the `GL₂` Weyl dimension at `(2 μ₀, 0)` (`= 2 μ₀ + 1`). -/
theorem oddOrthogonalWeylDimension_one_eq_weylDimension (μ : YoungDiagram) :
    oddOrthogonalWeylDimension 1 μ = weylDimension (b1ToA1DominantWeight μ) := by
  have h2 := weylDimension_fin_two (b1ToA1DominantWeight μ)
  rw [b1ToA1DominantWeight_zero, b1ToA1DominantWeight_one, sub_zero] at h2
  rw [oddOrthogonalWeylDimension_one_eq_two_mul_rowLen_add_one]
  exact_mod_cast h2.symm

/-- Left `A₁` dominant weight `λ₋ = (μ₀, μ₁)` in the `D₂ ≅ A₁ × A₁` (`Spin₄ ≅ SL₂ × SL₂`)
factorization. -/
def d2LeftDominantWeight (μ : YoungDiagram) : DominantWeight 2 :=
  weightOfShape 2 μ

/-- Unfolding identity for `TauCeti.d2LeftDominantWeight`. -/
theorem d2LeftDominantWeight_def (μ : YoungDiagram) :
    d2LeftDominantWeight μ = weightOfShape 2 μ :=
  rfl

/-- The $i$-th coordinate of `TauCeti.d2LeftDominantWeight μ` is `μ.rowLen i`. -/
@[simp, grind =]
theorem d2LeftDominantWeight_apply (μ : YoungDiagram) (i : Fin 2) :
    (d2LeftDominantWeight μ).1 i = μ.rowLen i :=
  rfl

/-- Right `A₁` dominant weight `λ₊ = (μ₀ + μ₁, 0)` in the `D₂ ≅ A₁ × A₁` (`Spin₄ ≅ SL₂ × SL₂`)
factorization. -/
def d2RightDominantWeight (μ : YoungDiagram) : DominantWeight 2 :=
  ⟨![(μ.rowLen 0 : ℤ) + μ.rowLen 1, 0], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact absurd hij (by decide)
    · rfl⟩

/-- Unfolding identity for `TauCeti.d2RightDominantWeight`. -/
theorem d2RightDominantWeight_def (μ : YoungDiagram) :
    (d2RightDominantWeight μ).1 = ![(μ.rowLen 0 : ℤ) + μ.rowLen 1, 0] :=
  rfl

/-- The $0$-th coordinate of `TauCeti.d2RightDominantWeight μ` is `μ.rowLen 0 + μ.rowLen 1`. -/
@[simp, grind =]
theorem d2RightDominantWeight_zero (μ : YoungDiagram) :
    (d2RightDominantWeight μ).1 0 = (μ.rowLen 0 : ℤ) + μ.rowLen 1 :=
  rfl

/-- The $1$-st coordinate of `TauCeti.d2RightDominantWeight μ` is `0`. -/
@[simp, grind =]
theorem d2RightDominantWeight_one (μ : YoungDiagram) :
    (d2RightDominantWeight μ).1 1 = 0 :=
  rfl

/-- `D₂ ≅ A₁ × A₁` factorized Weyl dimension identity: for every Young diagram `μ`,
`evenOrthogonalWeylDimension 2 μ = weylDimension (d2LeftDominantWeight μ) *
weylDimension (d2RightDominantWeight μ)`. -/
theorem evenOrthogonalWeylDimension_two_eq_mul_weylDimension (μ : YoungDiagram) :
    evenOrthogonalWeylDimension 2 μ =
      weylDimension (d2LeftDominantWeight μ) * weylDimension (d2RightDominantWeight μ) := by
  have hle : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 zero_le_one
  have hL := weylDimension_fin_two (d2LeftDominantWeight μ)
  have hR := weylDimension_fin_two (d2RightDominantWeight μ)
  rw [d2LeftDominantWeight_apply, d2LeftDominantWeight_apply] at hL
  rw [d2RightDominantWeight_zero, d2RightDominantWeight_one, sub_zero] at hR
  rw [evenOrthogonalWeylDimension_two]
  zify [hle]
  exact (congrArg₂ (· * ·) hL hR).symm

/-- Closed-form rank-`2` symplectic (`C₂` / `Sp₄`) Weyl dimension identity:
`6 * symplecticWeylDimension 2 μ = (a + 2)(b + 1)(a - b + 1)(a + b + 3)`. -/
theorem six_mul_symplecticWeylDimension_two (μ : YoungDiagram) :
    6 * symplecticWeylDimension 2 μ =
      (μ.rowLen 0 + 2) * (μ.rowLen 1 + 1) * (μ.rowLen 0 - μ.rowLen 1 + 1) *
        (μ.rowLen 0 + μ.rowLen 1 + 3) := by
  have h := symplecticWeylDimension_mul_prod_factorial 2 μ
  have hle : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 zero_le_one
  rw [symplecticWeylDimensionNumerator_eq_prod_prod] at h
  have hr2 : range 2 = {0, 1} := by decide
  have hi0 : Ico (0 + 1) 2 = {1} := by decide
  have hi1 : Ico (1 + 1) 2 = ∅ := by decide
  rw [hr2] at h
  simp only [prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), prod_singleton,
    hi0, hi1, prod_empty, symplecticRhoShift_apply] at h
  norm_num [Nat.factorial] at h
  zify [hle]
  linear_combination h

/-- Closed-form rank-`2` odd orthogonal (`B₂` / `SO₅`) Weyl dimension identity:
`6 * oddOrthogonalWeylDimension 2 μ = (2a + 3)(2b + 1)(a - b + 1)(a + b + 2)`. -/
theorem six_mul_oddOrthogonalWeylDimension_two (μ : YoungDiagram) :
    6 * oddOrthogonalWeylDimension 2 μ =
      (2 * μ.rowLen 0 + 3) * (2 * μ.rowLen 1 + 1) * (μ.rowLen 0 - μ.rowLen 1 + 1) *
        (μ.rowLen 0 + μ.rowLen 1 + 2) := by
  have h := oddOrthogonalWeylDimension_mul_prod_factorial 2 μ
  have hle : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 zero_le_one
  rw [oddOrthogonalWeylDimensionNumerator_eq_prod_prod] at h
  have hr2 : range 2 = {0, 1} := by decide
  have hi0 : Ico (0 + 1) 2 = {1} := by decide
  have hi1 : Ico (1 + 1) 2 = ∅ := by decide
  rw [hr2] at h
  simp only [prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), prod_singleton,
    hi0, hi1, prod_empty, orthogonalRhoShift_apply] at h
  norm_num [Nat.factorial] at h
  zify [hle]
  linear_combination h

/-- Canonical two-row `Sp₄` Young diagram `(μ₀ + μ₁, μ₀ - μ₁)` associated to an `SO₅` Young
diagram `μ` under the `B₂ ≅ C₂` (`Spin₅ ≅ Sp₄`) root-system isomorphism. -/
def b2ToC2Shape (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![μ.rowLen 0 + μ.rowLen 1, μ.rowLen 0 - μ.rowLen 1]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
      · exact absurd hij (by decide)
      · rfl)

/-- Unfolding identity for `TauCeti.b2ToC2Shape`. -/
theorem b2ToC2Shape_def (μ : YoungDiagram) :
    b2ToC2Shape μ =
      YoungDiagram.ofRowLensFin ![μ.rowLen 0 + μ.rowLen 1, μ.rowLen 0 - μ.rowLen 1]
        (fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          · rfl
          · exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
          · exact absurd hij (by decide)
          · rfl) :=
  rfl

/-- Row `0` of `TauCeti.b2ToC2Shape μ` has length `μ.rowLen 0 + μ.rowLen 1`. -/
@[simp, grind =]
theorem rowLen_b2ToC2Shape_zero (μ : YoungDiagram) :
    (b2ToC2Shape μ).rowLen 0 = μ.rowLen 0 + μ.rowLen 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 0

/-- Row `1` of `TauCeti.b2ToC2Shape μ` has length `μ.rowLen 0 - μ.rowLen 1`. -/
@[simp, grind =]
theorem rowLen_b2ToC2Shape_one (μ : YoungDiagram) :
    (b2ToC2Shape μ).rowLen 1 = μ.rowLen 0 - μ.rowLen 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 1

/-- Every row `i ≥ 2` of `TauCeti.b2ToC2Shape μ` is empty. -/
@[simp, grind =]
theorem rowLen_b2ToC2Shape_of_two_le (μ : YoungDiagram) {i : ℕ} (hi : 2 ≤ i) :
    (b2ToC2Shape μ).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- The translated `Sp₄` shape `b2ToC2Shape μ` has at most `2` rows. -/
theorem colLen_zero_b2ToC2Shape_le (μ : YoungDiagram) :
    (b2ToC2Shape μ).colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Exact `B₂ ↔ C₂` (`SO₅ ↔ Sp₄`) Weyl dimension translation: for any Young diagrams `μ` and
`μtilde` with `μtilde.rowLen 0 = μ.rowLen 0 + μ.rowLen 1` and
`μtilde.rowLen 1 = μ.rowLen 0 - μ.rowLen 1`, `oddOrthogonalWeylDimension 2 μ =
symplecticWeylDimension 2 μtilde`. -/
theorem oddOrthogonalWeylDimension_two_eq_symplecticWeylDimension_two
    (μ μtilde : YoungDiagram)
    (h0 : μtilde.rowLen 0 = μ.rowLen 0 + μ.rowLen 1)
    (h1 : μtilde.rowLen 1 = μ.rowLen 0 - μ.rowLen 1) :
    oddOrthogonalWeylDimension 2 μ = symplecticWeylDimension 2 μtilde := by
  have hle : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 zero_le_one
  have hB := six_mul_oddOrthogonalWeylDimension_two μ
  have hC := six_mul_symplecticWeylDimension_two μtilde
  rw [h0, h1] at hC
  have heq : 6 * oddOrthogonalWeylDimension 2 μ = 6 * symplecticWeylDimension 2 μtilde := by
    zify [hle, show μ.rowLen 0 - μ.rowLen 1 ≤ μ.rowLen 0 + μ.rowLen 1 by omega] at hB hC ⊢
    linear_combination hB - hC
  exact Nat.eq_of_mul_eq_mul_left (by decide) heq

/-- Evaluating the rank-`2` symplectic Weyl dimension at `b2ToC2Shape μ` recovers the rank-`2` odd
orthogonal Weyl dimension at `μ`. -/
@[simp]
theorem symplecticWeylDimension_two_b2ToC2Shape (μ : YoungDiagram) :
    symplecticWeylDimension 2 (b2ToC2Shape μ) = oddOrthogonalWeylDimension 2 μ :=
  (oddOrthogonalWeylDimension_two_eq_symplecticWeylDimension_two μ (b2ToC2Shape μ)
    (rowLen_b2ToC2Shape_zero μ) (rowLen_b2ToC2Shape_one μ)).symm

/-- Dominant weight `λ_{D₃}(μ) = (μ₀ + μ₁, μ₀ - μ₂, μ₁ - μ₂, 0) ∈ DominantWeight 4` of `GL₄`
corresponding to an `SO₆` Young diagram `μ` under the `D₃ ≅ A₃` (`Spin₆ ≅ SL₄`) isomorphism. -/
def d3ToA3DominantWeight (μ : YoungDiagram) : DominantWeight 4 :=
  ⟨![(μ.rowLen 0 : ℤ) + μ.rowLen 1, (μ.rowLen 0 : ℤ) - μ.rowLen 2,
      (μ.rowLen 1 : ℤ) - μ.rowLen 2, 0],
    fun i j hij ↦ by
      have h01 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
      have h12 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by decide)
      fin_cases i <;> fin_cases j
      · rfl
      · dsimp; omega
      · dsimp; omega
      · dsimp; omega
      · exact absurd hij (by decide)
      · rfl
      · dsimp; omega
      · dsimp; omega
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · rfl
      · dsimp; omega
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · rfl⟩

/-- Unfolding identity for `TauCeti.d3ToA3DominantWeight`. -/
theorem d3ToA3DominantWeight_def (μ : YoungDiagram) :
    (d3ToA3DominantWeight μ).1 =
      ![(μ.rowLen 0 : ℤ) + μ.rowLen 1, (μ.rowLen 0 : ℤ) - μ.rowLen 2,
        (μ.rowLen 1 : ℤ) - μ.rowLen 2, 0] :=
  rfl

/-- The $0$-th coordinate of `TauCeti.d3ToA3DominantWeight μ` is `μ.rowLen 0 + μ.rowLen 1`. -/
@[simp, grind =]
theorem d3ToA3DominantWeight_zero (μ : YoungDiagram) :
    (d3ToA3DominantWeight μ).1 0 = (μ.rowLen 0 : ℤ) + μ.rowLen 1 :=
  rfl

/-- The $1$-st coordinate of `TauCeti.d3ToA3DominantWeight μ` is `μ.rowLen 0 - μ.rowLen 2`. -/
@[simp, grind =]
theorem d3ToA3DominantWeight_one (μ : YoungDiagram) :
    (d3ToA3DominantWeight μ).1 1 = (μ.rowLen 0 : ℤ) - μ.rowLen 2 :=
  rfl

/-- The $2$-nd coordinate of `TauCeti.d3ToA3DominantWeight μ` is `μ.rowLen 1 - μ.rowLen 2`. -/
@[simp, grind =]
theorem d3ToA3DominantWeight_two (μ : YoungDiagram) :
    (d3ToA3DominantWeight μ).1 2 = (μ.rowLen 1 : ℤ) - μ.rowLen 2 :=
  rfl

/-- The $3$-rd coordinate of `TauCeti.d3ToA3DominantWeight μ` is `0`. -/
@[simp, grind =]
theorem d3ToA3DominantWeight_three (μ : YoungDiagram) :
    (d3ToA3DominantWeight μ).1 3 = 0 :=
  rfl

/-- Closed-form rank-`3` even orthogonal (`D₃` / `SO₆`) Weyl dimension identity:
`12 * evenOrthogonalWeylDimension 3 μ =
(a - b + 1)(a + b + 3)(a - c + 2)(a + c + 2)(b - c + 1)(b + c + 1)`. -/
theorem twelve_mul_evenOrthogonalWeylDimension_three (μ : YoungDiagram) :
    12 * evenOrthogonalWeylDimension 3 μ =
      (μ.rowLen 0 - μ.rowLen 1 + 1) * (μ.rowLen 0 + μ.rowLen 1 + 3) *
        (μ.rowLen 0 - μ.rowLen 2 + 2) * (μ.rowLen 0 + μ.rowLen 2 + 2) *
        (μ.rowLen 1 - μ.rowLen 2 + 1) * (μ.rowLen 1 + μ.rowLen 2 + 1) := by
  have h := evenOrthogonalWeylDimension_mul_prod_add_one_mul_factorial 3 μ
  have h01 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
  have h12 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by decide)
  have h02 : μ.rowLen 2 ≤ μ.rowLen 0 := h12.trans h01
  rw [evenOrthogonalWeylDimensionNumerator_eq_prod_prod] at h
  have hr3 : range 3 = {0, 1, 2} := by decide
  have hr2 : range (3 - 1) = {0, 1} := by decide
  have hi0 : Ico (0 + 1) 3 = {1, 2} := by decide
  have hi1 : Ico (1 + 1) 3 = {2} := by decide
  have hi2 : Ico (2 + 1) 3 = ∅ := by decide
  rw [hr3, hr2] at h
  simp only [prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
    prod_singleton, hi0, hi1, hi2, prod_empty, orthogonalRhoShift_apply] at h
  norm_num [Nat.factorial] at h
  zify [h01, h12, h02]
  linear_combination h

/-- Exact `D₃ ≅ A₃` (`SO₆ ↔ SL₄`) Weyl dimension identity: for every Young diagram `μ`,
`evenOrthogonalWeylDimension 3 μ = weylDimension (d3ToA3DominantWeight μ)`. -/
theorem evenOrthogonalWeylDimension_three_eq_weylDimension (μ : YoungDiagram) :
    evenOrthogonalWeylDimension 3 μ = weylDimension (d3ToA3DominantWeight μ) := by
  have h01 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
  have h12 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by decide)
  have h02 : μ.rowLen 2 ≤ μ.rowLen 0 := h12.trans h01
  have hD := twelve_mul_evenOrthogonalWeylDimension_three μ
  have hA := weylDimension_mul_superFactorial (d3ToA3DominantWeight μ)
  have hsf : ((4 - 1).superFactorial : ℤ) = 12 := by decide
  rw [hsf, weylDimensionNumerator_eq_prod_prod] at hA
  have hu4 : (univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hj0 : Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have hj1 : Ioi (1 : Fin 4) = {2, 3} := by decide
  have hj2 : Ioi (2 : Fin 4) = {3} := by decide
  have hj3 : Ioi (3 : Fin 4) = ∅ := by decide
  rw [hu4] at hA
  simp only [prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    prod_singleton, hj0, hj1, hj2, hj3, prod_empty,
    d3ToA3DominantWeight_zero, d3ToA3DominantWeight_one, d3ToA3DominantWeight_two,
    d3ToA3DominantWeight_three] at hA
  norm_num at hA
  have heq : (12 : ℤ) * evenOrthogonalWeylDimension 3 μ =
      12 * weylDimension (d3ToA3DominantWeight μ) := by
    zify [h01, h12, h02] at hD
    linear_combination hD - hA
  exact_mod_cast mul_left_cancel₀ (by decide : (12 : ℤ) ≠ 0) heq

/-- Standard single-box Young diagram `(1)` indexing the fundamental vector representation. -/
def vectorBoxShape : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1] (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)

/-- Unfolding identity for `TauCeti.vectorBoxShape`. -/
theorem vectorBoxShape_def :
    vectorBoxShape =
      YoungDiagram.ofRowLensFin ![1] (fun i j _ ↦ by fin_cases i; fin_cases j; rfl) :=
  rfl

/-- Row `0` of `TauCeti.vectorBoxShape` has length `1`. -/
@[simp, grind =]
theorem rowLen_vectorBoxShape_zero : vectorBoxShape.rowLen 0 = 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 0

/-- Every row `i ≥ 1` of `TauCeti.vectorBoxShape` is empty. -/
@[simp, grind =]
theorem rowLen_vectorBoxShape_of_one_le {i : ℕ} (hi : 1 ≤ i) : vectorBoxShape.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Two-box single-column Young diagram `(1, 1)` indexing the traceless exterior square of `Sp₄`
corresponding to the vector representation of `SO₅` under `B₂ ≅ C₂`. -/
def twoRowColumnShape : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![1, 1] (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl)

/-- Unfolding identity for `TauCeti.twoRowColumnShape`. -/
theorem twoRowColumnShape_def :
    twoRowColumnShape =
      YoungDiagram.ofRowLensFin ![1, 1] (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> rfl) :=
  rfl

/-- Row `0` of `TauCeti.twoRowColumnShape` has length `1`. -/
@[simp, grind =]
theorem rowLen_twoRowColumnShape_zero : twoRowColumnShape.rowLen 0 = 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 0

/-- Row `1` of `TauCeti.twoRowColumnShape` has length `1`. -/
@[simp, grind =]
theorem rowLen_twoRowColumnShape_one : twoRowColumnShape.rowLen 1 = 1 :=
  YoungDiagram.rowLen_ofRowLensFin _ _ 1

/-- Every row `i ≥ 2` of `TauCeti.twoRowColumnShape` is empty. -/
@[simp, grind =]
theorem rowLen_twoRowColumnShape_of_two_le {i : ℕ} (hi : 2 ≤ i) :
    twoRowColumnShape.rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- Under the `B₂ ↔ C₂` shape map, the single-box vector shape `(1)` maps to the two-row column
shape `(1, 1)`. -/
@[simp]
theorem b2ToC2Shape_vectorBoxShape : b2ToC2Shape vectorBoxShape = twoRowColumnShape := by
  apply YoungDiagram.rowLen_injective
  funext i
  rcases i with _ | _ | i <;> simp

/-- At the vector shape `(1, 0)` of `SO₅`, `oddOrthogonalWeylDimension 2 vectorBoxShape = 5`. -/
@[simp]
theorem oddOrthogonalWeylDimension_two_vectorBoxShape :
    oddOrthogonalWeylDimension 2 vectorBoxShape = 5 := by
  have h := six_mul_oddOrthogonalWeylDimension_two vectorBoxShape
  simp only [rowLen_vectorBoxShape_zero, rowLen_vectorBoxShape_of_one_le (le_refl 1)] at h
  omega

/-- At the translated shape `(1, 1)` of `Sp₄`, `symplecticWeylDimension 2 twoRowColumnShape = 5`
(the dimension of the traceless exterior square `⋀²₀(ℂ⁴)`). -/
@[simp]
theorem symplecticWeylDimension_two_twoRowColumnShape :
    symplecticWeylDimension 2 twoRowColumnShape = 5 := by
  rw [← b2ToC2Shape_vectorBoxShape, symplecticWeylDimension_two_b2ToC2Shape,
    oddOrthogonalWeylDimension_two_vectorBoxShape]

/-- At the vector shape `(1, 0)` of `Sp₄`, `symplecticWeylDimension 2 vectorBoxShape = 4`. -/
@[simp]
theorem symplecticWeylDimension_two_vectorBoxShape :
    symplecticWeylDimension 2 vectorBoxShape = 4 := by
  have h := six_mul_symplecticWeylDimension_two vectorBoxShape
  simp only [rowLen_vectorBoxShape_zero, rowLen_vectorBoxShape_of_one_le (le_refl 1)] at h
  omega

/-- Concrete separation between the untranslated `C₂` and `B₂` dimension formulas at `(1, 0)`:
`symplecticWeylDimension 2 vectorBoxShape = 4 ≠ 5 = oddOrthogonalWeylDimension 2 vectorBoxShape`. -/
theorem symplecticWeylDimension_two_vectorBoxShape_ne_oddOrthogonalWeylDimension_two :
    symplecticWeylDimension 2 vectorBoxShape ≠ oddOrthogonalWeylDimension 2 vectorBoxShape := by
  simp

/-- At the vector shape `(1, 0, 0)` of `SO₆`,
`evenOrthogonalWeylDimension 3 vectorBoxShape = 6`. -/
@[simp]
theorem evenOrthogonalWeylDimension_three_vectorBoxShape :
    evenOrthogonalWeylDimension 3 vectorBoxShape = 6 := by
  have h := twelve_mul_evenOrthogonalWeylDimension_three vectorBoxShape
  simp only [rowLen_vectorBoxShape_zero,
    rowLen_vectorBoxShape_of_one_le (le_refl 1),
    rowLen_vectorBoxShape_of_one_le (by decide : 1 ≤ 2)] at h
  omega

/-- Under `D₃ ≅ A₃`, `d3ToA3DominantWeight vectorBoxShape = (1, 1, 0, 0)` has `GL₄` Weyl dimension
`6 = Nat.choose 4 2`, matching `evenOrthogonalWeylDimension 3 vectorBoxShape`. -/
@[simp]
theorem weylDimension_d3ToA3DominantWeight_vectorBoxShape :
    weylDimension (d3ToA3DominantWeight vectorBoxShape) = 6 := by
  rw [← evenOrthogonalWeylDimension_three_eq_weylDimension,
    evenOrthogonalWeylDimension_three_vectorBoxShape]

end ClassicalWeylBridges

end TauCeti
