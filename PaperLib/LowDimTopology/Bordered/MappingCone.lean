module

public import PaperLib.LowDimTopology.Bordered.TypeD

/-!
# Boundedness and Box-Tensor Exactness of Type `D` Mapping Cones

This module develops the mapping-cone theory for finite-generator bordered type `D` structures on
top of `TauCeti.LowDimTopology.Bordered.TypeD`, `TauCeti.Algebra.Homology.SquareZero`, and
`PaperLib.LowDimTopology.Bordered.TypeD`. It establishes block formulas for the iterated structure
coefficients of a mapping cone `cone N N' F hF hF'`, proves that mapping cones preserve boundedness,
constructs the canonical `R`-linear splitting of `(cone N N' F hF hF').boxTensor M` into
`N.boxTensor M × N'.boxTensor M` intertwining `boxTensorDifferential` with `LinearMap.mappingCone`
in characteristic two, and characterizes quasi-isomorphisms on box-tensor homology by exactness of
the mapping cone. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.TypeDStructure.coneBoxTensorEquiv`: canonical `R`-linear splitting
  `(cone N N' F hF hF').boxTensor M ≃ₗ[R] N.boxTensor M × N'.boxTensor M`.

## Main results

* `PaperLib.TypeDStructure.cone_iteratedCoeff_inr_inl`,
  `PaperLib.TypeDStructure.cone_iteratedCoeff_inr_inr`,
  `PaperLib.TypeDStructure.cone_iteratedCoeff_inl_inl`: block formulas for the iterated structure
  coefficients of `cone N N' F hF hF'`.
* `PaperLib.TypeDStructure.IsBounded.cone`: boundedness of mapping cones of bounded type `D`
  structures.
* `PaperLib.TypeDStructure.coneBoxTensorEquiv_comp_boxTensorDifferential`: characteristic-two
  intertwining of the cone box-tensor differential with `LinearMap.mappingCone`.
* `PaperLib.TypeDStructure.ker_le_range_cone_boxTensorDifferential_iff`: exactness criterion
  characterizing bijectivity of `boxTensorHomologyMap`.

## References

* R. Lipshitz, P. S. Ozsváth, and D. P. Thurston, *Bordered Heegaard Floer homology* (2018), Memoirs
  of the American Mathematical Society 254(1216), Chapter 2, §§2.3–2.4, doi:10.1090/memo/1216.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, Chapter 1, §1.5, Corollary 1.5.4,
  doi:10.1017/cbo9781139644136.

## Tags

bordered Heegaard Floer homology, type D structure, mapping cone, boundedness, box tensor product
-/

public section

namespace PaperLib.TypeDStructure

open MulOpposite TauCeti TauCeti.TypeDStructure

section MappingCone

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' : Type*} [Fintype X] [Fintype X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {F : Matrix X X' A} {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}

section ConeIterates

variable [DecidableEq X] [DecidableEq X']

/-- Paths in `cone N N' F hF hF'` starting in `X'` never reach `X`. -/
@[scoped simp]
theorem cone_iteratedCoeff_inr_inl (k : ℕ) (y : X') (x : X) :
    (cone N N' F hF hF').iteratedCoeff k (Sum.inr y) (Sum.inl x) = 0 := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [← LinearMap.id_apply (R := R) ((cone N N' F hF hF').iteratedCoeff (k + 1) _ _),
      ← PiTensorProduct.lift_tprod, lift_iteratedCoeff_succ, Fintype.sum_sum_type]
    simp [ih]

private theorem lift_cone_iteratedCoeff_inr_inr {P : Type*} [AddCommGroup P] [Module R P]
    (k : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) P) (y z : X') :
    PiTensorProduct.lift f ((cone N N' F hF hF').iteratedCoeff k (Sum.inr y) (Sum.inr z)) =
      PiTensorProduct.lift f (N'.iteratedCoeff k y z) := by
  induction k generalizing P y with
  | zero => simp
  | succ k ih =>
    rw [lift_iteratedCoeff_succ, N'.lift_iteratedCoeff_succ, Fintype.sum_sum_type]
    simp [ih]

/-- On `X' × X'`, the iterated structure coefficients of `cone N N' F hF hF'` coincide with those
of `N'`. -/
@[scoped simp]
theorem cone_iteratedCoeff_inr_inr (k : ℕ) (y z : X') :
    (cone N N' F hF hF').iteratedCoeff k (Sum.inr y) (Sum.inr z) = N'.iteratedCoeff k y z := by
  simpa using lift_cone_iteratedCoeff_inr_inr (F := F) (hF := hF) (hF' := hF') k
    (PiTensorProduct.tprod R) y z

private theorem lift_cone_iteratedCoeff_inl_inl {P : Type*} [AddCommGroup P] [Module R P]
    (k : ℕ) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) P) (x z : X) :
    PiTensorProduct.lift f ((cone N N' F hF hF').iteratedCoeff k (Sum.inl x) (Sum.inl z)) =
      PiTensorProduct.lift f (N.iteratedCoeff k x z) := by
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    rw [lift_iteratedCoeff_succ, N.lift_iteratedCoeff_succ, Fintype.sum_sum_type]
    simp [ih]

/-- On `X × X`, the iterated structure coefficients of `cone N N' F hF hF'` coincide with those
of `N`. -/
@[scoped simp]
theorem cone_iteratedCoeff_inl_inl (k : ℕ) (x z : X) :
    (cone N N' F hF hF').iteratedCoeff k (Sum.inl x) (Sum.inl z) = N.iteratedCoeff k x z := by
  simpa using lift_cone_iteratedCoeff_inl_inl (F := F) (hF := hF) (hF' := hF') k
    (PiTensorProduct.tprod R) x z

private def iterCurry {P : Type*} [AddCommGroup P] [Module R P] (m : ℕ) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ A) P →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A)
        (MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ A) P)
  | 0 =>
    { toFun f := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  | n + 1 =>
    { toFun f := ((iterCurry m n).comp f.curryLeft).uncurryLeft
      map_add' f g := by
        ext a b
        have hfg : (f + g).curryLeft (a 0) = f.curryLeft (a 0) + g.curryLeft (a 0) := by
          ext; rfl
        simp [hfg]
      map_smul' r f := by
        ext a b
        have hrf : (r • f).curryLeft (a 0) = r • f.curryLeft (a 0) := by
          ext; rfl
        simp [hrf] }

private noncomputable def evalIter {P : Type*} [AddCommGroup P] [Module R P] (m n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ A) P)
    (w : PiTensorProduct R (fun _ : Fin m ↦ A)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) P :=
  (PiTensorProduct.lift.toLinearMap.flip w).compMultilinearMap (iterCurry m n f)

private theorem evalIter_succ_curryLeft {P : Type*} [AddCommGroup P] [Module R P] (m n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + (n + 1)) ↦ A) P)
    (w : PiTensorProduct R (fun _ : Fin m ↦ A)) (a : A) :
    (evalIter m (n + 1) f w).curryLeft a = evalIter m n (f.curryLeft a) w := by
  ext b
  simp [evalIter, iterCurry]

private theorem lift_cone_iteratedCoeff_inl_inr_of_ge {m : ℕ} {z : X'}
    (hm : ∀ k, m ≤ k → ∀ y, N'.iteratedCoeff k y z = 0) (n : ℕ)
    {P : Type*} [AddCommGroup P] [Module R P]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (m + n) ↦ A) P) (x : X) :
    PiTensorProduct.lift f
        ((cone N N' F hF hF').iteratedCoeff (m + n) (Sum.inl x) (Sum.inr z)) =
      ∑ y : X, PiTensorProduct.lift
        (evalIter m n f ((cone N N' F hF hF').iteratedCoeff m (Sum.inl y) (Sum.inr z)))
        (N.iteratedCoeff n x y) := by
  induction n generalizing P x with
  | zero =>
    simp only [iteratedCoeff_zero, apply_ite, map_zero, PiTensorProduct.lift.tprod,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  | succ n ih =>
    refine Eq.trans
      ((cone N N' F hF hF').lift_iteratedCoeff_succ (m + n) f (Sum.inl x) (Sum.inr z)) ?_
    rw [Fintype.sum_sum_type]
    have h_inr : ∀ y' : X',
        (cone N N' F hF hF').iteratedCoeff (m + n) (Sum.inr y') (Sum.inr z) = 0 := fun y' ↦ by
      rw [cone_iteratedCoeff_inr_inr]
      exact hm (m + n) (Nat.le_add_right m n) y'
    simp only [cone_coeff, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, h_inr, map_zero,
      Finset.sum_const_zero, add_zero]
    simp_rw [ih (f.curryLeft _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [N.lift_iteratedCoeff_succ]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [evalIter_succ_curryLeft]

/-- **Boundedness of mapping cones**: if `N` and `N'` are bounded type `D` structures, then their
mapping cone `cone N N' F hF hF'` along any homomorphism `F` is bounded. -/
theorem IsBounded.cone (hN : N.IsBounded) (hN' : N'.IsBounded) :
    (TauCeti.TypeDStructure.cone N N' F hF hF').IsBounded := by
  obtain ⟨K₁, hK₁⟩ := N.isBounded_iff.mp hN
  obtain ⟨K₂, hK₂⟩ := N'.isBounded_iff.mp hN'
  refine (TauCeti.TypeDStructure.cone N N' F hF hF').isBounded_iff.mpr
    ⟨K₂ + K₁, fun k hk a b ↦ ?_⟩
  rcases a with x | y <;> rcases b with z | z
  · rw [cone_iteratedCoeff_inl_inl]
    exact hK₁ k (by omega) x z
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right K₂ K₁) hk)
    have hn : K₁ ≤ n := by omega
    have h := lift_cone_iteratedCoeff_inl_inr_of_ge (F := F) (hF := hF) (hF' := hF')
      (fun l hl y' ↦ hK₂ l hl y' z) n (PiTensorProduct.tprod R) x
    simpa [hK₁ n hn x] using h
  · exact cone_iteratedCoeff_inr_inl k y z
  · rw [cone_iteratedCoeff_inr_inr]
    exact hK₂ k (by omega) y z

end ConeIterates

section ConeBoxTensor

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

variable (M) in
/-- The restricted box tensor product `(cone N N' F hF hF').boxTensor M` splits canonically as
`N.boxTensor M × N'.boxTensor M` via `φ ↦ (φ ∘ Sum.inl, φ ∘ Sum.inr)`. -/
def coneBoxTensorEquiv :
    (cone N N' F hF hF').boxTensor M ≃ₗ[R] N.boxTensor M × N'.boxTensor M where
  toFun φ :=
    (⟨φ.1 ∘ Sum.inl, mem_boxTensor_iff.mpr fun x ↦ by
        simpa [cone_idem] using mem_boxTensor_iff.mp φ.2 (Sum.inl x)⟩,
      ⟨φ.1 ∘ Sum.inr, mem_boxTensor_iff.mpr fun y ↦ by
        simpa [cone_idem] using mem_boxTensor_iff.mp φ.2 (Sum.inr y)⟩)
  invFun p :=
    ⟨Sum.elim p.1.1 p.2.1, mem_boxTensor_iff.mpr fun z ↦ by
      rcases z with x | y
      · simpa [cone_idem] using mem_boxTensor_iff.mp p.1.2 x
      · simpa [cone_idem] using mem_boxTensor_iff.mp p.2.2 y⟩
  left_inv φ := Subtype.ext <| funext fun z ↦ by cases z <;> rfl
  right_inv p := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Forward action of `coneBoxTensorEquiv` restricting a box-tensor element on `X ⊕ X'` to its
`X` and `X'` components. -/
theorem coneBoxTensorEquiv_apply (φ : (cone N N' F hF hF').boxTensor M) :
    coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M φ =
      (⟨φ.1 ∘ Sum.inl, mem_boxTensor_iff.mpr fun x ↦ by
          simpa [cone_idem] using mem_boxTensor_iff.mp φ.2 (Sum.inl x)⟩,
        ⟨φ.1 ∘ Sum.inr, mem_boxTensor_iff.mpr fun y ↦ by
          simpa [cone_idem] using mem_boxTensor_iff.mp φ.2 (Sum.inr y)⟩) := by
  rfl

/-- Underlying `X`-component row vector of `coneBoxTensorEquiv M φ`. -/
@[simp]
theorem coe_coneBoxTensorEquiv_apply_fst (φ : (cone N N' F hF hF').boxTensor M) :
    ((coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M φ).1 : X → M) =
      (φ : X ⊕ X' → M) ∘ Sum.inl := by
  rfl

/-- Underlying `X'`-component row vector of `coneBoxTensorEquiv M φ`. -/
@[simp]
theorem coe_coneBoxTensorEquiv_apply_snd (φ : (cone N N' F hF hF').boxTensor M) :
    ((coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M φ).2 : X' → M) =
      (φ : X ⊕ X' → M) ∘ Sum.inr := by
  rfl

/-- Underlying row vector of `(coneBoxTensorEquiv M).symm p` given by `Sum.elim p.1 p.2`. -/
@[simp]
theorem coe_coneBoxTensorEquiv_symm_apply (p : N.boxTensor M × N'.boxTensor M) :
    ((coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M).symm p : X ⊕ X' → M) =
      Sum.elim (p.1 : X → M) (p.2 : X' → M) := by
  rfl

/-- In characteristic two, `coneBoxTensorEquiv` intertwines the box-tensor differential of
`cone N N' F hF hF'` with `LinearMap.mappingCone` of `boxTensorMap M hF`. -/
theorem coneBoxTensorEquiv_comp_boxTensorDifferential [CharP R 2] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) :
    (coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M).toLinearMap ∘ₗ
        (cone N N' F hF hF').boxTensorDifferential hι hM =
      LinearMap.mappingCone (N.boxTensorDifferential hι hM) (N'.boxTensorDifferential hι hM)
          (boxTensorMap M hF) ∘ₗ
        (coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M).toLinearMap := by
  refine LinearMap.ext fun φ ↦ Prod.ext (Subtype.ext <| funext fun x ↦ ?_)
    (Subtype.ext <| funext fun y ↦ ?_)
  · have hneg : -N.boxTensorDifferential hι hM
        (coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M φ).1 =
        N.boxTensorDifferential hι hM
          (coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M φ).1 :=
      (eq_neg_of_add_eq_zero_left (add_self_eq_zero_of_charTwo R _)).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mappingCone_apply]
    rw [hneg]
    simp only [coe_coneBoxTensorEquiv_apply_fst, coe_boxTensorDifferential_apply,
      boxDifferential_apply, cone_coeff, Pi.add_apply, Function.comp_apply,
      continuationMap_apply (R := R) (M := M) (Matrix.fromBlocks N.coeff F 0 N'.coeff),
      continuationMap_apply (R := R) (M := M) N.coeff, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, op_zero, zero_smul,
      Finset.sum_const_zero, add_zero]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mappingCone_apply,
      Submodule.coe_add, coe_coneBoxTensorEquiv_apply_fst, coe_coneBoxTensorEquiv_apply_snd,
      coe_boxTensorMap_apply, coe_boxTensorDifferential_apply, boxDifferential_apply, cone_coeff,
      Pi.add_apply, Function.comp_apply,
      continuationMap_apply (R := R) (M := M) (Matrix.fromBlocks N.coeff F 0 N'.coeff),
      continuationMap_apply (R := R) (M := M) F,
      continuationMap_apply (R := R) (M := M) N'.coeff, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
    abel

/-- **Mapping-Cone Exactness Criterion**: a type `D` homomorphism `F` induces a bijection on
box-tensor homology if and only if the box-tensor differential of `cone N N' F hF hF'` is exact
(`ker ≤ range`). -/
theorem ker_le_range_cone_boxTensorDifferential_iff [CharP R 2] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) :
    LinearMap.ker ((cone N N' F hF hF').boxTensorDifferential hι hM) ≤
        LinearMap.range ((cone N N' F hF hF').boxTensorDifferential hι hM) ↔
      Function.Bijective (boxTensorHomologyMap M hι hM ⟨hF, hF'⟩) := by
  let E := coneBoxTensorEquiv (F := F) (hF := hF) (hF' := hF') M
  let mc := LinearMap.mappingCone (N.boxTensorDifferential hι hM)
    (N'.boxTensorDifferential hι hM) (boxTensorMap M hF)
  have hcomp : (cone N N' F hF hF').boxTensorDifferential hι hM =
      E.symm.toLinearMap ∘ₗ mc ∘ₗ E.toLinearMap := by
    refine LinearMap.ext fun φ ↦ E.injective ?_
    simpa [E, mc] using congr($(coneBoxTensorEquiv_comp_boxTensorDifferential (F := F) (hF := hF)
      (hF' := hF') hι hM) φ)
  rw [hcomp, LinearEquiv.ker_comp, LinearMap.ker_comp, LinearMap.range_comp,
    LinearEquiv.range_comp, Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm,
    Submodule.comap_le_comap_iff_of_surjective E.surjective]
  exact LinearMap.ker_le_range_mappingCone_iff (boxTensorMap M hF)
    (N.boxTensorDifferential_comp_self hι hM) (N'.boxTensorDifferential_comp_self hι hM)
    (boxTensorMap_comp_boxTensorDifferential hι hM ⟨hF, hF'⟩)

end ConeBoxTensor

end MappingCone

end PaperLib.TypeDStructure
