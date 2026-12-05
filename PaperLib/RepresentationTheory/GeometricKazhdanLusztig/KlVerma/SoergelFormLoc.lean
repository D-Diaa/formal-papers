/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.SoergelForm

/-!
# Adjoints, Opposite Bimodules, and Left Frobenius Tensors

This file develops the algebraic bimodule-form machinery built on `SoergelForm`:

* **Graded Gram matrix and `R`-valued bimodule adjoints**: `gramMatrix`, `isUnit_det_gramMatrix`,
  `InvariantForm.adjoint`, `adjoint_spec`, `adjoint_unique`, and `specBilin_adjoint`.
* **Opposite bimodules and right-`R`-bilinear forms**: `GradedRBimodule.opBim`, `wallOpIso`,
  `tensorOpIso`, `bottSamelsonOpIso`, and `bsRightForm`.
* **Left Frobenius tensor `frobTensorLeft` and its left-`R`-bilinear form**: `tensorWallLeftIso`,
  `frobLeftLeftForm`, the Leibniz specialization identity `soergelAug_demazureOp_ι_mul`, and the
  short exact sequence
  `0 → leftSpec B (-1) → leftSpec (frobTensorLeft P i B) → leftSpec B (+1) → 0`.
-/

@[expose] public section

namespace SoergelBimodule

open CategoryTheory RootPairing TauCeti
open LinearMap (BilinForm)
open scoped DirectSum

universe uι uF uM uN

/-! ### Graded Gram Matrices and `R`-Valued Bimodule Adjoints -/

section Adjoint

variable {F : Type uF} {N : Type uN} [Field F] [AddCommGroup N] [Module F N]

/-- The `R`-valued Gram matrix of `ω : InvariantForm B` with respect to a finite left `R`-basis
`b` of `GradedRModule.ofBimodule B`. -/
noncomputable def gramMatrix {B : GradedRBimodule F N} {n : ℕ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (ω : InvariantForm B) : Matrix (Fin n) (Fin n) (soergelRing F N) :=
  Matrix.of fun i j ↦ ω.toFun (ofBimoduleTo (b i)) (ofBimoduleTo (b j))

theorem gramMatrix_mem {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i))
    (ω : InvariantForm B) (i j : Fin n) :
    gramMatrix b ω i j ∈ soergelGrading F N (d i + d j) :=
  ω.deg_mem (hb i) (hb j)

theorem sum_deg_eq_zero_of_specBilin_nondegenerate {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i))
    (ω : InvariantForm B) (hnd : ω.specBilin.Nondegenerate) :
    ∑ i : Fin n, d i = 0 := by
  classical
  have _ : FiniteDimensional F (leftSpec B) := Module.Finite.of_basis (leftSpecBasis b)
  have hcard : ∀ k : ℤ,
      (Finset.univ.filter fun i : Fin n ↦ d i = k).card =
      (Finset.univ.filter fun i : Fin n ↦ d i = -k).card := fun k ↦ by
    rw [← finrank_leftSpecGrading_piece_eq_card b hb k,
      ← finrank_leftSpecGrading_piece_eq_card b hb (-k)]
    have hle : ∀ m : ℤ,
        Module.finrank F ((leftSpecGrading B).piece m) ≤
        Module.finrank F ((leftSpecGrading B).piece (-m)) := fun m ↦ by
      let φ : ((leftSpecGrading B).piece m) →ₗ[F]
          Module.Dual F ((leftSpecGrading B).piece (-m)) :=
        { toFun := fun u ↦
            { toFun := fun v ↦ ω.specBilin u.1 v.1
              map_add' := fun _ _ ↦ map_add _ _ _
              map_smul' := fun c v ↦ by
                change ω.specBilin u.1 (c • v.1) = c * ω.specBilin u.1 v.1
                simp }
          map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
            change ω.specBilin (u₁.1 + u₂.1) v.1 = ω.specBilin u₁.1 v.1 + ω.specBilin u₂.1 v.1
            simp
          map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
            change ω.specBilin (c • u.1) v.1 = c * ω.specBilin u.1 v.1
            simp }
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        apply Subtype.ext
        refine hnd.1 u.1 fun w ↦ ?_
        have hsum := DirectSum.sum_support_decompose (leftSpecGrading B).piece w
        rw [← hsum, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = -m
        · subst hj
          exact LinearMap.congr_fun hu (DirectSum.decompose (leftSpecGrading B).piece w (-m))
        · exact ω.specBilin_deg_zero u.2 (DirectSum.decompose (leftSpecGrading B).piece w j).2
            (by omega)
      calc Module.finrank F ((leftSpecGrading B).piece m)
          ≤ Module.finrank F (Module.Dual F ((leftSpecGrading B).piece (-m))) :=
            LinearMap.finrank_le_finrank_of_injective hinj
        _ = Module.finrank F ((leftSpecGrading B).piece (-m)) := Subspace.dual_finrank_eq
    refine le_antisymm (hle k) ?_
    have h := hle (-k)
    rwa [neg_neg] at h
  let S : Finset ℤ := Finset.univ.image d
  have h1 : ∑ i : Fin n, d i =
      ∑ k ∈ S, ((Finset.univ.filter fun i : Fin n ↦ d i = k).card : ℤ) * k := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := d)
      (fun i _ ↦ Finset.mem_image_of_mem d (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
  let T : Finset ℤ := S ∪ S.image Neg.neg
  have hmemT : ∀ k ∈ T, -k ∈ T := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with hS | hNS
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS)
    · rcases Finset.mem_image.mp hNS with ⟨m, hm, rfl⟩
      rw [neg_neg]; exact Finset.mem_union_left _ hm
  have h2 : ∑ k ∈ S, ((Finset.univ.filter fun i : Fin n ↦ d i = k).card : ℤ) * k =
      ∑ k ∈ T, ((Finset.univ.filter fun i : Fin n ↦ d i = k).card : ℤ) * k := by
    refine Finset.sum_subset Finset.subset_union_left fun k _ hkS ↦ ?_
    have hemp : (Finset.univ.filter fun i : Fin n ↦ d i = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hdi ↦
        hkS (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hdi⟩)
    simp [hemp]
  have hneg : ∑ k ∈ T, ((Finset.univ.filter fun i : Fin n ↦ d i = k).card : ℤ) * k =
      -(∑ k ∈ T, ((Finset.univ.filter fun i : Fin n ↦ d i = k).card : ℤ) * k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ -k) hmemT (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, hmemT k hk, neg_neg k⟩) (fun k _ ↦ by rw [hcard k]; ring)
  omega

theorem det_gramMatrix_mem_zero {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i))
    (ω : InvariantForm B) (hnd : ω.specBilin.Nondegenerate) :
    (gramMatrix b ω).det ∈ soergelGrading F N 0 := by
  classical
  have hd0 := sum_deg_eq_zero_of_specBilin_nondegenerate b hb ω hnd
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, gramMatrix b ω (σ i) i) ∈ soergelGrading F N (∑ i ∈ s, (d (σ i) + d i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact SetLike.GradedOne.one_mem (A := soergelGrading F N)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) (gramMatrix_mem b hb ω (σ a) a) ih
  have hsum : ∑ i : Fin n, (d (σ i) + d i) = 0 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ d, hd0, add_zero]
  have hmem : (∏ i : Fin n, gramMatrix b ω (σ i) i) ∈ soergelGrading F N 0 := by
    simpa [hsum] using hprod Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
  · rw [h1]; simpa using hmem
  · rw [hm1]; simpa using Submodule.neg_mem _ hmem

theorem isUnit_det_gramMatrix {B : GradedRBimodule F N} {n : ℕ} {d : Fin n → ℤ}
    (b : Module.Basis (Fin n) (soergelRing F N) (GradedRModule.ofBimodule B))
    (hb : ∀ i, b i ∈ (GradedRModule.ofBimodule B).piece (d i))
    (ω : InvariantForm B) (hnd : ω.specBilin.Nondegenerate) :
    IsUnit (gramMatrix b ω).det := by
  have h0 := det_gramMatrix_mem_zero b hb ω hnd
  have heq := algebraMap_soergelAug_of_mem_zero F N h0
  rw [← heq]
  refine IsUnit.map (algebraMap F (soergelRing F N)) (isUnit_iff_ne_zero.mpr ?_)
  let G₀ : Matrix (Fin n) (Fin n) F := (gramMatrix b ω).map (soergelAug F N)
  have hinj : Function.Injective G₀.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let x : leftSpec B := ∑ j : Fin n, v j • leftSpecBasis b j
    have hx0 : x = 0 := hnd.2 x fun y ↦ by
      let c := (leftSpecBasis b).repr y
      rw [← (leftSpecBasis b).sum_repr y]
      have hL : ω.specBilin (∑ i : Fin n, c i • leftSpecBasis b i) x =
          ∑ i : Fin n, c i * ω.specBilin (leftSpecBasis b i) x := by
        simp [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [hL]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ω.specBilin (leftSpecBasis b i) x = G₀.mulVecLin v i := by
        dsimp only [x, G₀]
        rw [map_sum, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, leftSpecBasis_apply, leftSpecBasis_apply,
          InvariantForm.specBilin_mk, Matrix.map_apply, gramMatrix, Matrix.of_apply, mul_comm]
      rw [hi, hv, Pi.zero_apply, mul_zero]
    ext j
    have h1 := congrArg (fun z ↦ (leftSpecBasis b).repr z j) hx0
    simp only [x, map_sum, Finset.sum_apply', map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
    rw [Finset.sum_eq_single j] at h1
    · simpa [Finsupp.single_eq_same] using h1
    · intro i _ hij; simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsurj : Function.Surjective G₀.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofBijective G₀.mulVecLin ⟨hinj, hsurj⟩
  let H : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : H * G₀ = 1 := by
    ext i j
    have h1 : (H * G₀).mulVec (Pi.single j 1) i =
        (1 : Matrix (Fin n) (Fin n) F).mulVec (Pi.single j 1) i := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (e (Pi.single j 1)) i = _
      rw [Matrix.toLin'_toMatrix']
      exact congrFun (e.symm_apply_apply (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h1
  intro hdet
  have hdet' : G₀.det = 0 := by
    have hm := RingHom.map_det (soergelAug F N).toRingHom (gramMatrix b ω)
    change soergelAug F N (gramMatrix b ω).det = G₀.det at hm
    rw [← hm, hdet]
  have h10 : (1 : F) = 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, hdet', mul_zero] at this
    exact this.symm
  exact one_ne_zero h10

private theorem toFun_sum_left {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (u : α → B) (z : B) :
    ω.toFun (∑ p ∈ s, u p) z = ∑ p ∈ s, ω.toFun (u p) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ω.zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ω.add_left, ih]

private theorem toFun_sum_right {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (x : B) (u : α → B) :
    ω.toFun x (∑ p ∈ s, u p) = ∑ p ∈ s, ω.toFun x (u p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ω.zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ω.add_right, ih]

private theorem toFun_sum_lsmul_right {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (x : B) (c : α → soergelRing F N) (v : α → B) :
    ω.toFun x (∑ j ∈ s, B.lsmul (c j) (v j)) = ∑ j ∈ s, c j * ω.toFun x (v j) := by
  rw [toFun_sum_right]; exact Finset.sum_congr rfl fun j _ ↦ ω.lsmul_right _ _ _

private theorem toFun_sum_lsmul_left {B : GradedRBimodule F N} (ω : InvariantForm B)
    {α : Type*} (s : Finset α) (c : α → soergelRing F N) (v : α → B) (y : B) :
    ω.toFun (∑ j ∈ s, B.lsmul (c j) (v j)) y = ∑ j ∈ s, c j * ω.toFun (v j) y := by
  rw [toFun_sum_left]; exact Finset.sum_congr rfl fun j _ ↦ ω.lsmul_left _ _ _

theorem eq_zero_of_toFun_eq_zero_of_isGradedFree {B : GradedRBimodule F N}
    (hfree : (GradedRModule.ofBimodule B).IsGradedFree)
    (ω : InvariantForm B) (hnd : ω.specBilin.Nondegenerate) {x : B}
    (hx : ∀ y : B, ω.toFun y x = 0) : x = 0 := by
  obtain ⟨n, d, b, hb⟩ := hfree
  have hunit := isUnit_det_gramMatrix b hb ω hnd
  let G : Matrix (Fin n) (Fin n) (soergelRing F N) := gramMatrix b ω
  have hmul : G.mulVec (b.repr (toOfBimodule x)) = 0 := by
    ext i
    have hsum : x = ∑ j : Fin n, B.lsmul (b.repr (toOfBimodule x) j) (ofBimoduleTo (b j)) :=
      (b.sum_repr (toOfBimodule x)).symm
    have h0 : ω.toFun (ofBimoduleTo (b i))
        (∑ j : Fin n, B.lsmul (b.repr (toOfBimodule x) j) (ofBimoduleTo (b j))) = 0 := by
      rw [← hsum]; exact hx (ofBimoduleTo (b i))
    rw [toFun_sum_lsmul_right] at h0
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h0]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvec0 : (b.repr (toOfBimodule x) : Fin n → soergelRing F N) = 0 := by
    have := congrArg (G⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hrepr0 : b.repr (toOfBimodule x) = b.repr (0 : GradedRModule.ofBimodule B) := by
    ext j; simpa using congrFun hvec0 j
  exact b.repr.injective hrepr0

/-- Underlying function of the `R`-valued bimodule adjoint computed via `gramMatrix`. -/
noncomputable def adjointFun {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) (y : B₂) : B₁ :=
  let n := hfree₁.choose
  let b := hfree₁.choose_spec.choose_spec.choose
  let G := gramMatrix b ω₁
  ∑ j : Fin n, B₁.lsmul
    ((G⁻¹.mulVec fun i ↦ ω₂.toFun (f (ofBimoduleTo (b i))) y) j) (ofBimoduleTo (b j))

theorem adjointFun_spec {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) (x : B₁) (y : B₂) :
    ω₁.toFun x (adjointFun hfree₁ ω₁ ω₂ f y) = ω₂.toFun (f x) y := by
  let n := hfree₁.choose
  let b := hfree₁.choose_spec.choose_spec.choose
  let hb := hfree₁.choose_spec.choose_spec.choose_spec
  let G := gramMatrix b ω₁
  have hunit : IsUnit G.det := isUnit_det_gramMatrix b hb ω₁ hnd₁
  have hbasis : ∀ i : Fin n,
      ω₁.toFun (ofBimoduleTo (b i)) (adjointFun hfree₁ ω₁ ω₂ f y) =
        ω₂.toFun (f (ofBimoduleTo (b i))) y := fun i ↦ by
    dsimp only [adjointFun]
    rw [toFun_sum_lsmul_right]
    have hG : (∑ j : Fin n, (G⁻¹.mulVec fun k ↦ ω₂.toFun (f (ofBimoduleTo (b k))) y) j *
          ω₁.toFun (ofBimoduleTo (b i)) (ofBimoduleTo (b j))) =
        (G.mulVec (G⁻¹.mulVec fun k ↦ ω₂.toFun (f (ofBimoduleTo (b k))) y)) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
  have hxsum : x = ∑ i : Fin n, B₁.lsmul (b.repr (toOfBimodule x) i) (ofBimoduleTo (b i)) :=
    (b.sum_repr (toOfBimodule x)).symm
  conv_lhs => rw [hxsum]
  conv_rhs => rw [hxsum]
  rw [toFun_sum_lsmul_left]
  have hfx : f (∑ i : Fin n, B₁.lsmul (b.repr (toOfBimodule x) i) (ofBimoduleTo (b i))) =
      ∑ i : Fin n, B₂.lsmul (b.repr (toOfBimodule x) i) (f (ofBimoduleTo (b i))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ f.map_lsmul _ _
  rw [hfx, toFun_sum_lsmul_left]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hbasis i]

/-- The unique degree-`0` `(R, R)`-bimodule adjoint `f* : B₂ ⟶ B₁` of `f : B₁ ⟶ B₂` with respect
to nondegenerate invariant forms `ω₁` on `B₁` and `ω₂` on `B₂`. -/
noncomputable def InvariantForm.adjoint {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) : B₂ ⟶ B₁ where
  toLinearMap :=
    { toFun := adjointFun hfree₁ ω₁ ω₂ f
      map_add' := fun y₁ y₂ ↦ by
        rw [← sub_eq_zero]
        refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
        rw [sub_eq_add_neg, ω₁.add_right, ω₁.neg_right, ω₁.add_right,
          adjointFun_spec hfree₁ ω₁ hnd₁, adjointFun_spec hfree₁ ω₁ hnd₁,
          adjointFun_spec hfree₁ ω₁ hnd₁, ω₂.add_right, add_neg_cancel]
      map_smul' := fun c y ↦ by
        rw [← sub_eq_zero]
        refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
        rw [sub_eq_add_neg, ω₁.add_right, ω₁.neg_right, RingHom.id_apply, ω₁.smul_right,
          adjointFun_spec hfree₁ ω₁ hnd₁, adjointFun_spec hfree₁ ω₁ hnd₁, ω₂.smul_right,
          add_neg_cancel] }
  map_lsmul' := fun r y ↦ by
    rw [← sub_eq_zero]
    refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
    change ω₁.toFun x (adjointFun hfree₁ ω₁ ω₂ f (B₂.lsmul r y) -
      B₁.lsmul r (adjointFun hfree₁ ω₁ ω₂ f y)) = 0
    rw [sub_eq_add_neg, ω₁.add_right, ω₁.neg_right, ω₁.lsmul_right,
      adjointFun_spec hfree₁ ω₁ hnd₁, adjointFun_spec hfree₁ ω₁ hnd₁, ω₂.lsmul_right,
      add_neg_cancel]
  map_rsmul' := fun y r ↦ by
    rw [← sub_eq_zero]
    refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
    change ω₁.toFun x (adjointFun hfree₁ ω₁ ω₂ f (B₂.rsmul y r) -
      B₁.rsmul (adjointFun hfree₁ ω₁ ω₂ f y) r) = 0
    rw [sub_eq_add_neg, ω₁.add_right, ω₁.neg_right, ← ω₁.rsmul_adj,
      adjointFun_spec hfree₁ ω₁ hnd₁, adjointFun_spec hfree₁ ω₁ hnd₁, f.map_rsmul,
      ω₂.rsmul_adj, add_neg_cancel]
  map_piece' := fun {k y} hy ↦ by
    classical
    set ay := adjointFun hfree₁ ω₁ ω₂ f y
    have hcomp : ∀ m : ℤ, m ≠ k →
        (DirectSum.decompose B₁.grading.piece ay m : B₁) = 0 := fun m hmk ↦ by
      refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
      conv_lhs => rw [← DirectSum.sum_support_decompose B₁.grading.piece x]
      rw [toFun_sum_left]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      let xp : B₁ := DirectSum.decompose B₁.grading.piece x p
      have hxp : xp ∈ B₁.piece p := (DirectSum.decompose B₁.grading.piece x p).2
      have htot : ω₁.toFun xp ay ∈ soergelGrading F N (p + k) := by
        rw [adjointFun_spec hfree₁ ω₁ hnd₁]; exact ω₂.deg_mem (f.map_piece hxp) hy
      have hproj := congrArg
        (fun r ↦ (DirectSum.decompose (soergelInternalGrading F N).piece r (p + m) :
          soergelRing F N))
        (by rw [← toFun_sum_right, DirectSum.sum_support_decompose] :
          ∑ q ∈ (DirectSum.decompose B₁.grading.piece ay).support,
            ω₁.toFun xp (DirectSum.decompose B₁.grading.piece ay q : B₁) = ω₁.toFun xp ay)
      have hrhs : (DirectSum.decompose (soergelInternalGrading F N).piece
          (ω₁.toFun xp ay) (p + m) : soergelRing F N) = 0 :=
        DirectSum.decompose_of_mem_ne (soergelInternalGrading F N).piece
          (by rwa [soergelInternalGrading_piece]) (by omega)
      rw [hrhs, decompose_finset_sum_val (soergelInternalGrading F N)] at hproj
      by_cases hm : m ∈ (DirectSum.decompose B₁.grading.piece ay).support
      · rw [Finset.sum_eq_single m] at hproj
        · rwa [DirectSum.decompose_of_mem_same (soergelInternalGrading F N).piece
            (by rw [soergelInternalGrading_piece]
                exact ω₁.deg_mem hxp (DirectSum.decompose B₁.grading.piece ay m).2)] at hproj
        · intro q _ hqm
          exact DirectSum.decompose_of_mem_ne (soergelInternalGrading F N).piece
            (by rw [soergelInternalGrading_piece]
                exact ω₁.deg_mem hxp (DirectSum.decompose B₁.grading.piece ay q).2) (by omega)
        · intro h; exact absurd hm h
      · have hz : DirectSum.decompose B₁.grading.piece ay m = 0 := by
          simpa [DFinsupp.mem_support_iff] using hm
        rw [hz, Submodule.coe_zero, ω₁.zero_right]
    have hsum := DirectSum.sum_support_decompose B₁.grading.piece ay
    have heq : ay = (DirectSum.decompose B₁.grading.piece ay k : B₁) := by
      conv_lhs => rw [← hsum]
      by_cases hk : k ∈ (DirectSum.decompose B₁.grading.piece ay).support
      · exact Finset.sum_eq_single k (fun m _ hmk ↦ hcomp m hmk) (fun h ↦ absurd hk h)
      · rw [Finset.sum_eq_zero fun m hm ↦ hcomp m (fun h ↦ hk (h ▸ hm))]
        have hz : DirectSum.decompose B₁.grading.piece ay k = 0 := by
          simpa [DFinsupp.mem_support_iff] using hk
        rw [hz, Submodule.coe_zero]
    change ay ∈ B₁.piece k
    rw [heq]; exact (DirectSum.decompose B₁.grading.piece ay k).2

theorem InvariantForm.adjoint_spec {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) (x : B₁) (y : B₂) :
    ω₁.toFun x (InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f y) = ω₂.toFun (f x) y :=
  adjointFun_spec hfree₁ ω₁ hnd₁ ω₂ f x y

theorem InvariantForm.adjoint_unique {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) {g : B₂ ⟶ B₁}
    (hg : ∀ x y, ω₁.toFun x (g y) = ω₂.toFun (f x) y) :
    g = InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f := by
  refine GradedRBimoduleHom.hom_ext fun y ↦ ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_toFun_eq_zero_of_isGradedFree hfree₁ ω₁ hnd₁ fun x ↦ ?_
  rw [sub_eq_add_neg, ω₁.add_right, ω₁.neg_right, hg x y,
    InvariantForm.adjoint_spec hfree₁ ω₁ hnd₁ ω₂ f x y, add_neg_cancel]

theorem InvariantForm.specBilin_adjoint {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (f : B₁ ⟶ B₂) (u : leftSpec B₁) (v : leftSpec B₂) :
    ω₁.specBilin u (leftSpecMap (InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f) v) =
      ω₂.specBilin (leftSpecMap f u) v := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective B₁ u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective B₂ v
  simp only [leftSpecMap_mk, InvariantForm.specBilin_mk]
  exact congrArg (soergelAug F N) (InvariantForm.adjoint_spec hfree₁ ω₁ hnd₁ ω₂ f x y)

theorem InvariantForm.adjoint_id {B : GradedRBimodule F N}
    (hfree : (GradedRModule.ofBimodule B).IsGradedFree)
    (ω : InvariantForm B) (hnd : ω.specBilin.Nondegenerate) :
    InvariantForm.adjoint hfree ω hnd ω (𝟙 B) = 𝟙 B :=
  (InvariantForm.adjoint_unique hfree ω hnd ω (𝟙 B) fun _ _ ↦ rfl).symm

theorem InvariantForm.adjoint_comp {B₁ B₂ B₃ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (hfree₂ : (GradedRModule.ofBimodule B₂).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (hnd₂ : ω₂.specBilin.Nondegenerate)
    (ω₃ : InvariantForm B₃) (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₃ (f ≫ g) =
      InvariantForm.adjoint hfree₂ ω₂ hnd₂ ω₃ g ≫
        InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f :=
  (InvariantForm.adjoint_unique hfree₁ ω₁ hnd₁ ω₃ (f ≫ g) fun x z ↦ by
    change ω₁.toFun x (InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f
        (InvariantForm.adjoint hfree₂ ω₂ hnd₂ ω₃ g z)) = ω₃.toFun (g (f x)) z
    rw [InvariantForm.adjoint_spec, InvariantForm.adjoint_spec]).symm

theorem InvariantForm.adjoint_adjoint {B₁ B₂ : GradedRBimodule F N}
    (hfree₁ : (GradedRModule.ofBimodule B₁).IsGradedFree)
    (hfree₂ : (GradedRModule.ofBimodule B₂).IsGradedFree)
    (ω₁ : InvariantForm B₁) (hnd₁ : ω₁.specBilin.Nondegenerate)
    (ω₂ : InvariantForm B₂) (hnd₂ : ω₂.specBilin.Nondegenerate) (f : B₁ ⟶ B₂) :
    InvariantForm.adjoint hfree₂ ω₂ hnd₂ ω₁
      (InvariantForm.adjoint hfree₁ ω₁ hnd₁ ω₂ f) = f :=
  (InvariantForm.adjoint_unique hfree₂ ω₂ hnd₂ ω₁ _ fun y x ↦ by
    rw [ω₂.symm y (f x), ← InvariantForm.adjoint_spec hfree₁ ω₁ hnd₁ ω₂ f x y, ω₁.symm]).symm

end Adjoint

/-! ### Opposite Bimodules and Right-`R`-Bilinear Forms -/

section OpBimodule

variable {F : Type uF} {N : Type uN} [Field F] [AddCommGroup N] [Module F N]

/-- The opposite graded `(R, R)`-bimodule `B.opBim`, obtained by swapping the left and right
`R`-actions (valid since `R = soergelRing F N` is commutative). -/
def GradedRBimodule.opBim (B : GradedRBimodule F N) : GradedRBimodule F N where
  carrier := B.carrier
  addCommGroup := B.addCommGroup
  moduleF := B.moduleF
  leftModule := B.rightModule
  rightModule := B.leftModule
  lsmul_rsmul r s x := (B.lsmul_rsmul s r x).symm
  lsmul_algebraMap := B.rsmul_algebraMap
  rsmul_algebraMap := B.lsmul_algebraMap
  grading := B.grading
  lsmul_mem {p q r x} hr hx := by
    have h := B.rsmul_mem hr hx; rwa [add_comm q p] at h
  rsmul_mem {p q r x} hr hx := by
    have h := B.lsmul_mem hr hx; rwa [add_comm p q] at h

/-- Coerce an element of `B` into `B.opBim`. -/
def toOp {B : GradedRBimodule F N} (x : B) : B.opBim := x

/-- Coerce an element of `B.opBim` back into `B`. -/
def ofOp {B : GradedRBimodule F N} (x : B.opBim) : B := x

@[simp] theorem ofOp_toOp {B : GradedRBimodule F N} (x : B) : ofOp (toOp x) = x := rfl

@[simp] theorem toOp_ofOp {B : GradedRBimodule F N} (x : B.opBim) : toOp (ofOp x) = x := rfl

@[simp] theorem opBim_lsmul {B : GradedRBimodule F N} (r : soergelRing F N) (x : B.opBim) :
    B.opBim.lsmul r x = toOp (B.rsmul (ofOp x) r) := rfl

@[simp] theorem opBim_rsmul {B : GradedRBimodule F N} (x : B.opBim) (r : soergelRing F N) :
    B.opBim.rsmul x r = toOp (B.lsmul r (ofOp x)) := rfl

@[simp] theorem opBim_opBim (B : GradedRBimodule F N) : B.opBim.opBim = B := rfl

/-- Opposite morphism `opBimHom f : B.opBim ⟶ C.opBim`. -/
def opBimHom {B C : GradedRBimodule F N} (f : B ⟶ C) : B.opBim ⟶ C.opBim where
  toLinearMap := f.toLinearMap
  map_lsmul' r x := f.map_rsmul' x r
  map_rsmul' x r := f.map_lsmul' r x
  map_piece' hx := f.map_piece' hx

@[simp] theorem opBimHom_apply {B C : GradedRBimodule F N} (f : B ⟶ C) (x : B.opBim) :
    opBimHom f x = toOp (f (ofOp x)) := rfl

/-- Opposite isomorphism `opBimIso e : B.opBim ≅ C.opBim`. -/
def opBimIso {B C : GradedRBimodule F N} (e : B ≅ C) : B.opBim ≅ C.opBim where
  hom := opBimHom e.hom
  inv := opBimHom e.inv
  hom_inv_id := GradedRBimoduleHom.hom_ext fun x ↦
    congrArg (fun g : B ⟶ B ↦ toOp (g (ofOp x))) e.hom_inv_id
  inv_hom_id := GradedRBimoduleHom.hom_ext fun y ↦
    congrArg (fun g : C ⟶ C ↦ toOp (g (ofOp y))) e.inv_hom_id

section
variable (F N)

/-- Canonical isomorphism `(regularBimodule F N).opBim ≅ regularBimodule F N`. -/
noncomputable def regularOpIso : (regularBimodule F N).opBim ≅ regularBimodule F N where
  hom :=
    { toLinearMap := LinearMap.id
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun hx ↦ hx }
  inv :=
    { toLinearMap := LinearMap.id
      map_lsmul' := fun _ _ ↦ rfl
      map_rsmul' := fun _ _ ↦ rfl
      map_piece' := fun hx ↦ hx }
  hom_inv_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl
  inv_hom_id := GradedRBimoduleHom.hom_ext fun _ ↦ rfl

end

/-- Canonical isomorphism `(tensorBimodule B C).opBim ≅ tensorBimodule C.opBim B.opBim`. -/
noncomputable def tensorOpIso (B C : GradedRBimodule F N) :
    (tensorBimodule B C).opBim ≅ tensorBimodule C.opBim B.opBim := by
  let swapHom : ∀ (X Y : GradedRBimodule F N),
      (tensorBimodule X Y).opBim ⟶ tensorBimodule Y.opBim X.opBim := fun X Y ↦
    opBimHom <|
      tensorLift (B := X) (C := Y) (D := (tensorBimodule Y.opBim X.opBim).opBim)
        { toFun := fun x ↦
            { toFun := fun y ↦ toOp (tmul Y.opBim X.opBim (toOp y) (toOp x))
              map_add' := fun y₁ y₂ ↦ tmul_add_left Y.opBim X.opBim (toOp y₁) (toOp y₂) (toOp x)
              map_smul' := fun c y ↦ tmul_smul_left Y.opBim X.opBim c (toOp y) (toOp x) }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦
            tmul_add_right Y.opBim X.opBim (toOp y) (toOp x₁) (toOp x₂)
          map_smul' := fun c x ↦ LinearMap.ext fun y ↦
            tmul_smul_right Y.opBim X.opBim (toOp y) c (toOp x) }
        (fun x r y ↦ (tmul_rsmul Y.opBim X.opBim (toOp y) r (toOp x)).symm)
        (fun r x y ↦ (rsmul_tmul Y.opBim X.opBim (toOp y) (toOp x) r).symm)
        (fun x y r ↦ (lsmul_tmul Y.opBim X.opBim r (toOp y) (toOp x)).symm)
        (fun {p q x y} hx hy ↦ by
          have h := tmul_mem_piece Y.opBim X.opBim hy hx; rwa [add_comm q p] at h)
  exact
    { hom := swapHom B C
      inv := opBimHom (swapHom C.opBim B.opBim)
      hom_inv_id := by
        have h : opBimHom (swapHom B C ≫ opBimHom (swapHom C.opBim B.opBim)) =
            𝟙 (tensorBimodule B C) := tensorBimodule_hom_ext fun _ _ ↦ rfl
        exact GradedRBimoduleHom.hom_ext fun x ↦
          congrArg (fun g : tensorBimodule B C ⟶ tensorBimodule B C ↦ toOp (g (ofOp x))) h
      inv_hom_id := tensorBimodule_hom_ext fun _ _ ↦ rfl }

@[simp]
theorem tensorOpIso_hom_tmul (B C : GradedRBimodule F N) (b : B) (c : C) :
    (tensorOpIso B C).hom (toOp (tmul B C b c)) = tmul C.opBim B.opBim (toOp c) (toOp b) := rfl

section WallOp

variable {ι : Type uι} {M : Type uM} [AddCommGroup M] [Module F M] [CharZero F]
  (P : RootPairing ι F M N)

private theorem demazureOp_mul_right_decomp' (i : ι) (r s : soergelRing F N) :
    (demazureOp P i).demazure (r * s) =
      (demazureOp P i).demazure (r * halfCoroot P i) * (demazureOp P i).demazure s +
        (demazureOp P i).demazure r * (demazureOp P i).demazure (s * halfCoroot P i) := by
  have hr := frobenius_decomp P i r
  have h1 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i (r * halfCoroot P i)) s
  have h2 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i r) (halfCoroot P i * s)
  conv_lhs => rw [hr, add_mul, map_add, mul_assoc, h1, h2]
  rw [mul_comm (halfCoroot P i) s]

private theorem demazureOp_mul_halfCoroot_decomp' (i : ι) (r s : soergelRing F N) :
    (demazureOp P i).demazure (r * s * halfCoroot P i) =
      (demazureOp P i).demazure (r * halfCoroot P i) *
          (demazureOp P i).demazure (s * halfCoroot P i) +
        (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * (demazureOp P i).demazure s) := by
  have hr := frobenius_decomp P i r
  have h1 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i (r * halfCoroot P i)) (s * halfCoroot P i)
  have h2 := demazureOp_mul_of_mem_invariants P i
    (demazureOp_mem_invariants P i r) (halfCoroot P i ^ 2 * s)
  have h3 := demazureOp_mul_of_mem_invariants P i
    (by rw [sq]; exact halfCoroot_sq_mem_invariants P i :
      halfCoroot P i ^ 2 ∈ invariantsSubalgebra P i) s
  conv_lhs =>
    rw [hr, add_mul, add_mul, map_add, mul_assoc ((demazureOp P i).demazure (r * halfCoroot P i)),
      show (demazureOp P i).demazure r * halfCoroot P i * s * halfCoroot P i =
        (demazureOp P i).demazure r * (halfCoroot P i ^ 2 * s) by ring, h1, h2, h3]

/-- The swap involution identifying `(wallBimodule P i).opBim ≅ wallBimodule P i`
(corresponding to `a ⊗ b ↦ b ⊗ a` on `R ⊗_{R^{s_i}} R(1)`). -/
noncomputable def wallOpIso (i : ι) : (wallBimodule P i).opBim ≅ wallBimodule P i := by
  let σFun : wallBimodule P i → wallBimodule P i := fun p ↦
    let f₁ : soergelRing F N := regToRing (frobRightFst P p)
    let f₂ : soergelRing F N := regToRing (frobRightSnd P p)
    frobRightMk P i
      (ringToReg ((demazureOp P i).demazure (f₁ * halfCoroot P i) +
        (demazureOp P i).demazure (f₂ * halfCoroot P i) * halfCoroot P i))
      (ringToReg ((demazureOp P i).demazure f₁ +
        (demazureOp P i).demazure f₂ * halfCoroot P i))
  have hσ_invol : ∀ p : wallBimodule P i, σFun (σFun p) = p := fun p ↦ by
    let f₁ : soergelRing F N := regToRing (frobRightFst P p)
    let f₂ : soergelRing F N := regToRing (frobRightSnd P p)
    have hA₁ := frobenius_decomp_unique P i
      (demazureOp_mem_invariants P i (f₁ * halfCoroot P i))
      (demazureOp_mem_invariants P i (f₂ * halfCoroot P i))
    have hA₂ := frobenius_decomp_unique P i
      (demazureOp_mem_invariants P i f₁)
      (demazureOp_mem_invariants P i f₂)
    refine Prod.ext ?_ ?_
    · change (demazureOp P i).demazure (((demazureOp P i).demazure (f₁ * halfCoroot P i) +
          (demazureOp P i).demazure (f₂ * halfCoroot P i) * halfCoroot P i) * halfCoroot P i) +
        (demazureOp P i).demazure (((demazureOp P i).demazure f₁ +
          (demazureOp P i).demazure f₂ * halfCoroot P i) * halfCoroot P i) * halfCoroot P i = f₁
      rw [hA₁.2, hA₂.2]; exact (frobenius_decomp P i f₁).symm
    · change (demazureOp P i).demazure ((demazureOp P i).demazure (f₁ * halfCoroot P i) +
          (demazureOp P i).demazure (f₂ * halfCoroot P i) * halfCoroot P i) +
        (demazureOp P i).demazure ((demazureOp P i).demazure f₁ +
          (demazureOp P i).demazure f₂ * halfCoroot P i) * halfCoroot P i = f₂
      rw [hA₁.1, hA₂.1]; exact (frobenius_decomp P i f₂).symm
  have hσ_rsmul : ∀ (r : soergelRing F N) (p : wallBimodule P i),
      σFun ((wallBimodule P i).lsmul r p) = (wallBimodule P i).rsmul (σFun p) r := fun r p ↦ by
    let f₁ : soergelRing F N := regToRing (frobRightFst P p)
    let f₂ : soergelRing F N := regToRing (frobRightSnd P p)
    refine Prod.ext ?_ ?_
    · have h : (demazureOp P i).demazure (r * f₁ * halfCoroot P i) +
          (demazureOp P i).demazure (r * f₂ * halfCoroot P i) * halfCoroot P i =
        (demazureOp P i).demazure (r * halfCoroot P i) *
          ((demazureOp P i).demazure (f₁ * halfCoroot P i) +
            (demazureOp P i).demazure (f₂ * halfCoroot P i) * halfCoroot P i) +
        (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) *
          ((demazureOp P i).demazure f₁ + (demazureOp P i).demazure f₂ * halfCoroot P i) := by
        rw [demazureOp_mul_halfCoroot_decomp' P i r f₁, demazureOp_mul_halfCoroot_decomp' P i r f₂]
        ring
      exact h
    · have h : (demazureOp P i).demazure (r * f₁) +
          (demazureOp P i).demazure (r * f₂) * halfCoroot P i =
        (demazureOp P i).demazure r *
          ((demazureOp P i).demazure (f₁ * halfCoroot P i) +
            (demazureOp P i).demazure (f₂ * halfCoroot P i) * halfCoroot P i) +
        (demazureOp P i).demazure (r * halfCoroot P i) *
          ((demazureOp P i).demazure f₁ + (demazureOp P i).demazure f₂ * halfCoroot P i) := by
        rw [demazureOp_mul_right_decomp' P i r f₁, demazureOp_mul_right_decomp' P i r f₂]
        ring
      exact h
  have hσ_lsmul : ∀ (r : soergelRing F N) (p : wallBimodule P i),
      σFun ((wallBimodule P i).rsmul p r) = (wallBimodule P i).lsmul r (σFun p) := fun r p ↦ by
    have h := congrArg σFun (hσ_rsmul r (σFun p))
    rw [hσ_invol, hσ_invol] at h; exact h.symm
  let σHom : (wallBimodule P i).opBim ⟶ wallBimodule P i :=
    { toLinearMap :=
        { toFun := fun p ↦ σFun (ofOp p)
          map_add' := fun p q ↦ Prod.ext
            (by set a₁ := regToRing (frobRightFst P (ofOp p))
                set a₂ := regToRing (frobRightSnd P (ofOp p))
                set b₁ := regToRing (frobRightFst P (ofOp q))
                set b₂ := regToRing (frobRightSnd P (ofOp q))
                change ((demazureOp P i).demazure ((a₁ + b₁) * halfCoroot P i) +
                  (demazureOp P i).demazure ((a₂ + b₂) * halfCoroot P i) * halfCoroot P i :
                    soergelRing F N) =
                  ((demazureOp P i).demazure (a₁ * halfCoroot P i) +
                    (demazureOp P i).demazure (a₂ * halfCoroot P i) * halfCoroot P i) +
                  ((demazureOp P i).demazure (b₁ * halfCoroot P i) +
                    (demazureOp P i).demazure (b₂ * halfCoroot P i) * halfCoroot P i)
                rw [add_mul, add_mul, map_add, map_add, add_mul]; ring)
            (by set a₁ := regToRing (frobRightFst P (ofOp p))
                set a₂ := regToRing (frobRightSnd P (ofOp p))
                set b₁ := regToRing (frobRightFst P (ofOp q))
                set b₂ := regToRing (frobRightSnd P (ofOp q))
                change ((demazureOp P i).demazure (a₁ + b₁) +
                  (demazureOp P i).demazure (a₂ + b₂) * halfCoroot P i : soergelRing F N) =
                  ((demazureOp P i).demazure a₁ + (demazureOp P i).demazure a₂ * halfCoroot P i) +
                  ((demazureOp P i).demazure b₁ + (demazureOp P i).demazure b₂ * halfCoroot P i)
                rw [map_add, map_add, add_mul]; ring)
          map_smul' := fun c p ↦ Prod.ext
            (by set a₁ := regToRing (frobRightFst P (ofOp p))
                set a₂ := regToRing (frobRightSnd P (ofOp p))
                change ((demazureOp P i).demazure ((c • a₁) * halfCoroot P i) +
                  (demazureOp P i).demazure ((c • a₂) * halfCoroot P i) * halfCoroot P i :
                    soergelRing F N) =
                  c • ((demazureOp P i).demazure (a₁ * halfCoroot P i) +
                    (demazureOp P i).demazure (a₂ * halfCoroot P i) * halfCoroot P i)
                rw [smul_mul_assoc, smul_mul_assoc, demazureOp_smul, demazureOp_smul,
                  smul_mul_assoc, ← smul_add])
            (by set a₁ := regToRing (frobRightFst P (ofOp p))
                set a₂ := regToRing (frobRightSnd P (ofOp p))
                change ((demazureOp P i).demazure (c • a₁) +
                  (demazureOp P i).demazure (c • a₂) * halfCoroot P i : soergelRing F N) =
                  c • ((demazureOp P i).demazure a₁ + (demazureOp P i).demazure a₂ * halfCoroot P i)
                rw [demazureOp_smul, demazureOp_smul, smul_mul_assoc, ← smul_add]) }
      map_lsmul' := fun r p ↦ hσ_lsmul r (ofOp p)
      map_rsmul' := fun p r ↦ hσ_rsmul r (ofOp p)
      map_piece' := fun {k p} hp ↦ by
        have hp' := (frob_piece_iff P (regularBimodule F N) i k (ofOp p)).mp hp
        have h1 : regToRing (frobRightFst P (ofOp p)) ∈ soergelGrading F N (k + 1) :=
          mem_regularBimodule_piece_iff.mp hp'.1
        have h2 : regToRing (frobRightSnd P (ofOp p)) ∈ soergelGrading F N (k + -1) :=
          mem_regularBimodule_piece_iff.mp hp'.2
        have hΛ := halfCoroot_mem_soergelGrading_two P i
        refine (frob_piece_iff P (regularBimodule F N) i k _).mpr ⟨?_, ?_⟩
        · refine mem_regularBimodule_piece_iff.mpr (Submodule.add_mem _ ?_ ?_)
          · have h := demazureOp_mem_soergelGrading P i
              (SetLike.GradedMul.mul_mem (A := soergelGrading F N) h1 hΛ)
            rwa [show k + 1 + 2 - 2 = k + 1 by omega] at h
          · have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N)
              (demazureOp_mem_soergelGrading P i
                (SetLike.GradedMul.mul_mem (A := soergelGrading F N) h2 hΛ)) hΛ
            rwa [show k + -1 + 2 - 2 + 2 = k + 1 by omega] at h
        · refine mem_regularBimodule_piece_iff.mpr (Submodule.add_mem _ ?_ ?_)
          · have h := demazureOp_mem_soergelGrading P i h1
            rwa [show k + 1 - 2 = k + -1 by omega] at h
          · have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N)
              (demazureOp_mem_soergelGrading P i h2) hΛ
            rwa [show k + -1 - 2 + 2 = k + -1 by omega] at h }
  exact
    { hom := σHom
      inv := opBimHom σHom
      hom_inv_id := GradedRBimoduleHom.hom_ext fun p ↦ hσ_invol (ofOp p)
      inv_hom_id := GradedRBimoduleHom.hom_ext fun p ↦ hσ_invol p }

/-- Canonical isomorphism `(bottSamelson P b l).opBim ≅ bottSamelson P b l.reverse`. -/
noncomputable def bottSamelsonOpIso (b : P.Base) :
    (l : List b.support) → (bottSamelson P b l).opBim ≅ bottSamelson P b l.reverse
  | [] => regularOpIso F N
  | i :: l =>
    (tensorOpIso (bottSamelson P b l) (wallBimodule P i.1)).trans <|
      (tensorIso (wallOpIso P i.1) (bottSamelsonOpIso b l)).trans <|
        (tensorIso (tensorLeftUnitor (wallBimodule P i.1)).symm
          (Iso.refl (bottSamelson P b l.reverse))).trans <|
          (bottSamelsonAppendIso P b [i] l.reverse).trans <|
            eqToIso (congrArg (bottSamelson P b) (List.reverse_cons).symm)

/-- Canonical right-`R`-bilinear invariant form on `bottSamelson P b l`, defined as an
`InvariantForm` on `(bottSamelson P b l).opBim` via `bottSamelsonOpIso`. -/
noncomputable def bsRightForm (b : P.Base) (l : List b.support) :
    InvariantForm (bottSamelson P b l).opBim :=
  (InvariantForm.bottSamelsonForm P b l.reverse).pullback (bottSamelsonOpIso P b l).hom

theorem bsRightForm_specBilin_nondegenerate (b : P.Base) (l : List b.support) :
    (bsRightForm P b l).specBilin.Nondegenerate := by
  have hnd := InvariantForm.bottSamelsonForm_specBilin_nondegenerate P b l.reverse
  let e := leftSpecEquiv (bottSamelsonOpIso P b l)
  refine ⟨fun u hu ↦ e.injective ?_, fun u hu ↦ e.injective ?_⟩
  · rw [map_zero]; refine hnd.1 (e u) fun w ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    change (InvariantForm.bottSamelsonForm P b l.reverse).specBilin
      (leftSpecMap (bottSamelsonOpIso P b l).hom u)
      (leftSpecMap (bottSamelsonOpIso P b l).hom v) = 0
    rw [← InvariantForm.specBilin_pullback]; exact hu v
  · rw [map_zero]; refine hnd.2 (e u) fun w ↦ ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    change (InvariantForm.bottSamelsonForm P b l.reverse).specBilin
      (leftSpecMap (bottSamelsonOpIso P b l).hom v)
      (leftSpecMap (bottSamelsonOpIso P b l).hom u) = 0
    rw [← InvariantForm.specBilin_pullback]; exact hu v

end WallOp

end OpBimodule

/-! ### Left Frobenius Tensor `frobTensorLeft`, Exact Sequence, and Leibniz Formula -/

section FrobLeft

variable {ι : Type uι} {F : Type uF} {M : Type uM} {N : Type uN}
  [Field F] [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N] [CharZero F]
  (P : RootPairing ι F M N)

/-- Explicit left wall-crossing bimodule `B_i ⊗_R B ≅ (frobTensorRight P B.opBim i).opBim`. -/
noncomputable def frobTensorLeft (i : ι) (B : GradedRBimodule F N) : GradedRBimodule F N :=
  (frobTensorRight P B.opBim i).opBim

/-- Pair constructor into `frobTensorLeft P i B` representing `1 ⊗ a + Λ_i ⊗ b`. -/
noncomputable def frobLeftMk {B : GradedRBimodule F N} (i : ι) (a b : B) :
    frobTensorLeft P i B :=
  toOp (frobRightMk P i (toOp a) (toOp b))

/-- First projection from `frobTensorLeft P i B`. -/
noncomputable def frobLeftFst {B : GradedRBimodule F N} {i : ι} (x : frobTensorLeft P i B) : B :=
  ofOp (frobRightFst P (ofOp x))

/-- Second projection from `frobTensorLeft P i B`. -/
noncomputable def frobLeftSnd {B : GradedRBimodule F N} {i : ι} (x : frobTensorLeft P i B) : B :=
  ofOp (frobRightSnd P (ofOp x))

@[simp] theorem frobLeftFst_mk {B : GradedRBimodule F N} (i : ι) (a b : B) :
    frobLeftFst P (frobLeftMk P i a b) = a := rfl

@[simp] theorem frobLeftSnd_mk {B : GradedRBimodule F N} (i : ι) (a b : B) :
    frobLeftSnd P (frobLeftMk P i a b) = b := rfl

theorem frobLeft_piece_iff {B : GradedRBimodule F N} (i : ι) (k : ℤ)
    (x : frobTensorLeft P i B) :
    x ∈ (frobTensorLeft P i B).piece k ↔
      frobLeftFst P x ∈ B.piece (k + 1) ∧ frobLeftSnd P x ∈ B.piece (k + -1) :=
  frob_piece_iff P B.opBim i k (ofOp x)

theorem frobLeft_lsmul_inv {B : GradedRBimodule F N} (i : ι) (x : frobTensorLeft P i B)
    {z : soergelRing F N} (hz : z ∈ invariantsSubalgebra P i) :
    (frobTensorLeft P i B).lsmul z x =
      frobLeftMk P i (B.lsmul z (frobLeftFst P x)) (B.lsmul z (frobLeftSnd P x)) :=
  frob_rsmul_inv P B.opBim i (ofOp x) hz

theorem frobLeft_lsmul_halfCoroot {B : GradedRBimodule F N} (i : ι) (a b : B) :
    (frobTensorLeft P i B).lsmul (halfCoroot P i) (frobLeftMk P i a b) =
      frobLeftMk P i (B.lsmul (halfCoroot P i ^ 2) b) a := by
  have h0 : (demazureOp P i).demazure (halfCoroot P i * halfCoroot P i) = 0 :=
    demazureOp_eq_zero_of_mem_invariants P i (halfCoroot_sq_mem_invariants P i)
  have h1 : (demazureOp P i).demazure (halfCoroot P i) = 1 := demazureOp_halfCoroot P i
  refine Prod.ext ?_ ?_
  · change B.lsmul ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) a +
        B.lsmul (halfCoroot P i ^ 2 * (demazureOp P i).demazure (halfCoroot P i)) b =
      B.lsmul (halfCoroot P i ^ 2) b
    rw [h0, h1, B.lsmul_zero, zero_add, mul_one]
  · change B.lsmul ((demazureOp P i).demazure (halfCoroot P i)) a +
        B.lsmul ((demazureOp P i).demazure (halfCoroot P i * halfCoroot P i)) b = a
    rw [h0, h1, B.lsmul_one, B.lsmul_zero, add_zero]

/-- Canonical isomorphism `B_i ⊗_R B ≅ frobTensorLeft P i B`. -/
noncomputable def tensorWallLeftIso (i : ι) (B : GradedRBimodule F N) :
    tensorBimodule (wallBimodule P i) B ≅ frobTensorLeft P i B :=
  opBimIso <|
    (tensorOpIso (wallBimodule P i) B).trans <|
      (tensorIso (Iso.refl B.opBim) (wallOpIso P i)).trans <|
        tensorWallRightIso P B.opBim i

/-- Canonical left-`R`-bilinear invariant form on `frobTensorLeft P i B` induced by `ω` on `B`:
`((x₁, x₂), (y₁, y₂)) ↦ ∂_i(ω x₁ y₁) + Λ_i ∂_i(ω x₁ y₂ + ω x₂ y₁) + Λ_i^2 ∂_i(ω x₂ y₂)`. -/
noncomputable def InvariantForm.frobLeftLeftForm {B : GradedRBimodule F N} (i : ι)
    (ω : InvariantForm B) : InvariantForm (frobTensorLeft P i B) where
  toFun x y :=
    (demazureOp P i).demazure (ω.toFun (frobLeftFst P x) (frobLeftFst P y)) +
    halfCoroot P i * (demazureOp P i).demazure
      (ω.toFun (frobLeftFst P x) (frobLeftSnd P y) +
       ω.toFun (frobLeftSnd P x) (frobLeftFst P y)) +
    halfCoroot P i ^ 2 * (demazureOp P i).demazure (ω.toFun (frobLeftSnd P x) (frobLeftSnd P y))
  add_left x₁ x₂ y := by
    change (demazureOp P i).demazure (ω.toFun (frobLeftFst P x₁ + frobLeftFst P x₂) _) +
      halfCoroot P i * (demazureOp P i).demazure
        (ω.toFun (frobLeftFst P x₁ + frobLeftFst P x₂) _ +
         ω.toFun (frobLeftSnd P x₁ + frobLeftSnd P x₂) _) +
      halfCoroot P i ^ 2 * (demazureOp P i).demazure
        (ω.toFun (frobLeftSnd P x₁ + frobLeftSnd P x₂) _) = _
    simp only [ω.add_left, map_add, mul_add]; ring
  lsmul_left r x y := by
    set A := (demazureOp P i).demazure (r * halfCoroot P i)
    set C := (demazureOp P i).demazure r
    have hA : A ∈ invariantsSubalgebra P i := demazureOp_mem_invariants P i _
    have hC : C ∈ invariantsSubalgebra P i := demazureOp_mem_invariants P i _
    have hΛ2C : halfCoroot P i ^ 2 * C ∈ invariantsSubalgebra P i :=
      (invariantsSubalgebra P i).mul_mem (by rw [sq]; exact halfCoroot_sq_mem_invariants P i) hC
    have hr : r = A + C * halfCoroot P i := frobenius_decomp P i r
    change (demazureOp P i).demazure
        (ω.toFun (B.lsmul A (frobLeftFst P x) + B.lsmul (halfCoroot P i ^ 2 * C) (frobLeftSnd P x))
          (frobLeftFst P y)) +
      halfCoroot P i * (demazureOp P i).demazure
        (ω.toFun (B.lsmul A (frobLeftFst P x) + B.lsmul (halfCoroot P i ^ 2 * C) (frobLeftSnd P x))
          (frobLeftSnd P y) +
         ω.toFun (B.lsmul C (frobLeftFst P x) + B.lsmul A (frobLeftSnd P x))
          (frobLeftFst P y)) +
      halfCoroot P i ^ 2 * (demazureOp P i).demazure
        (ω.toFun (B.lsmul C (frobLeftFst P x) + B.lsmul A (frobLeftSnd P x))
          (frobLeftSnd P y)) = _
    simp only [ω.add_left, ω.lsmul_left, map_add, demazureOp_mul_of_mem_invariants P i hA,
      demazureOp_mul_of_mem_invariants P i hC, demazureOp_mul_of_mem_invariants P i hΛ2C]
    rw [hr]; ring
  symm x y := by
    rw [ω.symm (frobLeftFst P x) (frobLeftFst P y), ω.symm (frobLeftSnd P x) (frobLeftSnd P y),
      ω.symm (frobLeftFst P x) (frobLeftSnd P y), ω.symm (frobLeftSnd P x) (frobLeftFst P y),
      add_comm (ω.toFun (frobLeftSnd P y) (frobLeftFst P x))]
  rsmul_adj r x y := by
    change (demazureOp P i).demazure (ω.toFun (B.rsmul (frobLeftFst P x) r) (frobLeftFst P y)) +
      halfCoroot P i * (demazureOp P i).demazure
        (ω.toFun (B.rsmul (frobLeftFst P x) r) (frobLeftSnd P y) +
         ω.toFun (B.rsmul (frobLeftSnd P x) r) (frobLeftFst P y)) +
      halfCoroot P i ^ 2 * (demazureOp P i).demazure
        (ω.toFun (B.rsmul (frobLeftSnd P x) r) (frobLeftSnd P y)) = _
    simp only [ω.rsmul_adj]; rfl
  deg_mem {p q x y} hx hy := by
    have hx' := (frobLeft_piece_iff P i p x).mp hx
    have hy' := (frobLeft_piece_iff P i q y).mp hy
    have hΛ := halfCoroot_mem_soergelGrading_two P i
    have hΛ2 : halfCoroot P i ^ 2 ∈ soergelGrading F N 4 := by
      rw [sq]; exact SetLike.GradedMul.mul_mem (A := soergelGrading F N) hΛ hΛ
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · have h := demazureOp_mem_soergelGrading P i (ω.deg_mem hx'.1 hy'.1)
      rwa [show p + 1 + (q + 1) - 2 = p + q by omega] at h
    · have h1 : ω.toFun (frobLeftFst P x) (frobLeftSnd P y) ∈ soergelGrading F N (p + q) := by
        have h := ω.deg_mem hx'.1 hy'.2; rwa [show p + 1 + (q + -1) = p + q by omega] at h
      have h2 : ω.toFun (frobLeftSnd P x) (frobLeftFst P y) ∈ soergelGrading F N (p + q) := by
        have h := ω.deg_mem hx'.2 hy'.1; rwa [show p + -1 + (q + 1) = p + q by omega] at h
      have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N) hΛ
        (demazureOp_mem_soergelGrading P i (Submodule.add_mem _ h1 h2))
      rwa [show 2 + (p + q - 2) = p + q by omega] at h
    · have h := SetLike.GradedMul.mul_mem (A := soergelGrading F N) hΛ2
        (demazureOp_mem_soergelGrading P i (ω.deg_mem hx'.2 hy'.2))
      rwa [show 4 + (p + -1 + (q + -1) - 2) = p + q by omega] at h

/-- **Leibniz specialization identity**: `ev_0(∂_i(ι y * r)) = ⟨α_i, y⟩ * ev_0(r)`. -/
theorem soergelAug_demazureOp_ι_mul (i : ι) (y : N) (r : soergelRing F N) :
    soergelAug F N ((demazureOp P i).demazure (SymmetricAlgebra.ι F N y * r)) =
      P.root' i y * soergelAug F N r := by
  rw [(demazureOp P i).demazure_mul, demazureOp_ι P i y, demazureOp_s_eq, weylAlgEquiv_ι,
    weylCoweightEquiv_ofIdx, map_add, map_mul, map_mul,
    show soergelAug F N (SymmetricAlgebra.ι F N (P.coreflection i y)) = 0 from
      mem_soergelAugIdeal_iff.mp (ι_mem_soergelAugIdeal _),
    zero_mul, add_zero, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem soergelAug_demazureOp_halfCoroot_mul (i : ι) (r : soergelRing F N) :
    soergelAug F N ((demazureOp P i).demazure (halfCoroot P i * r)) = soergelAug F N r := by
  rw [halfCoroot_eq, soergelAug_demazureOp_ι_mul, map_smul, smul_eq_mul, P.root_coroot_two,
    inv_mul_cancel₀ two_ne_zero, one_mul]

omit [CharZero F] in
private theorem soergelAug_halfCoroot (i : ι) : soergelAug F N (halfCoroot P i) = 0 :=
  mem_soergelAugIdeal_iff.mp (mem_soergelAugIdeal_of_pos (by norm_num : (0 : ℤ) < 2)
    (halfCoroot_mem_soergelGrading_two P i))

private theorem soergelAug_demazureOp_mul_halfCoroot_eq_zero (i : ι) {r : soergelRing F N}
    (hr : r ∈ soergelAugIdeal F N) :
    (demazureOp P i).demazure (r * halfCoroot P i) ∈ soergelAugIdeal F N := by
  rw [mem_soergelAugIdeal_iff]
  have h := congrArg (soergelAug F N) (frobenius_decomp P i r)
  rw [mem_soergelAugIdeal_iff.mp hr, map_add, map_mul (soergelAug F N),
    soergelAug_halfCoroot P i, mul_zero, add_zero] at h
  exact h.symm

omit [CharZero F] in
private theorem halfCoroot_sq_mul_mem_augIdeal (i : ι) (s : soergelRing F N) :
    halfCoroot P i ^ 2 * s ∈ soergelAugIdeal F N := by
  rw [mem_soergelAugIdeal_iff, map_mul, map_pow, soergelAug_halfCoroot P i,
    zero_pow (by norm_num), zero_mul]

theorem InvariantForm.frobLeftLeftForm_specBilin_mk {B : GradedRBimodule F N} (i : ι)
    (ω : InvariantForm B) (x y : frobTensorLeft P i B) :
    (ω.frobLeftLeftForm P i).specBilin (leftSpecMk _ x) (leftSpecMk _ y) =
      soergelAug F N ((demazureOp P i).demazure (ω.toFun (frobLeftFst P x) (frobLeftFst P y))) := by
  simp [InvariantForm.specBilin_mk, InvariantForm.frobLeftLeftForm, soergelAug_halfCoroot P i]

theorem InvariantForm.frobLeftLeftForm_specBilin_lsmul_ι {B : GradedRBimodule F N} (i : ι)
    (ω : InvariantForm B) (y : N) (a₁ a₂ : B) :
    (ω.frobLeftLeftForm P i).specBilin
        (leftSpecMk _ (frobLeftMk P i (B.lsmul (SymmetricAlgebra.ι F N y) a₁) 0))
        (leftSpecMk _ (frobLeftMk P i a₂ 0)) =
      P.root' i y * ω.specBilin (leftSpecMk B a₁) (leftSpecMk B a₂) := by
  rw [InvariantForm.frobLeftLeftForm_specBilin_mk, frobLeftFst_mk, frobLeftFst_mk,
    ω.lsmul_left, soergelAug_demazureOp_ι_mul, InvariantForm.specBilin_mk]

/-- Exact-sequence injection `leftSpec B (-1) ↪ leftSpec (frobTensorLeft P i B)` sending
`mk a ↦ mk (Λ_i · a, 0)`. -/
noncomputable def frobLeftUnit (i : ι) (B : GradedRBimodule F N) :
    leftSpec B →ₗ[F] leftSpec (frobTensorLeft P i B) :=
  (leftAugSub B).liftQ
    { toFun := fun a ↦ leftSpecMk (frobTensorLeft P i B)
        (frobLeftMk P i (B.lsmul (halfCoroot P i) a) 0)
      map_add' := fun a₁ a₂ ↦ by
        rw [B.lsmul_add, show frobLeftMk P i (B.lsmul (halfCoroot P i) a₁ +
            B.lsmul (halfCoroot P i) a₂) 0 =
            frobLeftMk P i (B.lsmul (halfCoroot P i) a₁) 0 +
            frobLeftMk P i (B.lsmul (halfCoroot P i) a₂) 0 from
          Prod.ext rfl (by change (0 : B) = 0 + 0; exact (add_zero 0).symm), map_add]
      map_smul' := fun c a ↦ by
        have hsm : B.lsmul (halfCoroot P i) (c • a) = c • B.lsmul (halfCoroot P i) a := by
          rw [← B.lsmul_algebraMap' c a, ← B.lsmul_mul, mul_comm, B.lsmul_mul, B.lsmul_algebraMap']
        rw [hsm, show frobLeftMk P i (c • B.lsmul (halfCoroot P i) a) 0 =
            c • frobLeftMk P i (B.lsmul (halfCoroot P i) a) 0 from
          Prod.ext rfl (by change (0 : B) = c • 0; exact (smul_zero c).symm), map_smul]; rfl }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, hr, z, rfl⟩
        set A := (demazureOp P i).demazure (r * halfCoroot P i)
        set C := (demazureOp P i).demazure r
        have hΛ2C_inv : halfCoroot P i ^ 2 * C ∈ invariantsSubalgebra P i :=
          (invariantsSubalgebra P i).mul_mem (by rw [sq]; exact halfCoroot_sq_mem_invariants P i)
            (demazureOp_mem_invariants P i _)
        have heq : frobLeftMk P i (B.lsmul (halfCoroot P i) (B.lsmul r z)) 0 =
            (frobTensorLeft P i B).lsmul A (frobLeftMk P i (B.lsmul (halfCoroot P i) z) 0) +
            (frobTensorLeft P i B).lsmul (halfCoroot P i ^ 2 * C) (frobLeftMk P i z 0) := by
          rw [frobLeft_lsmul_inv P i _ (demazureOp_mem_invariants P i _),
            frobLeft_lsmul_inv P i _ hΛ2C_inv]
          refine Prod.ext ?_ ?_
          · change B.lsmul (halfCoroot P i) (B.lsmul r z) =
              B.lsmul A (B.lsmul (halfCoroot P i) z) + B.lsmul (halfCoroot P i ^ 2 * C) z
            rw [← B.lsmul_mul, ← B.lsmul_mul, ← B.add_lsmul]
            congr 1; conv_lhs => rw [frobenius_decomp P i r]
            ring
          · change (0 : B) = B.lsmul A 0 + B.lsmul (halfCoroot P i ^ 2 * C) 0
            rw [B.lsmul_zero_right, B.lsmul_zero_right, add_zero]
        change leftSpecMk (frobTensorLeft P i B)
          (frobLeftMk P i (B.lsmul (halfCoroot P i) (B.lsmul r z)) 0) = 0
        rw [heq, leftSpecMk_eq_zero_iff]
        exact Submodule.add_mem _
          (mem_leftAugSub_lsmul (soergelAug_demazureOp_mul_halfCoroot_eq_zero P i hr) _)
          (mem_leftAugSub_lsmul (halfCoroot_sq_mul_mem_augIdeal P i C) _)
      | zero => exact map_zero _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | smul c _ _ ih => rw [map_smul, ih, smul_zero]

@[simp]
theorem frobLeftUnit_mk (i : ι) (B : GradedRBimodule F N) (a : B) :
    frobLeftUnit P i B (leftSpecMk B a) =
      leftSpecMk (frobTensorLeft P i B) (frobLeftMk P i (B.lsmul (halfCoroot P i) a) 0) := rfl

/-- Exact-sequence surjection `leftSpec (frobTensorLeft P i B) ↠ leftSpec B (+1)` sending
`mk (a, b) ↦ mk a`. -/
noncomputable def frobLeftCounit (i : ι) (B : GradedRBimodule F N) :
    leftSpec (frobTensorLeft P i B) →ₗ[F] leftSpec B :=
  (leftAugSub (frobTensorLeft P i B)).liftQ
    { toFun := fun x ↦ leftSpecMk B (frobLeftFst P x)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, hr, z, rfl⟩
        change leftSpecMk B (B.lsmul ((demazureOp P i).demazure (r * halfCoroot P i))
            (frobLeftFst P z) +
          B.lsmul (halfCoroot P i ^ 2 * (demazureOp P i).demazure r) (frobLeftSnd P z)) = 0
        rw [leftSpecMk_eq_zero_iff]
        exact Submodule.add_mem _
          (mem_leftAugSub_lsmul (soergelAug_demazureOp_mul_halfCoroot_eq_zero P i hr) _)
          (mem_leftAugSub_lsmul (halfCoroot_sq_mul_mem_augIdeal P i _) _)
      | zero => exact map_zero _
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
      | smul c _ _ ih => rw [map_smul, ih, smul_zero]

@[simp]
theorem frobLeftCounit_mk (i : ι) (B : GradedRBimodule F N) (x : frobTensorLeft P i B) :
    frobLeftCounit P i B (leftSpecMk (frobTensorLeft P i B) x) =
      leftSpecMk B (frobLeftFst P x) := rfl

theorem frobLeftCounit_surjective (i : ι) (B : GradedRBimodule F N) :
    Function.Surjective (frobLeftCounit P i B) := fun v ↦ by
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B v
  exact ⟨leftSpecMk (frobTensorLeft P i B) (frobLeftMk P i a 0), rfl⟩

theorem frobLeftUnit_mem_piece (i : ι) (B : GradedRBimodule F N) {m : ℤ} {u : leftSpec B}
    (hu : u ∈ (leftSpecGrading B).piece (m - 1)) :
    frobLeftUnit P i B u ∈ (leftSpecGrading (frobTensorLeft P i B)).piece m := by
  obtain ⟨a, ha, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hu
  change leftSpecMk (frobTensorLeft P i B) (frobLeftMk P i (B.lsmul (halfCoroot P i) a) 0) ∈ _
  refine leftSpecMk_mem_piece ((frobLeft_piece_iff P i m _).mpr ⟨?_, ?_⟩)
  · rw [frobLeftFst_mk]
    have h := B.lsmul_mem (halfCoroot_mem_soergelGrading_two P i) ha
    rwa [show 2 + (m - 1) = m + 1 by omega] at h
  · rw [frobLeftSnd_mk]; exact Submodule.zero_mem _

theorem frobLeftCounit_mem_piece (i : ι) (B : GradedRBimodule F N) {m : ℤ}
    {v : leftSpec (frobTensorLeft P i B)}
    (hv : v ∈ (leftSpecGrading (frobTensorLeft P i B)).piece m) :
    frobLeftCounit P i B v ∈ (leftSpecGrading B).piece (m + 1) := by
  obtain ⟨x, hx, rfl⟩ := mem_leftSpecGrading_piece_iff.mp hv
  exact leftSpecMk_mem_piece ((frobLeft_piece_iff P i m x).mp hx).1

theorem frobLeftUnit_rsmul (i : ι) (B : GradedRBimodule F N) (r : soergelRing F N)
    (u : leftSpec B) :
    frobLeftUnit P i B (leftSpecRsmul B r u) =
      leftSpecRsmul (frobTensorLeft P i B) r (frobLeftUnit P i B u) := by
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B u
  simp only [leftSpecRsmul_mk, frobLeftUnit_mk]
  congr 1
  refine Prod.ext ?_ ?_
  · change B.lsmul (halfCoroot P i) (B.rsmul a r) = B.rsmul (B.lsmul (halfCoroot P i) a) r
    exact B.lsmul_rsmul_comm (halfCoroot P i) r a
  · change (0 : B) = B.rsmul 0 r; exact (B.rsmul_zero_left r).symm

theorem frobLeftCounit_rsmul (i : ι) (B : GradedRBimodule F N) (r : soergelRing F N)
    (v : leftSpec (frobTensorLeft P i B)) :
    frobLeftCounit P i B (leftSpecRsmul (frobTensorLeft P i B) r v) =
      leftSpecRsmul B r (frobLeftCounit P i B v) := by
  obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorLeft P i B) v; rfl

theorem frobLeftUnit_range_eq_ker_counit (i : ι) (B : GradedRBimodule F N) :
    LinearMap.range (frobLeftUnit P i B) = LinearMap.ker (frobLeftCounit P i B) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨a, rfl⟩ := leftSpecMk_surjective B u
    rw [LinearMap.mem_ker, frobLeftUnit_mk, frobLeftCounit_mk, frobLeftFst_mk,
      leftSpecMk_eq_zero_iff]
    exact mem_leftAugSub_lsmul
      (mem_soergelAugIdeal_of_pos (by norm_num) (halfCoroot_mem_soergelGrading_two P i)) a
  · intro v hv
    obtain ⟨x, rfl⟩ := leftSpecMk_surjective (frobTensorLeft P i B) v
    rw [LinearMap.mem_ker, frobLeftCounit_mk, leftSpecMk_eq_zero_iff] at hv
    have hkill2 : leftSpecMk (frobTensorLeft P i B) (frobLeftMk P i 0 (frobLeftSnd P x)) = 0 := by
      rw [leftSpecMk_eq_zero_iff, show frobLeftMk P i 0 (frobLeftSnd P x) =
          (frobTensorLeft P i B).lsmul (halfCoroot P i) (frobLeftMk P i (frobLeftSnd P x) 0) by
        rw [frobLeft_lsmul_halfCoroot, B.lsmul_zero_right]]
      exact mem_leftAugSub_lsmul
        (mem_soergelAugIdeal_of_pos (by norm_num) (halfCoroot_mem_soergelGrading_two P i)) _
    have hsplit : leftSpecMk (frobTensorLeft P i B) x =
        leftSpecMk (frobTensorLeft P i B) (frobLeftMk P i (frobLeftFst P x) 0) := by
      have hx : x = frobLeftMk P i (frobLeftFst P x) 0 + frobLeftMk P i 0 (frobLeftSnd P x) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      conv_lhs => rw [hx, map_add, hkill2, add_zero]
    rw [hsplit]
    generalize frobLeftFst P x = a at hv ⊢
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, z, rfl⟩
      set A := (demazureOp P i).demazure (r * halfCoroot P i)
      set C := (demazureOp P i).demazure r
      refine ⟨leftSpecMk B (B.lsmul C z), ?_⟩
      rw [frobLeftUnit_mk]
      have hdiff : frobLeftMk P i (B.lsmul r z) 0 -
          frobLeftMk P i (B.lsmul (halfCoroot P i) (B.lsmul C z)) 0 =
          (frobTensorLeft P i B).lsmul A (frobLeftMk P i z 0) := by
        rw [frobLeft_lsmul_inv P i _ (demazureOp_mem_invariants P i _)]
        refine Prod.ext ?_ ?_
        · change B.lsmul r z - B.lsmul (halfCoroot P i) (B.lsmul C z) = B.lsmul A z
          rw [← B.lsmul_mul]; refine sub_eq_of_eq_add ?_; rw [← B.add_lsmul]
          congr 1; conv_lhs => rw [frobenius_decomp P i r]
          ring
        · change (0 : B) - 0 = B.lsmul A 0; rw [sub_self, B.lsmul_zero_right]
      symm
      rw [← sub_eq_zero, ← map_sub, hdiff, leftSpecMk_eq_zero_iff]
      exact mem_leftAugSub_lsmul (soergelAug_demazureOp_mul_halfCoroot_eq_zero P i hr) _
    | zero => exact ⟨0, map_zero _⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨u₁, hu₁⟩; rcases ih₂ with ⟨u₂, hu₂⟩
      refine ⟨u₁ + u₂, ?_⟩
      rw [map_add, hu₁, hu₂, ← map_add]
      congr 1; exact Prod.ext rfl (by change (0 : B) + 0 = 0; exact add_zero 0)
    | smul c x₁ _ ih =>
      rcases ih with ⟨u₁, hu₁⟩
      refine ⟨c • u₁, ?_⟩
      rw [map_smul, hu₁, ← map_smul]
      congr 1; exact Prod.ext rfl (by change c • (0 : B) = 0; exact smul_zero c)

theorem frobLeftUnit_injective (i : ι) {B : GradedRBimodule F N}
    (hfree : (GradedRModule.ofBimodule B).IsGradedFree) :
    Function.Injective (frobLeftUnit P i B) := by
  obtain ⟨n, _, b, _⟩ := hfree
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B u
  rw [frobLeftUnit_mk, leftSpecMk_eq_zero_iff] at hu
  have hkill : ∀ {y : frobTensorLeft P i B}, y ∈ leftAugSub (frobTensorLeft P i B) →
      ∀ j : Fin n, soergelAug F N
        ((demazureOp P i).demazure (b.repr (toOfBimodule (frobLeftFst P y)) j)) = 0 := by
    intro y hy j
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨r, hr, w, rfl⟩
      set A := (demazureOp P i).demazure (r * halfCoroot P i)
      set C := (demazureOp P i).demazure r
      have hΛ2C_inv : halfCoroot P i ^ 2 * C ∈ invariantsSubalgebra P i :=
        (invariantsSubalgebra P i).mul_mem (by rw [sq]; exact halfCoroot_sq_mem_invariants P i)
          (demazureOp_mem_invariants P i _)
      have hrep : b.repr (toOfBimodule (frobLeftFst P ((frobTensorLeft P i B).lsmul r w))) j =
          A * b.repr (toOfBimodule (frobLeftFst P w)) j +
          (halfCoroot P i ^ 2 * C) * b.repr (toOfBimodule (frobLeftSnd P w)) j := by
        change b.repr (A • toOfBimodule (frobLeftFst P w) +
          (halfCoroot P i ^ 2 * C) • toOfBimodule (frobLeftSnd P w)) j = _
        rw [map_add, Finsupp.add_apply, map_smul, map_smul, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hrep, map_add, demazureOp_mul_of_mem_invariants P i (demazureOp_mem_invariants P i _),
        demazureOp_mul_of_mem_invariants P i hΛ2C_inv, map_add, map_mul (soergelAug F N),
        map_mul (soergelAug F N),
        mem_soergelAugIdeal_iff.mp (soergelAug_demazureOp_mul_halfCoroot_eq_zero P i hr),
        mem_soergelAugIdeal_iff.mp (halfCoroot_sq_mul_mem_augIdeal P i C),
        zero_mul, zero_mul, add_zero]
    | zero =>
      change soergelAug F N ((demazureOp P i).demazure
        (b.repr (0 : GradedRModule.ofBimodule B) j)) = 0
      rw [map_zero, Finsupp.zero_apply, map_zero, map_zero]
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      have hrep : b.repr (toOfBimodule (frobLeftFst P (y₁ + y₂))) j =
          b.repr (toOfBimodule (frobLeftFst P y₁)) j +
          b.repr (toOfBimodule (frobLeftFst P y₂)) j := by
        change b.repr (toOfBimodule (frobLeftFst P y₁) + toOfBimodule (frobLeftFst P y₂)) j = _
        rw [map_add, Finsupp.add_apply]
      rw [hrep, map_add, map_add, ih₁, ih₂, add_zero]
    | smul c y₁ _ ih =>
      have hrep : b.repr (toOfBimodule (frobLeftFst P (c • y₁))) j =
          c • b.repr (toOfBimodule (frobLeftFst P y₁)) j := by
        rw [show frobLeftFst P (c • y₁) = c • frobLeftFst P y₁ from rfl,
          ← B.lsmul_algebraMap' c (frobLeftFst P y₁)]
        change b.repr (algebraMap F (soergelRing F N) c • toOfBimodule (frobLeftFst P y₁)) j = _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← Algebra.smul_def]
      rw [hrep, demazureOp_smul, map_smul, ih, smul_zero]
  apply (leftSpecBasis b).repr.injective; ext j
  rw [leftSpecBasis_repr, map_zero, Finsupp.zero_apply]
  have hj := hkill hu j
  have hrep : b.repr (toOfBimodule (frobLeftFst P
      (frobLeftMk P i (B.lsmul (halfCoroot P i) a) 0))) j =
      halfCoroot P i * b.repr (toOfBimodule a) j := by
    rw [frobLeftFst_mk]; change b.repr (halfCoroot P i • toOfBimodule a) j = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rwa [hrep, soergelAug_demazureOp_halfCoroot_mul] at hj

theorem InvariantForm.frobLeftLeftForm_specBilin_frobLeftUnit {B : GradedRBimodule F N} (i : ι)
    (ω : InvariantForm B) (u : leftSpec B) (v : leftSpec (frobTensorLeft P i B)) :
    (ω.frobLeftLeftForm P i).specBilin (frobLeftUnit P i B u) v =
      ω.specBilin u (frobLeftCounit P i B v) := by
  obtain ⟨a, rfl⟩ := leftSpecMk_surjective B u
  obtain ⟨y, rfl⟩ := leftSpecMk_surjective (frobTensorLeft P i B) v
  rw [frobLeftUnit_mk, frobLeftCounit_mk, InvariantForm.frobLeftLeftForm_specBilin_mk,
    frobLeftFst_mk, ω.lsmul_left, soergelAug_demazureOp_halfCoroot_mul, InvariantForm.specBilin_mk]

end FrobLeft

end SoergelBimodule
