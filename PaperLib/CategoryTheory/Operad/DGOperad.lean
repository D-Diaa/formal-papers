module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Differential Graded Linear Operads and Cooperads

Differential graded nonsymmetric linear operads and coaugmented conilpotent cooperads over a
commutative ring `R`, arity transport equivalences `castFamily`, Koszul-signed tensor swaps
`gradedTensorSwap` and `gradedSwap23`, operad and cooperad morphisms, and the coradical filtration
characterizing conilpotent cooperads.
-/

public section

open scoped DirectSum TensorProduct

namespace CategoryTheory.Operad

universe uR uP uC uP' uC'

/-! ### Arity Transports and Graded Tensor Swaps -/

section Helpers

variable (R : Type uR) [CommRing R]

section CastFamily
variable {F : ℕ → Type uP} [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]

/-- Linear equivalence transporting an `ℕ`-indexed family of `R`-modules along an arity equality. -/
@[expose] def castFamily (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    {p q : ℕ} (h : p = q) : F p ≃ₗ[R] F q := h ▸ LinearEquiv.refl R (F p)

@[simp] theorem castFamily_rfl (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    (p : ℕ) : castFamily R F (rfl : p = p) = LinearEquiv.refl R (F p) := by rfl

theorem castFamily_apply_rfl (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)]
    [∀ n, Module R (F n)] (p : ℕ) (x : F p) : castFamily R F (rfl : p = p) x = x := by rfl

@[simp] theorem castFamily_symm (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)] [∀ n, Module R (F n)]
    {p q : ℕ} (h : p = q) : (castFamily R F h).symm = castFamily R F h.symm := by subst h; rfl

@[simp] theorem castFamily_castFamily (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)]
    [∀ n, Module R (F n)] {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (x : F p) :
    castFamily R F h₂ (castFamily R F h₁ x) = castFamily R F (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

theorem castFamily_comp_castFamily (F : ℕ → Type uP) [∀ n, AddCommGroup (F n)]
    [∀ n, Module R (F n)] {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) :
    (castFamily R F h₂).toLinearMap ∘ₗ (castFamily R F h₁).toLinearMap =
      (castFamily R F (h₁.trans h₂)).toLinearMap := by subst h₁; subst h₂; ext x; rfl

theorem castFamily_natural {G : ℕ → Type uC} [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    (f : ∀ n, F n →ₗ[R] G n) {p q : ℕ} (h : p = q) :
    (castFamily R G h).toLinearMap ∘ₗ f p = f q ∘ₗ (castFamily R F h).toLinearMap := by
  subst h; ext x; rfl

theorem castFamily_isHomogeneous (G : ∀ n, TauCeti.InternalGrading R (F n) ℤ) {p q : ℕ}
    (h : p = q) :
    TauCeti.LinearMap.IsHomogeneous (castFamily R F h).toLinearMap (G p).piece (G q).piece 0 := by
  subst h; exact TauCeti.LinearMap.isHomogeneous_id (G p).piece

theorem castFamily_koszulTwist (G : ∀ n, TauCeti.InternalGrading R (F n) ℤ) {p q : ℕ} (h : p = q)
    (k : ℤ) : (castFamily R F h).toLinearMap ∘ₗ (G p).koszulTwist k =
      (G q).koszulTwist k ∘ₗ (castFamily R F h).toLinearMap := by subst h; ext x; rfl

end CastFamily

variable {R}
variable {M : Type uP} {N : Type uC} {K : Type uP'}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K]

/-- Koszul-signed tensor transposition `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x` on graded modules. -/
noncomputable def gradedTensorSwap (G : TauCeti.InternalGrading R M ℤ)
    (H : TauCeti.InternalGrading R N ℤ) : M ⊗[R] N →ₗ[R] N ⊗[R] M :=
  TensorProduct.lift
    ((DirectSum.toModule R ℤ (N →ₗ[R] N ⊗[R] M) fun p ↦
        ((TensorProduct.mk R N M).flip.compl₂ (H.koszulTwist p)) ∘ₗ (G.piece p).subtype) ∘ₗ
      (DirectSum.decomposeLinearEquiv G.piece).toLinearMap)

theorem gradedTensorSwap_tmul_of_mem (G : TauCeti.InternalGrading R M ℤ)
    (H : TauCeti.InternalGrading R N ℤ) {p q : ℤ} {x : M} {y : N}
    (hx : x ∈ G.piece p) (hy : y ∈ H.piece q) :
    gradedTensorSwap G H (x ⊗ₜ[R] y) = (((p * q).negOnePow : ℤ) : R) • (y ⊗ₜ[R] x) := by
  rw [gradedTensorSwap, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem (ℳ := G.piece) hx,
    ← DirectSum.lof_eq_of R ℤ (fun i : ℤ ↦ G.piece i)]
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.compl₂_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    H.koszulTwist_apply_of_mem hy, TensorProduct.smul_tmul']

/-- Koszul-signed swap of the second and third factors in `(M ⊗ N) ⊗ P → (M ⊗ P) ⊗ N`. -/
noncomputable def gradedSwap23 (_G : TauCeti.InternalGrading R M ℤ)
    (H : TauCeti.InternalGrading R N ℤ) (J : TauCeti.InternalGrading R K ℤ) :
    (M ⊗[R] N) ⊗[R] K →ₗ[R] (M ⊗[R] K) ⊗[R] N :=
  (TensorProduct.assoc R M K N).symm.toLinearMap ∘ₗ
    (gradedTensorSwap H J).lTensor M ∘ₗ (TensorProduct.assoc R M N K).toLinearMap

theorem gradedSwap23_tmul_of_mem (G : TauCeti.InternalGrading R M ℤ)
    (H : TauCeti.InternalGrading R N ℤ) (J : TauCeti.InternalGrading R K ℤ)
    {q r : ℤ} (x : M) {y : N} {z : K} (hy : y ∈ H.piece q) (hz : z ∈ J.piece r) :
    gradedSwap23 G H J ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      (((q * r).negOnePow : ℤ) : R) • ((x ⊗ₜ[R] z) ⊗ₜ[R] y) := by
  simp only [gradedSwap23, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, gradedTensorSwap_tmul_of_mem H J hy hz,
    TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul]

theorem gradedSwap23_involutive (G : TauCeti.InternalGrading R M ℤ)
    (H : TauCeti.InternalGrading R N ℤ) (J : TauCeti.InternalGrading R K ℤ) :
    gradedSwap23 G J H ∘ₗ gradedSwap23 G H J = LinearMap.id := by
  refine TensorProduct.ext (TensorProduct.ext (G.linearMap_ext fun _ x _ ↦
    H.linearMap_ext fun q y hy ↦ J.linearMap_ext fun r z hz ↦ ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.id_apply, gradedSwap23_tmul_of_mem G H J x hy hz, map_smul,
    gradedSwap23_tmul_of_mem G J H x hz hy, smul_smul, ← Int.cast_mul, ← Units.val_mul]
  rw [mul_comm r q, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]; simp

end Helpers

/-! ### Differential Graded Linear Operads and Cooperads -/

/-- A differential graded nonsymmetric linear operad over a commutative ring `R`. -/
structure DGLinearOperad (R : Type uR) [CommRing R] : Type (max uR (uP + 1)) where
  /-- Underlying arity-indexed family of `R`-modules `P(n)`. -/
  Op : ℕ → Type uP
  [addCommGroup : ∀ n, AddCommGroup (Op n)]
  [module : ∀ n, Module R (Op n)]
  /-- Internal `ℤ`-grading on each arity component `P(n)`. -/
  grading : ∀ n, TauCeti.InternalGrading R (Op n) ℤ
  /-- Internal differential `d : P(n) → P(n)` of homological degree `+1`. -/
  diff : ∀ n, Op n →ₗ[R] Op n
  diff_mem : ∀ {n : ℕ} {p : ℤ} {x : Op n},
    x ∈ (grading n).piece p → diff n x ∈ (grading n).piece (p + 1)
  diff_sq : ∀ (n : ℕ) (x : Op n), diff n (diff n x) = 0
  /-- Operadic unit map `η : R → P(1)` in degree `0`. -/
  unit : R →ₗ[R] Op 1
  unit_mem : ∀ r : R, unit r ∈ (grading 1).piece 0
  diff_unit : ∀ r : R, diff 1 (unit r) = 0
  /-- Partial operadic composition `∘_i : P(m + 1) ⊗ P(n) → P(m + n)`. -/
  pComp : ∀ (m n : ℕ) (_i : Fin (m + 1)), Op (m + 1) ⊗[R] Op n →ₗ[R] Op (m + n)
  pComp_homogeneous : ∀ (m n : ℕ) (i : Fin (m + 1)),
    TauCeti.LinearMap.IsHomogeneous (pComp m n i)
      ((grading (m + 1)).tensorProduct (grading n)).piece (grading (m + n)).piece 0
  pComp_leibniz : ∀ (m n : ℕ) (i : Fin (m + 1)),
    diff (m + n) ∘ₗ pComp m n i =
      pComp m n i ∘ₗ ((diff (m + 1)).rTensor (Op n) +
        TensorProduct.map ((grading (m + 1)).koszulTwist 1) (diff n))
  pComp_unit_left : ∀ (n : ℕ) (x : Op n),
    castFamily R Op (Nat.zero_add n) (pComp 0 n 0 (unit 1 ⊗ₜ[R] x)) = x
  pComp_unit_right : ∀ (m : ℕ) (i : Fin (m + 1)) (x : Op (m + 1)),
    pComp m 1 i (x ⊗ₜ[R] unit 1) = x
  pComp_seq_assoc : ∀ (a b c : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)),
    (castFamily R Op (Nat.add_assoc a b c)).toLinearMap ∘ₗ
      pComp (a + b) c ⟨i.1 + j.1, by omega⟩ ∘ₗ (pComp a (b + 1) i).rTensor (Op c) =
    pComp a (b + c) i ∘ₗ (pComp b c j).lTensor (Op (a + 1)) ∘ₗ
      (TensorProduct.assoc R (Op (a + 1)) (Op (b + 1)) (Op c)).toLinearMap
  pComp_par_assoc : ∀ (a b c : ℕ) (i j : Fin (a + 2)) (_hij : i.1 < j.1),
    (castFamily R Op (Nat.add_right_comm a b c)).toLinearMap ∘ₗ
      pComp (a + b) c ⟨i.1, by omega⟩ ∘ₗ
      ((castFamily R Op (by omega : a + 1 + b = a + b + 1)).toLinearMap ∘ₗ
        pComp (a + 1) b j).rTensor (Op c) =
    pComp (a + c) b ⟨j.1 - 1 + c, by omega⟩ ∘ₗ
      ((castFamily R Op (by omega : a + 1 + c = a + c + 1)).toLinearMap ∘ₗ
        pComp (a + 1) c i).rTensor (Op b) ∘ₗ
      gradedSwap23 (grading (a + 2)) (grading b) (grading c)

attribute [instance] DGLinearOperad.addCommGroup DGLinearOperad.module

namespace DGLinearOperad

variable {R : Type uR} [CommRing R]

theorem isHomogeneous_diff (P : DGLinearOperad R) (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (P.diff n) (P.grading n).piece (P.grading n).piece 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ P.diff_mem hx

/-- A morphism of differential graded linear operads. -/
structure Hom (P : DGLinearOperad.{uR, uP} R) (Q : DGLinearOperad.{uR, uP'} R) :
    Type (max uR uP uP') where
  /-- Arity-wise linear components `P(n) → Q(n)` of the operad morphism. -/
  app : ∀ n, P.Op n →ₗ[R] Q.Op n
  app_homogeneous : ∀ n,
    TauCeti.LinearMap.IsHomogeneous (app n) (P.grading n).piece (Q.grading n).piece 0
  map_diff : ∀ n, app n ∘ₗ P.diff n = Q.diff n ∘ₗ app n
  map_unit : app 1 ∘ₗ P.unit = Q.unit
  map_pComp : ∀ (m n : ℕ) (i : Fin (m + 1)),
    app (m + n) ∘ₗ P.pComp m n i = Q.pComp m n i ∘ₗ TensorProduct.map (app (m + 1)) (app n)

namespace Hom

variable {P : DGLinearOperad.{uR, uP} R} {Q : DGLinearOperad.{uR, uP'} R}
  {S : DGLinearOperad.{uR, uC} R} {T : DGLinearOperad.{uR, uC'} R}

@[ext] theorem ext {f g : Hom P Q} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

/-- The identity morphism of a DG linear operad. -/
def id (P : DGLinearOperad.{uR, uP} R) : Hom P P where
  app _ := LinearMap.id
  app_homogeneous n := TauCeti.LinearMap.isHomogeneous_id (P.grading n).piece
  map_diff _ := rfl; map_unit := LinearMap.id_comp _; map_pComp _ _ _ := by simp

/-- Composition of morphisms of DG linear operads. -/
def comp (g : Hom Q S) (f : Hom P Q) : Hom P S where
  app n := g.app n ∘ₗ f.app n
  app_homogeneous n := by
    simpa only [add_zero] using (g.app_homogeneous n).comp (f.app_homogeneous n)
  map_diff n := by
    rw [LinearMap.comp_assoc, f.map_diff, ← LinearMap.comp_assoc, g.map_diff, LinearMap.comp_assoc]
  map_unit := by rw [LinearMap.comp_assoc, f.map_unit, g.map_unit]
  map_pComp m n i := by
    rw [LinearMap.comp_assoc, f.map_pComp, ← LinearMap.comp_assoc, g.map_pComp,
      LinearMap.comp_assoc, TensorProduct.map_comp]

@[simp] theorem id_app (P : DGLinearOperad.{uR, uP} R) (n : ℕ) :
    (id P).app n = LinearMap.id := by rfl

@[simp] theorem comp_app (g : Hom Q S) (f : Hom P Q) (n : ℕ) :
    (g.comp f).app n = g.app n ∘ₗ f.app n := by rfl

@[simp] theorem id_comp (f : Hom P Q) : (id Q).comp f = f := by ext n x; rfl

@[simp] theorem comp_id (f : Hom P Q) : f.comp (id P) = f := by ext n x; rfl

theorem comp_assoc (h : Hom S T) (g : Hom Q S) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext n x; rfl

end Hom

end DGLinearOperad

/-- A coaugmented differential graded nonsymmetric linear cooperad over a commutative ring `R`. -/
structure DGLinearCooperad (R : Type uR) [CommRing R] : Type (max uR (uC + 1)) where
  /-- Underlying arity-indexed family of `R`-modules `C(n)`. -/
  Coop : ℕ → Type uC
  [addCommGroup : ∀ n, AddCommGroup (Coop n)]
  [module : ∀ n, Module R (Coop n)]
  /-- Internal `ℤ`-grading on each arity component `C(n)`. -/
  grading : ∀ n, TauCeti.InternalGrading R (Coop n) ℤ
  /-- Internal differential `d : C(n) → C(n)` of homological degree `+1`. -/
  diff : ∀ n, Coop n →ₗ[R] Coop n
  diff_mem : ∀ {n : ℕ} {p : ℤ} {x : Coop n},
    x ∈ (grading n).piece p → diff n x ∈ (grading n).piece (p + 1)
  diff_sq : ∀ (n : ℕ) (x : Coop n), diff n (diff n x) = 0
  /-- Cooperadic counit map `ε : C(1) → R` in degree `0`. -/
  counit : Coop 1 →ₗ[R] R
  counit_homogeneous :
    TauCeti.LinearMap.IsHomogeneous counit (grading 1).piece (TauCeti.trivialGrading R R) 0
  counit_diff : ∀ x : Coop 1, counit (diff 1 x) = 0
  /-- Cooperadic coaugmentation map `u : R → C(1)` in degree `0`. -/
  coaug : R →ₗ[R] Coop 1
  coaug_mem : ∀ r : R, coaug r ∈ (grading 1).piece 0
  counit_coaug : ∀ r : R, counit (coaug r) = r
  diff_coaug : ∀ r : R, diff 1 (coaug r) = 0
  /-- Partial cooperadic decomposition `Δ_i : C(m + n) → C(m + 1) ⊗ C(n)`. -/
  pDecomp : ∀ (m n : ℕ) (_i : Fin (m + 1)), Coop (m + n) →ₗ[R] Coop (m + 1) ⊗[R] Coop n
  pDecomp_homogeneous : ∀ (m n : ℕ) (i : Fin (m + 1)),
    TauCeti.LinearMap.IsHomogeneous (pDecomp m n i)
      (grading (m + n)).piece ((grading (m + 1)).tensorProduct (grading n)).piece 0
  pDecomp_leibniz : ∀ (m n : ℕ) (i : Fin (m + 1)),
    pDecomp m n i ∘ₗ diff (m + n) =
      ((diff (m + 1)).rTensor (Coop n) +
        TensorProduct.map ((grading (m + 1)).koszulTwist 1) (diff n)) ∘ₗ pDecomp m n i
  pDecomp_counit_left : ∀ n : ℕ,
    (TensorProduct.lid R (Coop n)).toLinearMap ∘ₗ counit.rTensor (Coop n) ∘ₗ
      pDecomp 0 n 0 ∘ₗ (castFamily R Coop (Nat.zero_add n).symm).toLinearMap = LinearMap.id
  pDecomp_counit_right : ∀ (m : ℕ) (i : Fin (m + 1)),
    (TensorProduct.rid R (Coop (m + 1))).toLinearMap ∘ₗ counit.lTensor (Coop (m + 1)) ∘ₗ
      pDecomp m 1 i = LinearMap.id
  pDecomp_coaug_one : pDecomp 0 1 0 (coaug 1) = coaug 1 ⊗ₜ[R] coaug 1
  pDecomp_coaug_zero : ∀ i : Fin 2, pDecomp 1 0 i (coaug 1) = 0
  pDecomp_seq_coassoc : ∀ (a b c : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)),
    (pDecomp a (b + 1) i).rTensor (Coop c) ∘ₗ pDecomp (a + b) c ⟨i.1 + j.1, by omega⟩ ∘ₗ
      (castFamily R Coop (Nat.add_assoc a b c).symm).toLinearMap =
    (TensorProduct.assoc R (Coop (a + 1)) (Coop (b + 1)) (Coop c)).symm.toLinearMap ∘ₗ
      (pDecomp b c j).lTensor (Coop (a + 1)) ∘ₗ pDecomp a (b + c) i
  pDecomp_par_coassoc : ∀ (a b c : ℕ) (i j : Fin (a + 2)) (_hij : i.1 < j.1),
    (pDecomp (a + 1) c i ∘ₗ
        (castFamily R Coop (by omega : a + c + 1 = a + 1 + c)).toLinearMap).rTensor (Coop b) ∘ₗ
      pDecomp (a + c) b ⟨j.1 - 1 + c, by omega⟩ ∘ₗ
      (castFamily R Coop (Nat.add_right_comm a b c)).toLinearMap =
    gradedSwap23 (grading (a + 2)) (grading b) (grading c) ∘ₗ
      (pDecomp (a + 1) b j ∘ₗ
        (castFamily R Coop (by omega : a + b + 1 = a + 1 + b)).toLinearMap).rTensor (Coop c) ∘ₗ
      pDecomp (a + b) c ⟨i.1, by omega⟩

attribute [instance] DGLinearCooperad.addCommGroup DGLinearCooperad.module

namespace DGLinearCooperad

variable {R : Type uR} [CommRing R]

theorem isHomogeneous_diff (C : DGLinearCooperad R) (n : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (C.diff n) (C.grading n).piece (C.grading n).piece 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ C.diff_mem hx

theorem pDecomp_koszulTwist (C : DGLinearCooperad R) (m n : ℕ) (i : Fin (m + 1)) (q : ℤ) :
    TensorProduct.map ((C.grading (m + 1)).koszulTwist q) ((C.grading n).koszulTwist q) ∘ₗ
      C.pDecomp m n i = C.pDecomp m n i ∘ₗ (C.grading (m + n)).koszulTwist q := by
  ext x; have h := (C.pDecomp_homogeneous m n i).koszulTwist_apply q x
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul,
    TauCeti.InternalGrading.koszulTwist_tensorProduct] at h; exact h

/-- Projection onto the coaugmentation coideal in each arity. -/
def coidealProj (C : DGLinearCooperad R) : ∀ n, C.Coop n →ₗ[R] C.Coop n
  | 1 => LinearMap.id - C.coaug ∘ₗ C.counit
  | _ => LinearMap.id

@[simp] theorem coidealProj_one (C : DGLinearCooperad R) (x : C.Coop 1) :
    C.coidealProj 1 x = x - C.coaug (C.counit x) := by rfl

@[simp] theorem coidealProj_zero (C : DGLinearCooperad R) :
    C.coidealProj 0 = LinearMap.id := by rfl

@[simp] theorem coidealProj_add_two (C : DGLinearCooperad R) (n : ℕ) :
    C.coidealProj (n + 2) = LinearMap.id := by rfl

theorem coidealProj_of_ne_one (C : DGLinearCooperad R) {n : ℕ} (hn : n ≠ 1) :
    C.coidealProj n = LinearMap.id := by
  cases n with | zero => rfl | succ k => cases k with | zero => exact (hn rfl).elim | succ _ => rfl

/-- Reduced infinitesimal partial decomposition projecting both factors into the coideal. -/
def reducedDecomp (C : DGLinearCooperad R) (m n : ℕ) (i : Fin (m + 1)) :
    C.Coop (m + n) →ₗ[R] C.Coop (m + 1) ⊗[R] C.Coop n :=
  TensorProduct.map (C.coidealProj (m + 1)) (C.coidealProj n) ∘ₗ C.pDecomp m n i

theorem reducedDecomp_def (C : DGLinearCooperad R) (m n : ℕ) (i : Fin (m + 1)) :
    C.reducedDecomp m n i =
      TensorProduct.map (C.coidealProj (m + 1)) (C.coidealProj n) ∘ₗ C.pDecomp m n i := by rfl

@[simp] theorem reducedDecomp_apply (C : DGLinearCooperad R) (m n : ℕ) (i : Fin (m + 1))
    (x : C.Coop (m + n)) :
    C.reducedDecomp m n i x =
      TensorProduct.map (C.coidealProj (m + 1)) (C.coidealProj n) (C.pDecomp m n i x) := by rfl

/-- The coradical filtration `F_r C(n) ⊆ C(n)` defined recursively via reduced decompositions. -/
def coradicalFiltration (C : DGLinearCooperad R) : ℕ → ∀ n, Submodule R (C.Coop n)
  | 0, 1 => LinearMap.range C.coaug
  | 0, _ => ⊥
  | r + 1, k =>
      { carrier := { x | ∀ (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)),
          C.reducedDecomp m n i (castFamily R C.Coop h.symm x) ∈
            Submodule.map₂ (TensorProduct.mk R (C.Coop (m + 1)) (C.Coop n))
              (C.coradicalFiltration r (m + 1)) (C.coradicalFiltration r n) }
        zero_mem' := fun _ _ _ _ ↦ by simp
        add_mem' := fun hx hy m n h i ↦ by
          simpa only [map_add] using add_mem (hx m n h i) (hy m n h i)
        smul_mem' := fun c _ hx m n h i ↦ by
          simpa only [map_smul] using Submodule.smul_mem _ c (hx m n h i) }

@[simp] theorem coradicalFiltration_zero_zero (C : DGLinearCooperad R) :
    C.coradicalFiltration 0 0 = ⊥ := by rfl

@[simp] theorem coradicalFiltration_zero_one (C : DGLinearCooperad R) :
    C.coradicalFiltration 0 1 = LinearMap.range C.coaug := by rfl

@[simp] theorem coradicalFiltration_zero_add_two (C : DGLinearCooperad R) (k : ℕ) :
    C.coradicalFiltration 0 (k + 2) = ⊥ := by rfl

theorem mem_coradicalFiltration_succ (C : DGLinearCooperad R) (r k : ℕ) (x : C.Coop k) :
    x ∈ C.coradicalFiltration (r + 1) k ↔
      ∀ (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)),
        C.reducedDecomp m n i (castFamily R C.Coop h.symm x) ∈
          Submodule.map₂ (TensorProduct.mk R (C.Coop (m + 1)) (C.Coop n))
            (C.coradicalFiltration r (m + 1)) (C.coradicalFiltration r n) := by
  exact Iff.rfl

/-- A coaugmented DG linear cooperad is conilpotent if its coradical filtration is exhaustive. -/
def IsConilpotent (C : DGLinearCooperad R) : Prop :=
  ∀ (k : ℕ) (x : C.Coop k), ∃ r : ℕ, x ∈ C.coradicalFiltration r k

@[simp, grind =] theorem isConilpotent_iff (C : DGLinearCooperad R) :
    C.IsConilpotent ↔ ∀ (k : ℕ) (x : C.Coop k), ∃ r : ℕ, x ∈ C.coradicalFiltration r k := by
  exact Iff.rfl

/-- The coradical filtration is increasing: `F_r C(k) ≤ F_{r + 1} C(k)`. -/
theorem coradicalFiltration_mono (C : DGLinearCooperad R) :
    ∀ (r k : ℕ), C.coradicalFiltration r k ≤ C.coradicalFiltration (r + 1) k
  | 0, k => by
    intro x hx m n h i
    cases k with
    | zero => simp only [coradicalFiltration, Submodule.mem_bot] at hx; subst hx; simp
    | succ k' =>
      cases k' with
      | zero =>
        change x ∈ LinearMap.range C.coaug at hx; rcases hx with ⟨c, rfl⟩
        have hco : C.coaug c = c • C.coaug 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        rw [hco, map_smul, map_smul]; refine Submodule.smul_mem _ c ?_
        rcases (by omega : (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi : i = 0 := Fin.eq_zero i; subst hi
          have h1 : castFamily R C.Coop h.symm (C.coaug 1) = C.coaug 1 := rfl
          rw [h1, reducedDecomp_def, LinearMap.comp_apply, C.pDecomp_coaug_one,
            TensorProduct.map_tmul, coidealProj_one, C.counit_coaug, sub_self,
            TensorProduct.zero_tmul]; exact zero_mem _
        · have h1 : castFamily R C.Coop h.symm (C.coaug 1) = C.coaug 1 := rfl
          rw [h1, reducedDecomp_def, LinearMap.comp_apply, C.pDecomp_coaug_zero i, map_zero]
          exact zero_mem _
      | succ _ => simp only [coradicalFiltration, Submodule.mem_bot] at hx; subst hx; simp
  | r + 1, k => fun x hx m n h i ↦
      Submodule.map₂_le_map₂ (coradicalFiltration_mono C r (m + 1))
        (coradicalFiltration_mono C r n) (hx m n h i)

/-- A morphism of coaugmented differential graded linear cooperads. -/
structure Hom (C : DGLinearCooperad.{uR, uC} R) (D : DGLinearCooperad.{uR, uC'} R) :
    Type (max uR uC uC') where
  /-- Arity-wise linear components `C(n) → D(n)` of the cooperad morphism. -/
  app : ∀ n, C.Coop n →ₗ[R] D.Coop n
  app_homogeneous : ∀ n,
    TauCeti.LinearMap.IsHomogeneous (app n) (C.grading n).piece (D.grading n).piece 0
  map_diff : ∀ n, app n ∘ₗ C.diff n = D.diff n ∘ₗ app n
  map_counit : D.counit ∘ₗ app 1 = C.counit
  map_coaug : app 1 ∘ₗ C.coaug = D.coaug
  map_pDecomp : ∀ (m n : ℕ) (i : Fin (m + 1)),
    D.pDecomp m n i ∘ₗ app (m + n) = TensorProduct.map (app (m + 1)) (app n) ∘ₗ C.pDecomp m n i

namespace Hom

variable {C : DGLinearCooperad.{uR, uC} R} {D : DGLinearCooperad.{uR, uC'} R}
  {E : DGLinearCooperad.{uR, uP} R} {F : DGLinearCooperad.{uR, uP'} R}

@[ext] theorem ext {f g : Hom C D} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

/-- The identity morphism of a DG linear cooperad. -/
def id (C : DGLinearCooperad.{uR, uC} R) : Hom C C where
  app _ := LinearMap.id
  app_homogeneous n := TauCeti.LinearMap.isHomogeneous_id (C.grading n).piece
  map_diff _ := rfl; map_counit := LinearMap.comp_id _
  map_coaug := LinearMap.id_comp _; map_pDecomp _ _ _ := by simp

/-- Composition of morphisms of DG linear cooperads. -/
def comp (g : Hom D E) (f : Hom C D) : Hom C E where
  app n := g.app n ∘ₗ f.app n
  app_homogeneous n := by
    simpa only [add_zero] using (g.app_homogeneous n).comp (f.app_homogeneous n)
  map_diff n := by
    rw [LinearMap.comp_assoc, f.map_diff, ← LinearMap.comp_assoc, g.map_diff, LinearMap.comp_assoc]
  map_counit := by rw [← LinearMap.comp_assoc, g.map_counit, f.map_counit]
  map_coaug := by rw [LinearMap.comp_assoc, f.map_coaug, g.map_coaug]
  map_pDecomp m n i := by
    rw [← LinearMap.comp_assoc, g.map_pDecomp, LinearMap.comp_assoc, f.map_pDecomp,
      ← LinearMap.comp_assoc, TensorProduct.map_comp]

@[simp] theorem id_app (C : DGLinearCooperad.{uR, uC} R) (n : ℕ) :
    (id C).app n = LinearMap.id := by rfl

@[simp] theorem comp_app (g : Hom D E) (f : Hom C D) (n : ℕ) :
    (g.comp f).app n = g.app n ∘ₗ f.app n := by rfl

@[simp] theorem id_comp (f : Hom C D) : (id D).comp f = f := by ext n x; rfl

@[simp] theorem comp_id (f : Hom C D) : f.comp (id C) = f := by ext n x; rfl

theorem comp_assoc (h : Hom E F) (g : Hom D E) (f : Hom C D) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext n x; rfl

end Hom

end DGLinearCooperad

end CategoryTheory.Operad
