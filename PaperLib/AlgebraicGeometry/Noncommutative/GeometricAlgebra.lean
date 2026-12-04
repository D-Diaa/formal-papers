module

public import PaperLib.AlgebraicGeometry.Noncommutative.QuadraticAlgebra
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Mori's Geometric Quadratic Algebras, Zhang Twist Characterization, and AS-Regularity

Develops the two-way characterization of quadratic `ℤ`-twisting sequences as invertible Zhang
twists, three-variable bilinear evaluation and `3 × 3` left-evaluation matrices, Mori's geometric
quadratic algebras (conditions (G1) and (G2), twist covariance, and projective criteria for graded
isomorphism and Morita equivalence in `ℙ k (Dual k V)` and `ℙ k (Fin 3 → k)`), and genuine
Artin–Schelter regularity over fields.

## Main declarations

* `GradedAlgebra.quadraticDegOneEquiv`, `GradedAlgebra.quadraticGradedAutMulEquiv`,
  `GradedAlgebra.exists_invertibleZhangTwist_gradedAlgEquiv_iff`,
  `GradedAlgebra.not_exists_zhangTwist_gradedAlgEquiv_counterexample`.
* `GradedAlgebra.evalRel3`, `GradedAlgebra.leftEvalMatrix3`,
  `GradedAlgebra.exists_ne_zero_evalRel3_eq_zero_iff_det_eq_zero`,
  `GradedAlgebra.leftEvalMatrix3_map_mulVecLin`, `GradedAlgebra.det_leftEvalMatrix3_map_mulVecLin`,
  `GradedAlgebra.det_leftEvalMatrix3_rowChange`.
* `GradedAlgebra.evalDualPair`, `GradedAlgebra.vanishesAtProj`, `GradedAlgebra.zeroLocusRel`,
  `GradedAlgebra.dualProjAut`, `GradedAlgebra.IsProjectiveEquiv`, `GradedAlgebra.GeometricPair`,
  `GradedAlgebra.SatisfiesG1`, `GradedAlgebra.geometricRel`, `GradedAlgebra.SatisfiesG2`,
  `GradedAlgebra.IsGeometricAlgebra`, `GradedAlgebra.GeometricPair.twist`,
  `GradedAlgebra.isQuadraticGradedIso_iff_exists_projectiveEquiv`,
  `GradedAlgebra.isQuadraticMoritaEquiv_iff_exists_projectiveEquiv_seq`.
* `GradedAlgebra.coordDualEquiv3`, `GradedAlgebra.vanishesAtProj3`, `GradedAlgebra.zeroLocusRel3`,
  `GradedAlgebra.projAut3`, `GradedAlgebra.IsProjectiveEquiv3`, `GradedAlgebra.GeometricPair3`,
  `GradedAlgebra.SatisfiesG1Coord3`, `GradedAlgebra.geometricRel3`,
  `GradedAlgebra.SatisfiesG2Coord3`, `GradedAlgebra.IsGeometricAlgebra3`, `GradedAlgebra.commRel3`.
* `GradedAlgebra.IsConnectedGraded`, `GradedAlgebra.gradedPartialSum`,
  `GradedAlgebra.gkDim_eq_sInf_gradedPartialSum`, `GradedAlgebra.augmentationLeftIdeal`,
  `GradedAlgebra.trivialLeftModule`, `GradedAlgebra.IsArtinSchelterRegular`,
  `GradedAlgebra.isArtinSchelterRegular_zero_field`,
  `GradedAlgebra.not_isArtinSchelterRegular_quadraticQuotient_bot_fin_two`.
-/

@[expose] public section
open scoped DirectSum TensorProduct Matrix LinearAlgebra.Projectivization
namespace GradedAlgebra

/-! ### 1. Graded Automorphism Group Isomorphism and Two-Way Zhang Twist Characterization -/
section ZhangTwistIff
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
local notation "QQ" => QuadraticQuotient
local notation "QP" => quadraticQuotientPiece
local notation "t2T" => tensorSquareToTensorAlgebra k V
local notation "TV" => V ⊗[k] V

/-- Restriction of a graded `k`-algebra isomorphism between quadratic quotient algebras to `V`. -/
noncomputable def quadraticDegOneEquiv (R R' : Submodule k TV) (e : QP R ≃ₐᵍ[k] QP R') :
    V ≃ₗ[k] V :=
  (QuadraticQuotient.pieceOneEquiv R).trans
    ((e.gradedLinearEquiv 1).trans (QuadraticQuotient.pieceOneEquiv R').symm)
@[simp, grind =] theorem quadraticDegOneEquiv_ι (R R' : Submodule k TV) (e : QP R ≃ₐᵍ[k] QP R')
    (v : V) : QuadraticQuotient.ι R' (quadraticDegOneEquiv R R' e v) =
      e (QuadraticQuotient.ι R v) := by
  simp only [quadraticDegOneEquiv, LinearEquiv.trans_apply,
    QuadraticQuotient.ι_pieceOneEquiv_symm_apply, GradedAlgEquiv.coe_gradedLinearEquiv_apply,
    QuadraticQuotient.coe_pieceOneEquiv_apply]
/-- Any graded `k`-algebra isomorphism `QuadraticQuotient R ≃ₐᵍ[k] QuadraticQuotient R'` carries `R`
onto `R'` via its degree-`1` restriction `quadraticDegOneEquiv R R' e`. -/
theorem diagMapRel_quadraticDegOneEquiv (R R' : Submodule k TV) (e : QP R ≃ₐᵍ[k] QP R') :
    diagMapRel (quadraticDegOneEquiv R R' e) R = R' := by
  let ϕ := quadraticDegOneEquiv R R' e
  have hmap : ∀ x, e (QuadraticQuotient.mkAlgHom R (t2T x)) =
      QuadraticQuotient.mkAlgHom R' (t2T (TensorProduct.congr ϕ ϕ x)) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => simp [ϕ, tensorSquareToTensorAlgebra_tmul]
    | add _ _ hx hy => simp only [map_add, hx, hy]
  ext y; rw [diagMapRel_def, mem_mapRel_iff,
    ← QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero_iff R,
    ← QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero_iff R']
  have hyeq := hmap (TensorProduct.congr ϕ.symm ϕ.symm y)
  rw [show TensorProduct.congr ϕ ϕ (TensorProduct.congr ϕ.symm ϕ.symm y) = y from by
    simpa [TensorProduct.congr_trans] using (TensorProduct.congr ϕ ϕ).apply_symm_apply y] at hyeq
  rw [← hyeq]
  exact ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ e.injective (h0.trans (map_zero e).symm)⟩
/-- Restriction to degree `1` gives a group isomorphism from the graded `k`-algebra automorphism
group of `QuadraticQuotient R` onto `quadraticGradedAut k V R`. -/
noncomputable def quadraticGradedAutMulEquiv (R : Submodule k TV) :
    (QP R ≃ₐᵍ[k] QP R) ≃* quadraticGradedAut k V R where
  toFun e := ⟨quadraticDegOneEquiv R R e, diagMapRel_quadraticDegOneEquiv R R e⟩
  invFun ϕ := quadraticGradedAut.toGradedAlgEquiv ϕ
  left_inv e := GradedAlgEquiv.toAlgEquiv_injective <| AlgEquiv.ext fun x ↦ AlgHom.congr_fun
    (QuadraticQuotient.algHom_ext (f := (quadraticGradedAut.toGradedAlgEquiv
      ⟨quadraticDegOneEquiv R R e, diagMapRel_quadraticDegOneEquiv R R e⟩).toAlgEquiv.toAlgHom)
      (g := e.toAlgEquiv.toAlgHom)
      fun v ↦ (quadraticGradedAut.toGradedAlgEquiv_ι _ v).trans (quadraticDegOneEquiv_ι R R e v)) x
  right_inv ϕ := Subtype.ext <| LinearEquiv.ext fun v ↦ QuadraticQuotient.ι_injective R <|
    (quadraticDegOneEquiv_ι R R _ v).trans (quadraticGradedAut.toGradedAlgEquiv_ι ϕ v)
  map_mul' e₁ e₂ := Subtype.ext <| LinearEquiv.ext fun v ↦ QuadraticQuotient.ι_injective R <| by
    change QuadraticQuotient.ι R (quadraticDegOneEquiv R R (e₁ * e₂) v) =
      QuadraticQuotient.ι R (quadraticDegOneEquiv R R e₁ (quadraticDegOneEquiv R R e₂ v))
    simp [GradedAlgEquiv.mul_apply]
@[simp, grind =] theorem quadraticGradedAutMulEquiv_symm_apply (R : Submodule k TV)
    (ϕ : quadraticGradedAut k V R) :
    (quadraticGradedAutMulEquiv R).symm ϕ = quadraticGradedAut.toGradedAlgEquiv ϕ := rfl
@[simp, grind =] theorem ι_quadraticGradedAutMulEquiv_apply (R : Submodule k TV)
    (e : QP R ≃ₐᵍ[k] QP R) (v : V) :
    QuadraticQuotient.ι R ((quadraticGradedAutMulEquiv R e).1 v) =
      e (QuadraticQuotient.ι R v) := quadraticDegOneEquiv_ι R R e v
/-- For `ϕ ∈ quadraticGradedAut k V R`, the left twist `(ϕ ⊗ id)(R)` agrees with `(id ⊗ ϕ⁻¹)(R)`. -/
theorem twistRel_eq_mapRel_refl_symm {R : Submodule k TV} {ϕ : V ≃ₗ[k] V}
    (hϕ : ϕ ∈ quadraticGradedAut k V R) :
    twistRel ϕ R = mapRel (LinearEquiv.refl k V) ϕ.symm R := by
  have hinv := (mem_quadraticGradedAut_iff k V ϕ.symm).1 ((quadraticGradedAut k V R).inv_mem hϕ)
  conv_lhs => rw [twistRel_def, ← hinv, diagMapRel_def, mapRel_mapRel]
  rw [LinearEquiv.symm_trans_self, LinearEquiv.trans_refl]

private theorem isZTwistSeq_shift {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) : IsZTwistSeq (fun p ↦ ψ (n + p)) R R' := fun p ↦ by
  simpa [add_assoc] using (isZTwistSeq_iff ψ R R').1 hψ (n + p)
private def zTwistRightPieceMap (R : Submodule k TV) (β : ℤ → (V ≃ₗ[k] V)) (p : ℤ) :
    QP R p →ₗ[k] V →ₗ[k] QQ R where
  toFun x := ((LinearMap.mulLeft k (x : QQ R)).comp (QuadraticQuotient.ι R)).comp (β p).toLinearMap
  map_add' x₁ x₂ := LinearMap.ext fun _ ↦ add_mul x₁.1 x₂.1 _
  map_smul' r x := LinearMap.ext fun _ ↦ Algebra.smul_mul_assoc r x.1 _
private noncomputable def zTwistRightOpMap (R : Submodule k TV) (β : ℤ → (V ≃ₗ[k] V)) :
    V →ₗ[k] (Module.End k (QQ R))ᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv k).toLinearMap.comp
    (((DirectSum.toModule k ℤ (V →ₗ[k] QQ R) (zTwistRightPieceMap R β)).comp
      (DirectSum.decomposeLinearEquiv (QP R)).toLinearMap).flip)
private theorem unop_zTwistRightOpMap_of_mem (R : Submodule k TV) (β : ℤ → (V ≃ₗ[k] V)) (u : V)
    {p : ℤ} {x : QQ R} (hx : x ∈ QP R p) :
    (zTwistRightOpMap R β u).unop x = x * QuadraticQuotient.ι R (β p u) := by
  change (DirectSum.toModule k ℤ (V →ₗ[k] QQ R) (zTwistRightPieceMap R β)
    (DirectSum.decomposeLinearEquiv (QP R) x)) u = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe (QP R) p ⟨x, hx⟩, DirectSum.toModule_lof]; rfl
private theorem zTwistRightLift_vanishes {R' R : Submodule k TV} {β : ℤ → (V ≃ₗ[k] V)}
    (hβ : IsZTwistSeq β R' R) (r' : TV) (hr' : r' ∈ R') :
    TensorAlgebra.lift k (zTwistRightOpMap R β) (t2T r') = 0 := by
  have happly : ∀ {p : ℤ} {x : QQ R} (_ : x ∈ QP R p) (s : TV),
      (TensorAlgebra.lift k (zTwistRightOpMap R β) (t2T s)).unop x =
        x * QuadraticQuotient.mkAlgHom R (t2T (TensorProduct.congr (β p) (β (p + 1)) s)) :=
    fun {p x} hx s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul u w =>
        simp only [tensorSquareToTensorAlgebra_tmul, map_mul, TensorAlgebra.lift_ι_apply,
          MulOpposite.unop_mul, mul_apply_eq_comp, TensorProduct.congr_tmul,
          QuadraticQuotient.mkAlgHom_ι]
        have h1 : (zTwistRightOpMap R β u).unop x ∈ QP R (p + 1) :=
          unop_zTwistRightOpMap_of_mem R β u hx ▸
            SetLike.GradedMul.mul_mem hx (QuadraticQuotient.ι_mem_piece_one R _)
        rw [unop_zTwistRightOpMap_of_mem R β w h1, unop_zTwistRightOpMap_of_mem R β u hx, mul_assoc]
      | add _ _ h₁ h₂ =>
        simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, h₁, h₂, mul_add]
  apply MulOpposite.unop_injective; rw [MulOpposite.unop_zero]; refine LinearMap.ext fun x ↦ ?_
  induction x using DirectSum.Decomposition.inductionOn (QP R) with
  | zero => simp
  | @homogeneous p x =>
    rw [happly x.2 r', LinearMap.zero_apply, QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero
      ((isZTwistSeq_iff β R' R).1 hβ p ▸ Submodule.mem_map_of_mem hr'), mul_zero]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.zero_apply] at h₁ h₂ ⊢; rw [h₁, h₂, add_zero]
private noncomputable def zTwistRightAlgHom {R' R : Submodule k TV} {β : ℤ → (V ≃ₗ[k] V)}
    (hβ : IsZTwistSeq β R' R) : QQ R' →ₐ[k] (Module.End k (QQ R))ᵐᵒᵖ :=
  QuadraticQuotient.liftAlgHom R' (zTwistRightOpMap R β) (zTwistRightLift_vanishes hβ)
private theorem zTwistRightAlgHom_leftMul {R' R : Submodule k TV} {β : ℤ → (V ≃ₗ[k] V)}
    (hβ : IsZTwistSeq β R' R) (n : ℤ) {p : ℤ} {x : QQ R} (hx : x ∈ QP R p)
    (a' : QQ R') (y : QQ R) :
    (zTwistRightAlgHom (isZTwistSeq_shift hβ n) a').unop (x * y) =
      x * (zTwistRightAlgHom (isZTwistSeq_shift hβ (n + p)) a').unop y := by
  obtain ⟨t, rfl⟩ := QuadraticQuotient.mkAlgHom_surjective R' a'
  induction t using TensorAlgebra.induction generalizing y with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; simp [Algebra.algebraMap_eq_smul_one]
  | ι u =>
    rw [QuadraticQuotient.mkAlgHom_ι, zTwistRightAlgHom, zTwistRightAlgHom,
      QuadraticQuotient.liftAlgHom_ι, QuadraticQuotient.liftAlgHom_ι]
    induction y using DirectSum.Decomposition.inductionOn (QP R) with
    | zero => simp
    | @homogeneous q y =>
      rw [unop_zTwistRightOpMap_of_mem R _ u (SetLike.GradedMul.mul_mem hx y.2),
        unop_zTwistRightOpMap_of_mem R _ u y.2, mul_assoc, show n + (p + q) = n + p + q by omega]
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | mul _ _ h₁ h₂ => simp only [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]; rw [h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, h₁, h₂, mul_add]
private noncomputable def zTwistLinearMap {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) : QQ R →ₗ[k] QQ R' where
  toFun a := (zTwistRightAlgHom (isZTwistSeq_shift hψ n) a).unop 1
  map_add' _ _ := by simp
  map_smul' _ _ := by rw [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, RingHom.id_apply]
private theorem zTwistLinearMap_ι {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) (v : V) :
    zTwistLinearMap hψ n (QuadraticQuotient.ι R v) = QuadraticQuotient.ι R' (ψ n v) := by
  change (zTwistRightAlgHom (isZTwistSeq_shift hψ n) (QuadraticQuotient.ι R v)).unop 1 = _
  rw [zTwistRightAlgHom, QuadraticQuotient.liftAlgHom_ι,
    unop_zTwistRightOpMap_of_mem R' _ v SetLike.GradedOne.one_mem, one_mul, add_zero]
private theorem zTwistLinearMap_mul_of_mem {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) {m : ℤ} {a : QQ R}
    (ha : zTwistLinearMap hψ n a ∈ QP R' m) (b : QQ R) :
    zTwistLinearMap hψ n (a * b) = zTwistLinearMap hψ n a * zTwistLinearMap hψ (n + m) b := by
  change (zTwistRightAlgHom (isZTwistSeq_shift hψ n) (a * b)).unop 1 = _
  rw [map_mul, MulOpposite.unop_mul, mul_apply_eq_comp]
  change (zTwistRightAlgHom (isZTwistSeq_shift hψ n) b).unop (zTwistLinearMap hψ n a) = _
  conv_lhs => rw [← mul_one (zTwistLinearMap hψ n a)]
  exact zTwistRightAlgHom_leftMul hψ n ha b 1
private theorem zTwistLinearMap_ι_mul {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) (v : V) (b : QQ R) :
    zTwistLinearMap hψ n (QuadraticQuotient.ι R v * b) =
      QuadraticQuotient.ι R' (ψ n v) * zTwistLinearMap hψ (n + 1) b := by
  have hmem : zTwistLinearMap hψ n (QuadraticQuotient.ι R v) ∈ QP R' 1 :=
    zTwistLinearMap_ι hψ n v ▸ QuadraticQuotient.ι_mem_piece_one R' _
  rw [zTwistLinearMap_mul_of_mem hψ n hmem b, zTwistLinearMap_ι]
private theorem tensorAlgebraPiece_degOne_le {n : ℤ} {C : Submodule k (TensorAlgebra k V)}
    (hC : ∀ (m : ℕ) (u : Fin m → V), (m : ℤ) = n → TensorAlgebra.tprod k V m u ∈ C) :
    TauCeti.tensorAlgebraPiece (degOneGrading k V) n ≤ C :=
  TauCeti.tensorAlgebraPiece_le fun m d u hu hd ↦ by
    by_cases h0 : ∃ i : Fin m, u i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [TensorAlgebra.tprod_apply, List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)]
      exact zero_mem _
    · push Not at h0
      have hd1 : ∀ i, d i = 1 := fun i ↦
        ((mem_degOneGrading_piece_iff k V).1 (hu i)).resolve_right (h0 i)
      exact hC m u (by simpa [hd1] using hd)
private theorem zTwistLinearMap_mem {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n m : ℤ) {a : QQ R} (ha : a ∈ QP R m) :
    zTwistLinearMap hψ n a ∈ QP R' m := by
  obtain ⟨t, ht, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).1 ha
  let C : Submodule k (TensorAlgebra k V) :=
    { carrier := {t | ∀ q, zTwistLinearMap hψ q (QuadraticQuotient.mkAlgHom R t) ∈ QP R' m}
      add_mem' := fun h₁ h₂ q ↦ by rw [map_add, map_add]; exact add_mem (h₁ q) (h₂ q)
      zero_mem' := fun _ ↦ by simp
      smul_mem' := fun c _ hc q ↦ by rw [map_smul, map_smul]; exact Submodule.smul_mem _ c (hc q) }
  refine tensorAlgebraPiece_degOne_le (C := C) (fun r u hrm q ↦ ?_) ht n
  rw [← hrm, TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn]
  have hlist : ∀ (l : List V) (q : ℤ),
      zTwistLinearMap hψ q ((l.map (QuadraticQuotient.ι R)).prod) ∈ QP R' (l.length : ℤ) := by
    intro l; induction l with
    | nil => intro q; simpa [zTwistLinearMap] using SetLike.GradedOne.one_mem
    | cons v vs ih =>
      intro q; simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      rw [zTwistLinearMap_ι_mul, show (vs.length : ℤ) + 1 = 1 + (vs.length : ℤ) by omega]
      exact SetLike.GradedMul.mul_mem (QuadraticQuotient.ι_mem_piece_one R' _) (ih (q + 1))
  simpa [List.map_ofFn, Function.comp_def] using hlist (List.ofFn u) q
private theorem zTwistLinearMap_left_inv {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) (a : QQ R) :
    zTwistLinearMap hψ.symm n (zTwistLinearMap hψ n a) = a := by
  obtain ⟨t, rfl⟩ := QuadraticQuotient.mkAlgHom_surjective R a
  have hgen : ∀ (t₁ : TensorAlgebra k V) (b : QQ R),
      (∀ q, zTwistLinearMap hψ.symm q (zTwistLinearMap hψ q b) = b) → ∀ q,
        zTwistLinearMap hψ.symm q (zTwistLinearMap hψ q (QuadraticQuotient.mkAlgHom R t₁ * b)) =
          QuadraticQuotient.mkAlgHom R t₁ * b := fun t₁ ↦ by
    induction t₁ using TensorAlgebra.induction with
    | algebraMap c => intro b hb q; rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, map_smul, hb q]
    | ι v => intro b hb q; rw [QuadraticQuotient.mkAlgHom_ι, zTwistLinearMap_ι_mul,
        zTwistLinearMap_ι_mul, LinearEquiv.symm_apply_apply, hb (q + 1)]
    | mul _ _ h₁ h₂ =>
      intro b hb q; rw [map_mul (QuadraticQuotient.mkAlgHom R), mul_assoc]; exact h₁ _ (h₂ b hb) q
    | add _ _ h₁ h₂ => intro b hb q; rw [map_add, add_mul, map_add, map_add, h₁ b hb q, h₂ b hb q]
  simpa only [mul_one] using hgen t 1 (fun q ↦ by simp [zTwistLinearMap]) n
private noncomputable def zTwistLinearEquiv {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) : QQ R ≃ₗ[k] QQ R' :=
  LinearEquiv.ofLinearMap (zTwistLinearMap hψ n) (zTwistLinearMap hψ.symm n)
    (LinearMap.ext (zTwistLinearMap_left_inv hψ.symm n))
    (LinearMap.ext (zTwistLinearMap_left_inv hψ n))
private noncomputable def zTwistSystemOfSeq {R R' : Submodule k TV} {ψ : ℤ → (V ≃ₗ[k] V)}
    (hψ : IsZTwistSeq ψ R R') (n : ℤ) : QQ R ≃ₗ[k] QQ R :=
  (zTwistLinearEquiv hψ 0).trans (zTwistLinearEquiv hψ n).symm
private theorem isInvertibleZhangTwist_zTwistSystemOfSeq {R R' : Submodule k TV}
    {ψ : ℤ → (V ≃ₗ[k] V)} (hψ : IsZTwistSeq ψ R R') :
    IsInvertibleZhangTwist (QP R) (zTwistSystemOfSeq hψ) where
  map_mem n m _ hx := zTwistLinearMap_mem hψ.symm n m (zTwistLinearMap_mem hψ 0 m hx)
  zero_eq_id := LinearMap.ext fun x ↦ (zTwistLinearEquiv hψ 0).symm_apply_apply x
  map_one n := by simp [zTwistSystemOfSeq, zTwistLinearEquiv, zTwistLinearMap]
  cocycle n m _ y z hy _ := by
    have hprod : y * zTwistSystemOfSeq hψ m z =
        zTwistLinearMap hψ.symm 0 (zTwistLinearMap hψ 0 y * zTwistLinearMap hψ 0 z) := by
      rw [zTwistLinearMap_mul_of_mem hψ.symm 0 (by rwa [zTwistLinearMap_left_inv]), zero_add,
        zTwistLinearMap_left_inv]; rfl
    change zTwistLinearMap hψ.symm n (zTwistLinearMap hψ 0 (y * zTwistSystemOfSeq hψ m z)) =
      zTwistLinearMap hψ.symm n (zTwistLinearMap hψ 0 y) *
        zTwistLinearMap hψ.symm (n + m) (zTwistLinearMap hψ 0 z)
    rw [hprod, zTwistLinearMap_left_inv hψ.symm 0]
    exact zTwistLinearMap_mul_of_mem hψ.symm n
      (zTwistLinearMap_mem hψ.symm n m (zTwistLinearMap_mem hψ 0 m hy)) _
  symm_map_mem n m _ hx := zTwistLinearMap_mem hψ.symm 0 m (zTwistLinearMap_mem hψ n m hx)

/-- There exists an invertible Zhang twisting system `τ` on `QuadraticQuotient R` whose twisted
graded algebra is graded `k`-algebra isomorphic to `QuadraticQuotient R'` if and only if
`IsQuadraticMoritaEquiv R R'` holds. -/
theorem exists_invertibleZhangTwist_gradedAlgEquiv_iff (R R' : Submodule k TV) :
    (∃ (τ : ℤ → (QQ R ≃ₗ[k] QQ R)) (_ : IsInvertibleZhangTwist (QP R) τ),
      Nonempty (zhangTwistPiece (QP R) (fun n ↦ (τ n).toLinearMap) ≃ₐᵍ[k] QP R')) ↔
      IsQuadraticMoritaEquiv R R' := by
  constructor
  · rintro ⟨τ, hτ, ⟨e⟩⟩
    let τₗ : ℤ → (QQ R →ₗ[k] QQ R) := fun n ↦ (τ n).toLinearMap
    let pieceOne := QuadraticQuotient.pieceOneEquiv R
    let τPiece : ℤ → (QP R 1 ≃ₗ[k] QP R 1) := fun n ↦
      { toFun := fun x ↦ ⟨τ n x.1, hτ.map_mem n 1 x.2⟩
        invFun := fun x ↦ ⟨(τ n).symm x.1, hτ.symm_map_mem n 1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (τ n) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (τ n) c x.1)
        left_inv := fun x ↦ Subtype.ext ((τ n).symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext ((τ n).apply_symm_apply x.1) }
    let t : ℤ → (V ≃ₗ[k] V) := fun n ↦ pieceOne.trans ((τPiece n).trans pieceOne.symm)
    let ϕ : V ≃ₗ[k] V := pieceOne.trans ((zhangTwistPieceLinearEquiv (QP R) τₗ 1).symm.trans
      ((e.gradedLinearEquiv 1).trans (QuadraticQuotient.pieceOneEquiv R').symm))
    have hϕ_symm_ι : ∀ u : V, e.symm (QuadraticQuotient.ι R' u) =
        toZhangTwist (QP R) τₗ (QuadraticQuotient.ι R (ϕ.symm u)) := fun u ↦ e.injective (by
      change e (e.symm _) = e _; rw [GradedAlgEquiv.apply_symm_apply]; simp [ϕ, pieceOne])
    let ψ : ℤ → (V ≃ₗ[k] V) := fun n ↦ (t n).symm.trans ϕ
    refine ⟨ψ, fun n ↦ ?_⟩
    have hrel : ∀ y : TV, τ n (ofZhangTwist (QP R) τₗ
        (e.symm (QuadraticQuotient.mkAlgHom R' (t2T y)))) =
        QuadraticQuotient.mkAlgHom R (t2T (TensorProduct.congr (ψ n).symm (ψ (n + 1)).symm y)) :=
      fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul u w =>
          simp only [tensorSquareToTensorAlgebra_tmul, map_mul, QuadraticQuotient.mkAlgHom_ι,
            hϕ_symm_ι, ofZhangTwist_mul_of_mem (QP R) τₗ (QuadraticQuotient.ι_mem_piece_one R _),
            TensorProduct.congr_tmul]
          have hcoc := hτ.cocycle n 1 1 (QuadraticQuotient.ι_mem_piece_one R (ϕ.symm u))
            (QuadraticQuotient.ι_mem_piece_one R (ϕ.symm w))
          simp only [τₗ, LinearEquiv.coe_coe] at hcoc ⊢; rw [hcoc]; simp [t, τPiece, pieceOne, ψ]
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    ext y; rw [mem_mapRel_iff, ← QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero_iff R, ← hrel y,
      ← QuadraticQuotient.mkAlgHom_tensorSquare_eq_zero_iff R']
    exact ⟨fun h0 ↦ e.symm.injective <| (ofZhangTwist (QP R) τₗ).injective <| (τ n).injective <|
      by simpa using h0, fun h0 ↦ by simp [h0]⟩
  · rintro ⟨ψ, hψ⟩
    let τ := zTwistSystemOfSeq hψ
    let τₗ : ℤ → (QQ R →ₗ[k] QQ R) := fun n ↦ (τ n).toLinearMap
    have : IsZhangTwist (QP R) τₗ := (isInvertibleZhangTwist_zTwistSystemOfSeq hψ).toIsZhangTwist
    let linEquiv : ZhangTwist (QP R) τₗ ≃ₗ[k] QQ R' :=
      (ofZhangTwist (QP R) τₗ).trans (zTwistLinearEquiv hψ 0)
    have hmul : ∀ x y, linEquiv (x * y) = linEquiv x * linEquiv y := fun x y ↦ by
      obtain ⟨a, rfl⟩ := (toZhangTwist (QP R) τₗ).surjective x
      obtain ⟨b, rfl⟩ := (toZhangTwist (QP R) τₗ).surjective y
      induction a using DirectSum.Decomposition.inductionOn (QP R) with
      | zero => simp [map_zero]
      | @homogeneous m a =>
        simp only [linEquiv, LinearEquiv.trans_apply, toZhangTwist_mul_of_mem (QP R) τₗ a.2,
          ofZhangTwist_toZhangTwist]
        change zTwistLinearMap hψ 0 (a.1 * zTwistLinearMap hψ.symm m (zTwistLinearMap hψ 0 b)) =
          zTwistLinearMap hψ 0 a.1 * zTwistLinearMap hψ 0 b
        rw [zTwistLinearMap_mul_of_mem hψ 0 (zTwistLinearMap_mem hψ 0 m a.2), zero_add,
          zTwistLinearMap_left_inv hψ.symm m]
      | add _ _ h₁ h₂ => simp only [map_add, add_mul] at h₁ h₂ ⊢; rw [h₁, h₂]
    let algEquiv : ZhangTwist (QP R) τₗ ≃ₐ[k] QQ R' :=
      AlgEquiv.ofLinearEquiv linEquiv (by simp [linEquiv, zTwistLinearEquiv, zTwistLinearMap]) hmul
    refine ⟨τ, isInvertibleZhangTwist_zTwistSystemOfSeq hψ, ⟨{ algEquiv, algEquiv.toAlgHom with
      map_mem := fun {_ x} hx ↦ zTwistLinearMap_mem hψ 0 _
        ((mem_zhangTwistPiece_iff (QP R) τₗ).1 hx) }⟩⟩
variable (k) in
/-- Over any nontrivial commutative ring `k`, twisting `counterexampleRel k` by the non-automorphism
`counterexampleSwapEquiv k` is not graded `k`-algebra isomorphic to any invertible Zhang twist of
`QuadraticQuotient (counterexampleRel k)`. -/
theorem not_exists_zhangTwist_gradedAlgEquiv_counterexample [Nontrivial k] :
    ¬ ∃ (τ : ℤ → (QQ (counterexampleRel k) ≃ₗ[k] QQ (counterexampleRel k)))
        (_ : IsInvertibleZhangTwist (QP (counterexampleRel k)) τ),
        Nonempty (zhangTwistPiece (QP (counterexampleRel k)) (fun n ↦ (τ n).toLinearMap) ≃ₐᵍ[k]
          QP (twistRel (counterexampleSwapEquiv k) (counterexampleRel k))) :=
  (exists_invertibleZhangTwist_gradedAlgEquiv_iff (counterexampleRel k)
      (twistRel (counterexampleSwapEquiv k) (counterexampleRel k))).1.mt
    (not_isQuadraticMoritaEquiv_counterexample k)
end ZhangTwistIff

/-! ### 2. Three-Variable Bilinear Evaluation and `3 × 3` Left-Evaluation Matrix -/
section ThreeVarEvalMatrix
variable {k : Type*} [CommRing k]
local notation "V3" => Fin 3 → k
local notation "T3" => (Fin 3 → k) ⊗[k] (Fin 3 → k)

/-- Diagonal congruence scales the `3 × 3` coefficient-matrix determinant by `(det P) ^ 2`. -/
theorem det_tensorToMatrix3_diag (ϕ : V3 ≃ₗ[k] V3) (x : T3) :
    (tensorToMatrix3 k (TensorProduct.congr ϕ ϕ x)).det =
      (LinearMap.toMatrix' ϕ.toLinearMap).det ^ 2 * (tensorToMatrix3 k x).det := by
  rw [det_tensorToMatrix3_congr]; ring
/-- Left-factor twisting scales the `3 × 3` coefficient-matrix determinant by `det P`. -/
theorem det_tensorToMatrix3_twist (ϕ : V3 ≃ₗ[k] V3) (x : T3) :
    (tensorToMatrix3 k (TensorProduct.congr ϕ (LinearEquiv.refl k _) x)).det =
      (LinearMap.toMatrix' ϕ.toLinearMap).det * (tensorToMatrix3 k x).det := by
  rw [det_tensorToMatrix3_congr, show (LinearEquiv.refl k V3).toLinearMap = LinearMap.id from rfl,
    LinearMap.toMatrix'_id, Matrix.det_one]; ring
/-- Bilinear coordinate evaluation `u ⬝ᵥ (tensorToMatrix3 k f *ᵥ v)` of a three-variable quadratic
tensor `f : (Fin 3 → k) ⊗[k] (Fin 3 → k)` on dual coordinate vectors `u, v : Fin 3 → k`. -/
def evalRel3 (f : T3) (u v : V3) : k := u ⬝ᵥ (tensorToMatrix3 k f *ᵥ v)
theorem evalRel3_def (f : T3) (u v : V3) : evalRel3 f u v = u ⬝ᵥ (tensorToMatrix3 k f *ᵥ v) := rfl
@[simp, grind =] theorem evalRel3_tmul (x y u v : V3) :
    evalRel3 (x ⊗ₜ[k] y) u v = (u ⬝ᵥ x) * (v ⬝ᵥ y) := by
  simp only [evalRel3_def, Matrix.mulVec, dotProduct, tensorToMatrix3_apply, evalCoordPair_tmul,
    Fin.sum_univ_three]; ring
@[simp, grind =] theorem evalRel3_zero_left (u v : V3) : evalRel3 (0 : T3) u v = 0 := by
  simp [evalRel3_def]
@[simp, grind =] theorem evalRel3_add_left (f g : T3) (u v : V3) :
    evalRel3 (f + g) u v = evalRel3 f u v + evalRel3 g u v := by
  simp [evalRel3_def, Matrix.add_mulVec, dotProduct_add]
@[simp, grind =] theorem evalRel3_smul_left (c : k) (f : T3) (u v : V3) :
    evalRel3 (c • f) u v = c * evalRel3 f u v := by simp [evalRel3_def, Matrix.smul_mulVec]
@[simp, grind =] theorem evalRel3_neg_left (f : T3) (u v : V3) :
    evalRel3 (-f) u v = -evalRel3 f u v := by simp [evalRel3_def, Matrix.neg_mulVec]
@[simp, grind =] theorem evalRel3_sub_left (f g : T3) (u v : V3) :
    evalRel3 (f - g) u v = evalRel3 f u v - evalRel3 g u v := by
  rw [sub_eq_add_neg, evalRel3_add_left, evalRel3_neg_left, sub_eq_add_neg]
@[simp, grind =] theorem evalRel3_zero_mid (f : T3) (v : V3) : evalRel3 f 0 v = 0 := by
  simp [evalRel3_def]
@[simp, grind =] theorem evalRel3_add_mid (f : T3) (u₁ u₂ v : V3) :
    evalRel3 f (u₁ + u₂) v = evalRel3 f u₁ v + evalRel3 f u₂ v := by
  simp [evalRel3_def, add_dotProduct]
@[simp, grind =] theorem evalRel3_smul_mid (f : T3) (c : k) (u v : V3) :
    evalRel3 f (c • u) v = c * evalRel3 f u v := by simp [evalRel3_def]
@[simp, grind =] theorem evalRel3_zero_right (f : T3) (u : V3) : evalRel3 f u 0 = 0 := by
  simp [evalRel3_def]
@[simp, grind =] theorem evalRel3_add_right (f : T3) (u v₁ v₂ : V3) :
    evalRel3 f u (v₁ + v₂) = evalRel3 f u v₁ + evalRel3 f u v₂ := by
  simp [evalRel3_def, Matrix.mulVec_add, dotProduct_add]
@[simp, grind =] theorem evalRel3_smul_right (f : T3) (c : k) (u v : V3) :
    evalRel3 f u (c • v) = c * evalRel3 f u v := by simp [evalRel3_def, Matrix.mulVec_smul]
/-- Contragredient transformation of `evalRel3` under `P.mulVecLin ⊗ Q.mulVecLin`. -/
@[simp, grind =] theorem evalRel3_map_mulVecLin (P Q : Matrix (Fin 3) (Fin 3) k) (f : T3)
    (u v : V3) : evalRel3 (TensorProduct.map P.mulVecLin Q.mulVecLin f) u v =
      evalRel3 f (Pᵀ *ᵥ u) (Qᵀ *ᵥ v) := by
  rw [evalRel3_def, evalRel3_def, tensorToMatrix3_map_mulVecLin, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
/-- Contragredient transformation of `evalRel3` under `TensorProduct.congr ϕ ψ`. -/
@[simp, grind =] theorem evalRel3_congr (ϕ ψ : V3 ≃ₗ[k] V3) (f : T3) (u v : V3) :
    evalRel3 (TensorProduct.congr ϕ ψ f) u v = evalRel3 f
      ((LinearMap.toMatrix' ϕ.toLinearMap)ᵀ *ᵥ u) ((LinearMap.toMatrix' ψ.toLinearMap)ᵀ *ᵥ v) := by
  rw [evalRel3_def, evalRel3_def, tensorToMatrix3_congr_mulVecLin, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
/-- The `3 × 3` left-evaluation matrix `M(u)` of three quadratic relations `f₁, f₂, f₃`, whose rows
`0, 1, 2` are `u ᵥ* tensorToMatrix3 k f_r`. -/
def leftEvalMatrix3 (f₁ f₂ f₃ : T3) (u : V3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of ![u ᵥ* tensorToMatrix3 k f₁, u ᵥ* tensorToMatrix3 k f₂, u ᵥ* tensorToMatrix3 k f₃]
theorem leftEvalMatrix3_def (f₁ f₂ f₃ : T3) (u : V3) : leftEvalMatrix3 f₁ f₂ f₃ u = Matrix.of
    ![u ᵥ* tensorToMatrix3 k f₁, u ᵥ* tensorToMatrix3 k f₂, u ᵥ* tensorToMatrix3 k f₃] := rfl
@[simp, grind =] theorem leftEvalMatrix3_zero (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 f₁ f₂ f₃ u 0 = u ᵥ* tensorToMatrix3 k f₁ := rfl
@[simp, grind =] theorem leftEvalMatrix3_one (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 f₁ f₂ f₃ u 1 = u ᵥ* tensorToMatrix3 k f₂ := rfl
@[simp, grind =] theorem leftEvalMatrix3_two (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 f₁ f₂ f₃ u 2 = u ᵥ* tensorToMatrix3 k f₃ := rfl
/-- Multiplying `leftEvalMatrix3 f₁ f₂ f₃ u` by `v` evaluates `(f₁(u, v), f₂(u, v), f₃(u, v))`. -/
@[simp, grind =] theorem leftEvalMatrix3_mulVec (f₁ f₂ f₃ : T3) (u v : V3) :
    leftEvalMatrix3 f₁ f₂ f₃ u *ᵥ v = ![evalRel3 f₁ u v, evalRel3 f₂ u v, evalRel3 f₃ u v] := by
  ext r; fin_cases r <;> simp [Matrix.mulVec, evalRel3_def, Matrix.dotProduct_mulVec]
/-- Transformation of `leftEvalMatrix3` under `TensorProduct.map P.mulVecLin Q.mulVecLin`. -/
theorem leftEvalMatrix3_map_mulVecLin (P Q : Matrix (Fin 3) (Fin 3) k) (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 (TensorProduct.map P.mulVecLin Q.mulVecLin f₁)
      (TensorProduct.map P.mulVecLin Q.mulVecLin f₂)
      (TensorProduct.map P.mulVecLin Q.mulVecLin f₃) u =
      leftEvalMatrix3 f₁ f₂ f₃ (Pᵀ *ᵥ u) * Qᵀ := by
  have hrow : ∀ f : T3, ∀ j : Fin 3,
      (u ᵥ* tensorToMatrix3 k (TensorProduct.map P.mulVecLin Q.mulVecLin f)) j =
        (((Pᵀ *ᵥ u) ᵥ* tensorToMatrix3 k f) ᵥ* Qᵀ) j := fun f j ↦ by
    rw [tensorToMatrix3_map_mulVecLin, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      Matrix.mulVec_transpose]
  ext r j; fin_cases r <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, leftEvalMatrix3_zero, leftEvalMatrix3_one,
      leftEvalMatrix3_two, Matrix.mul_apply, hrow]; rfl
/-- Determinant transformation of `leftEvalMatrix3` under `P.mulVecLin ⊗ Q.mulVecLin`. -/
theorem det_leftEvalMatrix3_map_mulVecLin (P Q : Matrix (Fin 3) (Fin 3) k) (f₁ f₂ f₃ : T3)
    (u : V3) : (leftEvalMatrix3 (TensorProduct.map P.mulVecLin Q.mulVecLin f₁)
      (TensorProduct.map P.mulVecLin Q.mulVecLin f₂)
      (TensorProduct.map P.mulVecLin Q.mulVecLin f₃) u).det =
      Q.det * (leftEvalMatrix3 f₁ f₂ f₃ (Pᵀ *ᵥ u)).det := by
  rw [leftEvalMatrix3_map_mulVecLin, Matrix.det_mul, Matrix.det_transpose, mul_comm]
/-- Transformation of `leftEvalMatrix3` under `TensorProduct.congr ϕ ψ`. -/
theorem leftEvalMatrix3_congr (ϕ ψ : V3 ≃ₗ[k] V3) (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 (TensorProduct.congr ϕ ψ f₁) (TensorProduct.congr ϕ ψ f₂)
      (TensorProduct.congr ϕ ψ f₃) u =
      leftEvalMatrix3 f₁ f₂ f₃ ((LinearMap.toMatrix' ϕ.toLinearMap)ᵀ *ᵥ u) *
        (LinearMap.toMatrix' ψ.toLinearMap)ᵀ := by
  have hmap : ∀ f, TensorProduct.congr ϕ ψ f = TensorProduct.map
      (LinearMap.toMatrix' ϕ.toLinearMap).mulVecLin
      (LinearMap.toMatrix' ψ.toLinearMap).mulVecLin f := fun f ↦ by
    induction f using TensorProduct.inductionOn with
    | tmul _ _ => simp [LinearMap.toMatrix'_mulVec]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  rw [hmap f₁, hmap f₂, hmap f₃]; exact leftEvalMatrix3_map_mulVecLin _ _ f₁ f₂ f₃ u
/-- Determinant transformation of `leftEvalMatrix3` under `TensorProduct.congr ϕ ψ`. -/
theorem det_leftEvalMatrix3_congr (ϕ ψ : V3 ≃ₗ[k] V3) (f₁ f₂ f₃ : T3) (u : V3) :
    (leftEvalMatrix3 (TensorProduct.congr ϕ ψ f₁) (TensorProduct.congr ϕ ψ f₂)
      (TensorProduct.congr ϕ ψ f₃) u).det = (LinearMap.toMatrix' ψ.toLinearMap).det *
        (leftEvalMatrix3 f₁ f₂ f₃ ((LinearMap.toMatrix' ϕ.toLinearMap)ᵀ *ᵥ u)).det := by
  rw [leftEvalMatrix3_congr, Matrix.det_mul, Matrix.det_transpose, mul_comm]
/-- Changing the relation basis `(f₁, f₂, f₃)` by `S` left-multiplies `leftEvalMatrix3` by `S`. -/
theorem leftEvalMatrix3_rowChange (S : Matrix (Fin 3) (Fin 3) k) (f₁ f₂ f₃ : T3) (u : V3) :
    leftEvalMatrix3 (∑ r : Fin 3, S 0 r • ![f₁, f₂, f₃] r) (∑ r : Fin 3, S 1 r • ![f₁, f₂, f₃] r)
      (∑ r : Fin 3, S 2 r • ![f₁, f₂, f₃] r) u = S * leftEvalMatrix3 f₁ f₂ f₃ u := by
  ext i j; fin_cases i <;>
    simp [leftEvalMatrix3_def, Fin.sum_univ_three, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.mul_apply]
/-- Changing the relation basis `(f₁, f₂, f₃)` by `S` scales `det (leftEvalMatrix3 ...)` by
`S.det`. -/
theorem det_leftEvalMatrix3_rowChange (S : Matrix (Fin 3) (Fin 3) k) (f₁ f₂ f₃ : T3) (u : V3) :
    (leftEvalMatrix3 (∑ r : Fin 3, S 0 r • ![f₁, f₂, f₃] r) (∑ r : Fin 3, S 1 r • ![f₁, f₂, f₃] r)
      (∑ r : Fin 3, S 2 r • ![f₁, f₂, f₃] r) u).det = S.det * (leftEvalMatrix3 f₁ f₂ f₃ u).det := by
  rw [leftEvalMatrix3_rowChange, Matrix.det_mul]
/-- Over an integral domain (in particular any field), there exists a nonzero `v : Fin 3 → k`
annihilated by `evalRel3 f_r u` for `r = 1, 2, 3` iff `(leftEvalMatrix3 f₁ f₂ f₃ u).det = 0`. -/
theorem exists_ne_zero_evalRel3_eq_zero_iff_det_eq_zero [IsDomain k] (f₁ f₂ f₃ : T3) (u : V3) :
    (∃ v : V3, v ≠ 0 ∧ evalRel3 f₁ u v = 0 ∧ evalRel3 f₂ u v = 0 ∧ evalRel3 f₃ u v = 0) ↔
      (leftEvalMatrix3 f₁ f₂ f₃ u).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [leftEvalMatrix3_mulVec]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ by ext r; fin_cases r <;> assumption,
    fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩⟩
end ThreeVarEvalMatrix

/-! ### 3. Abstract Bilinear Dual Evaluation, Geometric Pairs, and Mori's Criteria -/
section GeometricPairs
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
local notation "PD" => ℙ k (Module.Dual k V)
local notation "TV" => V ⊗[k] V
/-- Multilinear evaluation `evalDualPair : (V ⊗[k] V) →ₗ[k] Dual k V →ₗ[k] Dual k V →ₗ[k] k`
sending `v ⊗ₜ w` to `(ξ, η) ↦ ξ v * η w`. -/
def evalDualPair : TV →ₗ[k] Module.Dual k V →ₗ[k] Module.Dual k V →ₗ[k] k :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun (v w : V) ↦ LinearMap.mk₂ k (fun (ξ η : Module.Dual k V) ↦ ξ v * η w)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_left_comm])
@[simp, grind =] theorem evalDualPair_tmul (v w : V) (ξ η : Module.Dual k V) :
    evalDualPair (v ⊗ₜ[k] w) ξ η = ξ v * η w := rfl
/-- Dual linear automorphism `ϕ^* : Dual k V ≃ₗ[k] Dual k V` defined by `ϕ^*(ξ)(v) = ξ(ϕ(v))`. -/
def dualLinearEquiv (ϕ : V ≃ₗ[k] V) : Module.Dual k V ≃ₗ[k] Module.Dual k V where
  toFun ξ := ξ.comp ϕ.toLinearMap; invFun ξ := ξ.comp ϕ.symm.toLinearMap
  left_inv ξ := LinearMap.ext fun v ↦ congrArg ξ (ϕ.apply_symm_apply v)
  right_inv ξ := LinearMap.ext fun v ↦ congrArg ξ (ϕ.symm_apply_apply v)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem dualLinearEquiv_apply (ϕ : V ≃ₗ[k] V) (ξ : Module.Dual k V) (v : V) :
    dualLinearEquiv ϕ ξ v = ξ (ϕ v) := rfl
@[simp, grind =] theorem dualLinearEquiv_symm (ϕ : V ≃ₗ[k] V) :
    (dualLinearEquiv ϕ).symm = dualLinearEquiv ϕ.symm := rfl
@[simp, grind =] theorem dualLinearEquiv_refl :
    dualLinearEquiv (LinearEquiv.refl k V) = LinearEquiv.refl k (Module.Dual k V) := rfl
@[simp, grind =] theorem dualLinearEquiv_trans (ϕ₁ ϕ₂ : V ≃ₗ[k] V) :
    dualLinearEquiv (ϕ₁.trans ϕ₂) = (dualLinearEquiv ϕ₂).trans (dualLinearEquiv ϕ₁) := rfl
@[simp, grind =] theorem evalDualPair_congr (ϕ ψ : V ≃ₗ[k] V) (g : TV) (ξ η : Module.Dual k V) :
    evalDualPair (TensorProduct.congr ϕ ψ g) ξ η =
      evalDualPair g (dualLinearEquiv ϕ ξ) (dualLinearEquiv ψ η) := by
  induction g using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
/-- Projective vanishing predicate `g(p, q) = 0` on `ℙ k (Module.Dual k V)`. -/
def vanishesAtProj (g : TV) (p q : PD) : Prop := evalDualPair g p.rep q.rep = 0
theorem vanishesAtProj_def (g : TV) (p q : PD) :
    vanishesAtProj g p q = (evalDualPair g p.rep q.rep = 0) := rfl
@[simp, grind =] theorem vanishesAtProj_mk_iff (g : TV) {ξ η : Module.Dual k V}
    (hξ : ξ ≠ 0) (hη : η ≠ 0) : vanishesAtProj g (Projectivization.mk k ξ hξ)
      (Projectivization.mk k η hη) ↔ evalDualPair g ξ η = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k ξ hξ
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep k η hη
  rw [vanishesAtProj_def, ← ha, ← hb, Units.smul_def, Units.smul_def, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_eq_zero, mul_eq_zero]
  simp [a.ne_zero, b.ne_zero]
@[simp] theorem vanishesAtProj_zero (p q : PD) : vanishesAtProj (0 : TV) p q := by
  simp [vanishesAtProj_def]
/-- Multilinear projective zero locus `𝒱(R) ⊆ ℙ(V*) × ℙ(V*)` of a relation subspace `R`. -/
def zeroLocusRel (R : Submodule k TV) : Set (PD × PD) := {pq | ∀ g ∈ R, vanishesAtProj g pq.1 pq.2}
theorem zeroLocusRel_def (R : Submodule k TV) :
    zeroLocusRel R = {pq | ∀ g ∈ R, vanishesAtProj g pq.1 pq.2} := rfl
@[simp, grind =] theorem mem_zeroLocusRel_iff (R : Submodule k TV) (p q : PD) :
    (p, q) ∈ zeroLocusRel R ↔ ∀ g ∈ R, vanishesAtProj g p q := Iff.rfl
/-- Induced projective automorphism on `ℙ k (Module.Dual k V)` associated to `ϕ : V ≃ₗ[k] V`. -/
noncomputable def dualProjAut (ϕ : V ≃ₗ[k] V) : Equiv.Perm PD :=
  Projectivization.mapEquiv (dualLinearEquiv ϕ)
theorem dualProjAut_def (ϕ : V ≃ₗ[k] V) :
    dualProjAut ϕ = Projectivization.mapEquiv (dualLinearEquiv ϕ) := rfl
@[simp, grind =] theorem dualProjAut_mk (ϕ : V ≃ₗ[k] V) {ξ : Module.Dual k V} (hξ : ξ ≠ 0) :
    dualProjAut ϕ (Projectivization.mk k ξ hξ) = Projectivization.mk k (dualLinearEquiv ϕ ξ)
      (map_zero (dualLinearEquiv ϕ) ▸ (dualLinearEquiv ϕ).injective.ne hξ) := rfl
@[simp, grind =] theorem dualProjAut_symm (ϕ : V ≃ₗ[k] V) :
    (dualProjAut ϕ).symm = dualProjAut ϕ.symm := rfl
@[simp, grind =] theorem dualProjAut_refl : dualProjAut (LinearEquiv.refl k V) = Equiv.refl PD :=
  Projectivization.mapEquiv_refl
@[simp, grind =] theorem dualProjAut_trans (ϕ₁ ϕ₂ : V ≃ₗ[k] V) :
    dualProjAut (ϕ₁.trans ϕ₂) = (dualProjAut ϕ₂).trans (dualProjAut ϕ₁) := by
  rw [dualProjAut_def, dualLinearEquiv_trans, Projectivization.mapEquiv_trans]; rfl
/-- Projective vanishing covariance under `TensorProduct.congr ϕ ψ`. -/
@[simp, grind =] theorem vanishesAtProj_congr (ϕ ψ : V ≃ₗ[k] V) (g : TV) (p q : PD) :
    vanishesAtProj (TensorProduct.congr ϕ ψ g) p q ↔
      vanishesAtProj g (dualProjAut ϕ p) (dualProjAut ψ q) := by
  induction p using Projectivization.ind with | h ξ hξ =>
  induction q using Projectivization.ind with | h η hη => simp
/-- Zero locus covariance under `mapRel ϕ ψ R`. -/
theorem mem_zeroLocusRel_mapRel_iff (ϕ ψ : V ≃ₗ[k] V) (R : Submodule k TV)
    (p q : PD) : (p, q) ∈ zeroLocusRel (mapRel ϕ ψ R) ↔
      (dualProjAut ϕ p, dualProjAut ψ q) ∈ zeroLocusRel R := by
  simp only [mem_zeroLocusRel_iff, mem_mapRel_iff]
  refine ⟨fun h g hg ↦ (vanishesAtProj_congr ϕ ψ g p q).1
    (h _ (((TensorProduct.congr ϕ ψ).symm_apply_apply g).symm ▸ hg)), fun h g hg ↦
    ((TensorProduct.congr ϕ ψ).apply_symm_apply g) ▸ (vanishesAtProj_congr ϕ ψ _ p q).2 (h _ hg)⟩
/-- A bijection `θ : E ≃ E'` is a projective equivalence if it is the restriction of
`dualProjAut ψ` for some `ψ : V ≃ₗ[k] V`. -/
def IsProjectiveEquiv {E E' : Set PD} (θ : E ≃ E') : Prop :=
  ∃ ψ : V ≃ₗ[k] V, ∀ x : E, (θ x : PD) = dualProjAut ψ x.1
theorem isProjectiveEquiv_def {E E' : Set PD} (θ : E ≃ E') :
    IsProjectiveEquiv θ = ∃ ψ : V ≃ₗ[k] V, ∀ x : E, (θ x : PD) = dualProjAut ψ x.1 := rfl
/-- The identity bijection on `E` is a projective equivalence. -/
theorem isProjectiveEquiv_refl (E : Set PD) :
    IsProjectiveEquiv (Equiv.refl E) := ⟨LinearEquiv.refl k V, fun _ ↦ by simp⟩
/-- The inverse of a projective equivalence is a projective equivalence. -/
theorem IsProjectiveEquiv.symm {E E' : Set PD} {θ : E ≃ E'} (hθ : IsProjectiveEquiv θ) :
    IsProjectiveEquiv θ.symm := by
  rcases hθ with ⟨ψ, hψ⟩; refine ⟨ψ.symm, fun y ↦ ?_⟩
  have h1 := hψ (θ.symm y); rw [Equiv.apply_symm_apply] at h1
  rw [h1, ← dualProjAut_symm, Equiv.symm_apply_apply]
/-- The composite of two projective equivalences is a projective equivalence. -/
theorem IsProjectiveEquiv.trans {E₁ E₂ E₃ : Set PD} {θ₁ : E₁ ≃ E₂} {θ₂ : E₂ ≃ E₃}
    (h₁ : IsProjectiveEquiv θ₁) (h₂ : IsProjectiveEquiv θ₂) : IsProjectiveEquiv (θ₁.trans θ₂) := by
  rcases h₁ with ⟨ψ₁, hψ₁⟩; rcases h₂ with ⟨ψ₂, hψ₂⟩
  exact ⟨ψ₂.trans ψ₁, fun x ↦ by simp [hψ₂, hψ₁]⟩
/-- Restricting `dualProjAut ψ` to subsets `E, E'` linked by `∀ p, dualProjAut ψ p ∈ E' ↔ p ∈ E`. -/
noncomputable def restrictDualProjAut {E E' : Set PD} (ψ : V ≃ₗ[k] V)
    (hψ : ∀ p, dualProjAut ψ p ∈ E' ↔ p ∈ E) : E ≃ E' where
  toFun x := ⟨dualProjAut ψ x.1, (hψ x.1).2 x.2⟩
  invFun y := ⟨dualProjAut ψ.symm y.1, (hψ _).1 (by simp [← dualProjAut_symm])⟩
  left_inv _ := Subtype.ext <| by simp [← dualProjAut_symm]
  right_inv _ := Subtype.ext <| by simp [← dualProjAut_symm]
/-- Any restricted dual projective automorphism `restrictDualProjAut ψ hψ` is projective. -/
theorem isProjectiveEquiv_restrictDualProjAut {E E' : Set PD} (ψ : V ≃ₗ[k] V)
    (hψ : ∀ p, dualProjAut ψ p ∈ E' ↔ p ∈ E) : IsProjectiveEquiv (restrictDualProjAut ψ hψ) :=
  ⟨ψ, fun _ ↦ rfl⟩
variable (k V) in
/-- A geometric pair `(E, σ)` in `ℙ k (Module.Dual k V)`. -/
structure GeometricPair where
  /-- The underlying point subset `E ⊆ ℙ(V*)`. -/
  carrier : Set PD
  /-- The automorphism `σ ∈ Aut(E)`. -/
  aut : Equiv.Perm carrier
/-- Extensionality for `GeometricPair`: equal carriers and equal underlying point images. -/
@[ext (iff := false)] theorem GeometricPair.ext {P Q : GeometricPair k V}
    (hE : P.carrier = Q.carrier)
    (hσ : ∀ (p : PD) (hp : p ∈ P.carrier), (P.aut ⟨p, hp⟩ : PD) = (Q.aut ⟨p, hE ▸ hp⟩ : PD)) :
    P = Q := by
  cases P; cases Q; dsimp only at hE hσ; subst hE; congr 1; ext ⟨p, hp⟩; exact hσ p hp
/-- The graph `{(p, σ(p)) | p ∈ E} ⊆ ℙ(V*) × ℙ(V*)` of a geometric pair `P = (E, σ)`. -/
def GeometricPair.graph (P : GeometricPair k V) : Set (PD × PD) :=
  {pq | ∃ hp : pq.1 ∈ P.carrier, pq.2 = (P.aut ⟨pq.1, hp⟩).1}
@[simp, grind =] theorem GeometricPair.mem_graph_iff (P : GeometricPair k V) (p q : PD) :
    (p, q) ∈ P.graph ↔ ∃ hp : p ∈ P.carrier, q = (P.aut ⟨p, hp⟩).1 := Iff.rfl
/-- Condition (G1): the multilinear zero locus `𝒱(R)` equals the graph of `P = (E, σ)`. -/
def SatisfiesG1 (R : Submodule k TV) (P : GeometricPair k V) : Prop := zeroLocusRel R = P.graph
theorem satisfiesG1_def (R : Submodule k TV) (P : GeometricPair k V) :
    SatisfiesG1 R P = (zeroLocusRel R = P.graph) := rfl
/-- Uniqueness of the geometric pair in condition (G1). -/
theorem GeometricPair.eq_of_satisfiesG1 {R : Submodule k TV} {P Q : GeometricPair k V}
    (hP : SatisfiesG1 R P) (hQ : SatisfiesG1 R Q) : P = Q := by
  have hgr : P.graph = Q.graph := hP.symm.trans hQ
  have hmem : ∀ (p : PD) (hp : p ∈ P.carrier), (p, (P.aut ⟨p, hp⟩).1) ∈ Q.graph :=
    fun p hp ↦ by rw [← hgr]; exact ⟨hp, rfl⟩
  have hE : P.carrier = Q.carrier := Set.ext fun p ↦ ⟨fun hp ↦ (hmem p hp).1, fun hp ↦
    (show (p, (Q.aut ⟨p, hp⟩).1) ∈ P.graph by rw [hgr]; exact ⟨hp, rfl⟩).1⟩
  exact GeometricPair.ext hE fun p hp ↦ (hmem p hp).2
/-- The relation space `R(E, σ) := {f ∈ V ⊗ V | ∀ p ∈ E, f(p, σ(p)) = 0}`. -/
noncomputable def geometricRel (P : GeometricPair k V) : Submodule k TV :=
  ⨅ x : P.carrier, LinearMap.ker ((evalDualPair.flip x.1.rep).flip (P.aut x).1.rep)
@[simp, grind =] theorem mem_geometricRel_iff (P : GeometricPair k V) (f : TV) :
    f ∈ geometricRel P ↔ ∀ x : P.carrier, vanishesAtProj f x.1 (P.aut x).1 := by
  simp [geometricRel, Submodule.mem_iInf, vanishesAtProj_def]
/-- Condition (G2): `R = R(E, σ)`. -/
def SatisfiesG2 (R : Submodule k TV) (P : GeometricPair k V) : Prop := R = geometricRel P
theorem satisfiesG2_def (R : Submodule k TV) (P : GeometricPair k V) :
    SatisfiesG2 R P = (R = geometricRel P) := rfl
/-- A quadratic algebra `T(V)/(R)` is geometric for `P = (E, σ)` if it satisfies (G1) and (G2). -/
def IsGeometricAlgebra (R : Submodule k TV) (P : GeometricPair k V) : Prop :=
  SatisfiesG1 R P ∧ SatisfiesG2 R P
theorem isGeometricAlgebra_def (R : Submodule k TV) (P : GeometricPair k V) :
    IsGeometricAlgebra R P = (SatisfiesG1 R P ∧ SatisfiesG2 R P) := rfl
/-- Twisting `P = (E, σ)` by `ϕ ∈ GL(V)` preserving `E` replaces `σ` by `σ ∘ dualProjAut ϕ|_E`. -/
noncomputable def GeometricPair.twist (P : GeometricPair k V) (ϕ : V ≃ₗ[k] V)
    (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) : GeometricPair k V where
  carrier := P.carrier
  aut := (restrictDualProjAut ϕ hϕ).trans P.aut
@[simp, grind =] theorem GeometricPair.twist_carrier (P : GeometricPair k V) (ϕ : V ≃ₗ[k] V)
    (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    (P.twist ϕ hϕ).carrier = P.carrier := rfl
theorem GeometricPair.twist_aut_apply (P : GeometricPair k V) (ϕ : V ≃ₗ[k] V)
    (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) (x : P.carrier) :
    ((P.twist ϕ hϕ).aut x : PD) = (P.aut ⟨dualProjAut ϕ x.1, (hϕ x.1).2 x.2⟩ : PD) := rfl
/-- Twisting a geometric pair `(E, σ)` by `ϕ` twists its relation space `R(E, σ)` by `ϕ ⊗ id`. -/
theorem geometricRel_twist (P : GeometricPair k V) (ϕ : V ≃ₗ[k] V)
    (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    geometricRel (P.twist ϕ hϕ) = twistRel ϕ (geometricRel P) := by
  ext f; rw [mem_geometricRel_iff, twistRel_def, mem_mapRel_iff, mem_geometricRel_iff]
  refine ⟨fun hf y ↦ ?_, fun hf x ↦ ?_⟩
  · have hy : dualProjAut ϕ.symm y.1 ∈ P.carrier := (hϕ _).1 (by simp [← dualProjAut_symm])
    have h1 := hf ⟨dualProjAut ϕ.symm y.1, hy⟩
    change vanishesAtProj f (dualProjAut ϕ.symm y.1)
      (P.aut ⟨dualProjAut ϕ (dualProjAut ϕ.symm y.1), (hϕ _).2 hy⟩).1 at h1
    simpa [vanishesAtProj_congr, ← dualProjAut_symm] using h1
  · have h1 := hf ⟨dualProjAut ϕ x.1, (hϕ x.1).2 x.2⟩
    have hrefl : (LinearEquiv.refl k V).symm = LinearEquiv.refl k V := rfl
    rwa [vanishesAtProj_congr, hrefl, dualProjAut_refl, Equiv.refl_apply, ← dualProjAut_symm,
      Equiv.symm_apply_apply] at h1
/-- Twisting by `ϕ` preserving `E` preserves condition (G1). -/
theorem SatisfiesG1.twist {R : Submodule k TV} {P : GeometricPair k V} (hG1 : SatisfiesG1 R P)
    {ϕ : V ≃ₗ[k] V} (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    SatisfiesG1 (twistRel ϕ R) (P.twist ϕ hϕ) := by
  ext ⟨p, q⟩
  rw [twistRel_def, mem_zeroLocusRel_mapRel_iff, dualProjAut_refl, Equiv.refl_apply, hG1,
    GeometricPair.mem_graph_iff, GeometricPair.mem_graph_iff]
  exact ⟨fun ⟨hp, hq⟩ ↦ ⟨(hϕ p).1 hp, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨(hϕ p).2 hp, hq⟩⟩
/-- Twisting by `ϕ` preserving `E` preserves geometricity. -/
theorem IsGeometricAlgebra.twist {R : Submodule k TV} {P : GeometricPair k V}
    (hgeom : IsGeometricAlgebra R P) {ϕ : V ≃ₗ[k] V}
    (hϕ : ∀ p, dualProjAut ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    IsGeometricAlgebra (twistRel ϕ R) (P.twist ϕ hϕ) :=
  ⟨hgeom.1.twist hϕ, by rw [SatisfiesG2, geometricRel_twist, ← hgeom.2]⟩
private theorem carrier_iff_of_projEquiv {E E' : Set PD} {θ : E ≃ E'} {ψ : V ≃ₗ[k] V}
    (hψ : ∀ x : E, (θ x : PD) = dualProjAut ψ x.1) (p) : dualProjAut ψ p ∈ E' ↔ p ∈ E :=
  ⟨fun hp' ↦ by
    have h1 := hψ (θ.symm ⟨dualProjAut ψ p, hp'⟩); rw [Equiv.apply_symm_apply] at h1
    exact ((dualProjAut ψ).injective h1.symm) ▸ (θ.symm ⟨dualProjAut ψ p, hp'⟩).2,
  fun hp ↦ by rw [← hψ ⟨p, hp⟩]; exact (θ ⟨p, hp⟩).2⟩
private theorem mapRel_eq_of_projectiveEquiv {R R' : Submodule k TV} {P P' : GeometricPair k V}
    (hG2 : SatisfiesG2 R P) (hG2' : SatisfiesG2 R' P') {ψ₁ ψ₂ : V ≃ₗ[k] V}
    (hE₁ : ∀ p, dualProjAut ψ₁ p ∈ P'.carrier ↔ p ∈ P.carrier)
    (hcomm : ∀ x : P.carrier, (P'.aut ⟨dualProjAut ψ₁ x.1, (hE₁ x.1).2 x.2⟩ : PD) =
        dualProjAut ψ₂ (P.aut x).1) : mapRel ψ₁.symm ψ₂.symm R = R' := by
  rw [hG2, hG2']; ext f
  rw [mem_mapRel_iff, LinearEquiv.symm_symm, LinearEquiv.symm_symm, mem_geometricRel_iff,
    mem_geometricRel_iff]
  refine ⟨fun hf y ↦ ?_, fun hf x ↦ by
    simpa [vanishesAtProj_congr, hcomm x] using hf ⟨dualProjAut ψ₁ x.1, (hE₁ x.1).2 x.2⟩⟩
  have hy : dualProjAut ψ₁.symm y.1 ∈ P.carrier := (hE₁ _).1 (by simp [← dualProjAut_symm])
  have hcancel : dualProjAut ψ₁ (dualProjAut ψ₁.symm y.1) = y.1 := by simp [← dualProjAut_symm]
  have hcomm' := hcomm ⟨dualProjAut ψ₁.symm y.1, hy⟩
  rw [show (⟨dualProjAut ψ₁ (dualProjAut ψ₁.symm y.1), (hE₁ _).2 hy⟩ : P'.carrier) = y from
    Subtype.ext hcancel] at hcomm'
  simpa [vanishesAtProj_congr, hcancel, ← hcomm'] using hf ⟨dualProjAut ψ₁.symm y.1, hy⟩
private theorem projectiveEquiv_of_mapRel_eq {R R' : Submodule k TV} {P P' : GeometricPair k V}
    (hG1 : SatisfiesG1 R P) (hG1' : SatisfiesG1 R' P') {α₁ α₂ : V ≃ₗ[k] V}
    (hmap : mapRel α₁ α₂ R = R') :
    ∃ hE : ∀ p, dualProjAut α₁.symm p ∈ P'.carrier ↔ p ∈ P.carrier, ∀ x : P.carrier,
      (P'.aut ⟨dualProjAut α₁.symm x.1, (hE x.1).2 x.2⟩ : PD) =
        dualProjAut α₂.symm (P.aut x).1 := by
  have hR : R = mapRel α₁.symm α₂.symm R' := by
    rw [← hmap, mapRel_mapRel, LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm,
      mapRel_refl]
  have hfwd : ∀ x : P.carrier,
      (dualProjAut α₁.symm x.1, dualProjAut α₂.symm (P.aut x).1) ∈ P'.graph := fun x ↦ by
    rw [← hG1', ← mem_zeroLocusRel_mapRel_iff, ← hR, hG1]; exact ⟨x.2, rfl⟩
  refine ⟨fun p ↦ ⟨fun hp' ↦ ?_, fun hp ↦ (hfwd ⟨p, hp⟩).1⟩, fun x ↦ (hfwd x).2.symm⟩
  have hmem : (p, dualProjAut α₂ (P'.aut ⟨dualProjAut α₁.symm p, hp'⟩).1) ∈ zeroLocusRel R := by
    rw [hR, mem_zeroLocusRel_mapRel_iff, hG1', GeometricPair.mem_graph_iff]
    exact ⟨dualProjAut_symm α₁ ▸ hp', by simp [← dualProjAut_symm]⟩
  rw [hG1] at hmem; exact hmem.1
/-- Two geometric quadratic algebras `T(V)/(R)` and `T(V)/(R')` are graded isomorphic if and only
if there exists a projective equivalence `θ : E ≃ E'` satisfying `σ' ∘ θ = θ ∘ σ`. -/
theorem isQuadraticGradedIso_iff_exists_projectiveEquiv {R R' : Submodule k TV}
    {P P' : GeometricPair k V} (hP : IsGeometricAlgebra R P) (hP' : IsGeometricAlgebra R' P') :
    IsQuadraticGradedIso R R' ↔ ∃ θ : P.carrier ≃ P'.carrier,
      IsProjectiveEquiv θ ∧ ∀ x : P.carrier, P'.aut (θ x) = θ (P.aut x) := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨θ, ⟨ψ, hψ⟩, hcomm⟩ ↦ ?_⟩
  · obtain ⟨hE, hcomm⟩ := projectiveEquiv_of_mapRel_eq hP.1 hP'.1 hα
    exact ⟨restrictDualProjAut α.symm hE, isProjectiveEquiv_restrictDualProjAut α.symm hE,
      fun x ↦ Subtype.ext (hcomm x)⟩
  · have hE := carrier_iff_of_projEquiv hψ
    refine ⟨ψ.symm, mapRel_eq_of_projectiveEquiv hP.2 hP'.2 hE fun x ↦ ?_⟩
    rw [show (⟨dualProjAut ψ x.1, (hE x.1).2 x.2⟩ : P'.carrier) = θ x from Subtype.ext (hψ x).symm,
      hcomm x, hψ (P.aut x)]
/-- Explicit graded `k`-algebra equivalence form of Mori's graded isomorphism criterion. -/
theorem nonempty_gradedAlgEquiv_iff_exists_projectiveEquiv {R R' : Submodule k TV}
    {P P' : GeometricPair k V} (hP : IsGeometricAlgebra R P) (hP' : IsGeometricAlgebra R' P') :
    Nonempty (quadraticQuotientPiece R ≃ₐᵍ[k] quadraticQuotientPiece R') ↔
      ∃ θ : P.carrier ≃ P'.carrier,
        IsProjectiveEquiv θ ∧ ∀ x : P.carrier, P'.aut (θ x) = θ (P.aut x) :=
  (nonempty_gradedAlgEquiv_quadraticQuotient_iff R R').trans
    (isQuadraticGradedIso_iff_exists_projectiveEquiv hP hP')
/-- Two geometric quadratic algebras `T(V)/(R)` and `T(V)/(R')` are related by a quadratic
`ℤ`-twisting sequence if and only if there exists a family of projective equivalences
`θ_i : E ≃ E'` satisfying `σ' ∘ θ_i = θ_{i+1} ∘ σ` for all `i ∈ ℤ`. -/
theorem isQuadraticMoritaEquiv_iff_exists_projectiveEquiv_seq {R R' : Submodule k TV}
    {P P' : GeometricPair k V} (hP : IsGeometricAlgebra R P) (hP' : IsGeometricAlgebra R' P') :
    IsQuadraticMoritaEquiv R R' ↔ ∃ θ : ℤ → (P.carrier ≃ P'.carrier),
      (∀ i, IsProjectiveEquiv (θ i)) ∧ ∀ i (x : P.carrier), P'.aut (θ i x) = θ (i + 1) (P.aut x) :=
  ⟨fun ⟨α, hα⟩ ↦ by
    choose hE hcomm using fun i ↦ projectiveEquiv_of_mapRel_eq hP.1 hP'.1 (hα i)
    exact ⟨fun i ↦ restrictDualProjAut (α i).symm (hE i),
      fun i ↦ isProjectiveEquiv_restrictDualProjAut (α i).symm (hE i),
      fun i x ↦ Subtype.ext (hcomm i x)⟩,
  fun ⟨θ, hθ, hcomm⟩ ↦ by
    choose ψ hψ using hθ; have hE := fun i ↦ carrier_iff_of_projEquiv (hψ i)
    refine ⟨fun i ↦ (ψ i).symm, fun i ↦ mapRel_eq_of_projectiveEquiv hP.2 hP'.2 (hE i) fun x ↦ ?_⟩
    rw [show (⟨dualProjAut (ψ i) x.1, (hE i x.1).2 x.2⟩ : P'.carrier) = θ i x from
      Subtype.ext (hψ i x).symm, hcomm i x, hψ (i + 1) (P.aut x)]⟩
/-- Invertible Zhang twist form of Mori's graded Morita criterion. -/
theorem exists_zhangTwist_gradedAlgEquiv_iff_exists_projectiveEquiv_seq {R R' : Submodule k TV}
    {P P' : GeometricPair k V} (hP : IsGeometricAlgebra R P) (hP' : IsGeometricAlgebra R' P') :
    (∃ (τ : ℤ → (QuadraticQuotient R ≃ₗ[k] QuadraticQuotient R))
        (_ : IsInvertibleZhangTwist (quadraticQuotientPiece R) τ),
        Nonempty (zhangTwistPiece (quadraticQuotientPiece R) (fun n ↦ (τ n).toLinearMap) ≃ₐᵍ[k]
          quadraticQuotientPiece R')) ↔
      ∃ θ : ℤ → (P.carrier ≃ P'.carrier), (∀ i, IsProjectiveEquiv (θ i)) ∧
        ∀ i (x : P.carrier), P'.aut (θ i x) = θ (i + 1) (P.aut x) :=
  (exists_invertibleZhangTwist_gradedAlgEquiv_iff R R').trans
    (isQuadraticMoritaEquiv_iff_exists_projectiveEquiv_seq hP hP')
/-- A sequence of projective equivalences `θ_i : E ≃ E'` satisfying `σ' ∘ θ_i = θ_{i+1} ∘ σ`
induces an equivalence of graded module categories `GradedModuleCat A ≌ GradedModuleCat A'`. -/
theorem nonempty_gradedModuleCat_equiv_of_exists_projectiveEquiv_seq.{v} {R R' : Submodule k TV}
    {P P' : GeometricPair k V} (hP : IsGeometricAlgebra R P) (hP' : IsGeometricAlgebra R' P')
    (hθ : ∃ θ : ℤ → (P.carrier ≃ P'.carrier), (∀ i, IsProjectiveEquiv (θ i)) ∧
      ∀ i (x : P.carrier), P'.aut (θ i x) = θ (i + 1) (P.aut x)) :
    Nonempty (TauCeti.GradedModuleCat.{v} (quadraticQuotientPiece R) ≌
      TauCeti.GradedModuleCat.{v} (quadraticQuotientPiece R')) := by
  obtain ⟨ψ, hψ⟩ := (isQuadraticMoritaEquiv_iff_exists_projectiveEquiv_seq hP hP').2 hθ
  exact ⟨gradedModuleCatEquivOfZTwistSeq.{v} hψ⟩
end GeometricPairs

/-! ### 4. Three-Variable Coordinate Projective Bridges (`ℙ k (Fin 3 → k)`) and Witnesses -/
section ThreeVarGeometric
variable {k : Type*} [Field k]
local notation "V3" => Fin 3 → k
local notation "T3" => (Fin 3 → k) ⊗[k] (Fin 3 → k)
local notation "P3" => ℙ k (Fin 3 → k)
local notation "PD3" => ℙ k (Module.Dual k (Fin 3 → k))
variable (k) in
/-- Canonical identification `(Fin 3 → k) ≃ₗ[k] Module.Dual k (Fin 3 → k)` via `dotProduct`. -/
def coordDualEquiv3 : V3 ≃ₗ[k] Module.Dual k V3 where
  toFun u := ⟨⟨fun v ↦ u ⬝ᵥ v, dotProduct_add u⟩, fun _ _ ↦ by simp [dotProduct_smul]⟩
  invFun ξ := ![ξ (genX k), ξ (genY k), ξ (genZ k)]
  left_inv u := by ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
  right_inv ξ := LinearMap.ext fun v ↦ by
    have hv : v = v 0 • genX k + v 1 • genY k + v 2 • genZ k := by ext i; fin_cases i <;> simp
    conv_rhs => rw [hv]
    simp [dotProduct, Fin.sum_univ_three]; ring
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_dotProduct]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_dotProduct]
@[simp, grind =] theorem coordDualEquiv3_apply (u v : V3) : coordDualEquiv3 k u v = u ⬝ᵥ v := rfl
@[simp, grind =] theorem evalDualPair_coordDualEquiv3 (f : T3) (u v : V3) :
    evalDualPair f (coordDualEquiv3 k u) (coordDualEquiv3 k v) = evalRel3 f u v := by
  induction f using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [h₁, h₂]
variable (k) in
/-- Projective identification `ℙ k (Fin 3 → k) ≃ ℙ k (Module.Dual k (Fin 3 → k))`. -/
noncomputable def coordDualProjEquiv3 : P3 ≃ PD3 := Projectivization.mapEquiv (coordDualEquiv3 k)
/-- Coordinate projective vanishing `evalRel3 f p.rep q.rep = 0` on `ℙ k (Fin 3 → k)`. -/
def vanishesAtProj3 (f : T3) (p q : P3) : Prop := evalRel3 f p.rep q.rep = 0
theorem vanishesAtProj3_def (f : T3) (p q : P3) :
    vanishesAtProj3 f p q = (evalRel3 f p.rep q.rep = 0) := rfl
theorem vanishesAtProj3_mk_iff (f : T3) {u v : V3} (hu : u ≠ 0) (hv : v ≠ 0) :
    vanishesAtProj3 f (Projectivization.mk k u hu) (Projectivization.mk k v hv) ↔
      evalRel3 f u v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  rw [vanishesAtProj3_def, ← ha, ← hb, Units.smul_def, Units.smul_def, evalRel3_smul_mid,
    evalRel3_smul_right, mul_eq_zero, mul_eq_zero]
  simp [a.ne_zero, b.ne_zero]
@[simp, grind =] theorem vanishesAtProj3_iff_vanishesAtProj (f : T3) (p q : P3) :
    vanishesAtProj3 f p q ↔
      vanishesAtProj f (coordDualProjEquiv3 k p) (coordDualProjEquiv3 k q) := by
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
    simp only [coordDualProjEquiv3, Projectivization.mapEquiv_mk, vanishesAtProj_mk_iff,
      vanishesAtProj3_mk_iff, evalDualPair_coordDualEquiv3]
/-- Coordinate multilinear zero locus in `ℙ k (Fin 3 → k) × ℙ k (Fin 3 → k)`. -/
def zeroLocusRel3 (R : Submodule k T3) : Set (P3 × P3) :=
  {pq | ∀ f ∈ R, vanishesAtProj3 f pq.1 pq.2}
@[simp, grind =] theorem mem_zeroLocusRel3_iff (R : Submodule k T3) (p q : P3) :
    (p, q) ∈ zeroLocusRel3 R ↔
      (coordDualProjEquiv3 k p, coordDualProjEquiv3 k q) ∈ zeroLocusRel R := by
  simp [zeroLocusRel3, zeroLocusRel]
theorem mem_zeroLocusRel3_relSpan3_iff (f₁ f₂ f₃ : T3) (p q : P3) :
    (p, q) ∈ zeroLocusRel3 (relSpan3 f₁ f₂ f₃) ↔
      vanishesAtProj3 f₁ p q ∧ vanishesAtProj3 f₂ p q ∧ vanishesAtProj3 f₃ p q := by
  refine ⟨fun h ↦ ⟨h _ (mem_relSpan3_first f₁ f₂ f₃), h _ (mem_relSpan3_second f₁ f₂ f₃),
      h _ (mem_relSpan3_third f₁ f₂ f₃)⟩, fun ⟨h1, h2, h3⟩ f hf ↦ ?_⟩
  let L := (evalDualPair.flip (coordDualEquiv3 k p.rep)).flip (coordDualEquiv3 k q.rep)
  have hmem : ∀ g, g ∈ LinearMap.ker L ↔ vanishesAtProj3 g p q := fun g ↦ by
    rw [LinearMap.mem_ker, LinearMap.flip_apply, LinearMap.flip_apply,
      evalDualPair_coordDualEquiv3, vanishesAtProj3_def]
  exact (hmem f).1 (((relSpan3_le_iff _ _ _ _).2 ⟨(hmem _).2 h1, (hmem _).2 h2, (hmem _).2 h3⟩) hf)
/-- Projective determinant criterion: `∃ q, ([u], q) ∈ zeroLocusRel3 (relSpan3 f₁ f₂ f₃)` iff
`det (leftEvalMatrix3 f₁ f₂ f₃ u) = 0`. -/
theorem exists_right_mem_zeroLocusRel3_relSpan3_iff_det_eq_zero (f₁ f₂ f₃ : T3) {u : V3}
    (hu : u ≠ 0) :
    (∃ q : P3, (Projectivization.mk k u hu, q) ∈ zeroLocusRel3 (relSpan3 f₁ f₂ f₃)) ↔
      (leftEvalMatrix3 f₁ f₂ f₃ u).det = 0 := by
  rw [← exists_ne_zero_evalRel3_eq_zero_iff_det_eq_zero]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ ⟨Projectivization.mk k v hv, by
    simpa only [mem_zeroLocusRel3_relSpan3_iff, vanishesAtProj3_mk_iff] using h⟩⟩
  induction q using Projectivization.ind with | h v hv =>
    exact ⟨v, hv, by simpa only [mem_zeroLocusRel3_relSpan3_iff, vanishesAtProj3_mk_iff] using hq⟩
/-- Transpose linear automorphism on `Fin 3 → k` conjugated from `dualLinearEquiv ϕ`. -/
def transposeEquiv3 (ϕ : V3 ≃ₗ[k] V3) : V3 ≃ₗ[k] V3 :=
  (coordDualEquiv3 k).trans ((dualLinearEquiv ϕ).trans (coordDualEquiv3 k).symm)
@[simp, grind =] theorem transposeEquiv3_apply (ϕ : V3 ≃ₗ[k] V3) (u : V3) :
    transposeEquiv3 ϕ u = (LinearMap.toMatrix' ϕ.toLinearMap)ᵀ *ᵥ u := by
  apply (coordDualEquiv3 k).injective; refine LinearMap.ext fun v ↦ ?_
  change coordDualEquiv3 k (transposeEquiv3 ϕ u) v = coordDualEquiv3 k _ v
  rw [transposeEquiv3, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, dualLinearEquiv_apply, coordDualEquiv3_apply,
    coordDualEquiv3_apply, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    LinearMap.toMatrix'_mulVec]; rfl
/-- Coordinate projective automorphism on `ℙ k (Fin 3 → k)` induced by `ϕ : GL₃(k)`. -/
noncomputable def projAut3 (ϕ : V3 ≃ₗ[k] V3) : Equiv.Perm P3 :=
  Projectivization.mapEquiv (transposeEquiv3 ϕ)
@[simp, grind =] theorem coordDualProjEquiv3_projAut3 (ϕ : V3 ≃ₗ[k] V3) (p : P3) :
    coordDualProjEquiv3 k (projAut3 ϕ p) = dualProjAut ϕ (coordDualProjEquiv3 k p) := by
  have heq : (transposeEquiv3 ϕ).trans (coordDualEquiv3 k) =
      (coordDualEquiv3 k).trans (dualLinearEquiv ϕ) := by ext u v; simp [transposeEquiv3]
  have hp := Equiv.congr_fun (congrArg Projectivization.mapEquiv heq) p
  rwa [Projectivization.mapEquiv_trans, Projectivization.mapEquiv_trans] at hp
/-- Projective equivalence between subsets of `ℙ k (Fin 3 → k)`. -/
def IsProjectiveEquiv3 {E E' : Set P3} (θ : E ≃ E') : Prop :=
  ∃ ψ : V3 ≃ₗ[k] V3, ∀ x : E, (θ x : P3) = projAut3 ψ x.1
variable (k) in
/-- Coordinate geometric pair `(E, σ)` in `ℙ k (Fin 3 → k)`. -/
structure GeometricPair3 where
  /-- Point subset `E ⊆ ℙ²(k)`. -/
  carrier : Set P3
  /-- Automorphism `σ ∈ Aut(E)`. -/
  aut : Equiv.Perm carrier
/-- Bijection between a subset `E ⊆ ℙ k (Fin 3 → k)` and its image under `coordDualProjEquiv3 k`. -/
noncomputable def coordDualImageEquiv3 (E : Set P3) :
    E ≃ (coordDualProjEquiv3 k '' E : Set PD3) where
  toFun x := ⟨coordDualProjEquiv3 k x.1, Set.mem_image_of_mem _ x.2⟩
  invFun y := ⟨(coordDualProjEquiv3 k).symm y.1, by
    rcases y.2 with ⟨p, hp, hpeq⟩; rwa [← hpeq, Equiv.symm_apply_apply]⟩
  left_inv x := Subtype.ext ((coordDualProjEquiv3 k).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((coordDualProjEquiv3 k).apply_symm_apply y.1)
@[simp, grind =] theorem coordDualImageEquiv3_coe (E : Set P3) (x : E) :
    (coordDualImageEquiv3 E x : PD3) = coordDualProjEquiv3 k x.1 := rfl
@[simp, grind =] theorem coordDualImageEquiv3_symm_mk (E : Set P3) {p : P3} (hp : p ∈ E)
    (hmem : coordDualProjEquiv3 k p ∈ coordDualProjEquiv3 k '' E) :
    (coordDualImageEquiv3 E).symm ⟨coordDualProjEquiv3 k p, hmem⟩ = ⟨p, hp⟩ :=
  Subtype.ext ((coordDualProjEquiv3 k).symm_apply_apply p)
/-- Transport a coordinate geometric pair in `ℙ k (Fin 3 → k)` to `ℙ k (Dual k (Fin 3 → k))`. -/
noncomputable def GeometricPair3.toGeometricPair (P : GeometricPair3 k) :
    GeometricPair k V3 where
  carrier := coordDualProjEquiv3 k '' P.carrier
  aut := ((coordDualImageEquiv3 P.carrier).symm.trans P.aut).trans (coordDualImageEquiv3 P.carrier)
@[simp, grind =] theorem GeometricPair3.toGeometricPair_carrier (P : GeometricPair3 k) :
    P.toGeometricPair.carrier = coordDualProjEquiv3 k '' P.carrier := rfl
theorem GeometricPair3.toGeometricPair_aut_imageEquiv3
    (P : GeometricPair3 k) (x : P.carrier) :
    P.toGeometricPair.aut (coordDualImageEquiv3 P.carrier x) =
      coordDualImageEquiv3 P.carrier (P.aut x) := by
  change coordDualImageEquiv3 P.carrier
    (P.aut ((coordDualImageEquiv3 P.carrier).symm (coordDualImageEquiv3 P.carrier x))) = _
  rw [Equiv.symm_apply_apply]
/-- Graph of a coordinate geometric pair in `ℙ k (Fin 3 → k) × ℙ k (Fin 3 → k)`. -/
def GeometricPair3.graph (P : GeometricPair3 k) : Set (P3 × P3) :=
  {pq | ∃ hp : pq.1 ∈ P.carrier, pq.2 = (P.aut ⟨pq.1, hp⟩).1}
/-- Coordinate condition (G1) in `ℙ k (Fin 3 → k)`. -/
def SatisfiesG1Coord3 (R : Submodule k T3) (P : GeometricPair3 k) : Prop :=
  zeroLocusRel3 R = P.graph
/-- Coordinate geometric relation space `R(E, σ) ⊆ (Fin 3 → k) ⊗ (Fin 3 → k)`. -/
noncomputable def geometricRel3 (P : GeometricPair3 k) : Submodule k T3 :=
  geometricRel P.toGeometricPair
/-- Coordinate condition (G2) in `ℙ k (Fin 3 → k)`. -/
def SatisfiesG2Coord3 (R : Submodule k T3) (P : GeometricPair3 k) : Prop := R = geometricRel3 P
/-- Coordinate geometricity in `ℙ k (Fin 3 → k)`. -/
def IsGeometricAlgebra3 (R : Submodule k T3) (P : GeometricPair3 k) : Prop :=
  SatisfiesG1Coord3 R P ∧ SatisfiesG2Coord3 R P
@[simp, grind =] theorem mem_geometricRel3_iff (P : GeometricPair3 k) (f : T3) :
    f ∈ geometricRel3 P ↔ ∀ x : P.carrier, vanishesAtProj3 f x.1 (P.aut x).1 := by
  rw [geometricRel3, mem_geometricRel_iff]
  change (∀ x : (coordDualProjEquiv3 k '' P.carrier : Set _),
    vanishesAtProj f x.1 (P.toGeometricPair.aut x).1) ↔ _
  rw [← (coordDualImageEquiv3 P.carrier).forall_congr_right]
  exact forall_congr' fun x ↦ by rw [GeometricPair3.toGeometricPair_aut_imageEquiv3,
    coordDualImageEquiv3_coe, coordDualImageEquiv3_coe, ← vanishesAtProj3_iff_vanishesAtProj]
@[simp, grind =] theorem satisfiesG1Coord3_iff (R : Submodule k T3) (P : GeometricPair3 k) :
    SatisfiesG1Coord3 R P ↔ SatisfiesG1 R P.toGeometricPair := by
  have hmem_iff : ∀ p q : P3, (p, q) ∈ P.graph ↔
      (coordDualProjEquiv3 k p, coordDualProjEquiv3 k q) ∈ P.toGeometricPair.graph := fun p q ↦ by
    rw [GeometricPair3.graph, Set.mem_ofPred_eq, GeometricPair.mem_graph_iff]; dsimp only
    refine ⟨fun ⟨hp, hq⟩ ↦ ⟨(coordDualImageEquiv3 P.carrier ⟨p, hp⟩).2, ?_⟩, fun ⟨hp_img, hq⟩ ↦ ?_⟩
    · change coordDualProjEquiv3 k q = (P.toGeometricPair.aut (coordDualImageEquiv3 _ ⟨p, hp⟩)).1
      rw [GeometricPair3.toGeometricPair_aut_imageEquiv3, coordDualImageEquiv3_coe, hq]
    · obtain ⟨⟨p', hp'⟩, hx⟩ :=
        (coordDualImageEquiv3 P.carrier).surjective ⟨coordDualProjEquiv3 k p, hp_img⟩
      obtain rfl : p' = p := (coordDualProjEquiv3 k).injective (congrArg Subtype.val hx)
      rw [show (⟨coordDualProjEquiv3 k p', hp_img⟩ : P.toGeometricPair.carrier) =
        coordDualImageEquiv3 P.carrier ⟨p', hp'⟩ from hx.symm,
        GeometricPair3.toGeometricPair_aut_imageEquiv3, coordDualImageEquiv3_coe] at hq
      exact ⟨hp', (coordDualProjEquiv3 k).injective hq⟩
  refine ⟨fun hG1 ↦ Set.ext fun ⟨p, q⟩ ↦ ?_, fun hG1 ↦ Set.ext fun ⟨p, q⟩ ↦ by
    rw [mem_zeroLocusRel3_iff, hG1, ← hmem_iff]⟩
  obtain ⟨p₀, rfl⟩ := (coordDualProjEquiv3 k).surjective p
  obtain ⟨q₀, rfl⟩ := (coordDualProjEquiv3 k).surjective q
  rw [← mem_zeroLocusRel3_iff, hG1, hmem_iff]
@[simp, grind =] theorem isGeometricAlgebra3_iff (R : Submodule k T3) (P : GeometricPair3 k) :
    IsGeometricAlgebra3 R P ↔ IsGeometricAlgebra R P.toGeometricPair := by
  rw [IsGeometricAlgebra3, IsGeometricAlgebra, satisfiesG1Coord3_iff]; rfl
/-- Twisting a coordinate geometric pair `P` in `ℙ²(k)` by `ϕ ∈ GL₃(k)`. -/
noncomputable def GeometricPair3.twist (P : GeometricPair3 k) (ϕ : V3 ≃ₗ[k] V3)
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) : GeometricPair3 k where
  carrier := P.carrier
  aut := { toFun := fun x ↦ P.aut ⟨projAut3 ϕ x.1, (hϕ x.1).2 x.2⟩
           invFun := fun y ↦ ⟨(projAut3 ϕ).symm (P.aut.symm y).1, (hϕ _).1 (by simp)⟩
           left_inv := fun _ ↦ Subtype.ext <| by simp
           right_inv := fun _ ↦ by simp }
private theorem dualProjAut_mem_toGeometricPair_iff (P : GeometricPair3 k) (ϕ : V3 ≃ₗ[k] V3)
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) (p) :
    dualProjAut ϕ p ∈ P.toGeometricPair.carrier ↔ p ∈ P.toGeometricPair.carrier := by
  obtain ⟨p₀, rfl⟩ := (coordDualProjEquiv3 k).surjective p
  simp [← coordDualProjEquiv3_projAut3, GeometricPair3.toGeometricPair_carrier, hϕ p₀]
private theorem geometricPair3_twist_toGeometricPair (P : GeometricPair3 k) (ϕ : V3 ≃ₗ[k] V3)
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    (P.twist ϕ hϕ).toGeometricPair =
      P.toGeometricPair.twist ϕ (dualProjAut_mem_toGeometricPair_iff P ϕ hϕ) := by
  refine GeometricPair.ext rfl fun p hp ↦ ?_
  obtain ⟨⟨q, hq⟩, hx⟩ := (coordDualImageEquiv3 P.carrier).surjective ⟨p, hp⟩
  have hqp : coordDualProjEquiv3 k q = p := congrArg Subtype.val hx
  have lhs_eq : ((P.twist ϕ hϕ).toGeometricPair.aut ⟨p, hp⟩ : PD3) =
      coordDualProjEquiv3 k ((P.twist ϕ hϕ).aut ⟨q, hq⟩).1 := by
    rw [show (⟨p, hp⟩ : (P.twist ϕ hϕ).toGeometricPair.carrier) =
      coordDualImageEquiv3 (P.twist ϕ hϕ).carrier ⟨q, hq⟩ from Subtype.ext hqp.symm,
      GeometricPair3.toGeometricPair_aut_imageEquiv3, coordDualImageEquiv3_coe]
  have rhs_eq : ((P.toGeometricPair.twist ϕ (dualProjAut_mem_toGeometricPair_iff P ϕ hϕ)).aut
      ⟨p, hp⟩ : PD3) = coordDualProjEquiv3 k (P.aut ⟨projAut3 ϕ q, (hϕ q).2 hq⟩).1 := by
    change (P.toGeometricPair.aut ⟨dualProjAut ϕ p, _⟩).1 = _
    rw [show (⟨dualProjAut ϕ p, (dualProjAut_mem_toGeometricPair_iff P ϕ hϕ p).2 hp⟩ :
      P.toGeometricPair.carrier) = coordDualImageEquiv3 P.carrier ⟨projAut3 ϕ q, (hϕ q).2 hq⟩ from
      Subtype.ext ((congrArg (dualProjAut ϕ) hqp.symm).trans
        (coordDualProjEquiv3_projAut3 ϕ q).symm),
      GeometricPair3.toGeometricPair_aut_imageEquiv3, coordDualImageEquiv3_coe]
  exact lhs_eq.trans rhs_eq.symm
/-- Twisting a coordinate geometric pair twists its associated quadratic relation space. -/
theorem geometricRel3_twist (P : GeometricPair3 k) (ϕ : V3 ≃ₗ[k] V3)
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    geometricRel3 (P.twist ϕ hϕ) = twistRel ϕ (geometricRel3 P) := by
  rw [geometricRel3, geometricPair3_twist_toGeometricPair, geometricRel_twist]; rfl
/-- Twisting preserves coordinate condition (G1) in `ℙ k (Fin 3 → k)`. -/
theorem SatisfiesG1Coord3.twist {R : Submodule k T3} {P : GeometricPair3 k}
    (hG1 : SatisfiesG1Coord3 R P) {ϕ : V3 ≃ₗ[k] V3}
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    SatisfiesG1Coord3 (twistRel ϕ R) (P.twist ϕ hϕ) := by
  rw [satisfiesG1Coord3_iff, geometricPair3_twist_toGeometricPair]
  exact ((satisfiesG1Coord3_iff R P).1 hG1).twist _
/-- Twisting preserves coordinate geometricity in `ℙ k (Fin 3 → k)`. -/
theorem IsGeometricAlgebra3.twist {R : Submodule k T3} {P : GeometricPair3 k}
    (hgeom : IsGeometricAlgebra3 R P) {ϕ : V3 ≃ₗ[k] V3}
    (hϕ : ∀ p, projAut3 ϕ p ∈ P.carrier ↔ p ∈ P.carrier) :
    IsGeometricAlgebra3 (twistRel ϕ R) (P.twist ϕ hϕ) :=
  ⟨hgeom.1.twist hϕ, by rw [SatisfiesG2Coord3, geometricRel3_twist, ← hgeom.2]⟩
private noncomputable def equivPair3 (P P' : GeometricPair3 k) :
    (P.carrier ≃ P'.carrier) ≃ (P.toGeometricPair.carrier ≃ P'.toGeometricPair.carrier) :=
  Equiv.equivCongr (coordDualImageEquiv3 P.carrier) (coordDualImageEquiv3 P'.carrier)
private theorem equivPair3_imageEquiv3 {P P' : GeometricPair3 k}
    (θ : P.carrier ≃ P'.carrier) (x : P.carrier) :
    equivPair3 P P' θ (coordDualImageEquiv3 P.carrier x) =
      coordDualImageEquiv3 P'.carrier (θ x) := by
  change coordDualImageEquiv3 P'.carrier
    (θ ((coordDualImageEquiv3 P.carrier).symm (coordDualImageEquiv3 P.carrier x))) = _
  rw [Equiv.symm_apply_apply]
private theorem isProjectiveEquiv_equivPair3_iff {P P' : GeometricPair3 k}
    (θ : P.carrier ≃ P'.carrier) :
    IsProjectiveEquiv (equivPair3 P P' θ) ↔ IsProjectiveEquiv3 θ := by
  refine exists_congr fun ψ ↦ ?_
  change (∀ y : (coordDualProjEquiv3 k '' P.carrier : Set _),
    ((equivPair3 P P' θ y : P'.toGeometricPair.carrier) : PD3) = dualProjAut ψ y.1) ↔ _
  rw [← (coordDualImageEquiv3 P.carrier).forall_congr_right]
  exact forall_congr' fun x ↦ by rw [equivPair3_imageEquiv3, coordDualImageEquiv3_coe,
    coordDualImageEquiv3_coe, ← coordDualProjEquiv3_projAut3,
    (coordDualProjEquiv3 k).injective.eq_iff]
private theorem comm_equivPair3_iff {P P' : GeometricPair3 k} (θ₁ θ₂ : P.carrier ≃ P'.carrier) :
    (∀ y : P.toGeometricPair.carrier, P'.toGeometricPair.aut (equivPair3 P P' θ₁ y) =
        equivPair3 P P' θ₂ (P.toGeometricPair.aut y)) ↔
      ∀ x : P.carrier, P'.aut (θ₁ x) = θ₂ (P.aut x) := by
  change (∀ y : (coordDualProjEquiv3 k '' P.carrier : Set _), _ = _) ↔ _
  rw [← (coordDualImageEquiv3 P.carrier).forall_congr_right]
  exact forall_congr' fun x ↦ by
    rw [equivPair3_imageEquiv3, GeometricPair3.toGeometricPair_aut_imageEquiv3,
      GeometricPair3.toGeometricPair_aut_imageEquiv3, equivPair3_imageEquiv3]
    exact (coordDualImageEquiv3 P'.carrier).injective.eq_iff
/-- Coordinate graded isomorphism criterion on `ℙ k (Fin 3 → k)`. -/
theorem isQuadraticGradedIso_iff_exists_projectiveEquiv3 {R R' : Submodule k T3}
    {P P' : GeometricPair3 k} (hP : IsGeometricAlgebra3 R P) (hP' : IsGeometricAlgebra3 R' P') :
    IsQuadraticGradedIso R R' ↔ ∃ θ : P.carrier ≃ P'.carrier,
      IsProjectiveEquiv3 θ ∧ ∀ x : P.carrier, P'.aut (θ x) = θ (P.aut x) := by
  rw [isQuadraticGradedIso_iff_exists_projectiveEquiv ((isGeometricAlgebra3_iff R P).1 hP)
    ((isGeometricAlgebra3_iff R' P').1 hP'), ← (equivPair3 P P').exists_congr_right]
  exact exists_congr fun θ ↦
    and_congr (isProjectiveEquiv_equivPair3_iff θ) (comm_equivPair3_iff θ θ)
/-- Coordinate graded Morita equivalence criterion on `ℙ k (Fin 3 → k)`. -/
theorem isQuadraticMoritaEquiv_iff_exists_projectiveEquiv3_seq {R R' : Submodule k T3}
    {P P' : GeometricPair3 k} (hP : IsGeometricAlgebra3 R P) (hP' : IsGeometricAlgebra3 R' P') :
    IsQuadraticMoritaEquiv R R' ↔ ∃ θ : ℤ → (P.carrier ≃ P'.carrier),
      (∀ i, IsProjectiveEquiv3 (θ i)) ∧
        ∀ i (x : P.carrier), P'.aut (θ i x) = θ (i + 1) (P.aut x) := by
  rw [isQuadraticMoritaEquiv_iff_exists_projectiveEquiv_seq ((isGeometricAlgebra3_iff R P).1 hP)
    ((isGeometricAlgebra3_iff R' P').1 hP'),
    ← (Equiv.piCongrRight fun _ : ℤ ↦ equivPair3 P P').exists_congr_right]
  exact exists_congr fun θ ↦
    and_congr (forall_congr' fun i ↦ isProjectiveEquiv_equivPair3_iff (θ i))
      (forall_congr' fun i ↦ comm_equivPair3_iff (θ i) (θ (i + 1)))
variable (k) in
/-- Commutator relations `x ⊗ y - y ⊗ x`, `y ⊗ z - z ⊗ y`, `z ⊗ x - x ⊗ z` of `k[x, y, z]`. -/
def commRel3 : Submodule k T3 :=
  relSpan3 (genX k ⊗ₜ[k] genY k - genY k ⊗ₜ[k] genX k)
    (genY k ⊗ₜ[k] genZ k - genZ k ⊗ₜ[k] genY k) (genZ k ⊗ₜ[k] genX k - genX k ⊗ₜ[k] genZ k)
variable (k) in
/-- The universal geometric pair `(ℙ²(k), id)` in `ℙ k (Fin 3 → k)`. -/
def univGeometricPair3 : GeometricPair3 k := ⟨Set.univ, Equiv.refl _⟩
variable (k) in
/-- Over any field `k`, `k[x, y, z]` is geometric for `(ℙ²(k), id)`. -/
theorem isGeometricAlgebra3_commRel3 : IsGeometricAlgebra3 (commRel3 k) (univGeometricPair3 k) := by
  constructor
  · ext ⟨p, q⟩
    induction p using Projectivization.ind with | h u hu =>
    induction q using Projectivization.ind with | h v hv =>
      rw [commRel3, mem_zeroLocusRel3_relSpan3_iff, vanishesAtProj3_mk_iff,
        vanishesAtProj3_mk_iff, vanishesAtProj3_mk_iff]
      rw [show (evalRel3 (genX k ⊗ₜ[k] genY k - genY k ⊗ₜ[k] genX k) u v = 0 ∧
          evalRel3 (genY k ⊗ₜ[k] genZ k - genZ k ⊗ₜ[k] genY k) u v = 0 ∧
          evalRel3 (genZ k ⊗ₜ[k] genX k - genX k ⊗ₜ[k] genZ k) u v = 0) ↔
          (u 0 * v 1 = u 1 * v 0 ∧ u 1 * v 2 = u 2 * v 1 ∧ u 2 * v 0 = u 0 * v 2) by
        simp [evalRel3_sub_left, evalRel3_tmul, dotProduct, sub_eq_zero]]
      change _ ↔ ∃ _ : Projectivization.mk k u hu ∈ Set.univ,
        Projectivization.mk k v hv = Projectivization.mk k u hu
      simp only [Set.mem_univ, exists_const, Projectivization.mk_eq_mk_iff]
      refine ⟨fun ⟨hxy, hyz, hzx⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
        have hvi : v i ≠ 0 := fun hvi0 ↦ hv <| by ext j; fin_cases i <;> fin_cases j <;> simp_all
        refine ⟨Units.mk0 (v i / u i) (div_ne_zero hvi hi), funext fun j ↦ ?_⟩
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
        rw [div_mul_eq_mul_div, div_eq_iff hi]
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          first | linear_combination -hxy | linear_combination hzx | linear_combination hxy |
            linear_combination -hyz | linear_combination -hzx | linear_combination hyz
      · have h := fun i ↦ congrFun ha i
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul] at h
        exact ⟨by rw [← h 0, ← h 1]; ring, by rw [← h 1, ← h 2]; ring, by rw [← h 2, ← h 0]; ring⟩
  · ext f; rw [mem_geometricRel3_iff]
    refine ⟨fun hf x ↦ ?_, fun hf ↦ ?_⟩
    · let L := (evalDualPair.flip (coordDualEquiv3 k x.1.rep)).flip (coordDualEquiv3 k x.1.rep)
      have hsub : commRel3 k ≤ LinearMap.ker L := by
        rw [commRel3, relSpan3_le_iff]; refine ⟨?_, ?_, ?_⟩ <;>
          (simp only [L, LinearMap.mem_ker, LinearMap.flip_apply, evalDualPair_coordDualEquiv3,
            evalRel3_sub_left, evalRel3_tmul]; ring)
      change evalRel3 f x.1.rep x.1.rep = 0; rw [← evalDualPair_coordDualEquiv3]; exact hsub hf
    · have hvan : ∀ u : V3, evalRel3 f u u = 0 := fun u ↦ by
        by_cases hu : u = 0
        · subst hu; simp
        · exact (vanishesAtProj3_mk_iff f hu hu).1 (hf ⟨Projectivization.mk k u hu, trivial⟩)
      let M := tensorToMatrix3 k f
      have hdiag : ∀ i : Fin 3, M i i = 0 := fun i ↦ by
        have h := hvan (Pi.single i 1)
        fin_cases i <;>
          simpa [M, evalRel3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      have hskew : ∀ i j : Fin 3, M j i = -M i j := fun i j ↦ eq_neg_of_add_eq_zero_left <| by
        have h := hvan (Pi.single i 1 + Pi.single j 1)
        rw [evalRel3_add_mid, evalRel3_add_right, evalRel3_add_right, hvan, hvan, zero_add,
          add_zero] at h
        rw [add_comm]; fin_cases i <;> fin_cases j <;>
          simpa [M, evalRel3_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      have hdecomp : f = M 0 1 • (genX k ⊗ₜ[k] genY k - genY k ⊗ₜ[k] genX k) +
          M 1 2 • (genY k ⊗ₜ[k] genZ k - genZ k ⊗ₜ[k] genY k) +
          M 2 0 • (genZ k ⊗ₜ[k] genX k - genX k ⊗ₜ[k] genZ k) := by
        apply (tensorToMatrix3Equiv k).injective; ext i j; change M i j = _
        fin_cases i <;> fin_cases j <;>
          simp [hdiag 0, hdiag 1, hdiag 2, hskew 0 1, hskew 1 2, hskew 2 0]
      rw [hdecomp]
      exact add_mem (add_mem (Submodule.smul_mem _ _ (mem_relSpan3_first _ _ _))
        (Submodule.smul_mem _ _ (mem_relSpan3_second _ _ _)))
        (Submodule.smul_mem _ _ (mem_relSpan3_third _ _ _))
variable (k) in
/-- Over any field `k`, the zero relation subspace `⊥` fails condition (G1) for every geometric
pair `P` in `ℙ k (Fin 3 → k)`. -/
theorem not_satisfiesG1Coord3_bot (P : GeometricPair3 k) :
    ¬ SatisfiesG1Coord3 (⊥ : Submodule k T3) P := by
  intro hG1
  have hX : genX k ≠ 0 := fun h ↦ one_ne_zero (α := k) (by simpa using congrFun h 0)
  have hY : genY k ≠ 0 := fun h ↦ one_ne_zero (α := k) (by simpa using congrFun h 1)
  have hmem : ∀ p q : P3, (p, q) ∈ P.graph := fun p q ↦ by
    rw [← hG1]; intro f hf; rw [(Submodule.mem_bot k).1 hf]
    exact (vanishesAtProj3_iff_vanishesAtProj 0 p q).2 (vanishesAtProj_zero _ _)
  have h1 := (hmem (Projectivization.mk k (genX k) hX) (Projectivization.mk k (genX k) hX)).2
  have h2 := (hmem (Projectivization.mk k (genX k) hX) (Projectivization.mk k (genY k) hY)).2
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k (genX k) (genY k) hX hY).1 (h1.trans h2.symm)
  simpa using congrFun ha 0
variable (k) in
/-- Over any field `k`, the free three-variable quadratic algebra is not geometric for any pair. -/
theorem not_isGeometricAlgebra3_bot (P : GeometricPair3 k) :
    ¬ IsGeometricAlgebra3 (⊥ : Submodule k T3) P := fun h ↦ not_satisfiesG1Coord3_bot k P h.1
end ThreeVarGeometric

/-! ### 5. Connected Graded Hilbert Partial Sums, GK-Dimension Bridge, and AS-Regularity -/
section ArtinSchelterRegular
universe u v
section ConnectedGraded
variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
/-- A `ℤ`-graded `k`-algebra `𝒜` is **connected** if `𝒜 n = ⊥` for all `n < 0` and `𝒜 0 = 1`. -/
def IsConnectedGraded (𝒜 : ℤ → Submodule k A) : Prop := (∀ n : ℤ, n < 0 → 𝒜 n = ⊥) ∧ 𝒜 0 = 1
theorem isConnectedGraded_def (𝒜 : ℤ → Submodule k A) :
    IsConnectedGraded 𝒜 = ((∀ n : ℤ, n < 0 → 𝒜 n = ⊥) ∧ 𝒜 0 = 1) := rfl
variable (k) in
/-- The trivial `ℤ`-grading on `k` itself is connected. -/
theorem isConnectedGraded_trivialGrading : IsConnectedGraded (TauCeti.trivialGrading k k) :=
  ⟨fun _ hn ↦ TauCeti.trivialGrading_eq_bot k k (ne_of_lt hn), Submodule.ext fun _ ↦ by simp⟩
/-- Every quadratic quotient algebra `QuadraticQuotient R` is connected `ℤ`-graded. -/
theorem isConnectedGraded_quadraticQuotientPiece {V : Type*} [AddCommGroup V] [Module k V]
    (R : Submodule k (V ⊗[k] V)) : IsConnectedGraded (quadraticQuotientPiece R) := by
  refine ⟨fun n hn ↦ Submodule.ext fun x ↦ ?_, Submodule.ext fun x ↦ ?_⟩
  · change x ∈ TauCeti.GradedAlgebra.quotientPiece _ _ _ ↔ x ∈ (⊥ : Submodule k _)
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff, Submodule.mem_bot]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨0, zero_mem _, map_zero _⟩⟩
    have hbot : TauCeti.tensorAlgebraPiece (degOneGrading k V) n = ⊥ :=
      eq_bot_iff.2 (tensorAlgebraPiece_degOne_le fun _ _ hmn ↦ by omega)
    rw [hbot, Submodule.mem_bot] at ht; rw [← htx, ht, map_zero]
  · change x ∈ TauCeti.GradedAlgebra.quotientPiece _ _ _ ↔ x ∈ (1 : Submodule k _)
    rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff, Submodule.mem_one]
    refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨algebraMap k _ c, ?_,
      ((QuadraticQuotient.mkAlgHom R).commutes c).trans hc⟩⟩
    · have h0 : TauCeti.tensorAlgebraPiece (degOneGrading k V) 0 ≤ 1 :=
        tensorAlgebraPiece_degOne_le fun m u hm ↦ by
          obtain rfl : m = 0 := Int.ofNat_eq_zero.1 hm
          rw [TensorAlgebra.tprod_apply]; simp [Submodule.mem_one]
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (h0 ht)
      exact ⟨c, ((QuadraticQuotient.mkAlgHom R).commutes c).symm.trans htx⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c SetLike.GradedOne.one_mem
/-- The degree-`≤ n` partial sum `∑_{i=0}^{n} 𝒜 i` of a `ℤ`-graded `k`-algebra `𝒜`. -/
def gradedPartialSum (𝒜 : ℤ → Submodule k A) (n : ℕ) : Submodule k A :=
  (Finset.range (n + 1)).sup fun i ↦ 𝒜 (i : ℤ)
theorem gradedPartialSum_def (𝒜 : ℤ → Submodule k A) (n : ℕ) :
    gradedPartialSum 𝒜 n = (Finset.range (n + 1)).sup fun i ↦ 𝒜 (i : ℤ) := rfl
private theorem gradedPartialSum_mono (𝒜 : ℤ → Submodule k A) : Monotone (gradedPartialSum 𝒜) :=
  fun _ _ hmn ↦ Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
/-- The partial sums `gradedPartialSum 𝒜` form a `SetLike.GradedMonoid`. -/
instance instGradedMonoid_gradedPartialSum (𝒜 : ℤ → Submodule k A) [SetLike.GradedMonoid 𝒜] :
    SetLike.GradedMonoid (gradedPartialSum 𝒜) where
  one_mem := Finset.le_sup (f := fun i : ℕ ↦ 𝒜 (i : ℤ))
    (Finset.mem_range.2 (Nat.zero_lt_succ 0)) (SetLike.GradedOne.one_mem (A := 𝒜))
  mul_mem {m n a b} ha hb := by
    have h1 : ∀ i ∈ Finset.range (m + 1), ∀ x ∈ 𝒜 (i : ℤ), gradedPartialSum 𝒜 n ≤
        Submodule.comap (LinearMap.mulLeft k x) (gradedPartialSum 𝒜 (m + n)) := fun i hi x hx ↦
      Finset.sup_le fun j hj y hy ↦ Finset.le_sup (f := fun t : ℕ ↦ 𝒜 (t : ℤ)) (b := i + j)
        (Finset.mem_range.2 (by rw [Finset.mem_range] at hi hj; omega))
        (by rw [Nat.cast_add]; exact SetLike.GradedMul.mul_mem hx hy)
    exact (Finset.sup_le fun i hi x hx ↦ h1 i hi x hx hb :
      gradedPartialSum 𝒜 m ≤ Submodule.comap (LinearMap.mulRight k b) _) ha
/-- The partial sums `gradedPartialSum 𝒜` form an increasing `k`-algebra filtration. -/
instance instIsRingFiltration_gradedPartialSum (𝒜 : ℤ → Submodule k A) [SetLike.GradedMonoid 𝒜] :
    IsRingFiltration (gradedPartialSum 𝒜) (Algebra.Filtration.prev (gradedPartialSum 𝒜)) :=
  Algebra.Filtration.isRingFiltration (gradedPartialSum_mono 𝒜)
/-- For a connected `ℤ`-graded algebra `𝒜`, `gradedPartialSum 𝒜` is exhaustive. -/
theorem isExhaustive_gradedPartialSum (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜]
    (hconn : IsConnectedGraded 𝒜) : Algebra.Filtration.IsExhaustive (gradedPartialSum 𝒜) := by
  rw [Algebra.Filtration.isExhaustive_iff_forall_exists_mem (gradedPartialSum_mono 𝒜)]
  intro a; induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, zero_mem _⟩
  | @homogeneous m x =>
    by_cases hm : m < 0
    · exact ⟨0, by rw [(Submodule.mem_bot k).1 (hconn.1 m hm ▸ x.2 : x.1 ∈ ⊥)]; exact zero_mem _⟩
    · exact ⟨m.toNat, Finset.le_sup (f := fun i : ℕ ↦ 𝒜 (i : ℤ)) (Finset.mem_range.2
        (Nat.lt_succ_self _)) (by rw [Int.toNat_of_nonneg (not_lt.1 hm)]; exact x.2)⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨n₁, hn₁⟩ := h₁; obtain ⟨n₂, hn₂⟩ := h₂
    exact ⟨max n₁ n₂, add_mem (gradedPartialSum_mono 𝒜 (le_max_left _ _) hn₁)
      (gradedPartialSum_mono 𝒜 (le_max_right _ _) hn₂)⟩
/-- The augmentation left ideal `A_+ = (⋃_{n ≥ 1} 𝒜 n)` of a `ℤ`-graded `k`-algebra `𝒜`. -/
def augmentationLeftIdeal (𝒜 : ℤ → Submodule k A) : Ideal A :=
  Ideal.span (⋃ (n : ℤ) (_ : 1 ≤ n), (𝒜 n : Set A))
theorem augmentationLeftIdeal_def (𝒜 : ℤ → Submodule k A) :
    augmentationLeftIdeal 𝒜 = Ideal.span (⋃ (n : ℤ) (_ : 1 ≤ n), (𝒜 n : Set A)) := rfl
end ConnectedGraded
/-- Over a field `k`, the dimension of `gradedPartialSum 𝒜 n` equals the Hilbert partial sum
`∑ i ∈ Finset.range (n + 1), Module.finrank k (𝒜 i)`. -/
theorem finrank_gradedPartialSum {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜]
    (hfin : ∀ n : ℕ, Module.Finite k (𝒜 (n : ℤ))) (n : ℕ) :
    Module.finrank k (gradedPartialSum 𝒜 n) =
      ∑ i ∈ Finset.range (n + 1), Module.finrank k (𝒜 (i : ℤ)) := by
  let S := Finset.range (n + 1)
  have hsup : gradedPartialSum 𝒜 n = ⨆ i : S, 𝒜 (i.1 : ℤ) := by
    rw [gradedPartialSum_def, Finset.sup_eq_iSup, iSup_subtype']
  have hindep : iSupIndep (fun i : S ↦ 𝒜 (i.1 : ℤ)) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜).1
      (DirectSum.Decomposition.isInternal 𝒜)).1.comp fun _ _ h ↦ Subtype.ext (Int.ofNat.inj h)
  have : ∀ i : S, Module.Finite k (𝒜 (i.1 : ℤ)) := fun i ↦ hfin i.1
  rw [(LinearEquiv.ofEq _ _ hsup).finrank_eq, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
    hindep]; exact Finset.sum_attach S fun i ↦ Module.finrank k (𝒜 (i : ℤ))
/-- For a connected `ℤ`-graded `k`-algebra generated in degree `1` with finite-dimensional graded
pieces, `Algebra.gkDim k A` equals the infimum of real growth exponents of its Hilbert partial
sums. -/
theorem gkDim_eq_sInf_gradedPartialSum {k A : Type*} [Field k] [Ring A] [Algebra k A] [Nontrivial A]
    (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMonoid 𝒜]
    (hconn : IsConnectedGraded 𝒜) (hfin : ∀ n : ℕ, Module.Finite k (𝒜 (n : ℤ)))
    (hgen : ∀ n : ℕ, gradedPartialSum 𝒜 1 ^ n = gradedPartialSum 𝒜 n) :
    Algebra.gkDim k A = sInf {x : EReal | ∃ α : ℝ, x = (α : EReal) ∧
      ∀ᶠ n : ℕ in Filter.atTop, (Module.finrank k (gradedPartialSum 𝒜 n) : ℝ) ≤ (n : ℝ) ^ α} := by
  have := isExhaustive_gradedPartialSum 𝒜 hconn
  have hF_fin : ∀ n : ℕ, Module.Finite k (gradedPartialSum 𝒜 n) := fun n ↦
    Module.Finite.of_fg <| Submodule.fg_finset_sup (Finset.range (n + 1)) (fun i : ℕ ↦ 𝒜 (i : ℤ))
      fun i _ ↦ Module.Finite.iff_fg.1 (hfin i)
  have h1 : (1 : A) ∈ gradedPartialSum 𝒜 1 := Finset.le_sup (f := fun i : ℕ ↦ 𝒜 (i : ℤ))
    (Finset.mem_range.2 (Nat.zero_lt_succ 1)) (SetLike.GradedOne.one_mem (A := 𝒜))
  refine le_antisymm (le_sInf fun _ ⟨α, hαeq, hα⟩ ↦ hαeq ▸ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hα
    have hα0 : 0 ≤ α := by
      by_contra hneg; push Not at hneg
      have h1_le : (1 : ℝ) ≤ (Module.finrank k (gradedPartialSum 𝒜 (max N 2)) : ℝ) := by
        rw [← hgen (max N 2)]; exact_mod_cast Algebra.one_le_finrank_pow (hF_fin 1) h1 (max N 2)
      have hlt1 : (((max N 2 : ℕ) : ℝ) ^ α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        (Nat.one_lt_cast.2 (lt_of_lt_of_le (by decide) (le_max_right N 2))) hneg
      linarith [hN (max N 2) (le_max_left N 2)]
    refine Algebra.gkDim_le_of_filtration (gradedPartialSum 𝒜) hF_fin hα0 ⟨max 1
      ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ fun i ↦ (Module.finrank k (gradedPartialSum 𝒜 i) :
        ℝ)), by positivity, fun n hn ↦ ?_⟩
    by_cases hnN : N ≤ n
    · exact (hN n hnN).trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) α)
        (le_max_left 1 _))
    · exact ((Finset.le_sup' (f := fun i ↦ (Module.finrank k (gradedPartialSum 𝒜 i) : ℝ))
        (Finset.mem_range.2 (by omega))).trans (le_max_right 1 _)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hn) hα0))
  · obtain ⟨α, hα_lo, hα_hi⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ((Real.log (Module.finrank k ↑(gradedPartialSum 𝒜 1 ^ n))
        / Real.log (n : ℝ) : ℝ) : EReal) < (α : EReal) := Filter.eventually_lt_of_limsup_lt (by
      simpa [Algebra.subspacePowGrowth_def] using
        (Algebra.subspacePowGrowth_le_gkDim (hF_fin 1) h1).trans_lt hα_lo)
    refine not_le_of_gt hα_hi (sInf_le ⟨α, rfl, ?_⟩)
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hfr_pos : (0 : ℝ) < (Module.finrank k (gradedPartialSum 𝒜 n) : ℝ) := by
      rw [← hgen n]; exact Nat.cast_pos.2 (Algebra.one_le_finrank_pow (hF_fin 1) h1 n)
    rw [hgen n] at hn
    calc (Module.finrank k (gradedPartialSum 𝒜 n) : ℝ)
        = Real.exp (Real.log (Module.finrank k (gradedPartialSum 𝒜 n))) :=
          (Real.exp_log hfr_pos).symm
      _ ≤ Real.exp (α * Real.log (n : ℝ)) :=
          Real.exp_le_exp.2 ((div_lt_iff₀ (Real.log_pos hn1)).1 (EReal.coe_lt_coe_iff.1 hn)).le
      _ = (n : ℝ) ^ α := by rw [Real.rpow_def_of_pos (zero_lt_one.trans hn1), mul_comm]
/-- The trivial left `A`-module `A / A_+` as an object of `ModuleCat A`. -/
abbrev trivialLeftModule {k : Type*} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) : ModuleCat.{v} A := ModuleCat.of A (A ⧸ augmentationLeftIdeal 𝒜)
/-- A connected `ℤ`-graded `k`-algebra `𝒜` is `d`-dimensional **Artin–Schelter regular** over `k`
if `globalDimension A = d`, `gkDim k A < ⊤`, `Ext_A^i(A / A_+, A) = 0` for `i ≠ d`, and
`Ext_A^d(A / A_+, A) ≃+ k`. -/
def IsArtinSchelterRegular {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) (d : ℕ) : Prop :=
  IsConnectedGraded 𝒜 ∧ TauCeti.globalDimension.{v} A = (d : WithBot ℕ∞) ∧ Algebra.gkDim k A < ⊤ ∧
    (∀ i : ℕ, i ≠ d →
      Subsingleton (CategoryTheory.Abelian.Ext.{v} (trivialLeftModule 𝒜) (ModuleCat.of A A) i)) ∧
    Nonempty (CategoryTheory.Abelian.Ext.{v} (trivialLeftModule 𝒜) (ModuleCat.of A A) d ≃+ k)
theorem isArtinSchelterRegular_def {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) (d : ℕ) : IsArtinSchelterRegular 𝒜 d = (IsConnectedGraded 𝒜 ∧
      TauCeti.globalDimension.{v} A = (d : WithBot ℕ∞) ∧ Algebra.gkDim k A < ⊤ ∧
      (∀ i : ℕ, i ≠ d → Subsingleton (CategoryTheory.Abelian.Ext.{v}
        (trivialLeftModule 𝒜) (ModuleCat.of A A) i)) ∧
      Nonempty (CategoryTheory.Abelian.Ext.{v} (trivialLeftModule 𝒜) (ModuleCat.of A A) d ≃+ k)) :=
  rfl
/-- Every field `k` with trivial `ℤ`-grading is `0`-dimensional Artin–Schelter regular. -/
theorem isArtinSchelterRegular_zero_field (k : Type u) [Field k] :
    IsArtinSchelterRegular (TauCeti.trivialGrading k k) 0 := by
  refine ⟨isConnectedGraded_trivialGrading k,
    by simpa using TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{u} (R := k),
    by rw [Algebra.gkDim_eq_zero_of_finite k k]; exact EReal.coe_lt_top 0, fun i hi ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact CategoryTheory.Abelian.Ext.subsingleton_of_projective _ _ n
  · have hbot : augmentationLeftIdeal (TauCeti.trivialGrading k k) = ⊥ := by
      rw [augmentationLeftIdeal_def, Ideal.span_eq_bot]; rintro x hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx; obtain ⟨n, hn, hx⟩ := hx
      rw [TauCeti.trivialGrading_eq_bot k k (by omega : n ≠ 0)] at hx
      exact (Submodule.mem_bot k).1 hx
    let eLin : ((k ⧸ augmentationLeftIdeal (TauCeti.trivialGrading k k)) →ₗ[k] k) ≃ₗ[k] k :=
      ((Submodule.quotEquivOfEqBot _ hbot).arrowCongr (LinearEquiv.refl k k)).trans
        (LinearMap.ringLmapEquivSelf k k k)
    exact ⟨(CategoryTheory.Abelian.Ext.addEquiv₀.trans ModuleCat.homAddEquiv).trans eLin.toAddEquiv⟩
/-- Over any field `k`, the trivially graded algebra `k` is not `(d + 1)`-dimensional
AS-regular. -/
theorem not_isArtinSchelterRegular_succ_field (k : Type u) [Field k] (d : ℕ) :
    ¬ IsArtinSchelterRegular (TauCeti.trivialGrading k k) (d + 1) := fun h ↦ by
  have h0 := TauCeti.globalDimension_eq_zero_of_isSemisimpleRing.{u} (R := k)
  exact Nat.succ_ne_zero d (Nat.cast_inj.1 (WithBot.coe_injective (h0.symm.trans h.2.1))).symm
/-- Over any field `k`, the free two-variable quadratic algebra `QuadraticQuotient ⊥` is
isomorphic to `FreeAlgebra k (Fin 2)` and has infinite Gelfand–Kirillov dimension, hence is not
AS-regular. -/
theorem not_isArtinSchelterRegular_quadraticQuotient_bot_fin_two (k : Type u) [Field k] (d : ℕ) :
    ¬ IsArtinSchelterRegular
      (quadraticQuotientPiece (⊥ : Submodule k ((Fin 2 → k) ⊗[k] (Fin 2 → k)))) d := by
  intro hAS
  have hgk_top : Algebra.gkDim k (FreeAlgebra k (Fin 2)) = ⊤ := by
    let V : Submodule k (FreeAlgebra k (Fin 2)) :=
      Submodule.span k {1, FreeAlgebra.ι k 0, FreeAlgebra.ι k 1}
    have hV_fin : Module.Finite k V := Module.Finite.span_of_finite k (by simp)
    have h1V : (1 : FreeAlgebra k (Fin 2)) ∈ V := Submodule.subset_span (by simp)
    have hge : ∀ c : ℝ, (c : EReal) ≤ Algebra.gkDim k (FreeAlgebra k (Fin 2)) := fun c ↦ by
      let m : ℕ := max 1 (Nat.ceil c)
      refine (EReal.coe_le_coe ((Nat.le_ceil c).trans (Nat.cast_le.2 (le_max_right 1 _)))).trans
        (Algebra.le_gkDim_of_subspace V h1V (d := (m : ℝ))
          ⟨(1 : ℝ) / ((2 * (m : ℝ)) ^ m), by positivity, fun n _ ↦ ?_⟩)
      have hcard : 2 ^ n ≤ Module.finrank k ↑(V ^ n) := by
        let emb : (Fin n → Fin 2) ↪ FreeMonoid (Fin 2) :=
          ⟨fun w ↦ FreeMonoid.ofList (List.ofFn w),
            fun _ _ h ↦ List.ofFn_inj.1 (congrArg FreeMonoid.toList h)⟩
        have hlist : ∀ l : List (Fin 2), (l.map (FreeAlgebra.ι k)).prod ∈ V ^ l.length :=
          fun l ↦ by
            induction l with
            | nil => simp
            | cons a l ih =>
              rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
              exact Submodule.mul_mem_mul
                (by fin_cases a <;> exact Submodule.subset_span (by simp)) ih
        let f : (Fin n → Fin 2) → ↑(V ^ n) := fun w ↦
          ⟨FreeAlgebra.basisFreeMonoid k (Fin 2) (emb w), by
            rw [TauCeti.basisFreeMonoid_apply, show (emb w).toList = List.ofFn w from rfl]
            simpa using hlist (List.ofFn w)⟩
        have hlin : LinearIndependent k f := LinearIndependent.of_comp (V ^ n).subtype
          ((FreeAlgebra.basisFreeMonoid k (Fin 2)).linearIndependent.comp emb emb.injective)
        have : Module.Finite k ↑(V ^ n) := Algebra.finite_pow hV_fin n
        simpa [Fintype.card_fun, Fintype.card_fin] using hlin.fintype_card_le_finrank
      have hexp : (n : ℝ) ^ m ≤ (2 * (m : ℝ)) ^ m * (2 : ℝ) ^ n := by
        have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Nat.ceil c))
        have hdiv : n ≤ m * (n / m + 1) := by
          have := Nat.div_add_mod n m; have := Nat.mod_lt n hmpos; nlinarith
        exact_mod_cast calc n ^ m ≤ (m * (n / m + 1)) ^ m := Nat.pow_le_pow_left hdiv m
          _ = m ^ m * (n / m + 1) ^ m := mul_pow m _ m
          _ ≤ m ^ m * (2 ^ (n / m + 1)) ^ m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le m)
          _ = (2 * m) ^ m * 2 ^ (m * (n / m)) := by rw [← pow_mul, mul_pow]; ring
          _ ≤ (2 * m) ^ m * 2 ^ n :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le n m))
      calc (1 / (2 * (m : ℝ)) ^ m) * (n : ℝ) ^ (m : ℝ)
          = (n : ℝ) ^ m / (2 * (m : ℝ)) ^ m := by rw [Real.rpow_natCast, one_div, div_eq_inv_mul]
        _ ≤ (2 : ℝ) ^ n := (div_le_iff₀ (by positivity)).2 (by linarith)
        _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (Module.finrank k ↑(V ^ n) : ℝ) := by exact_mod_cast hcard
    exact (EReal.eq_top_iff_forall_lt _).2 fun r ↦
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one r)) (hge (r + 1))
  let gInv : (Fin 2 → k) →ₗ[k] FreeAlgebra k (Fin 2) :=
    (LinearMap.proj (0 : Fin 2)).smulRight (FreeAlgebra.ι k 0) +
      (LinearMap.proj (1 : Fin 2)).smulRight (FreeAlgebra.ι k 1)
  let eFA : FreeAlgebra k (Fin 2) ≃ₐ[k]
      QuadraticQuotient (⊥ : Submodule k ((Fin 2 → k) ⊗[k] (Fin 2 → k))) :=
    AlgEquiv.ofAlgHom (FreeAlgebra.lift k fun i : Fin 2 ↦ QuadraticQuotient.ι ⊥ (Pi.single i 1))
      (QuadraticQuotient.liftAlgHom ⊥ gInv fun r hr ↦ by rw [(Submodule.mem_bot k).1 hr]; simp)
      (QuadraticQuotient.algHom_ext fun v ↦ by
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
        conv_rhs => rw [hv]
        simp [gInv, map_add, map_smul])
      (FreeAlgebra.hom_ext (funext fun i ↦ by fin_cases i <;> simp [gInv]))
  exact hAS.2.2.1.ne (by rw [← Algebra.gkDim_congr eFA, hgk_top])
end ArtinSchelterRegular
end GradedAlgebra
