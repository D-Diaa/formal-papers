module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable

/-!
# Algebraic `K₁`: Functoriality of `GL`, Product Additivity, and Matrix Morita Invariance

For associative unital rings `R`, `R₁`, `R₂`, this module develops covariant functoriality on
`TauCeti.StableGeneralLinearGroup`, finite-product additivity, and matrix Morita invariance under
standard Lean axioms:

* covariant functoriality `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map` along unital
  ring homomorphisms;
* finite-product decompositions `PaperLib.Algebra.KTheory.glProdMulEquiv`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv`
  (`GL(R₁ × R₂) ≃* GL(R₁) × GL(R₂)`), and `PaperLib.Algebra.KTheory.AlgebraicK1.prodEquiv`
  (`K₁(R₁ × R₂) ≃* K₁(R₁) × K₁(R₂)`);
* block-unblocking isomorphisms `PaperLib.Algebra.KTheory.glMatrixEquiv` and matrix Morita
  invariance `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.matrixEquiv`
  (`GL(Mₘ(R)) ≃* GL(R)`) and `PaperLib.Algebra.KTheory.AlgebraicK1.matrixEquiv`
  (`K₁(Mₘ(R)) ≃* K₁(R)`) for every `m ≥ 1`.

## Main definitions

* `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map`: covariant functoriality of `GL(R)`
  along unital ring homomorphisms.
* `PaperLib.Algebra.KTheory.glProdMulEquiv`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.prodEquiv`: product decompositions over `R₁ × R₂`.
* `PaperLib.Algebra.KTheory.glMatrixEquiv`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.matrixEquiv`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.matrixEquiv`: block-unblocking and matrix Morita
  invariance for `Mₘ(R)` (`m ≥ 1`).

## Main results

* `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_def`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_of`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_id`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_comp`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map_map`: unfolding, generator evaluation,
  and functoriality of `StableGeneralLinearGroup.map`.
* `PaperLib.Algebra.KTheory.glProdMulEquiv_apply`,
  `PaperLib.Algebra.KTheory.coe_glProdMulEquiv_symm_apply`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv_apply`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv_symm_of`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.prodEquiv_apply`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.toMonoidHom_prodEquiv`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.prodEquiv_symm_mk`: evaluation and inverse formulas for
  product additivity on `GL` and `K₁`.
* `PaperLib.Algebra.KTheory.glMatrixEquiv_def`,
  `PaperLib.Algebra.KTheory.coe_glMatrixEquiv_apply`,
  `PaperLib.Algebra.KTheory.coe_glMatrixEquiv_symm_apply`,
  `PaperLib.Algebra.KTheory.glMatrixEquiv_stabilizeGL`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.matrixEquiv_of`,
  `PaperLib.Algebra.KTheory.StableGeneralLinearGroup.matrixEquiv_symm_of`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.matrixEquiv_mk`,
  `PaperLib.Algebra.KTheory.AlgebraicK1.matrixEquiv_symm_mk`: block-unblocking formulas,
  stabilization compatibility, and Morita evaluation laws on `GL` and `K₁`.

## References

* H. Bass, *Algebraic K-Theory*, W. A. Benjamin, New York, 1968, Chapters II and V.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies **72**,
  Princeton University Press, 1971, ISBN `978-0-691-08101-4`, DOI `10.1515/9781400881796`, §3.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, Graduate Texts in Mathematics **147**,
  Springer-Verlag, New York, 1994, ISBN `978-0-387-94248-3`, DOI `10.1007/978-1-4612-4314-4`,
  Chapter 2.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, ISBN `978-0-8218-9132-2`,
  Chapter III, §§1–2.
-/

public section

noncomputable section

open Matrix TauCeti

namespace PaperLib.Algebra.KTheory

/-! ## Product additivity and matrix Morita invariance -/

section ProductAndMorita

/-- Covariant functoriality of `TauCeti.StableGeneralLinearGroup` along a ring homomorphism
`f : R →+* S`. -/
def StableGeneralLinearGroup.map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    TauCeti.StableGeneralLinearGroup R →* TauCeti.StableGeneralLinearGroup S :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦
      (TauCeti.StableGeneralLinearGroup.of S n).comp
        (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom))
    fun m n h u ↦ by
      simp only [MonoidHom.comp_apply, ← stabilizeGL_map,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

/-- Unfolding formula for `StableGeneralLinearGroup.map`. -/
theorem StableGeneralLinearGroup.map_def {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    StableGeneralLinearGroup.map f =
      TauCeti.StableGeneralLinearGroup.lift
        (fun n ↦
          (TauCeti.StableGeneralLinearGroup.of S n).comp
            (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom))
        (fun m n h u ↦ by
          simp only [MonoidHom.comp_apply, ← stabilizeGL_map,
            TauCeti.StableGeneralLinearGroup.of_stabilizeGL]) := by
  rfl

/-- `StableGeneralLinearGroup.map f` acts entrywise on finite-size matrix representatives. -/
@[simp, grind =]
theorem StableGeneralLinearGroup.map_of {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (n : ℕ)
    (u : GL (Fin n) R) :
    StableGeneralLinearGroup.map f (TauCeti.StableGeneralLinearGroup.of R n u) =
      TauCeti.StableGeneralLinearGroup.of S n
        (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom u) :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

/-- The identity ring homomorphism induces the identity on
`TauCeti.StableGeneralLinearGroup`. -/
@[simp]
theorem StableGeneralLinearGroup.map_id {R : Type*} [Ring R] :
    StableGeneralLinearGroup.map (RingHom.id R) =
      MonoidHom.id (TauCeti.StableGeneralLinearGroup R) := by
  ext n u
  simp

/-- `StableGeneralLinearGroup.map` preserves composition of ring homomorphisms. -/
theorem StableGeneralLinearGroup.map_comp {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) :
    StableGeneralLinearGroup.map (g.comp f) =
      (StableGeneralLinearGroup.map g).comp (StableGeneralLinearGroup.map f) := by
  ext n u
  simp only [MonoidHom.comp_apply, StableGeneralLinearGroup.map_of]
  refine congrArg _ (Units.ext ?_)
  simp [Matrix.map_map]

/-- Composing `StableGeneralLinearGroup.map` along `f` and `g` agrees with `g.comp f`. -/
@[simp]
theorem StableGeneralLinearGroup.map_map {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T) (x : TauCeti.StableGeneralLinearGroup R) :
    StableGeneralLinearGroup.map g (StableGeneralLinearGroup.map f x) =
      StableGeneralLinearGroup.map (g.comp f) x := by
  rw [StableGeneralLinearGroup.map_comp, MonoidHom.comp_apply]

private def matrixProdRingEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] (n : ℕ) :
    Matrix (Fin n) (Fin n) (R₁ × R₂) ≃+*
      Matrix (Fin n) (Fin n) R₁ × Matrix (Fin n) (Fin n) R₂ where
  toFun M := ((RingHom.fst R₁ R₂).mapMatrix M, (RingHom.snd R₁ R₂).mapMatrix M)
  invFun P := Matrix.of fun i j ↦ (P.1 i j, P.2 i j)
  left_inv M := by ext i j <;> rfl
  right_inv P := by ext i j <;> rfl
  map_mul' M N := by
    ext i j <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
  map_add' M N := by ext i j <;> rfl

/-- Entrywise coordinate projections identify `GL (Fin n) (R₁ × R₂)` with
`GL (Fin n) R₁ × GL (Fin n) R₂`. -/
def glProdMulEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] (n : ℕ) :
    GL (Fin n) (R₁ × R₂) ≃* GL (Fin n) R₁ × GL (Fin n) R₂ :=
  (Units.mapEquiv (matrixProdRingEquiv R₁ R₂ n).toMulEquiv).trans MulEquiv.prodUnits

/-- `glProdMulEquiv` projects an invertible matrix over `R₁ × R₂` onto its two `RingHom`
components. -/
@[simp]
theorem glProdMulEquiv_apply (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] (n : ℕ)
    (u : GL (Fin n) (R₁ × R₂)) :
    glProdMulEquiv R₁ R₂ n u =
      (Units.map ((RingHom.fst R₁ R₂).mapMatrix (m := Fin n)).toMonoidHom u,
        Units.map ((RingHom.snd R₁ R₂).mapMatrix (m := Fin n)).toMonoidHom u) := by
  rfl

/-- Entrywise formula for `(glProdMulEquiv R₁ R₂ n).symm`. -/
@[simp]
theorem coe_glProdMulEquiv_symm_apply (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] (n : ℕ)
    (p : GL (Fin n) R₁ × GL (Fin n) R₂) (i j : Fin n) :
    ((glProdMulEquiv R₁ R₂ n).symm p : Matrix (Fin n) (Fin n) (R₁ × R₂)) i j =
      ((p.1 : Matrix (Fin n) (Fin n) R₁) i j, (p.2 : Matrix (Fin n) (Fin n) R₂) i j) := by
  rfl

private lemma mapMatrix_fst_glProdMulEquiv_symm {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {n : ℕ} (u₁ : GL (Fin n) R₁) (u₂ : GL (Fin n) R₂) :
    Units.map ((RingHom.fst R₁ R₂).mapMatrix (m := Fin n)).toMonoidHom
        ((glProdMulEquiv R₁ R₂ n).symm (u₁, u₂)) = u₁ :=
  congrArg Prod.fst ((glProdMulEquiv R₁ R₂ n).apply_symm_apply (u₁, u₂))

private lemma mapMatrix_snd_glProdMulEquiv_symm {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {n : ℕ} (u₁ : GL (Fin n) R₁) (u₂ : GL (Fin n) R₂) :
    Units.map ((RingHom.snd R₁ R₂).mapMatrix (m := Fin n)).toMonoidHom
        ((glProdMulEquiv R₁ R₂ n).symm (u₁, u₂)) = u₂ :=
  congrArg Prod.snd ((glProdMulEquiv R₁ R₂ n).apply_symm_apply (u₁, u₂))

private lemma stabilizeGL_glProdMulEquiv_symm {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {m n : ℕ} (h : m ≤ n) (u₁ : GL (Fin m) R₁) (u₂ : GL (Fin m) R₂) :
    stabilizeGL (R₁ × R₂) h ((glProdMulEquiv R₁ R₂ m).symm (u₁, u₂)) =
      (glProdMulEquiv R₁ R₂ n).symm (stabilizeGL R₁ h u₁, stabilizeGL R₂ h u₂) := by
  apply (glProdMulEquiv R₁ R₂ n).injective
  rw [MulEquiv.apply_symm_apply, glProdMulEquiv_apply, ← stabilizeGL_map, ← stabilizeGL_map,
    mapMatrix_fst_glProdMulEquiv_symm, mapMatrix_snd_glProdMulEquiv_symm]

private def stableProdInl (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.StableGeneralLinearGroup R₁ →* TauCeti.StableGeneralLinearGroup (R₁ × R₂) :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦
      (TauCeti.StableGeneralLinearGroup.of (R₁ × R₂) n).comp
        ((glProdMulEquiv R₁ R₂ n).symm.toMonoidHom.comp (MonoidHom.inl _ _)))
    fun m n h u₁ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MulEquiv.coe_toMonoidHom]
      rw [← map_one (stabilizeGL R₂ h), ← stabilizeGL_glProdMulEquiv_symm,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

private def stableProdInr (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.StableGeneralLinearGroup R₂ →* TauCeti.StableGeneralLinearGroup (R₁ × R₂) :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦
      (TauCeti.StableGeneralLinearGroup.of (R₁ × R₂) n).comp
        ((glProdMulEquiv R₁ R₂ n).symm.toMonoidHom.comp (MonoidHom.inr _ _)))
    fun m n h u₂ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom]
      rw [← map_one (stabilizeGL R₁ h), ← stabilizeGL_glProdMulEquiv_symm,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

private lemma commute_stableProdInl_stableProdInr (R₁ R₂ : Type*) [Ring R₁] [Ring R₂]
    (x₁ : TauCeti.StableGeneralLinearGroup R₁) (x₂ : TauCeti.StableGeneralLinearGroup R₂) :
    Commute (stableProdInl R₁ R₂ x₁) (stableProdInr R₁ R₂ x₂) := by
  obtain ⟨n₁, u₁, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x₁
  obtain ⟨n₂, u₂, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x₂
  obtain ⟨k, h₁, h₂⟩ := exists_ge_ge n₁ n₂
  rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL h₁ u₁,
    ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL h₂ u₂]
  simp only [stableProdInl, stableProdInr, TauCeti.StableGeneralLinearGroup.lift_of,
    MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom]
  have hcomm :
      Commute (stabilizeGL R₁ h₁ u₁, (1 : GL (Fin k) R₂))
        ((1 : GL (Fin k) R₁), stabilizeGL R₂ h₂ u₂) := by
    simp [Commute, SemiconjBy]
  exact (hcomm.map (glProdMulEquiv R₁ R₂ k).symm.toMonoidHom).map
    (TauCeti.StableGeneralLinearGroup.of _ k)

/-- Coordinate projections induce a canonical group isomorphism
`GL(R₁ × R₂) ≃* GL(R₁) × GL(R₂)` on stable general linear groups. -/
def StableGeneralLinearGroup.prodEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.StableGeneralLinearGroup (R₁ × R₂) ≃*
      TauCeti.StableGeneralLinearGroup R₁ × TauCeti.StableGeneralLinearGroup R₂ := by
  let fwd : TauCeti.StableGeneralLinearGroup (R₁ × R₂) →*
      TauCeti.StableGeneralLinearGroup R₁ × TauCeti.StableGeneralLinearGroup R₂ :=
    (StableGeneralLinearGroup.map (RingHom.fst R₁ R₂)).prod
      (StableGeneralLinearGroup.map (RingHom.snd R₁ R₂))
  let inv : TauCeti.StableGeneralLinearGroup R₁ × TauCeti.StableGeneralLinearGroup R₂ →*
      TauCeti.StableGeneralLinearGroup (R₁ × R₂) :=
    (stableProdInl R₁ R₂).noncommCoprod (stableProdInr R₁ R₂)
      (commute_stableProdInl_stableProdInr R₁ R₂)
  refine MulEquiv.mk' (Equiv.mk fwd inv ?_ ?_) (map_mul fwd)
  · intro x
    have hcomp : inv.comp fwd = MonoidHom.id _ := by
      ext n u
      simp only [fwd, inv, MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.prod_apply,
        StableGeneralLinearGroup.map_of, MonoidHom.noncommCoprod_apply, stableProdInl,
        stableProdInr, TauCeti.StableGeneralLinearGroup.lift_of, MonoidHom.inl_apply,
        MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk, mul_one,
        one_mul]
      exact congrArg (TauCeti.StableGeneralLinearGroup.of (R₁ × R₂) n)
        ((glProdMulEquiv R₁ R₂ n).symm_apply_apply u)
    exact DFunLike.congr_fun hcomp x
  · rintro ⟨x₁, x₂⟩
    obtain ⟨n₁, u₁, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x₁
    obtain ⟨n₂, u₂, rfl⟩ := TauCeti.StableGeneralLinearGroup.exists_of x₂
    obtain ⟨k, h₁, h₂⟩ := exists_ge_ge n₁ n₂
    rw [← TauCeti.StableGeneralLinearGroup.of_stabilizeGL h₁ u₁,
      ← TauCeti.StableGeneralLinearGroup.of_stabilizeGL h₂ u₂]
    simp only [fwd, inv, MonoidHom.noncommCoprod_apply, stableProdInl, stableProdInr,
      TauCeti.StableGeneralLinearGroup.lift_of, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
      MonoidHom.prod_apply, StableGeneralLinearGroup.map_of, mapMatrix_fst_glProdMulEquiv_symm,
      mapMatrix_snd_glProdMulEquiv_symm]

/-- `StableGeneralLinearGroup.prodEquiv` evaluates via coordinate projections. -/
@[simp]
theorem StableGeneralLinearGroup.prodEquiv_apply (R₁ R₂ : Type*) [Ring R₁] [Ring R₂]
    (x : TauCeti.StableGeneralLinearGroup (R₁ × R₂)) :
    StableGeneralLinearGroup.prodEquiv R₁ R₂ x =
      (StableGeneralLinearGroup.map (RingHom.fst R₁ R₂) x,
        StableGeneralLinearGroup.map (RingHom.snd R₁ R₂) x) := by
  rfl

/-- Evaluating `(StableGeneralLinearGroup.prodEquiv R₁ R₂).symm` on common-size
representatives. -/
@[simp]
theorem StableGeneralLinearGroup.prodEquiv_symm_of (R₁ R₂ : Type*) [Ring R₁] [Ring R₂]
    (n : ℕ) (u₁ : GL (Fin n) R₁) (u₂ : GL (Fin n) R₂) :
    (StableGeneralLinearGroup.prodEquiv R₁ R₂).symm
        (TauCeti.StableGeneralLinearGroup.of R₁ n u₁,
          TauCeti.StableGeneralLinearGroup.of R₂ n u₂) =
      TauCeti.StableGeneralLinearGroup.of (R₁ × R₂) n
        ((glProdMulEquiv R₁ R₂ n).symm (u₁, u₂)) := by
  apply (StableGeneralLinearGroup.prodEquiv R₁ R₂).injective
  rw [MulEquiv.apply_symm_apply, StableGeneralLinearGroup.prodEquiv_apply,
    StableGeneralLinearGroup.map_of, StableGeneralLinearGroup.map_of,
    mapMatrix_fst_glProdMulEquiv_symm, mapMatrix_snd_glProdMulEquiv_symm]

private def k1ProdInl (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.AlgebraicK1 R₁ →* TauCeti.AlgebraicK1 (R₁ × R₂) :=
  TauCeti.AlgebraicK1.lift
    (fun n ↦
      (TauCeti.AlgebraicK1.mk (R₁ × R₂) n).comp
        ((glProdMulEquiv R₁ R₂ n).symm.toMonoidHom.comp (MonoidHom.inl _ _)))
    fun m n h u₁ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MulEquiv.coe_toMonoidHom]
      rw [← map_one (stabilizeGL R₂ h), ← stabilizeGL_glProdMulEquiv_symm,
        TauCeti.AlgebraicK1.mk_stabilizeGL]

private def k1ProdInr (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.AlgebraicK1 R₂ →* TauCeti.AlgebraicK1 (R₁ × R₂) :=
  TauCeti.AlgebraicK1.lift
    (fun n ↦
      (TauCeti.AlgebraicK1.mk (R₁ × R₂) n).comp
        ((glProdMulEquiv R₁ R₂ n).symm.toMonoidHom.comp (MonoidHom.inr _ _)))
    fun m n h u₂ ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.inr_apply, MulEquiv.coe_toMonoidHom]
      rw [← map_one (stabilizeGL R₁ h), ← stabilizeGL_glProdMulEquiv_symm,
        TauCeti.AlgebraicK1.mk_stabilizeGL]

/-- Coordinate projections induce a canonical group isomorphism
`K₁(R₁ × R₂) ≃* K₁(R₁) × K₁(R₂)` whose underlying homomorphism is
`(TauCeti.AlgebraicK1.map fst).prod (TauCeti.AlgebraicK1.map snd)`. -/
def AlgebraicK1.prodEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    TauCeti.AlgebraicK1 (R₁ × R₂) ≃* TauCeti.AlgebraicK1 R₁ × TauCeti.AlgebraicK1 R₂ := by
  let fwd : TauCeti.AlgebraicK1 (R₁ × R₂) →*
      TauCeti.AlgebraicK1 R₁ × TauCeti.AlgebraicK1 R₂ :=
    (TauCeti.AlgebraicK1.map (RingHom.fst R₁ R₂)).prod
      (TauCeti.AlgebraicK1.map (RingHom.snd R₁ R₂))
  let inv : TauCeti.AlgebraicK1 R₁ × TauCeti.AlgebraicK1 R₂ →*
      TauCeti.AlgebraicK1 (R₁ × R₂) :=
    (k1ProdInl R₁ R₂).coprod (k1ProdInr R₁ R₂)
  refine MulEquiv.mk' (Equiv.mk fwd inv ?_ ?_) (map_mul fwd)
  · intro x
    have hcomp : inv.comp fwd = MonoidHom.id _ := by
      ext n u
      simp only [fwd, inv, MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.prod_apply,
        TauCeti.AlgebraicK1.map_mk, MonoidHom.coprod_apply, k1ProdInl, k1ProdInr,
        TauCeti.AlgebraicK1.lift_mk, MonoidHom.inl_apply, MonoidHom.inr_apply,
        MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      exact congrArg (TauCeti.AlgebraicK1.mk (R₁ × R₂) n)
        ((glProdMulEquiv R₁ R₂ n).symm_apply_apply u)
    exact DFunLike.congr_fun hcomp x
  · rintro ⟨x₁, x₂⟩
    obtain ⟨n₁, u₁, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x₁
    obtain ⟨n₂, u₂, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x₂
    obtain ⟨k, h₁, h₂⟩ := exists_ge_ge n₁ n₂
    rw [← TauCeti.AlgebraicK1.mk_stabilizeGL h₁ u₁, ← TauCeti.AlgebraicK1.mk_stabilizeGL h₂ u₂]
    simp only [fwd, inv, MonoidHom.coprod_apply, k1ProdInl, k1ProdInr,
      TauCeti.AlgebraicK1.lift_mk, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply,
      MulEquiv.coe_toMonoidHom, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, MonoidHom.prod_apply,
      TauCeti.AlgebraicK1.map_mk, mapMatrix_fst_glProdMulEquiv_symm,
      mapMatrix_snd_glProdMulEquiv_symm]

/-- `AlgebraicK1.prodEquiv` evaluates via
`(TauCeti.AlgebraicK1.map fst, TauCeti.AlgebraicK1.map snd)`. -/
@[simp]
theorem AlgebraicK1.prodEquiv_apply (R₁ R₂ : Type*) [Ring R₁] [Ring R₂]
    (x : TauCeti.AlgebraicK1 (R₁ × R₂)) :
    AlgebraicK1.prodEquiv R₁ R₂ x =
      (TauCeti.AlgebraicK1.map (RingHom.fst R₁ R₂) x,
        TauCeti.AlgebraicK1.map (RingHom.snd R₁ R₂) x) := by
  rfl

/-- The monoid homomorphism underlying `AlgebraicK1.prodEquiv` is the product of the two
coordinate maps. -/
theorem AlgebraicK1.toMonoidHom_prodEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    (AlgebraicK1.prodEquiv R₁ R₂).toMonoidHom =
      (TauCeti.AlgebraicK1.map (RingHom.fst R₁ R₂)).prod
        (TauCeti.AlgebraicK1.map (RingHom.snd R₁ R₂)) := by
  rfl

/-- Evaluating `(AlgebraicK1.prodEquiv R₁ R₂).symm` on common-size matrix classes. -/
@[simp]
theorem AlgebraicK1.prodEquiv_symm_mk (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] (n : ℕ)
    (u₁ : GL (Fin n) R₁) (u₂ : GL (Fin n) R₂) :
    (AlgebraicK1.prodEquiv R₁ R₂).symm
        (TauCeti.AlgebraicK1.mk R₁ n u₁, TauCeti.AlgebraicK1.mk R₂ n u₂) =
      TauCeti.AlgebraicK1.mk (R₁ × R₂) n ((glProdMulEquiv R₁ R₂ n).symm (u₁, u₂)) := by
  apply (AlgebraicK1.prodEquiv R₁ R₂).injective
  rw [MulEquiv.apply_symm_apply, AlgebraicK1.prodEquiv_apply, TauCeti.AlgebraicK1.map_mk,
    TauCeti.AlgebraicK1.map_mk, mapMatrix_fst_glProdMulEquiv_symm,
    mapMatrix_snd_glProdMulEquiv_symm]

/-! ### Matrix Morita invariance -/

private def unblockRingEquiv (m n : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R) ≃+* Matrix (Fin (n * m)) (Fin (n * m)) R :=
  (Matrix.compRingEquiv (Fin n) (Fin m) R).trans (Matrix.reindexRingEquiv R finProdFinEquiv)

/-- Viewing an `n × n` invertible matrix over `Mₘ(R)` as an `(n * m) × (n * m)` block matrix
over `R` along `finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)`. -/
def glMatrixEquiv (m n : ℕ) (R : Type*) [Ring R] :
    GL (Fin n) (Matrix (Fin m) (Fin m) R) ≃* GL (Fin (n * m)) R :=
  Units.mapEquiv (unblockRingEquiv m n R).toMulEquiv

/-- Unfolding formula for `glMatrixEquiv`. -/
theorem glMatrixEquiv_def (m n : ℕ) (R : Type*) [Ring R] :
    glMatrixEquiv m n R =
      Units.mapEquiv
        ((Matrix.compRingEquiv (Fin n) (Fin m) R).trans
          (Matrix.reindexRingEquiv R finProdFinEquiv)).toMulEquiv := by
  rfl

/-- Entrywise formula for `glMatrixEquiv m n R` along `finProdFinEquiv`. -/
@[simp]
theorem coe_glMatrixEquiv_apply (m n : ℕ) (R : Type*) [Ring R]
    (U : GL (Fin n) (Matrix (Fin m) (Fin m) R)) (p q : Fin (n * m)) :
    (glMatrixEquiv m n R U : Matrix (Fin (n * m)) (Fin (n * m)) R) p q =
      (U : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R))
        (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
        (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by
  rfl

/-- Block-entrywise formula for `(glMatrixEquiv m n R).symm` along `finProdFinEquiv`. -/
@[simp]
theorem coe_glMatrixEquiv_symm_apply (m n : ℕ) (R : Type*) [Ring R]
    (A : GL (Fin (n * m)) R) (i j : Fin n) (a b : Fin m) :
    ((glMatrixEquiv m n R).symm A : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R)) i j a b =
      (A : Matrix (Fin (n * m)) (Fin (n * m)) R)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by
  rfl

private lemma finProdFinEquiv_val_lt_mul {n m k : ℕ} (i : Fin n) (a : Fin m) :
    (finProdFinEquiv (i, a) : ℕ) < k * m ↔ (i : ℕ) < k := by
  have hval : (finProdFinEquiv (i, a) : ℕ) = (a : ℕ) + m * (i : ℕ) := rfl
  rw [hval]
  have _ : (a : ℕ) < m := a.isLt
  constructor
  · intro hlt
    by_contra hik
    have hki : k ≤ (i : ℕ) := Nat.le_of_not_lt hik
    have hle : k * m ≤ m * (i : ℕ) := by
      rw [Nat.mul_comm k m]
      exact Nat.mul_le_mul_left m hki
    omega
  · intro hik
    have hi1 : (i : ℕ) + 1 ≤ k := hik
    have hle : m * ((i : ℕ) + 1) ≤ k * m := by
      rw [Nat.mul_comm k m]
      exact Nat.mul_le_mul_left m hi1
    have hexp : m * ((i : ℕ) + 1) = m * (i : ℕ) + m := Nat.mul_succ m (i : ℕ)
    omega

/-- Block unblocking `glMatrixEquiv` commutes with stabilization: stabilizing `U` from `k` to `n`
over `Mₘ(R)` unblocks to stabilizing `glMatrixEquiv m k R U` from `k * m` to `n * m` over `R`. -/
theorem glMatrixEquiv_stabilizeGL {m k n : ℕ} {R : Type*} [Ring R] (h : k ≤ n)
    (U : GL (Fin k) (Matrix (Fin m) (Fin m) R)) :
    glMatrixEquiv m n R (stabilizeGL (Matrix (Fin m) (Fin m) R) h U) =
      stabilizeGL R (Nat.mul_le_mul_right m h) (glMatrixEquiv m k R U) := by
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [coe_glMatrixEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    coe_stabilizeGL_apply, coe_stabilizeGL_apply]
  have hi_iff : (finProdFinEquiv (i, a) : ℕ) < k * m ↔ (i : ℕ) < k :=
    finProdFinEquiv_val_lt_mul i a
  have hj_iff : (finProdFinEquiv (j, b) : ℕ) < k * m ↔ (j : ℕ) < k :=
    finProdFinEquiv_val_lt_mul j b
  by_cases hij : (i : ℕ) < k ∧ (j : ℕ) < k
  · have hpq : (finProdFinEquiv (i, a) : ℕ) < k * m ∧ (finProdFinEquiv (j, b) : ℕ) < k * m :=
      ⟨hi_iff.mpr hij.1, hj_iff.mpr hij.2⟩
    rw [dite_eq_left_of_eq_true (eq_true hij), dite_eq_left_of_eq_true (eq_true hpq),
      coe_glMatrixEquiv_apply]
    have hp_eq : (⟨(finProdFinEquiv (i, a) : ℕ), hpq.1⟩ : Fin (k * m)) =
        finProdFinEquiv (⟨i, hij.1⟩, a) := Fin.ext rfl
    have hq_eq : (⟨(finProdFinEquiv (j, b) : ℕ), hpq.2⟩ : Fin (k * m)) =
        finProdFinEquiv (⟨j, hij.2⟩, b) := Fin.ext rfl
    rw [hp_eq, hq_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · have hpq :
        ¬ ((finProdFinEquiv (i, a) : ℕ) < k * m ∧ (finProdFinEquiv (j, b) : ℕ) < k * m) :=
      fun h' ↦ hij ⟨hi_iff.mp h'.1, hj_iff.mp h'.2⟩
    rw [dite_eq_right_of_eq_false (eq_false hij), dite_eq_right_of_eq_false (eq_false hpq),
      Matrix.one_apply, Matrix.one_apply]
    by_cases hij_eq : i = j <;> by_cases hab_eq : a = b
    · subst hij_eq hab_eq
      simp
    · subst hij_eq
      have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (i, b) := by
        simpa [Prod.mk.injEq] using hab_eq
      simp [hab_eq, hne]
    · have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) := by
        intro heq
        exact hij_eq (congrArg Prod.fst (finProdFinEquiv.injective heq))
      simp [hij_eq, hne]
    · have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) := by
        intro heq
        exact hij_eq (congrArg Prod.fst (finProdFinEquiv.injective heq))
      simp [hij_eq, hne]

private def stableMatrixFwd (m : ℕ) (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup (Matrix (Fin m) (Fin m) R) →*
      TauCeti.StableGeneralLinearGroup R :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦
      (TauCeti.StableGeneralLinearGroup.of R (n * m)).comp (glMatrixEquiv m n R).toMonoidHom)
    fun k n h U ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, glMatrixEquiv_stabilizeGL,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

private def stableMatrixInv (m : ℕ) [NeZero m] (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup R →*
      TauCeti.StableGeneralLinearGroup (Matrix (Fin m) (Fin m) R) :=
  TauCeti.StableGeneralLinearGroup.lift
    (fun n ↦
      (TauCeti.StableGeneralLinearGroup.of (Matrix (Fin m) (Fin m) R) n).comp
        ((glMatrixEquiv m n R).symm.toMonoidHom.comp
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)))))
    fun k n h A ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hstab :
          stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) (stabilizeGL R h A) =
            stabilizeGL R (Nat.mul_le_mul_right m h)
              (stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A) := by
        rw [stabilizeGL_stabilizeGL, stabilizeGL_stabilizeGL]
      rw [hstab]
      set B := (glMatrixEquiv m k R).symm
        (stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A)
      have hB :
          stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A =
            glMatrixEquiv m k R B :=
        ((glMatrixEquiv m k R).apply_symm_apply _).symm
      rw [hB, ← glMatrixEquiv_stabilizeGL h, MulEquiv.symm_apply_apply,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]

private lemma stableMatrixFwd_of (m : ℕ) (R : Type*) [Ring R] (n : ℕ)
    (U : GL (Fin n) (Matrix (Fin m) (Fin m) R)) :
    stableMatrixFwd m R
        (TauCeti.StableGeneralLinearGroup.of (Matrix (Fin m) (Fin m) R) n U) =
      TauCeti.StableGeneralLinearGroup.of R (n * m) (glMatrixEquiv m n R U) :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

private lemma stableMatrixInv_of (m : ℕ) [NeZero m] (R : Type*) [Ring R] (n : ℕ)
    (A : GL (Fin n) R) :
    stableMatrixInv m R (TauCeti.StableGeneralLinearGroup.of R n A) =
      TauCeti.StableGeneralLinearGroup.of (Matrix (Fin m) (Fin m) R) n
        ((glMatrixEquiv m n R).symm
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) A)) :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

/-- **Matrix Morita invariance of `GL`**: for `m ≥ 1` (`[NeZero m]`), block unblocking induces a
canonical group isomorphism `GL(Mₘ(R)) ≃* GL(R)`. -/
def StableGeneralLinearGroup.matrixEquiv (m : ℕ) [NeZero m] (R : Type*) [Ring R] :
    TauCeti.StableGeneralLinearGroup (Matrix (Fin m) (Fin m) R) ≃*
      TauCeti.StableGeneralLinearGroup R := by
  refine MulEquiv.mk' (Equiv.mk (stableMatrixFwd m R) (stableMatrixInv m R) ?_ ?_)
    (map_mul (stableMatrixFwd m R))
  · intro x
    have hcomp : (stableMatrixInv m R).comp (stableMatrixFwd m R) = MonoidHom.id _ := by
      refine TauCeti.StableGeneralLinearGroup.hom_ext fun n ↦ MonoidHom.ext fun U ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
        stableMatrixFwd_of, stableMatrixInv_of]
      have hle :
          Nat.le_mul_of_pos_right (n * m) (Nat.pos_of_neZero m) =
            Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) :=
        Subsingleton.elim _ _
      rw [hle, ← glMatrixEquiv_stabilizeGL (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)),
        MulEquiv.symm_apply_apply, TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
    exact DFunLike.congr_fun hcomp x
  · intro y
    have hcomp : (stableMatrixFwd m R).comp (stableMatrixInv m R) = MonoidHom.id _ := by
      refine TauCeti.StableGeneralLinearGroup.hom_ext fun n ↦ MonoidHom.ext fun A ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
        stableMatrixInv_of, stableMatrixFwd_of, MulEquiv.apply_symm_apply,
        TauCeti.StableGeneralLinearGroup.of_stabilizeGL]
    exact DFunLike.congr_fun hcomp y

/-- `StableGeneralLinearGroup.matrixEquiv` unblocks a size-`n` matrix over `Mₘ(R)` to size `n *
m`. -/
@[simp]
theorem StableGeneralLinearGroup.matrixEquiv_of (m : ℕ) [NeZero m] (R : Type*) [Ring R] (n : ℕ)
    (U : GL (Fin n) (Matrix (Fin m) (Fin m) R)) :
    StableGeneralLinearGroup.matrixEquiv m R
        (TauCeti.StableGeneralLinearGroup.of (Matrix (Fin m) (Fin m) R) n U) =
      TauCeti.StableGeneralLinearGroup.of R (n * m) (glMatrixEquiv m n R U) :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

/-- Inverse of `StableGeneralLinearGroup.matrixEquiv` on a size-`n` matrix over `R`. -/
@[simp]
theorem StableGeneralLinearGroup.matrixEquiv_symm_of (m : ℕ) [NeZero m] (R : Type*) [Ring R]
    (n : ℕ) (A : GL (Fin n) R) :
    (StableGeneralLinearGroup.matrixEquiv m R).symm
        (TauCeti.StableGeneralLinearGroup.of R n A) =
      TauCeti.StableGeneralLinearGroup.of (Matrix (Fin m) (Fin m) R) n
        ((glMatrixEquiv m n R).symm
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) A)) :=
  TauCeti.StableGeneralLinearGroup.lift_of ..

private def k1MatrixFwd (m : ℕ) (R : Type*) [Ring R] :
    TauCeti.AlgebraicK1 (Matrix (Fin m) (Fin m) R) →* TauCeti.AlgebraicK1 R :=
  TauCeti.AlgebraicK1.lift
    (fun n ↦ (TauCeti.AlgebraicK1.mk R (n * m)).comp (glMatrixEquiv m n R).toMonoidHom)
    fun k n h U ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, glMatrixEquiv_stabilizeGL,
        TauCeti.AlgebraicK1.mk_stabilizeGL]

private def k1MatrixInv (m : ℕ) [NeZero m] (R : Type*) [Ring R] :
    TauCeti.AlgebraicK1 R →* TauCeti.AlgebraicK1 (Matrix (Fin m) (Fin m) R) :=
  TauCeti.AlgebraicK1.lift
    (fun n ↦
      (TauCeti.AlgebraicK1.mk (Matrix (Fin m) (Fin m) R) n).comp
        ((glMatrixEquiv m n R).symm.toMonoidHom.comp
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)))))
    fun k n h A ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have hstab :
          stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) (stabilizeGL R h A) =
            stabilizeGL R (Nat.mul_le_mul_right m h)
              (stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A) := by
        rw [stabilizeGL_stabilizeGL, stabilizeGL_stabilizeGL]
      rw [hstab]
      set B := (glMatrixEquiv m k R).symm
        (stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A)
      have hB :
          stabilizeGL R (Nat.le_mul_of_pos_right k (Nat.pos_of_neZero m)) A =
            glMatrixEquiv m k R B :=
        ((glMatrixEquiv m k R).apply_symm_apply _).symm
      rw [hB, ← glMatrixEquiv_stabilizeGL h, MulEquiv.symm_apply_apply,
        TauCeti.AlgebraicK1.mk_stabilizeGL]

private lemma k1MatrixFwd_mk (m : ℕ) (R : Type*) [Ring R] (n : ℕ)
    (U : GL (Fin n) (Matrix (Fin m) (Fin m) R)) :
    k1MatrixFwd m R (TauCeti.AlgebraicK1.mk (Matrix (Fin m) (Fin m) R) n U) =
      TauCeti.AlgebraicK1.mk R (n * m) (glMatrixEquiv m n R U) :=
  TauCeti.AlgebraicK1.lift_mk ..

private lemma k1MatrixInv_mk (m : ℕ) [NeZero m] (R : Type*) [Ring R] (n : ℕ)
    (A : GL (Fin n) R) :
    k1MatrixInv m R (TauCeti.AlgebraicK1.mk R n A) =
      TauCeti.AlgebraicK1.mk (Matrix (Fin m) (Fin m) R) n
        ((glMatrixEquiv m n R).symm
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) A)) :=
  TauCeti.AlgebraicK1.lift_mk ..

/-- **Matrix Morita invariance of `K₁`**: for `m ≥ 1` (`[NeZero m]`), block unblocking induces a
canonical group isomorphism `K₁(Mₘ(R)) ≃* K₁(R)`. -/
def AlgebraicK1.matrixEquiv (m : ℕ) [NeZero m] (R : Type*) [Ring R] :
    TauCeti.AlgebraicK1 (Matrix (Fin m) (Fin m) R) ≃* TauCeti.AlgebraicK1 R := by
  refine MulEquiv.mk' (Equiv.mk (k1MatrixFwd m R) (k1MatrixInv m R) ?_ ?_)
    (map_mul (k1MatrixFwd m R))
  · intro x
    have hcomp : (k1MatrixInv m R).comp (k1MatrixFwd m R) = MonoidHom.id _ := by
      refine TauCeti.AlgebraicK1.hom_ext fun n ↦ MonoidHom.ext fun U ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
        k1MatrixFwd_mk, k1MatrixInv_mk]
      have hle :
          Nat.le_mul_of_pos_right (n * m) (Nat.pos_of_neZero m) =
            Nat.mul_le_mul_right m (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) :=
        Subsingleton.elim _ _
      rw [hle, ← glMatrixEquiv_stabilizeGL (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)),
        MulEquiv.symm_apply_apply, TauCeti.AlgebraicK1.mk_stabilizeGL]
    exact DFunLike.congr_fun hcomp x
  · intro y
    have hcomp : (k1MatrixFwd m R).comp (k1MatrixInv m R) = MonoidHom.id _ := by
      refine TauCeti.AlgebraicK1.hom_ext fun n ↦ MonoidHom.ext fun A ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.id_apply,
        k1MatrixInv_mk, k1MatrixFwd_mk, MulEquiv.apply_symm_apply,
        TauCeti.AlgebraicK1.mk_stabilizeGL]
    exact DFunLike.congr_fun hcomp y

/-- `AlgebraicK1.matrixEquiv` unblocks the class of a size-`n` matrix over `Mₘ(R)` to size `n *
m`. -/
@[simp]
theorem AlgebraicK1.matrixEquiv_mk (m : ℕ) [NeZero m] (R : Type*) [Ring R] (n : ℕ)
    (U : GL (Fin n) (Matrix (Fin m) (Fin m) R)) :
    AlgebraicK1.matrixEquiv m R (TauCeti.AlgebraicK1.mk (Matrix (Fin m) (Fin m) R) n U) =
      TauCeti.AlgebraicK1.mk R (n * m) (glMatrixEquiv m n R U) :=
  TauCeti.AlgebraicK1.lift_mk ..

/-- Inverse of `AlgebraicK1.matrixEquiv` on the class of a size-`n` matrix over `R`. -/
@[simp]
theorem AlgebraicK1.matrixEquiv_symm_mk (m : ℕ) [NeZero m] (R : Type*) [Ring R] (n : ℕ)
    (A : GL (Fin n) R) :
    (AlgebraicK1.matrixEquiv m R).symm (TauCeti.AlgebraicK1.mk R n A) =
      TauCeti.AlgebraicK1.mk (Matrix (Fin m) (Fin m) R) n
        ((glMatrixEquiv m n R).symm
          (stabilizeGL R (Nat.le_mul_of_pos_right n (Nat.pos_of_neZero m)) A)) :=
  TauCeti.AlgebraicK1.lift_mk ..

end ProductAndMorita

end PaperLib.Algebra.KTheory

end
