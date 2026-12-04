module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisJanuszkiewicz
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.Coxeter.Geometric.Sign

/-!
# Faithful Integral Reflection Representation, `ℤ`-Linearity, and Residual Finiteness

For any simple graph `Ω : SimpleGraph U`, this file constructs the symmetric `ℤ`-bilinear form
`Ω.integralGeometricForm` on `U →₀ ℤ` and the integral reflection representation
`Ω.integralReflectionHom : Ω.RightAngledCoxeterGroup →* LinearMap.GeneralLinearGroup ℤ (U →₀ ℤ)`.
Intertwining along scalar extension `ℤ → ℝ` with Tits' faithful geometric representation
`CoxeterSystem.geometricRepresentation_injective` proves `Ω.integralReflectionHom_injective` for
arbitrary (possibly infinite) simple graphs.

For finite simple graphs, combining this with the Davis--Januszkiewicz embedding yields faithful
integral matrix embeddings `racgMatrixHom : W(Γ) →* GL_V(ℤ)` and
`raagMatrixHom : A(Γ) →* GL_{V ⊕ V}(ℤ)`, together with `Group.ResiduallyFinite` instances for both
finite-rank Right-Angled Coxeter Groups and finite-rank Right-Angled Artin Groups, plus concrete
nontriviality witnesses on `SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.integralGeometricForm`, `SimpleGraph.integralReflectionEnd`,
  `SimpleGraph.integralReflection`, `SimpleGraph.integralReflectionHom`,
  `SimpleGraph.integralReflectionHom_injective`: faithful integral reflection representation
  `W(Ω) ↪ GL(ℤ^{(U)})`.
* `SimpleGraph.racgMatrixHom`, `SimpleGraph.racgMatrixHom_injective`,
  `SimpleGraph.raagMatrixHom`, `SimpleGraph.raagMatrixHom_injective`: faithful `GL_n(ℤ)`
  embeddings of finite-rank Right-Angled Coxeter and Artin Groups.
* `SimpleGraph.instResiduallyFiniteRightAngledCoxeterGroup`,
  `SimpleGraph.instResiduallyFiniteRightAngledArtinGroup`: residual finiteness of finite-rank
  Right-Angled Coxeter and Artin Groups.
* `SimpleGraph.exists_comm_nontrivial_raag_fin_two`,
  `SimpleGraph.not_commute_raagGen_bot_fin_two`,
  `SimpleGraph.orderOf_racgSimple_mul_bot_and_top_fin_two`: concrete nontriviality and non-vacuity
  witnesses on `SimpleGraph (Fin 2)`.
-/

public section

noncomputable section

open TauCeti

namespace SimpleGraph

/-! ### Faithful integral reflection representation, `ℤ`-linearity, and residual finiteness -/

section Linearity

section ArbitraryGraph

variable {U : Type*} (Ω : SimpleGraph U)

/-- The symmetric `ℤ`-bilinear form `B` on `U →₀ ℤ` associated to `Ω : SimpleGraph U`, taking
values `1` on `(b_u, b_u)`, `0` on `(b_u, b_v)` when `Ω.Adj u v`, and `-1` when `u ≠ v` and
`¬ Ω.Adj u v`. -/
def integralGeometricForm : LinearMap.BilinForm ℤ (U →₀ ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ fun u ↦
    Finsupp.linearCombination ℤ fun v ↦
      if u = v then (1 : ℤ) else if Ω.Adj u v then 0 else -1

/-- Definitional formula for `Ω.integralGeometricForm`. -/
theorem integralGeometricForm_def :
    Ω.integralGeometricForm =
      by classical exact Finsupp.linearCombination ℤ fun u ↦
        Finsupp.linearCombination ℤ fun v ↦
          if u = v then (1 : ℤ) else if Ω.Adj u v then 0 else -1 := by
  classical
  rfl

/-- Evaluation of `Ω.integralGeometricForm` on two scaled standard basis vectors. -/
theorem integralGeometricForm_single_single (u v : U) (a b : ℤ) :
    Ω.integralGeometricForm (Finsupp.single u a) (Finsupp.single v b) =
      a * b * (by classical exact if u = v then 1 else if Ω.Adj u v then 0 else -1) := by
  classical
  simp only [integralGeometricForm, Finsupp.linearCombination_single, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- On identical standard basis vectors, `Ω.integralGeometricForm` evaluates to `1`. -/
@[simp, grind =]
theorem integralGeometricForm_single_self (u : U) :
    Ω.integralGeometricForm (Finsupp.single u 1) (Finsupp.single u 1) = 1 := by
  rw [integralGeometricForm_single_single]
  simp

/-- On standard basis vectors of adjacent vertices, `Ω.integralGeometricForm` evaluates to `0`. -/
@[simp, grind =]
theorem integralGeometricForm_single_of_adj {u v : U} (h : Ω.Adj u v) :
    Ω.integralGeometricForm (Finsupp.single u 1) (Finsupp.single v 1) = 0 := by
  classical
  rw [integralGeometricForm_single_single]
  simp [h.ne, h]

/-- On standard basis vectors of distinct nonadjacent vertices, `Ω.integralGeometricForm` evaluates
to `-1`. -/
@[simp, grind =]
theorem integralGeometricForm_single_of_not_adj {u v : U} (huv : u ≠ v) (h : ¬ Ω.Adj u v) :
    Ω.integralGeometricForm (Finsupp.single u 1) (Finsupp.single v 1) = -1 := by
  classical
  rw [integralGeometricForm_single_single]
  simp [huv, h]

/-- Symmetry of the integral geometric bilinear form `Ω.integralGeometricForm`. -/
theorem integralGeometricForm_comm (x y : U →₀ ℤ) :
    Ω.integralGeometricForm x y = Ω.integralGeometricForm y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, LinearMap.add_apply] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
    | single v b =>
      classical
      rw [integralGeometricForm_single_single, integralGeometricForm_single_single]
      by_cases huv : u = v
      · subst v; simp [mul_comm]
      · by_cases h : Ω.Adj u v
        · simp [huv, Ne.symm huv, h, h.symm]
        · have hvu : ¬ Ω.Adj v u := fun h' ↦ h h'.symm
          simp [huv, Ne.symm huv, h, hvu, mul_comm]

/-- The `ℤ`-linear reflection `z ↦ z - 2 B(b_u, z) b_u` on `U →₀ ℤ` associated to `u : U`. -/
def integralReflectionEnd (u : U) : Module.End ℤ (U →₀ ℤ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℤ (U →₀ ℤ) (Finsupp.single u 1)).comp
      ((2 : ℤ) • Ω.integralGeometricForm (Finsupp.single u 1))

/-- Definitional formula for `Ω.integralReflectionEnd u`. -/
theorem integralReflectionEnd_def (u : U) :
    Ω.integralReflectionEnd u =
      LinearMap.id -
        (LinearMap.toSpanSingleton ℤ (U →₀ ℤ) (Finsupp.single u 1)).comp
          ((2 : ℤ) • Ω.integralGeometricForm (Finsupp.single u 1)) := by
  rfl

/-- Application formula `z - (2 * B(b_u, z)) • b_u` for `Ω.integralReflectionEnd u`. -/
@[simp, grind =]
theorem integralReflectionEnd_apply (u : U) (z : U →₀ ℤ) :
    Ω.integralReflectionEnd u z =
      z - (2 * Ω.integralGeometricForm (Finsupp.single u 1) z) • Finsupp.single u (1 : ℤ) := by
  simp [integralReflectionEnd]

/-- Each integral reflection endomorphism `Ω.integralReflectionEnd u` is an involution. -/
@[simp, grind =]
theorem integralReflectionEnd_mul_self (u : U) :
    Ω.integralReflectionEnd u * Ω.integralReflectionEnd u = 1 := by
  refine LinearMap.ext fun z ↦ ?_
  simp only [mul_apply_eq_comp, one_apply_eq_self, integralReflectionEnd_apply,
    map_sub, map_zsmul, integralGeometricForm_single_self]
  module

/-- The invertible `ℤ`-linear reflection `σ_u ∈ GL(ℤ^{(U)})` associated to vertex `u : U`. -/
def integralReflection (u : U) : LinearMap.GeneralLinearGroup ℤ (U →₀ ℤ) :=
  ⟨Ω.integralReflectionEnd u, Ω.integralReflectionEnd u,
    Ω.integralReflectionEnd_mul_self u, Ω.integralReflectionEnd_mul_self u⟩

/-- Pointwise action of `Ω.integralReflection u` agrees with `Ω.integralReflectionEnd u`. -/
theorem integralReflection_def (u : U) (z : U →₀ ℤ) :
    (Ω.integralReflection u : Module.End ℤ (U →₀ ℤ)) z = Ω.integralReflectionEnd u z := by
  rfl

/-- Underlying linear endomorphism of `Ω.integralReflection u`. -/
@[simp, grind =]
theorem coe_integralReflection (u : U) :
    (Ω.integralReflection u : Module.End ℤ (U →₀ ℤ)) = Ω.integralReflectionEnd u := by
  rfl

/-- Each invertible integral reflection `Ω.integralReflection u` is an involution. -/
@[simp, grind =]
theorem integralReflection_mul_self (u : U) :
    Ω.integralReflection u * Ω.integralReflection u = 1 :=
  Units.ext (Ω.integralReflectionEnd_mul_self u)

/-- Adjacent vertices in `Ω` give commuting integral reflections in `GL(ℤ^{(U)})`. -/
theorem commute_integralReflection_of_adj {u v : U} (h : Ω.Adj u v) :
    Commute (Ω.integralReflection u) (Ω.integralReflection v) := by
  rw [commute_iff_eq]
  apply Units.ext
  refine LinearMap.ext fun z ↦ ?_
  simp only [Units.val_mul, coe_integralReflection, mul_apply_eq_comp,
    integralReflectionEnd_apply, map_sub, map_zsmul,
    Ω.integralGeometricForm_single_of_adj h, Ω.integralGeometricForm_single_of_adj h.symm]
  module

/-- **Integral Reflection Representation**: the homomorphism `W(Ω) →* GL(ℤ^{(U)})` sending each
simple reflection `u` to `z ↦ z - 2 B(b_u, z) b_u`. -/
def integralReflectionHom :
    Ω.RightAngledCoxeterGroup →* LinearMap.GeneralLinearGroup ℤ (U →₀ ℤ) :=
  Ω.racgLift Ω.integralReflection Ω.integralReflection_mul_self
    fun h ↦ Ω.commute_integralReflection_of_adj h

/-- Definitional equation for `Ω.integralReflectionHom`. -/
theorem integralReflectionHom_def :
    Ω.integralReflectionHom =
      Ω.racgLift Ω.integralReflection Ω.integralReflection_mul_self
        (fun h ↦ Ω.commute_integralReflection_of_adj h) := by
  rfl

/-- `Ω.integralReflectionHom` sends each simple reflection `Ω.racgSimple u` to
`Ω.integralReflection u`. -/
@[simp, grind =]
theorem integralReflectionHom_racgSimple (u : U) :
    Ω.integralReflectionHom (Ω.racgSimple u) = Ω.integralReflection u :=
  Ω.racgLift_racgSimple _ _ _ u

private def scalarExtR : (U →₀ ℤ) →ₗ[ℤ] (U →₀ ℝ) :=
  Finsupp.mapRange.linearMap (Int.castAddHom ℝ).toIntLinearMap

private lemma scalarExtR_single (u : U) (a : ℤ) :
    scalarExtR (Finsupp.single u a) = Finsupp.single u (a : ℝ) := by
  simp [scalarExtR]

private lemma geometricForm_scalarExtR (x y : U →₀ ℤ) :
    Ω.rightAngledCoxeterMatrix.geometricForm (scalarExtR x) (scalarExtR y) =
      (Ω.integralGeometricForm x y : ℝ) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Int.cast_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]
    | single v b =>
      classical
      rw [scalarExtR_single, scalarExtR_single, CoxeterMatrix.geometricForm_single_single,
        integralGeometricForm_single_single]
      by_cases huv : u = v
      · subst v; simp
      · by_cases hadj : Ω.Adj u v <;> simp [huv, hadj]

private lemma scalarExtR_integralReflectionEnd (u : U) (z : U →₀ ℤ) :
    scalarExtR (Ω.integralReflectionEnd u z) =
      Ω.rightAngledCoxeterMatrix.geometricReflection u (scalarExtR z) := by
  rw [integralReflectionEnd_apply, map_sub, map_zsmul,
    CoxeterMatrix.geometricReflection_apply, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rw [← geometricForm_scalarExtR, scalarExtR_single]
  simp

private lemma scalarExtR_integralReflectionHom (w : Ω.RightAngledCoxeterGroup) (z : U →₀ ℤ) :
    scalarExtR ((Ω.integralReflectionHom w : Module.End ℤ (U →₀ ℤ)) z) =
      Ω.rightAngledCoxeterSystem.geometricRepresentation w (scalarExtR z) := by
  induction w using Ω.rightAngledCoxeterSystem.simple_induction generalizing z with
  | simple u =>
    rw [← Ω.racgSimple_def, Ω.integralReflectionHom_racgSimple, Ω.coe_integralReflection,
      Ω.racgSimple_def, Ω.rightAngledCoxeterSystem.geometricRepresentation_simple]
    exact Ω.scalarExtR_integralReflectionEnd u z
  | one => simp
  | mul w₁ w₂ hw₁ hw₂ =>
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp]
    rw [hw₁, hw₂]

/-- **Faithfulness of the Integral Reflection Representation**: for any (possibly infinite) simple
graph `Ω`, the integral reflection homomorphism `W(Ω) →* GL(ℤ^{(U)})` is injective. -/
theorem integralReflectionHom_injective : Function.Injective Ω.integralReflectionHom := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  apply Ω.rightAngledCoxeterSystem.geometricRepresentation_injective
  rw [map_one]
  refine Finsupp.basisSingleOne.ext fun u ↦ ?_
  have hz := Ω.scalarExtR_integralReflectionHom w (Finsupp.single u 1)
  rw [hw] at hz
  simpa [scalarExtR_single, Finsupp.coe_basisSingleOne] using hz.symm

end ArbitraryGraph

/-! ### Matrix `ℤ`-linearity and residual finiteness for finite simple graphs -/

section FiniteGraph

private lemma residuallyFinite_gl_int (N : Type*) [DecidableEq N] [Fintype N] :
    Group.ResiduallyFinite (Matrix.GeneralLinearGroup N ℤ) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  have hmat : (g : Matrix N N ℤ) ≠ 1 := fun h ↦ hg (Units.ext h)
  obtain ⟨i, j, hij⟩ : ∃ i j : N, (g : Matrix N N ℤ) i j ≠ (1 : Matrix N N ℤ) i j := by
    by_contra! hall
    exact hmat (Matrix.ext hall)
  set d : ℤ := (g : Matrix N N ℤ) i j - (1 : Matrix N N ℤ) i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hij
  let m : ℕ := d.natAbs + 2
  have : NeZero m := ⟨by omega⟩
  refine ⟨Matrix.GeneralLinearGroup N (ZMod m), inferInstance, inferInstance,
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)), ?_⟩
  intro hmap
  have hcell : (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m)) g) i j =
      (1 : Matrix.GeneralLinearGroup N (ZMod m)) i j := by rw [hmap]
  simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one,
    Int.coe_castRingHom] at hcell
  have hcast : ((d : ZMod m)) = 0 := by
    simp only [d, Int.cast_sub, sub_eq_zero]
    rw [hcell]
    by_cases hdiag : i = j <;> simp [Matrix.one_apply, hdiag]
  have hdvd : (m : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hcast
  have hle : m ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natCast_dvd.mp hdvd)
  omega

private lemma residuallyFinite_of_injective_hom {G H : Type*} [Group G] [Group H]
    [Group.ResiduallyFinite H] (f : G →* H) (hf : Function.Injective f) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro g hg
  exact hf (by
    rw [map_one]
    exact Group.eq_one_of_forall_finiteIndexNormalSubgroup (f g) fun K ↦ hg (K.comap f))

private def finsuppGLEquivMatrixGL (N : Type*) [Fintype N] [DecidableEq N] :
    LinearMap.GeneralLinearGroup ℤ (N →₀ ℤ) ≃* Matrix.GeneralLinearGroup N ℤ :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv
      (Finsupp.linearEquivFunOnFinite ℤ ℤ N)).trans
    Matrix.GeneralLinearGroup.toLin.symm

/-- Faithful integral matrix representation `W(Γ) →* GL_V(ℤ)` of the Right-Angled Coxeter Group of
a finite simple graph `Γ`. -/
def racgMatrixHom {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Γ.RightAngledCoxeterGroup →* Matrix.GeneralLinearGroup V ℤ :=
  (finsuppGLEquivMatrixGL V).toMonoidHom.comp Γ.integralReflectionHom

/-- Definitional factorization of `Γ.racgMatrixHom`. -/
theorem racgMatrixHom_def {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Γ.racgMatrixHom =
      (LinearMap.GeneralLinearGroup.congrLinearEquiv
          (Finsupp.linearEquivFunOnFinite ℤ ℤ V) |>.trans
        Matrix.GeneralLinearGroup.toLin.symm).toMonoidHom.comp Γ.integralReflectionHom := by
  rfl

/-- For every finite simple graph `Γ`, `Γ.racgMatrixHom : W(Γ) →* GL_V(ℤ)` is injective. -/
theorem racgMatrixHom_injective {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Function.Injective Γ.racgMatrixHom :=
  (finsuppGLEquivMatrixGL V).injective.comp Γ.integralReflectionHom_injective

/-- Faithful integral matrix representation `A(Γ) →* GL_{V ⊕ V}(ℤ)` of the Right-Angled Artin Group
of a finite simple graph `Γ`, obtained by composing the Davis--Januszkiewicz embedding into
`W(Ω_Γ)` with the integral reflection representation of `W(Ω_Γ)`. -/
def raagMatrixHom {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Γ.RightAngledArtinGroup →* Matrix.GeneralLinearGroup (V ⊕ V) ℤ :=
  Γ.davisJanuszkiewiczGraph.racgMatrixHom.comp Γ.davisJanuszkiewiczHom

/-- Definitional factorization of `Γ.raagMatrixHom`. -/
theorem raagMatrixHom_def {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Γ.raagMatrixHom = Γ.davisJanuszkiewiczGraph.racgMatrixHom.comp Γ.davisJanuszkiewiczHom := by
  rfl

/-- For every finite simple graph `Γ`, `Γ.raagMatrixHom : A(Γ) →* GL_{V ⊕ V}(ℤ)` is injective
(hence `A(Γ)` embeds faithfully into `GL_{2|V|}(ℤ)`). -/
theorem raagMatrixHom_injective {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) :
    Function.Injective Γ.raagMatrixHom :=
  Γ.davisJanuszkiewiczGraph.racgMatrixHom_injective.comp Γ.davisJanuszkiewiczHom_injective

/-- Every Right-Angled Coxeter Group on a finite vertex set is residually finite. -/
instance instResiduallyFiniteRightAngledCoxeterGroup {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.ResiduallyFinite Γ.RightAngledCoxeterGroup := by
  classical
  cases nonempty_fintype V
  have := residuallyFinite_gl_int V
  exact residuallyFinite_of_injective_hom Γ.racgMatrixHom Γ.racgMatrixHom_injective

/-- Every Right-Angled Artin Group on a finite vertex set is residually finite. -/
instance instResiduallyFiniteRightAngledArtinGroup {V : Type*} [Finite V] (Γ : SimpleGraph V) :
    Group.ResiduallyFinite Γ.RightAngledArtinGroup := by
  classical
  cases nonempty_fintype V
  have := residuallyFinite_gl_int (V ⊕ V)
  exact residuallyFinite_of_injective_hom Γ.raagMatrixHom Γ.raagMatrixHom_injective

end FiniteGraph

end Linearity

/-! ### Nontriviality and non-vacuity witnesses on `SimpleGraph (Fin 2)` -/

section Witnesses

/-- On the complete graph `⊤ : SimpleGraph (Fin 2)`, the Right-Angled Artin Group is commutative
(`A(K_2) ≅ ℤ²`) and nontrivial. -/
theorem exists_comm_nontrivial_raag_fin_two :
    ∃ g : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup, g ≠ 1 ∧
      ∀ a b : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup, Commute a b := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)).raagGen 0,
    by rw [raagGen_def]; exact ArtinGroup.gen_ne_one _ 0, fun a b ↦ ?_⟩
  exact completeRightAngledArtinEquiv.injective (by rw [map_mul, map_mul, mul_comm])

/-- On the edgeless graph `⊥ : SimpleGraph (Fin 2)`, the standard generators `0` and `1` of the
Right-Angled Artin Group `A(⊥) ≅ F_2` do not commute. -/
theorem not_commute_raagGen_bot_fin_two :
    ¬ Commute ((⊥ : SimpleGraph (Fin 2)).raagGen 0) ((⊥ : SimpleGraph (Fin 2)).raagGen 1) := by
  intro hcomm
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let φ := (⊥ : SimpleGraph (Fin 2)).raagLift ![σ₀, σ₁] (fun h ↦ False.elim h)
  have hφ := hcomm.map φ
  rw [commute_iff_eq, raagLift_raagGen, raagLift_raagGen] at hφ
  have h0 := Equiv.Perm.ext_iff.mp hφ 0
  have h0' : (σ₀ * σ₁) 0 ≠ (σ₁ * σ₀) 0 := by decide
  exact h0' h0

/-- On `⊥ : SimpleGraph (Fin 2)`, the product of the two distinct simple reflections in `W(⊥)` has
infinite order (`orderOf = 0`), whereas on `⊤ : SimpleGraph (Fin 2)` it has order `2`. -/
theorem orderOf_racgSimple_mul_bot_and_top_fin_two :
    orderOf (((⊥ : SimpleGraph (Fin 2)).racgSimple 0) * ((⊥ : SimpleGraph (Fin 2)).racgSimple 1)) =
      0 ∧
    orderOf (((⊤ : SimpleGraph (Fin 2)).racgSimple 0) * ((⊤ : SimpleGraph (Fin 2)).racgSimple 1)) =
      2 := by
  constructor
  · rw [racgSimple_def, racgSimple_def, CoxeterSystem.orderOf_simple_mul_simple]
    exact rightAngledCoxeterMatrix_apply_of_not_adj ⊥ (by decide) (by simp)
  · rw [racgSimple_def, racgSimple_def, CoxeterSystem.orderOf_simple_mul_simple]
    exact rightAngledCoxeterMatrix_apply_of_adj ⊤ (by decide)

end Witnesses

end SimpleGraph

end
