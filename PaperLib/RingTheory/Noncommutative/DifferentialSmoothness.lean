module

public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import PaperLib.RingTheory.Noncommutative.IntegrableCalculus
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.FiniteType

/-!
# Dual-Form Projectivity and Differential Smoothness

Building on `PaperLib.RingTheory.Noncommutative.IntegrableCalculus` and
`PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov`, this module formalizes Brzeziński–Sitarz's
projectivity and integrability criteria from dual-form decompositions (Lemmas 2.6 and 2.7), and
differential smoothness via Gelfand–Kirillov dimension (`IsDifferentiallySmooth`).

## Main declarations

- `DifferentialCalculus.RightDegreePiece`, `DifferentialCalculus.LeftDegreePiece`,
  `DifferentialCalculus.projective_of_dualFormPair`,
  `DifferentialCalculus.finite_of_dualFormPair`,
  `DifferentialCalculus.projective_left_of_dualFormPair`,
  `DifferentialCalculus.finite_left_of_dualFormPair`,
  `DifferentialCalculus.integrable_of_dualFormPairs`.
- `DifferentialCalculus.IsDifferentiallySmooth`,
  `DifferentialCalculus.isDifferentiallySmooth_of_calculus`.
-/

public section

namespace DifferentialCalculus

universe u v w

/-! ### Dual-form projectivity and integrability criterion -/

section DualForms

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {Ω : Type w} [Ring Ω] [Algebra k Ω]

/-- Degree-`m` forms `𝒜 m` viewed as an own-type right `A`-module (`Module Aᵐᵒᵖ`). -/
@[ext]
structure RightDegreePiece {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (_hc : IsDifferentialCalculus ι 𝒜 d) (m : ℕ) where
  /-- Underlying element of `Ω`. -/
  val : Ω
  /-- Proof that `val` lies in degree `m`. -/
  mem : val ∈ 𝒜 m

/-- Degree-`m` forms `𝒜 m` viewed as an own-type left `A`-module (`Module A`). -/
@[ext]
structure LeftDegreePiece {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (_hc : IsDifferentialCalculus ι 𝒜 d) (m : ℕ) where
  /-- Underlying element of `Ω`. -/
  val : Ω
  /-- Proof that `val` lies in degree `m`. -/
  mem : val ∈ 𝒜 m

section PieceInstances

variable {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
  {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d} {m : ℕ}

/-- Additive commutative group instance on `RightDegreePiece hc m`. -/
instance RightDegreePiece.instAddCommGroup : AddCommGroup (RightDegreePiece hc m) where
  add x y := ⟨x.1 + y.1, (𝒜 m).add_mem x.2 y.2⟩
  add_assoc _ _ _ := RightDegreePiece.ext (add_assoc _ _ _)
  zero := ⟨0, (𝒜 m).zero_mem⟩
  zero_add _ := RightDegreePiece.ext (zero_add _)
  add_zero _ := RightDegreePiece.ext (add_zero _)
  nsmul n x := ⟨n • x.1, (𝒜 m).nsmul_mem x.2 n⟩
  nsmul_zero _ := RightDegreePiece.ext (zero_nsmul _)
  nsmul_succ _ _ := RightDegreePiece.ext (succ_nsmul _ _)
  neg x := ⟨-x.1, (𝒜 m).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (𝒜 m).sub_mem x.2 y.2⟩
  zsmul z x := ⟨z • x.1, by
    rw [← Int.cast_smul_eq_zsmul k z x.1]; exact (𝒜 m).smul_mem (z : k) x.2⟩
  zsmul_zero' _ := RightDegreePiece.ext (zero_zsmul _)
  zsmul_succ' n x := RightDegreePiece.ext (by
    change ((n.succ : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := RightDegreePiece.ext (by
    change (Int.negSucc n) • x.1 = -(((n + 1 : ℕ) : ℤ) • x.1)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := RightDegreePiece.ext (neg_add_cancel _)
  add_comm _ _ := RightDegreePiece.ext (add_comm _ _)
  sub_eq_add_neg _ _ := RightDegreePiece.ext (sub_eq_add_neg _ _)

/-- Right `A`-module (`Module Aᵐᵒᵖ`) instance on `RightDegreePiece hc m`. -/
instance RightDegreePiece.instModuleOp : Module Aᵐᵒᵖ (RightDegreePiece hc m) where
  smul a x := ⟨x.1 * ι a.unop, by
    simpa only [add_zero] using SetLike.mul_mem_graded x.2 (ι_mem_degZero hc a.unop)⟩
  one_smul x := RightDegreePiece.ext (by change x.1 * ι 1 = x.1; simp)
  mul_smul a b x := RightDegreePiece.ext (by
    change x.1 * ι (b.unop * a.unop) = (x.1 * ι b.unop) * ι a.unop
    simp [mul_assoc])
  smul_zero a := RightDegreePiece.ext (by change (0 : Ω) * ι a.unop = 0; simp)
  smul_add a x y := RightDegreePiece.ext (by
    change (x.1 + y.1) * ι a.unop = x.1 * ι a.unop + y.1 * ι a.unop
    simp [add_mul])
  add_smul a b x := RightDegreePiece.ext (by
    change x.1 * ι (a.unop + b.unop) = x.1 * ι a.unop + x.1 * ι b.unop
    simp [mul_add])
  zero_smul x := RightDegreePiece.ext (by change x.1 * ι 0 = 0; simp)

/-- Additive commutative group instance on `LeftDegreePiece hc m`. -/
instance LeftDegreePiece.instAddCommGroup : AddCommGroup (LeftDegreePiece hc m) where
  add x y := ⟨x.1 + y.1, (𝒜 m).add_mem x.2 y.2⟩
  add_assoc _ _ _ := LeftDegreePiece.ext (add_assoc _ _ _)
  zero := ⟨0, (𝒜 m).zero_mem⟩
  zero_add _ := LeftDegreePiece.ext (zero_add _)
  add_zero _ := LeftDegreePiece.ext (add_zero _)
  nsmul n x := ⟨n • x.1, (𝒜 m).nsmul_mem x.2 n⟩
  nsmul_zero _ := LeftDegreePiece.ext (zero_nsmul _)
  nsmul_succ _ _ := LeftDegreePiece.ext (succ_nsmul _ _)
  neg x := ⟨-x.1, (𝒜 m).neg_mem x.2⟩
  sub x y := ⟨x.1 - y.1, (𝒜 m).sub_mem x.2 y.2⟩
  zsmul z x := ⟨z • x.1, by
    rw [← Int.cast_smul_eq_zsmul k z x.1]; exact (𝒜 m).smul_mem (z : k) x.2⟩
  zsmul_zero' _ := LeftDegreePiece.ext (zero_zsmul _)
  zsmul_succ' n x := LeftDegreePiece.ext (by
    change ((n.succ : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := LeftDegreePiece.ext (by
    change (Int.negSucc n) • x.1 = -(((n + 1 : ℕ) : ℤ) • x.1)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := LeftDegreePiece.ext (neg_add_cancel _)
  add_comm _ _ := LeftDegreePiece.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LeftDegreePiece.ext (sub_eq_add_neg _ _)

/-- Left `A`-module (`Module A`) instance on `LeftDegreePiece hc m`. -/
instance LeftDegreePiece.instModule : Module A (LeftDegreePiece hc m) where
  smul a x := ⟨ι a * x.1, by
    simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) x.2⟩
  one_smul x := LeftDegreePiece.ext (by change ι 1 * x.1 = x.1; simp)
  mul_smul a b x := LeftDegreePiece.ext (by
    change ι (a * b) * x.1 = ι a * (ι b * x.1)
    simp [mul_assoc])
  smul_zero a := LeftDegreePiece.ext (by change ι a * 0 = 0; simp)
  smul_add a x y := LeftDegreePiece.ext (by
    change ι a * (x.1 + y.1) = ι a * x.1 + ι a * y.1
    simp [mul_add])
  add_smul a b x := LeftDegreePiece.ext (by
    change ι (a + b) * x.1 = ι a * x.1 + ι b * x.1
    simp [add_mul])
  zero_smul x := LeftDegreePiece.ext (by change ι 0 * x.1 = 0; simp)

@[simp]
theorem RightDegreePiece.val_zero : (0 : RightDegreePiece hc m).val = 0 := by rfl

@[simp]
theorem RightDegreePiece.val_add (x y : RightDegreePiece hc m) :
    (x + y).val = x.val + y.val := by rfl

@[simp]
theorem RightDegreePiece.val_smul (a : Aᵐᵒᵖ) (x : RightDegreePiece hc m) :
    (a • x).val = x.val * ι a.unop := by rfl

@[simp]
theorem LeftDegreePiece.val_zero : (0 : LeftDegreePiece hc m).val = 0 := by rfl

@[simp]
theorem LeftDegreePiece.val_add (x y : LeftDegreePiece hc m) :
    (x + y).val = x.val + y.val := by rfl

@[simp]
theorem LeftDegreePiece.val_smul (a : A) (x : LeftDegreePiece hc m) :
    (a • x).val = ι a * x.val := by rfl

end PieceInstances

private lemma rightPiece_sum_val {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d} {m N : ℕ}
    (f : Fin N → RightDegreePiece hc m) :
    (∑ i : Fin N, f i).val = ∑ i : Fin N, (f i).val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, RightDegreePiece.val_add, ih]

private lemma leftPiece_sum_val {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} {hc : IsDifferentialCalculus ι 𝒜 d} {m N : ℕ}
    (f : Fin N → LeftDegreePiece hc m) :
    (∑ i : Fin N, f i).val = ∑ i : Fin N, (f i).val := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, LeftDegreePiece.val_add, ih]

private noncomputable def rightSplitSection {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m N : ℕ}
    (hm : m ≤ n) {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) (ωbars : Fin N → 𝒜 ↑(n - m)) :
    RightDegreePiece hc m →ₗ[Aᵐᵒᵖ] (Fin N → Aᵐᵒᵖ) where
  toFun x i := MulOpposite.op (piVolume hω ⟨(ωbars i).1 * x.1, by
    have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
    rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, RightDegreePiece.val_add, mul_add]
    have h1 := piVolume_add hω ⟨(ωbars i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩
      ⟨(ωbars i).1 * y.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 y.2⟩
    exact congrArg MulOpposite.op h1
  map_smul' a x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, RightDegreePiece.val_smul]
    have hmem : (ωbars i).1 * x.1 ∈ 𝒜 n := by
      have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
      rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2
    have hmem' : ((ωbars i).1 * x.1) * ι a.unop ∈ 𝒜 n := by
      simpa only [add_zero] using SetLike.mul_mem_graded hmem (ι_mem_degZero hc a.unop)
    have hR := piVolume_mul_right hω ⟨(ωbars i).1 * x.1, hmem⟩ a.unop hmem'
    have heq : (⟨(ωbars i).1 * (x.1 * ι a.unop), by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 (a • x).2⟩ : 𝒜 n) =
        ⟨((ωbars i).1 * x.1) * ι a.unop, hmem'⟩ := Subtype.ext (mul_assoc _ _ _).symm
    rw [heq, hR]
    rfl

private def rightSplitRetract {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {m N : ℕ} (ωs : Fin N → 𝒜 m) :
    (Fin N → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] RightDegreePiece hc m where
  toFun f := ∑ i : Fin N, f i • ⟨(ωs i).1, (ωs i).2⟩
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum, mul_smul]

/-- A finite right dual-form expansion for degree-`m` forms implies that `Ω^m A` is a projective
right `A`-module. -/
theorem projective_of_dualFormPair {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 m) (ωbars : Fin N → 𝒜 ↑(n - m))
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs i).1 * ι (piVolume hω ⟨(ωbars i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩)) = x.1) :
    Module.Projective Aᵐᵒᵖ (RightDegreePiece hc m) := by
  refine Module.Projective.of_split (rightSplitSection hc hm hω ωbars)
    (rightSplitRetract hc ωs) ?_
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, rightSplitRetract, rightSplitSection,
    LinearMap.coe_mk, AddHom.coe_mk, rightPiece_sum_val, RightDegreePiece.val_smul,
    MulOpposite.unop_op]
  exact hsum ⟨x.1, x.2⟩

/-- A finite right dual-form expansion for degree-`m` forms implies that `Ω^m A` is a finitely
generated right `A`-module. -/
theorem finite_of_dualFormPair {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 m) (ωbars : Fin N → 𝒜 ↑(n - m))
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs i).1 * ι (piVolume hω ⟨(ωbars i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars i).2 x.2⟩)) = x.1) :
    Module.Finite Aᵐᵒᵖ (RightDegreePiece hc m) := by
  refine Module.Finite.of_surjective (rightSplitRetract hc ωs) fun x ↦
    ⟨rightSplitSection hc hm hω ωbars x, ?_⟩
  ext
  simp only [rightSplitRetract, rightSplitSection, LinearMap.coe_mk, AddHom.coe_mk,
    rightPiece_sum_val, RightDegreePiece.val_smul, MulOpposite.unop_op]
  exact hsum ⟨x.1, x.2⟩

private noncomputable def leftSplitSection {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m N : ℕ}
    (hm : m ≤ n) {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) (ωs : Fin N → 𝒜 ↑(n - m)) :
    LeftDegreePiece hc m →ₗ[A] (Fin N → A) where
  toFun x i := (nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs i).1, by
    have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
    rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, LeftDegreePiece.val_add, add_mul]
    rw [← map_add (nuVolume hc hω).symm]
    congr 1
    exact piVolume_add hω ⟨x.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩
      ⟨y.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded y.2 (ωs i).2⟩
  map_smul' a x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, LeftDegreePiece.val_smul]
    have hmem : x.1 * (ωs i).1 ∈ 𝒜 n := by
      have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
      rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2
    have hmem' : ι a * (x.1 * (ωs i).1) ∈ 𝒜 n := by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) hmem
    have heq : (⟨(ι a * x.1) * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded (a • x).2 (ωs i).2⟩ : 𝒜 n) =
        ⟨ι a * (x.1 * (ωs i).1), hmem'⟩ := Subtype.ext (mul_assoc _ _ _)
    rw [heq, piVolume_mul_left hc hω a ⟨x.1 * (ωs i).1, hmem⟩ hmem', map_mul,
      AlgEquiv.symm_apply_apply]

private def leftSplitRetract {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {m N : ℕ} (ωbars : Fin N → 𝒜 m) :
    (Fin N → A) →ₗ[A] LeftDegreePiece hc m where
  toFun f := ∑ i : Fin N, f i • ⟨(ωbars i).1, (ωbars i).2⟩
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.smul_sum, mul_smul]

/-- A finite left dual-form expansion makes `Ω^m A` a projective left `A`-module. -/
theorem projective_left_of_dualFormPair {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 ↑(n - m)) (ωbars : Fin N → 𝒜 m)
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩)) * (ωbars i).1) = x.1) :
    Module.Projective A (LeftDegreePiece hc m) := by
  refine Module.Projective.of_split (leftSplitSection hc hm hω ωs)
    (leftSplitRetract hc ωbars) ?_
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, leftSplitRetract, leftSplitSection,
    LinearMap.coe_mk, AddHom.coe_mk, leftPiece_sum_val, LeftDegreePiece.val_smul]
  exact hsum ⟨x.1, x.2⟩

/-- A finite left dual-form expansion makes `Ω^m A` a finitely generated left `A`-module. -/
theorem finite_left_of_dualFormPair {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n m : ℕ} (hm : m ≤ n) {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ} (ωs : Fin N → 𝒜 ↑(n - m)) (ωbars : Fin N → 𝒜 m)
    (hsum : ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by zify [hm]; ring
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs i).2⟩)) * (ωbars i).1) = x.1) :
    Module.Finite A (LeftDegreePiece hc m) := by
  refine Module.Finite.of_surjective (leftSplitRetract hc ωbars) fun x ↦
    ⟨leftSplitSection hc hm hω ωs x, ?_⟩
  ext
  simp only [leftSplitRetract, leftSplitSection, LinearMap.coe_mk, AddHom.coe_mk,
    leftPiece_sum_val, LeftDegreePiece.val_smul]
  exact hsum ⟨x.1, x.2⟩

private lemma piVolume_wedgeAct_degZero_bij {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} {ω : Ω}
    (hω : IsVolumeForm ι 𝒜 n ω) :
    Function.Bijective (fun ω' : 𝒜 0 ↦
      IntegralForm.wedgeAct (by omega : 0 + (n - 0) = n) (piVolumeIntegralForm hc hω) ω') := by
  constructor
  · intro x₁ x₂ hEq
    obtain ⟨a₁, ha₁⟩ := exists_ι_eq_of_mem_degZero hc x₁.2
    obtain ⟨a₂, ha₂⟩ := exists_ι_eq_of_mem_degZero hc x₂.2
    have hpt := congrArg (fun φ : IntegralForm ι 𝒜 (n - 0) ↦
      φ ⟨ω, by simpa using hω.mem⟩) hEq
    simp only [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply] at hpt
    have hm1 : ι a₁ * ω ∈ 𝒜 ↑n := by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a₁) hω.mem
    have hm2 : ι a₂ * ω ∈ 𝒜 ↑n := by
      simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a₂) hω.mem
    have heq1 : (⟨x₁.1 * (⟨ω, by simpa using hω.mem⟩ : 𝒜 (n - 0)).1, by
        simpa using SetLike.mul_mem_graded x₁.2 hω.mem⟩ : 𝒜 n) = ⟨ι a₁ * ω, hm1⟩ :=
      Subtype.ext (by dsimp only; rw [← ha₁])
    have heq2 : (⟨x₂.1 * (⟨ω, by simpa using hω.mem⟩ : 𝒜 (n - 0)).1, by
        simpa using SetLike.mul_mem_graded x₂.2 hω.mem⟩ : 𝒜 n) = ⟨ι a₂ * ω, hm2⟩ :=
      Subtype.ext (by dsimp only; rw [← ha₂])
    have h1 : piVolume hω ⟨ι a₁ * ω, hm1⟩ = nuVolume hc hω a₁ := by
      rw [piVolume_mul_left hc hω a₁ ⟨ω, hω.mem⟩ hm1,
        piVolume_eq_of_eq hω (by simp : (⟨ω, hω.mem⟩ : 𝒜 n).1 = ω * ι 1), mul_one]
    have h2 : piVolume hω ⟨ι a₂ * ω, hm2⟩ = nuVolume hc hω a₂ := by
      rw [piVolume_mul_left hc hω a₂ ⟨ω, hω.mem⟩ hm2,
        piVolume_eq_of_eq hω (by simp : (⟨ω, hω.mem⟩ : 𝒜 n).1 = ω * ι 1), mul_one]
    have hν : nuVolume hc hω a₁ = nuVolume hc hω a₂ := by
      calc nuVolume hc hω a₁ = piVolume hω ⟨ι a₁ * ω, hm1⟩ := h1.symm
        _ = piVolume hω ⟨x₁.1 * ω, _⟩ := congrArg (piVolume hω) heq1.symm
        _ = piVolume hω ⟨x₂.1 * ω, _⟩ := hpt
        _ = piVolume hω ⟨ι a₂ * ω, hm2⟩ := congrArg (piVolume hω) heq2
        _ = nuVolume hc hω a₂ := h2
    exact Subtype.ext (by rw [← ha₁, ← ha₂, (nuVolume hc hω).injective hν])
  · intro φ
    let a : A := (nuVolume hc hω).symm (φ ⟨ω, by simpa using hω.mem⟩)
    refine ⟨⟨ι a, ι_mem_degZero hc a⟩, ?_⟩
    ext η
    have hη_mem : η.1 ∈ 𝒜 ↑n := by simp
    have hη_eq : η.1 = ω * ι (piVolume hω ⟨η.1, hη_mem⟩) :=
      (mul_ι_piVolume hω ⟨η.1, hη_mem⟩).symm
    have hmem_ωb : ω * ι (piVolume hω ⟨η.1, hη_mem⟩) ∈ 𝒜 ↑(n - 0) := hη_eq ▸ η.2
    have hlhs : IntegralForm.wedgeAct (by omega : 0 + (n - 0) = n) (piVolumeIntegralForm hc hω)
        ⟨ι a, ι_mem_degZero hc a⟩ η = nuVolume hc hω a * piVolume hω ⟨η.1, hη_mem⟩ := by
      simp only [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply]
      exact piVolume_mul_left hc hω a ⟨η.1, hη_mem⟩ _
    have hη_cast : η = ⟨ω * ι (piVolume hω ⟨η.1, hη_mem⟩), hmem_ωb⟩ := Subtype.ext hη_eq
    have hrhs : φ η = φ ⟨ω, by simpa using hω.mem⟩ * piVolume hω ⟨η.1, hη_mem⟩ := by
      calc φ η = φ ⟨ω * ι (piVolume hω ⟨η.1, hη_mem⟩), hmem_ωb⟩ := congrArg φ hη_cast
        _ = φ ⟨ω, by simpa using hω.mem⟩ * piVolume hω ⟨η.1, hη_mem⟩ :=
          φ.map_mul_right ⟨ω, by simpa using hω.mem⟩ _ hmem_ωb
    rw [hlhs, hrhs, AlgEquiv.apply_symm_apply]

/-- If a volume form `ω` admits finite dual-form decompositions in every intermediate degree
`1 ≤ m < n`, then the calculus is integrable and every homogeneous degree piece `Ω^m A`
(`m ∈ ℕ`) is finitely generated and projective as both a left and a right `A`-module. -/
theorem integrable_of_dualFormPairs {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω} [GradedAlgebra 𝒜]
    {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d) {n : ℕ} (hn : HasDimension 𝒜 n)
    {ω : Ω} (hω : IsVolumeForm ι 𝒜 n ω) {N : ℕ}
    (ωs : ∀ m : ℕ, Fin N → 𝒜 m) (ωbars : ∀ m : ℕ, Fin N → 𝒜 m)
    (hsum1 : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, (ωs m i).1 * ι (piVolume hω ⟨(ωbars (n - m) i).1 * x.1, by
        have hdeg : (↑n : ℤ) = ↑(n - m) + ↑m := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - m) i).2 x.2⟩)) = x.1)
    (hsum2 : ∀ (m : ℕ), 1 ≤ m → ∀ (hmn : m < n), ∀ (x : 𝒜 m),
      (∑ i : Fin N, ι ((nuVolume hc hω).symm (piVolume hω ⟨x.1 * (ωs (n - m) i).1, by
        have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        rw [hdeg]; exact SetLike.mul_mem_graded x.2 (ωs (n - m) i).2⟩)) *
          (ωbars m i).1) = x.1) :
    IsIntegrable hc n ∧ ∀ m : ℕ,
      Module.Finite Aᵐᵒᵖ (RightDegreePiece hc m) ∧
      Module.Projective Aᵐᵒᵖ (RightDegreePiece hc m) ∧
      Module.Finite A (LeftDegreePiece hc m) ∧
      Module.Projective A (LeftDegreePiece hc m) := by
  have hint : IsIntegrable hc n := by
    refine ((isIntegrable_tfae hc hn).out 1 4).mpr ?_
    refine ⟨ω, hω, fun m hm ↦ ?_⟩
    by_cases hm0 : m = 0
    · subst hm0
      exact piVolume_wedgeAct_degZero_bij hc hω
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hnm1 : 1 ≤ n - m := by omega
      have hnm_lt : n - m < n := by omega
      let invFun : IntegralForm ι 𝒜 (n - m) → 𝒜 m := fun φ ↦
        ⟨∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) * (ωbars m i).1,
          (𝒜 m).sum_mem fun i _ ↦ by
            simpa only [zero_add] using
              SetLike.mul_mem_graded (ι_mem_degZero hc _) (ωbars m i).2⟩
      refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun ω' ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
      · simpa [invFun] using hsum2 m hm1 hm ω'
      · ext η
        have hη_eq := hsum1 (n - m) hnm1 hnm_lt η
        have hsum_val : η = ∑ i : Fin N,
            ⟨(ωs (n - m) i).1 * ι (piVolume hω ⟨(ωbars (n - (n - m)) i).1 * η.1, by
              have hdeg : (↑n : ℤ) = ↑(n - (n - m)) + ↑(n - m) := by omega
              rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - (n - m)) i).2 η.2⟩), by
              simpa only [add_zero] using
                SetLike.mul_mem_graded (ωs (n - m) i).2 (ι_mem_degZero hc _)⟩ := by
          apply Subtype.ext
          conv_lhs => rw [← hη_eq]
          clear hη_eq
          have hcoe : ∀ (M : ℕ) (f : Fin M → 𝒜 ↑(n - m)),
              (∑ i : Fin M, f i).1 = ∑ i : Fin M, (f i).1 := fun M f ↦ by
            induction M with
            | zero => simp
            | succ M ih => simp only [Fin.sum_univ_castSucc, Submodule.coe_add, ih]
          rw [hcoe N]
        have hφ_sum : φ η = ∑ i : Fin N, φ (ωs (n - m) i) *
            piVolume hω ⟨(ωbars (n - (n - m)) i).1 * η.1, by
              have hdeg : (↑n : ℤ) = ↑(n - (n - m)) + ↑(n - m) := by omega
              rw [hdeg]; exact SetLike.mul_mem_graded (ωbars (n - (n - m)) i).2 η.2⟩ := by
          conv_lhs => rw [hsum_val]
          clear hsum_val hη_eq
          let φAdd : 𝒜 ↑(n - m) →+ A :=
            { toFun := φ
              map_zero' := φ.map_zero
              map_add' := φ.map_add }
          change φAdd (∑ i : Fin N, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact φ.map_mul_right (ωs (n - m) i) _ _
        simp only [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply, invFun]
        have hmul_sum : (∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
            (ωbars m i).1) * η.1 =
            ∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
              ((ωbars m i).1 * η.1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
        have hmem_term : ∀ i : Fin N,
            ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) * ((ωbars m i).1 * η.1) ∈ 𝒜 n := by
          intro i
          have hm_deg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
          simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc _)
            (by rw [hm_deg]; exact SetLike.mul_mem_graded (ωbars m i).2 η.2)
        have hmem_all : (∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
              (ωbars m i).1) * η.1 ∈ 𝒜 ↑n := by
          have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded ((𝒜 m).sum_mem fun i _ ↦ by
            simpa only [zero_add] using
              SetLike.mul_mem_graded (ι_mem_degZero hc _) (ωbars m i).2) η.2
        have hpi_sum : piVolume hω ⟨(∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
              (ωbars m i).1) * η.1, hmem_all⟩ =
            ∑ i : Fin N, piVolume hω ⟨ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
              ((ωbars m i).1 * η.1), hmem_term i⟩ := by
          have heq_sub : (⟨(∑ i : Fin N, ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
              (ωbars m i).1) * η.1, hmem_all⟩ : 𝒜 n) =
              ∑ i : Fin N, ⟨ι ((nuVolume hc hω).symm (φ (ωs (n - m) i))) *
                ((ωbars m i).1 * η.1), hmem_term i⟩ := by
            apply Subtype.ext
            dsimp only
            rw [hmul_sum]
            have hcoeN : ∀ (M : ℕ) (f : Fin M → 𝒜 ↑n),
                (∑ i : Fin M, f i).1 = ∑ i : Fin M, (f i).1 := fun M f ↦ by
              induction M with
              | zero => simp
              | succ M ih => simp only [Fin.sum_univ_castSucc, Submodule.coe_add, ih]
            rw [hcoeN N]
          rw [heq_sub]
          let piAdd : 𝒜 ↑n →+ A :=
            { toFun := piVolume hω
              map_zero' := piVolume_zero hω
              map_add' := piVolume_add hω }
          change piAdd (∑ i : Fin N, _) = _
          rw [map_sum]
          rfl
        rw [hpi_sum, hφ_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdeg_mn : (↑n : ℤ) = ↑m + ↑(n - m) := by omega
        have hωbar_mem : (ωbars m i).1 * η.1 ∈ 𝒜 ↑n := by
          rw [hdeg_mn]; exact SetLike.mul_mem_graded (ωbars m i).2 η.2
        rw [piVolume_mul_left hc hω _ ⟨(ωbars m i).1 * η.1, hωbar_mem⟩ (hmem_term i),
          AlgEquiv.apply_symm_apply]
        congr 1
        refine congrArg (piVolume hω) (Subtype.ext ?_)
        have hnn : n - (n - m) = m := by omega
        dsimp only
        rw [hnn]
  refine ⟨hint, fun m ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    let eR : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] RightDegreePiece hc 0 :=
      { toFun := fun a ↦ ⟨ι a.unop, ι_mem_degZero hc a.unop⟩
        invFun := fun x ↦ MulOpposite.op (Classical.choose (exists_ι_eq_of_mem_degZero hc x.2))
        left_inv := fun a ↦ by
          dsimp only; congr 1
          exact hc.ι_injective
            (Classical.choose_spec (exists_ι_eq_of_mem_degZero hc (ι_mem_degZero hc a.unop)))
        right_inv := fun x ↦ RightDegreePiece.ext
          (Classical.choose_spec (exists_ι_eq_of_mem_degZero hc x.2))
        map_add' := fun a b ↦ RightDegreePiece.ext (by simp)
        map_smul' := fun a b ↦ RightDegreePiece.ext (by simp) }
    let eL : A ≃ₗ[A] LeftDegreePiece hc 0 :=
      { toFun := fun a ↦ ⟨ι a, ι_mem_degZero hc a⟩
        invFun := fun x ↦ Classical.choose (exists_ι_eq_of_mem_degZero hc x.2)
        left_inv := fun a ↦ hc.ι_injective
          (Classical.choose_spec (exists_ι_eq_of_mem_degZero hc (ι_mem_degZero hc a)))
        right_inv := fun x ↦ LeftDegreePiece.ext
          (Classical.choose_spec (exists_ι_eq_of_mem_degZero hc x.2))
        map_add' := fun a b ↦ LeftDegreePiece.ext (by simp)
        map_smul' := fun a b ↦ LeftDegreePiece.ext (by simp) }
    exact ⟨Module.Finite.equiv eR, Module.Projective.of_equiv eR,
      Module.Finite.equiv eL, Module.Projective.of_equiv eL⟩
  · by_cases hmn : m < n
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      exact ⟨finite_of_dualFormPair hc hmn.le hω (ωs m) (ωbars (n - m)) (hsum1 m hm1 hmn),
        projective_of_dualFormPair hc hmn.le hω (ωs m) (ωbars (n - m)) (hsum1 m hm1 hmn),
        finite_left_of_dualFormPair hc hmn.le hω (ωs (n - m)) (ωbars m) (hsum2 m hm1 hmn),
        projective_left_of_dualFormPair hc hmn.le hω (ωs (n - m)) (ωbars m) (hsum2 m hm1 hmn)⟩
    · by_cases hmeq : m = n
      · subst hmeq
        let eR : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] RightDegreePiece hc m :=
          { toFun := fun a ↦ ⟨ω * ι a.unop, by
              simpa only [add_zero] using SetLike.mul_mem_graded hω.mem (ι_mem_degZero hc a.unop)⟩
            invFun := fun x ↦ MulOpposite.op (piVolume hω ⟨x.1, x.2⟩)
            left_inv := fun a ↦ by dsimp only; congr 1; exact piVolume_mul_ι hc hω a.unop
            right_inv := fun x ↦ RightDegreePiece.ext (mul_ι_piVolume hω ⟨x.1, x.2⟩)
            map_add' := fun a b ↦ RightDegreePiece.ext (by simp [mul_add])
            map_smul' := fun a b ↦ RightDegreePiece.ext (by simp [mul_assoc]) }
        let eL : A ≃ₗ[A] LeftDegreePiece hc m :=
          { toFun := fun a ↦ ⟨ι a * ω, by
              simpa only [zero_add] using SetLike.mul_mem_graded (ι_mem_degZero hc a) hω.mem⟩
            invFun := fun x ↦ (nuVolume hc hω).symm (piVolume hω ⟨x.1, x.2⟩)
            left_inv := fun a ↦ by
              dsimp only
              rw [piVolume_mul_left hc hω a ⟨ω, hω.mem⟩,
                piVolume_eq_of_eq hω (by simp : (⟨ω, hω.mem⟩ : 𝒜 m).1 = ω * ι 1),
                mul_one, AlgEquiv.symm_apply_apply]
            right_inv := fun x ↦ LeftDegreePiece.ext (by
              dsimp only
              obtain ⟨b, hb⟩ := (hω.left_free x.1 x.2).exists
              have hx : piVolume hω ⟨x.1, x.2⟩ = nuVolume hc hω b :=
                piVolume_eq_of_eq hω (hb.trans (ι_mul_omega_eq hc hω b))
              rw [hx, AlgEquiv.symm_apply_apply]
              exact hb.symm)
            map_add' := fun a b ↦ LeftDegreePiece.ext (by simp [add_mul])
            map_smul' := fun a b ↦ LeftDegreePiece.ext (by simp [mul_assoc]) }
        exact ⟨Module.Finite.equiv eR, Module.Projective.of_equiv eR,
          Module.Finite.equiv eL, Module.Projective.of_equiv eL⟩
      · have hgt : n < m := by omega
        have hbot : 𝒜 m = ⊥ := hn.vanish m hgt
        have : Subsingleton (RightDegreePiece hc m) := ⟨fun x y ↦ RightDegreePiece.ext (by
          have hx : x.1 ∈ (⊥ : Submodule k Ω) := hbot ▸ x.2
          have hy : y.1 ∈ (⊥ : Submodule k Ω) := hbot ▸ y.2
          rw [Submodule.mem_bot] at hx hy
          rw [hx, hy])⟩
        have : Subsingleton (LeftDegreePiece hc m) := ⟨fun x y ↦ LeftDegreePiece.ext (by
          have hx : x.1 ∈ (⊥ : Submodule k Ω) := hbot ▸ x.2
          have hy : y.1 ∈ (⊥ : Submodule k Ω) := hbot ▸ y.2
          rw [Submodule.mem_bot] at hx hy
          rw [hx, hy])⟩
        have hfinR : Module.Finite Aᵐᵒᵖ (RightDegreePiece hc m) :=
          Module.Finite.of_surjective (0 : (Fin 0 → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] RightDegreePiece hc m)
            fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
        have hprojR : Module.Projective Aᵐᵒᵖ (RightDegreePiece hc m) :=
          Module.Projective.of_split (0 : RightDegreePiece hc m →ₗ[Aᵐᵒᵖ] Fin 0 → Aᵐᵒᵖ) 0
            (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        have hfinL : Module.Finite A (LeftDegreePiece hc m) :=
          Module.Finite.of_surjective (0 : (Fin 0 → A) →ₗ[A] LeftDegreePiece hc m)
            fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
        have hprojL : Module.Projective A (LeftDegreePiece hc m) :=
          Module.Projective.of_split (0 : LeftDegreePiece hc m →ₗ[A] Fin 0 → A) 0
            (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        exact ⟨hfinR, hprojR, hfinL, hprojL⟩

end DualForms

/-! ### Differential smoothness and universe lifting -/

section DifferentialSmoothness

/-- An affine `k`-algebra `A` with integer Gelfand–Kirillov dimension `n` is *differentially
smooth* (in the sense of Brzeziński–Sitarz) if it admits an `n`-dimensional connected integrable
differential calculus `(ι, 𝒜, d)`. -/
def IsDifferentiallySmooth (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] : Prop :=
  Algebra.FiniteType k A ∧
    ∃ (n : ℕ), Algebra.gkDim k A = (n : EReal) ∧
      ∃ (Ω : Type (max u v)) (_ : Ring Ω) (_ : Algebra k Ω)
        (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω) (_ : GradedAlgebra 𝒜) (d : Ω →ₗ[k] Ω)
        (hc : IsDifferentialCalculus ι 𝒜 d),
        HasDimension 𝒜 n ∧ IsConnected ι d ∧ IsIntegrable hc n

/-- Unfolding lemma for `IsDifferentiallySmooth`. -/
theorem isDifferentiallySmooth_iff (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] :
    IsDifferentiallySmooth k A ↔
      Algebra.FiniteType k A ∧
        ∃ (n : ℕ), Algebra.gkDim k A = (n : EReal) ∧
          ∃ (Ω : Type (max u v)) (_ : Ring Ω) (_ : Algebra k Ω)
            (ι : A →ₐ[k] Ω) (𝒜 : ℤ → Submodule k Ω) (_ : GradedAlgebra 𝒜) (d : Ω →ₗ[k] Ω)
            (hc : IsDifferentialCalculus ι 𝒜 d),
            HasDimension 𝒜 n ∧ IsConnected ι d ∧ IsIntegrable hc n :=
  Iff.rfl

private structure LiftedOmega (k : Type u) (Ω : Type v) where
  toULift : ULift.{u, v} Ω

section LiftHelpers

variable {k : Type u} [Field k] {Ω : Type v} [Ring Ω] [Algebra k Ω]

private def liftVal (x : Ω) : LiftedOmega k Ω :=
  ⟨⟨x⟩⟩

private instance instLiftedRing : Ring (LiftedOmega k Ω) where
  add a b := liftVal (a.toULift.down + b.toULift.down)
  add_assoc a b c := by
    cases a; cases b; cases c; exact congrArg liftVal (add_assoc _ _ _)
  zero := liftVal 0
  zero_add a := by cases a; exact congrArg liftVal (zero_add _)
  add_zero a := by cases a; exact congrArg liftVal (add_zero _)
  nsmul n x := liftVal (n • x.toULift.down)
  nsmul_zero x := by cases x; exact congrArg liftVal (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg liftVal (succ_nsmul _ _)
  neg a := liftVal (-a.toULift.down)
  sub a b := liftVal (a.toULift.down - b.toULift.down)
  neg_add_cancel a := by cases a; exact congrArg liftVal (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg liftVal (add_comm _ _)
  zsmul z x := liftVal (z • x.toULift.down)
  zsmul_zero' x := by cases x; exact congrArg liftVal (zero_zsmul _)
  zsmul_succ' n x := congrArg liftVal (by
    change ((n.succ : ℕ) : ℤ) • x.toULift.down = (n : ℤ) • x.toULift.down + x.toULift.down
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg liftVal (by
    change (Int.negSucc n) • x.toULift.down = -(((n + 1 : ℕ) : ℤ) • x.toULift.down)
    rw [negSucc_zsmul, natCast_zsmul])
  mul a b := liftVal (a.toULift.down * b.toULift.down)
  left_distrib a b c := by
    cases a; cases b; cases c; exact congrArg liftVal (left_distrib _ _ _)
  right_distrib a b c := by
    cases a; cases b; cases c; exact congrArg liftVal (right_distrib _ _ _)
  zero_mul a := by cases a; exact congrArg liftVal (zero_mul _)
  mul_zero a := by cases a; exact congrArg liftVal (mul_zero _)
  mul_assoc a b c := by
    cases a; cases b; cases c; exact congrArg liftVal (mul_assoc _ _ _)
  one := liftVal 1
  one_mul a := by cases a; exact congrArg liftVal (one_mul _)
  mul_one a := by cases a; exact congrArg liftVal (mul_one _)
  natCast n := liftVal (n : Ω)
  natCast_zero := congrArg liftVal Nat.cast_zero
  natCast_succ n := congrArg liftVal (Nat.cast_succ n)
  intCast z := liftVal (z : Ω)
  intCast_ofNat n := congrArg liftVal (Int.cast_natCast n)
  intCast_negSucc n := congrArg liftVal (Int.cast_negSucc n)
  sub_eq_add_neg a b := by
    cases a; cases b; exact congrArg liftVal (sub_eq_add_neg _ _)

private instance instLiftedAlgebra : Algebra k (LiftedOmega k Ω) where
  smul c x := liftVal (c • x.toULift.down)
  algebraMap :=
    { toFun := fun c ↦ liftVal (algebraMap k Ω c)
      map_one' := congrArg liftVal (map_one _)
      map_mul' := fun a b ↦ congrArg liftVal (map_mul _ a b)
      map_zero' := congrArg liftVal (map_zero _)
      map_add' := fun a b ↦ congrArg liftVal (map_add _ a b) }
  commutes' c x := by cases x; exact congrArg liftVal (Algebra.commutes c _)
  smul_def' c x := by cases x; exact congrArg liftVal (Algebra.smul_def c _)

private def liftedAlgEquiv : Ω ≃ₐ[k] LiftedOmega k Ω where
  toFun := liftVal
  invFun x := x.toULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end LiftHelpers

/-- Bridge allowing any differential calculus with `Ω : Type v` (same universe as `A`) to witness
`IsDifferentiallySmooth k A`. -/
theorem isDifferentiallySmooth_of_calculus {k : Type u} [Field k] {A : Type v} [Ring A]
    [Algebra k A] (hft : Algebra.FiniteType k A) {n : ℕ} (hgk : Algebra.gkDim k A = (n : EReal))
    {Ω : Type v} [Ring Ω] [Algebra k Ω] {ι : A →ₐ[k] Ω} {𝒜 : ℤ → Submodule k Ω}
    [GradedAlgebra 𝒜] {d : Ω →ₗ[k] Ω} (hc : IsDifferentialCalculus ι 𝒜 d)
    (hdim : HasDimension 𝒜 n) (hconn : IsConnected ι d) (hint : IsIntegrable hc n) :
    IsDifferentiallySmooth k A := by
  refine ⟨hft, n, hgk, LiftedOmega k Ω, inferInstance, inferInstance, ?_⟩
  let e : Ω ≃ₐ[k] LiftedOmega k Ω := liftedAlgEquiv
  let ι' : A →ₐ[k] LiftedOmega k Ω := e.toAlgHom.comp ι
  let 𝒜' : ℤ → Submodule k (LiftedOmega k Ω) := fun i ↦ (𝒜 i).map e.toLinearMap
  have hmem_map : ∀ (i : ℤ) (x : Ω), e x ∈ 𝒜' i ↔ x ∈ 𝒜 i := fun i x ↦ by
    simp only [𝒜', Submodule.mem_map, AlgEquiv.toLinearMap_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← e.injective hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩
  let _instGM : SetLike.GradedMonoid 𝒜' :=
    { one_mem := by rw [← map_one e, hmem_map]; exact SetLike.one_mem_graded 𝒜
      mul_mem := fun i j x y hx hy ↦ by
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        obtain ⟨y₀, hy₀, rfl⟩ := hy
        change e x₀ * e y₀ ∈ 𝒜' (i + j)
        rw [← map_mul e, hmem_map]
        exact SetLike.mul_mem_graded hx₀ hy₀ }
  let mapPiece : ∀ i : ℤ, 𝒜 i ≃ₗ[k] 𝒜' i := fun i ↦
    { toFun := fun x ↦ ⟨e x.1, (hmem_map i x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨e.symm x.1, (hmem_map i (e.symm x.1)).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1) }
  let _instGA : GradedAlgebra 𝒜' :=
    { decompose' := fun x ↦
        DirectSum.map (fun i ↦ (mapPiece i).toLinearMap.toAddMonoidHom)
          (DirectSum.decompose 𝒜 (e.symm x))
      left_inv := fun x ↦ by
        have h' : (DirectSum.coeAddMonoidHom 𝒜')
            (DirectSum.map (fun i ↦ (mapPiece i).toLinearMap.toAddMonoidHom)
              (DirectSum.decompose 𝒜 (e.symm x))) =
            e (DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 (e.symm x))) := by
          induction DirectSum.decompose 𝒜 (e.symm x) using DirectSum.induction_on with
          | zero => simp only [map_zero]
          | of i y => simp [mapPiece]
          | add a b iha ihb =>
            rw [map_add, map_add, iha, ihb, map_add, map_add]
        have hdec : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 (e.symm x)) = e.symm x :=
          (DirectSum.decompose 𝒜).left_inv (e.symm x)
        change (DirectSum.coeAddMonoidHom 𝒜') _ = x
        rw [h', hdec, AlgEquiv.apply_symm_apply]
      right_inv := fun y ↦ by
        induction y using DirectSum.induction_on with
        | zero =>
          change DirectSum.map (fun i ↦ (mapPiece i).toLinearMap.toAddMonoidHom)
              (DirectSum.decompose 𝒜 (e.symm ((DirectSum.coeAddMonoidHom 𝒜') 0))) = 0
          rw [map_zero, map_zero, DirectSum.decompose_zero, map_zero]
        | of i z =>
          change DirectSum.map (fun j ↦ (mapPiece j).toLinearMap.toAddMonoidHom)
              (DirectSum.decompose 𝒜 (e.symm ((DirectSum.coeAddMonoidHom 𝒜')
                (DirectSum.of (fun j ↦ 𝒜' j) i z)))) = DirectSum.of (fun j ↦ 𝒜' j) i z
          rw [DirectSum.coeAddMonoidHom_of]
          have hmem_z : e.symm z.1 ∈ 𝒜 i := (hmem_map i (e.symm z.1)).mp (by simp)
          have hdec : DirectSum.decompose 𝒜 (e.symm z.1) =
              DirectSum.of (fun j ↦ 𝒜 j) i ⟨e.symm z.1, hmem_z⟩ :=
            DirectSum.decompose_of_mem 𝒜 hmem_z
          rw [hdec]
          simp [mapPiece]
        | add a b iha ihb =>
          change DirectSum.map (fun j ↦ (mapPiece j).toLinearMap.toAddMonoidHom)
              (DirectSum.decompose 𝒜 (e.symm ((DirectSum.coeAddMonoidHom 𝒜') (a + b)))) = a + b
          rw [map_add, map_add, DirectSum.decompose_add, map_add]
          exact congrArg₂ (· + ·) iha ihb }
  let d' : LiftedOmega k Ω →ₗ[k] LiftedOmega k Ω :=
    e.toLinearMap ∘ₗ d ∘ₗ e.symm.toLinearMap
  have hc' : IsDifferentialCalculus ι' 𝒜' d' :=
    { toIsDGAlgebra :=
        { map_mem := fun {_} x hx ↦ by
            dsimp [d']
            rw [hmem_map]
            exact hc.toIsDGAlgebra.map_mem ((hmem_map _ _).mp (by simpa using hx))
          sq_zero := fun x ↦ by
            simp only [d', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
              AlgEquiv.symm_apply_apply]
            rw [hc.toIsDGAlgebra.sq_zero, map_zero]
          leibniz := fun {p x} hx y ↦ by
            have hx0 : e.symm x ∈ 𝒜 p := (hmem_map p (e.symm x)).mp (by simpa using hx)
            have hl := hc.toIsDGAlgebra.leibniz hx0 (e.symm y)
            simp only [d', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
            rw [map_mul e.symm, hl]
            simp only [Units.smul_def, map_add, map_mul, map_zsmul, e.apply_symm_apply] }
      neg_eq_bot := fun p hp ↦ by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hx0 : e.symm x ∈ 𝒜 p := (hmem_map p (e.symm x)).mp (by simpa using hx)
        rw [hc.neg_eq_bot p hp, Submodule.mem_bot] at hx0
        simpa [map_zero] using congrArg e hx0
      ι_injective := e.injective.comp hc.ι_injective
      range_ι_eq_degZero := by
        ext x
        simp only [Set.mem_range, ι', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, SetLike.mem_coe]
        constructor
        · rintro ⟨a, rfl⟩
          change e (ι a) ∈ 𝒜' 0
          rw [hmem_map]
          exact ι_mem_degZero hc a
        · intro hx
          obtain ⟨a, ha⟩ :=
            exists_ι_eq_of_mem_degZero hc ((hmem_map 0 (e.symm x)).mp (by simpa using hx))
          exact ⟨a, (congrArg e ha).trans (e.apply_symm_apply x)⟩
      dense := fun m ↦ by
        apply Submodule.ext
        intro x
        rw [densitySubmodule_def]
        have heq_sub : densitySubmodule ι' d' m = (densitySubmodule ι d m).map e.toLinearMap := by
          rw [densitySubmodule_def, densitySubmodule_def, Submodule.map_span]
          congr 1
          ext z
          simp only [Set.mem_image, Set.mem_ofPred_eq, AlgEquiv.toLinearMap_apply]
          constructor
          · rintro ⟨a, b, rfl⟩
            refine ⟨ι a * (List.ofFn fun i ↦ d (ι (b i))).prod, ⟨a, b, rfl⟩, ?_⟩
            rw [map_mul, map_list_prod]
            congr 1
            congr 1; ext i; simp [d', ι']
          · rintro ⟨w, ⟨a, b, rfl⟩, rfl⟩
            refine ⟨a, b, ?_⟩
            rw [map_mul, map_list_prod]
            congr 1
            congr 1; ext i; simp [d', ι']
        rw [← densitySubmodule_def, heq_sub, ← hc.dense m] }
  have hdim' : HasDimension 𝒜' n :=
    { ne_bot := fun hbot ↦ hdim.ne_bot <| (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hx' : e x ∈ 𝒜' n := (hmem_map n x).mpr hx
        rw [hbot, Submodule.mem_bot] at hx'
        exact e.injective (hx'.trans (map_zero e).symm)
      vanish := fun m hm ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        have hx0 : e.symm x ∈ 𝒜 m := (hmem_map m (e.symm x)).mp (by simpa using hx)
        rw [hdim.vanish m hm, Submodule.mem_bot] at hx0
        simpa [map_zero] using congrArg e hx0 }
  have hconn' : IsConnected ι' d' := by
    rw [isConnected_def]
    intro a
    simp only [ι', d', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    have he0 : ∀ z : Ω, e z = 0 ↔ z = 0 := fun z ↦
      ⟨fun hz ↦ e.injective (hz.trans (map_zero e).symm), fun hz ↦ by rw [hz, map_zero]⟩
    rw [he0]
    exact (isConnected_def ι d).mp hconn a
  have hint' : IsIntegrable hc' n := by
    rcases ((isIntegrable_tfae hc hdim).out 1 4).mp hint with ⟨ω, hω, hbij⟩
    let hω' : IsVolumeForm ι' 𝒜' n (e ω) :=
      { mem := (hmem_map n ω).mpr hω.mem
        right_free := fun η hη ↦ by
          have hη0 : e.symm η ∈ 𝒜 n := (hmem_map n (e.symm η)).mp (by simpa using hη)
          obtain ⟨a, ha, ha_uniq⟩ := hω.right_free (e.symm η) hη0
          exact ⟨a, by simpa [ι', map_mul] using congrArg e ha, fun b hb ↦
            ha_uniq b (by simpa [ι', map_mul] using congrArg e.symm hb)⟩
        left_free := fun η hη ↦ by
          have hη0 : e.symm η ∈ 𝒜 n := (hmem_map n (e.symm η)).mp (by simpa using hη)
          obtain ⟨b, hb, hb_uniq⟩ := hω.left_free (e.symm η) hη0
          exact ⟨b, by simpa [ι', map_mul] using congrArg e hb, fun c hc_eq ↦
            hb_uniq c (by simpa [ι', map_mul] using congrArg e.symm hc_eq)⟩ }
    refine ((isIntegrable_tfae hc' hdim').out 1 4).mpr ?_
    refine ⟨e ω, hω', fun m hm ↦ ?_⟩
    have hpi_compat : ∀ (x : 𝒜' n), piVolume hω' x =
        piVolume hω ⟨e.symm x.1, (hmem_map n (e.symm x.1)).mp (by simp)⟩ := fun x ↦ by
      refine piVolume_eq_of_eq hω' ?_
      have hrec := mul_ι_piVolume hω ⟨e.symm x.1, (hmem_map n (e.symm x.1)).mp (by simp)⟩
      simpa [ι', map_mul] using (congrArg e hrec).symm
    let pullPiece : ∀ r : ℕ, 𝒜' r ≃ 𝒜 r := fun r ↦
      { toFun := fun x ↦ ⟨e.symm x.1, (hmem_map r (e.symm x.1)).mp (by simp)⟩
        invFun := fun x ↦ ⟨e x.1, (hmem_map r x.1).mpr x.2⟩
        left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }
    let pullForm : ∀ r : ℕ, IntegralForm ι' 𝒜' r ≃ IntegralForm ι 𝒜 r := fun r ↦
      { toFun := fun φ ↦
          { toFun := fun x ↦ φ ((pullPiece r).symm x)
            map_add' := fun x y ↦ by
              have heq : (pullPiece r).symm (x + y) =
                  (pullPiece r).symm x + (pullPiece r).symm y :=
                Subtype.ext (map_add e _ _)
              rw [heq, φ.map_add]
            map_mul_right' := fun x a hx ↦ by
              have hx' : ((pullPiece r).symm x).1 * ι' a ∈ 𝒜' r := by
                simpa only [add_zero] using
                  SetLike.mul_mem_graded ((pullPiece r).symm x).2 (ι_mem_degZero hc' a)
              have heq : (pullPiece r).symm ⟨x.1 * ι a, hx⟩ =
                  ⟨((pullPiece r).symm x).1 * ι' a, hx'⟩ :=
                Subtype.ext (by simp [pullPiece, ι'])
              rw [heq, φ.map_mul_right _ a hx'] }
        invFun := fun ψ ↦
          { toFun := fun x ↦ ψ (pullPiece r x)
            map_add' := fun x y ↦ by
              have heq : pullPiece r (x + y) = pullPiece r x + pullPiece r y :=
                Subtype.ext (map_add e.symm _ _)
              rw [heq, ψ.map_add]
            map_mul_right' := fun x a hx ↦ by
              have hx' : (pullPiece r x).1 * ι a ∈ 𝒜 r := by
                simpa only [add_zero] using
                  SetLike.mul_mem_graded (pullPiece r x).2 (ι_mem_degZero hc a)
              have heq : pullPiece r ⟨x.1 * ι' a, hx⟩ = ⟨(pullPiece r x).1 * ι a, hx'⟩ :=
                Subtype.ext (by simp [pullPiece, ι'])
              rw [heq, ψ.map_mul_right _ a hx'] }
        left_inv := fun φ ↦ IntegralForm.ext fun x ↦
          congrArg φ (Subtype.ext (e.apply_symm_apply x.1))
        right_inv := fun ψ ↦ IntegralForm.ext fun x ↦
          congrArg ψ (Subtype.ext (e.symm_apply_apply x.1)) }
    have hcomm_bij : pullForm (n - m) ∘
        (fun ω' : 𝒜' m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc' hω') ω') =
        (fun ω' : 𝒜 m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc hω) ω') ∘ pullPiece m := by
      ext ω' η
      dsimp only [Function.comp_apply]
      have hl : (pullForm (n - m) (IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc' hω') ω')) η =
          piVolume hω' ⟨ω'.1 * e η.1, by
            have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
              rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
            rw [hdeg]
            exact SetLike.mul_mem_graded ω'.2 ((hmem_map ↑(n - m) η.1).mpr η.2)⟩ := by
        change (IntegralForm.wedgeAct (by omega : m + (n - m) = n)
            (piVolumeIntegralForm hc' hω') ω') ((pullPiece (n - m)).symm η) = _
        rw [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply]
        rfl
      have hr : (IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc hω) (pullPiece m ω')) η =
          piVolume hω ⟨e.symm ω'.1 * η.1, by
            have hdeg : (↑n : ℤ) = ↑m + ↑(n - m) := by
              rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
            rw [hdeg]
            exact SetLike.mul_mem_graded ((hmem_map ↑m (e.symm ω'.1)).mp (by simp)) η.2⟩ := by
        rw [IntegralForm.wedgeAct_apply, piVolumeIntegralForm_apply]
        rfl
      rw [hl, hr, hpi_compat]
      exact congrArg (piVolume hω) (Subtype.ext (by simp))
    have hbi_comp : Function.Bijective (pullForm (n - m) ∘
        (fun ω' : 𝒜' m ↦ IntegralForm.wedgeAct (by omega : m + (n - m) = n)
          (piVolumeIntegralForm hc' hω') ω')) := by
      rw [hcomm_bij]
      exact (hbij m hm).comp (pullPiece m).bijective
    exact (Function.Bijective.of_comp_iff' (pullForm (n - m)).bijective _).mp hbi_comp
  exact ⟨ι', 𝒜', _instGA, d', hc', hdim', hconn', hint'⟩

end DifferentialSmoothness

end DifferentialCalculus
