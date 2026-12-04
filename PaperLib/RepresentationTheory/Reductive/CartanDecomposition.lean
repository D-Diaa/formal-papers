module

public import PaperLib.RepresentationTheory.Reductive.Satake
public import PaperLib.RepresentationTheory.Rep.MatrixRepresentation
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Basic

/-!
# Cartan and Iwasawa Decompositions for $\mathrm{GL}_n(F)$ and Dominance Triangularity

Over a nonarchimedean local field `F`, we prove that `K₀ = GL_n(𝒪[F])` is compact open with
normalizer `Z(GL_n(F)) · K₀`, establish the Iwasawa decomposition `GL_n(F) = B · K₀`, define
the dominance order on coweights, prove the Cartan decomposition `GL_n(F) = ⊔ K₀ π^λ K₀`, and
prove dominance triangularity (`hsupp`, `hlead`) of `HeckeCosetModule.satakeTransform`.

## Main declarations

* `Matrix.GeneralLinearGroup.isOpen_integralSubgroup`,
  `Matrix.GeneralLinearGroup.isCompact_integralSubgroup`,
  `Matrix.GeneralLinearGroup.integralOpenSubgroup`,
  `Matrix.GeneralLinearGroup.isHeckeTriple_integralSubgroup`
* `Matrix.GeneralLinearGroup.integralMatrixSubring`,
  `Matrix.GeneralLinearGroup.adjointStabilizer`,
  `Matrix.GeneralLinearGroup.normalizer_integralSubgroup`,
  `Matrix.GeneralLinearGroup.normalizer_adjointStabilizer`
* `Matrix.GeneralLinearGroup.exists_iwasawa_upper`, `Matrix.GeneralLinearGroup.coweightHom`,
  `Matrix.GeneralLinearGroup.integralSubgroup_le_ker_coweightHom`
* `HeckeCosetModule.DominantCoweight`, `HeckeCosetModule.dominancePartialOrder`,
  `HeckeCosetModule.existsUnique_perm_smul_eq_of_dominant`,
  `HeckeCosetModule.finite_dominantCoweight_le`
* `Matrix.GeneralLinearGroup.cartanDiag`, `Matrix.GeneralLinearGroup.exists_cartan_decomp`,
  `Matrix.GeneralLinearGroup.cartanDoubleCoset`, `Matrix.GeneralLinearGroup.cartanBasis`,
  `Matrix.GeneralLinearGroup.satakeTransform_coeff_mem_le`,
  `Matrix.GeneralLinearGroup.isUnit_satakeTransform_coeff_self`
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise HeckeCosetModule

namespace Matrix.GeneralLinearGroup

private lemma gl_mul_inv {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (g : Matrix (Fin n) (Fin n) R) * (↑g⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma gl_inv_mul {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (↑g⁻¹ : Matrix (Fin n) (Fin n) R) * (g : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

section CompactOpenAndNormalizer
section Topological

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The integral subgroup `integralSubgroup (Fin n) 𝒪[F]` is open in `GL (Fin n) F`. -/
theorem isOpen_integralSubgroup (n : ℕ) :
    IsOpen (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by
  have hopen : IsOpen {M : Matrix (Fin n) (Fin n) F | ∀ i j, M i j ∈ 𝒪[F]} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (Valuation.isOpen_integer (v := valuation F)).preimage (continuous_id.matrix_elem i j)
  exact (hopen.preimage Units.continuous_val).inter
    (hopen.preimage (Units.continuous_val.comp continuous_inv))

/-- The integral subgroup `integralSubgroup (Fin n) 𝒪[F]` is compact in `GL (Fin n) F`. -/
theorem isCompact_integralSubgroup (n : ℕ) :
    IsCompact (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by
  have hO : IsCompact (𝒪[F] : Set F) :=
    (Set.ext fun _ ↦ Valuation.mem_integer_iff _ _ : (𝒪[F] : Set F) = {x : F | valuation F x ≤ 1}) ▸
      IsNonarchimedeanLocalField.isCompact_closedBall F 1
  let B : Set (Matrix (Fin n) (Fin n) F) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ (𝒪[F] : Set F)
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hO
  have hpre : (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) =
      Units.embedProduct (Matrix (Fin n) (Fin n) F) ⁻¹' (B ×ˢ (MulOpposite.op '' B)) := by
    ext g; refine ⟨fun ⟨hg, hginv⟩ ↦ ⟨fun i _ j _ ↦ hg i j,
      ⟨((g⁻¹ : GL (Fin n) F) : _), fun i _ j _ ↦ hginv i j, rfl⟩⟩, ?_⟩
    rintro ⟨hg, M, hM, hMeq⟩; obtain rfl := MulOpposite.op_injective hMeq
    exact ⟨fun i j ↦ hg i (Set.mem_univ _) j (Set.mem_univ _),
      fun i j ↦ hM i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [hpre]; exact Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage
    (hB.prod (hB.image MulOpposite.continuous_op))

variable (F) in
/-- The compact open subgroup `GL_n(𝒪[F])` packaged as an `OpenSubgroup (GL (Fin n) F)`. -/
noncomputable def integralOpenSubgroup (n : ℕ) : OpenSubgroup (GL (Fin n) F) :=
  ⟨integralSubgroup (Fin n) 𝒪[F], isOpen_integralSubgroup n⟩

/-- Underlying subgroup of `integralOpenSubgroup F n`. -/
theorem integralOpenSubgroup_toSubgroup (n : ℕ) :
    (integralOpenSubgroup F n).toSubgroup = integralSubgroup (Fin n) 𝒪[F] := by ext; rfl

/-- Membership in `integralOpenSubgroup F n`. -/
@[simp, grind =]
theorem mem_integralOpenSubgroup_iff (n : ℕ) (g : GL (Fin n) F) :
    g ∈ integralOpenSubgroup F n ↔ g ∈ integralSubgroup (Fin n) 𝒪[F] := Iff.rfl

/-- `integralSubgroup (Fin n) 𝒪[F]` forms a diagonal Hecke triple inside `GL (Fin n) F`. -/
instance isHeckeTriple_integralSubgroup (n : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
  OpenSubgroup.isHeckeTriple_top (integralOpenSubgroup F n) (isCompact_integralSubgroup n)

end Topological
section AlgebraicNormalizer

variable {F : Type*} [Field F] [ValuativeRel F]
variable (F) in
/-- The integral matrix subring `M_n(𝒪[F]) ⊂ M_n(F)`. -/
def integralMatrixSubring (n : ℕ) : Subring (Matrix (Fin n) (Fin n) F) where
  carrier := {M | ∀ i j, M i j ∈ 𝒪[F]}
  mul_mem' hA hB i j := by
    rw [Matrix.mul_apply]; exact sum_mem fun k _ ↦ mul_mem (hA i k) (hB k j)
  one_mem' i j := by rw [Matrix.one_apply]; split_ifs <;> [exact one_mem _; exact zero_mem _]
  add_mem' hA hB i j := add_mem (hA i j) (hB i j)
  zero_mem' _ _ := zero_mem _
  neg_mem' hA i j := neg_mem (hA i j)

/-- Membership in `integralMatrixSubring F n`. -/
@[simp, grind =]
theorem mem_integralMatrixSubring_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) F} :
    M ∈ integralMatrixSubring F n ↔ ∀ i j, M i j ∈ 𝒪[F] := Iff.rfl

variable (F) in
/-- The adjoint stabilizer of `M_n(𝒪[F])` in `GL_n(F)`: all `g` such that
`g * M_n(𝒪[F]) * g⁻¹ = M_n(𝒪[F])`. -/
def adjointStabilizer (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g | ∀ M : Matrix (Fin n) (Fin n) F, M ∈ integralMatrixSubring F n ↔
    (g : Matrix (Fin n) (Fin n) F) * M * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) ∈
      integralMatrixSubring F n}
  mul_mem' {a b} ha hb M := by
    rw [hb M, ha ((b : Matrix (Fin n) (Fin n) F) * M * (↑b⁻¹ : Matrix (Fin n) (Fin n) F)),
      Units.val_mul, show (↑(a * b)⁻¹ : Matrix (Fin n) (Fin n) F) =
      (↑b⁻¹ : Matrix (Fin n) (Fin n) F) * (↑a⁻¹ : Matrix (Fin n) (Fin n) F) by
      rw [_root_.mul_inv_rev, Units.val_mul]]
    simp only [Matrix.mul_assoc]
  one_mem' _ := by simp
  inv_mem' {a} ha M := by
    have h := ha ((↑a⁻¹ : Matrix (Fin n) (Fin n) F) * M * (a : Matrix (Fin n) (Fin n) F))
    rw [show (a : Matrix (Fin n) (Fin n) F) * ((↑a⁻¹ : Matrix (Fin n) (Fin n) F) * M *
      (a : Matrix (Fin n) (Fin n) F)) * (↑a⁻¹ : Matrix (Fin n) (Fin n) F) = M by
      simp [← Matrix.mul_assoc]] at h
    rw [← h]; simp [inv_inv]

/-- Definitional characterization of `adjointStabilizer F n`. -/
theorem adjointStabilizer_def (n : ℕ) :
    (adjointStabilizer F n : Set (GL (Fin n) F)) =
      {g : GL (Fin n) F | ∀ M ∈ integralMatrixSubring F n,
        ((g : Matrix (Fin n) (Fin n) F) * M * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) ∈
          integralMatrixSubring F n) ∧
        ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * M * (g : Matrix (Fin n) (Fin n) F) ∈
          integralMatrixSubring F n)} := by
  ext g; refine ⟨fun hg M hM ↦ ⟨(hg M).mp hM, ?_⟩, fun hg M ↦ ⟨fun hM ↦ (hg M hM).1, ?_⟩⟩
  · simpa [inv_inv] using ((adjointStabilizer F n).inv_mem hg M).mp hM
  · intro hconj; have h2 := (hg _ hconj).2
    rwa [show (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * ((g : Matrix (Fin n) (Fin n) F) * M *
      (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) * (g : Matrix (Fin n) (Fin n) F) = M by
      simp [← Matrix.mul_assoc]] at h2

end AlgebraicNormalizer

section NormalizerCalculation

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma diag_mem_integral {n : ℕ} (d : Fin n → Fˣ)
    (hd : ∀ i, (d i : F) ∈ 𝒪[F] ∧ (↑(d i)⁻¹ : F) ∈ 𝒪[F]) :
    TauCeti.diagGL d ∈ integralSubgroup (Fin n) 𝒪[F] := by
  have hinv : (TauCeti.diagGL d)⁻¹ = TauCeti.diagGL (fun i ↦ (d i)⁻¹) :=
    (map_inv (TauCeti.diagGL (k := F) (ι := Fin n)) d).symm
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    [simp only [TauCeti.diagGL_coe, Matrix.diagonal_apply];
     rw [hinv, TauCeti.diagGL_coe, Matrix.diagonal_apply]] <;>
    split_ifs <;> [exact (hd i).1; exact zero_mem _; exact (hd i).2; exact zero_mem _]

private lemma mem_adjointStabilizer_of_mem_center_sup_integral {n : ℕ} {g : GL (Fin n) F}
    (hg : g ∈ Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F]) :
    g ∈ adjointStabilizer F n := by
  have hsub : Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F] ≤
      adjointStabilizer F n := sup_le (fun z hz M ↦ by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz; obtain ⟨u, rfl⟩ := hz
    rw [show (scalar (Fin n) u : Matrix (Fin n) (Fin n) F) * M =
      M * (scalar (Fin n) u : Matrix (Fin n) (Fin n) F) from by ext i j; simp [mul_comm],
      Matrix.mul_assoc, gl_mul_inv (scalar (Fin n) u), Matrix.mul_one]) fun k hk ↦ by
    change k ∈ (adjointStabilizer F n : Set (GL (Fin n) F)); rw [adjointStabilizer_def]
    exact fun M hM ↦
      ⟨(integralMatrixSubring F n).mul_mem ((integralMatrixSubring F n).mul_mem hk.1 hM) hk.2,
       (integralMatrixSubring F n).mul_mem ((integralMatrixSubring F n).mul_mem hk.2 hM) hk.1⟩
  exact hsub hg

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma mem_center_sup_integral_of_mem_adjointStabilizer {n : ℕ} (hn : 1 ≤ n)
    {g : GL (Fin n) F} (hg : g ∈ adjointStabilizer F n) :
    g ∈ Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F] := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change g ∈ (adjointStabilizer F n : Set (GL (Fin n) F)) at hg; rw [adjointStabilizer_def] at hg
  have hprod (i j k l : Fin n) :
      (g : Matrix (Fin n) (Fin n) F) i j * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) k l ∈ 𝒪[F] := by
    have hE := (hg (Matrix.single j k (1 : F)) fun r c ↦ by
      rw [Matrix.single_apply]; split_ifs <;> [exact one_mem _; exact zero_mem _]).1 i l
    rwa [show ((g : Matrix (Fin n) (Fin n) F) * Matrix.single j k (1 : F) *
        (↑g⁻¹ : Matrix (Fin n) (Fin n) F)) i l =
        (g : Matrix (Fin n) (Fin n) F) i j * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) k l by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single j (fun r _ hrj ↦ by
        simp [Matrix.mul_apply, hrj.symm]) (by simp), Matrix.single_mul_apply_same,
        one_mul]] at hE
  obtain ⟨⟨r₀, c₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin n × Fin n ↦ TauCeti.normalizedAbsoluteValue F
      ((g : Matrix (Fin n) (Fin n) F) p.1 p.2)) Finset.univ_nonempty
  have hne0 : (g : Matrix (Fin n) (Fin n) F) r₀ c₀ ≠ 0 := fun h0 ↦ by
    have hall0 (i j : Fin n) : (g : Matrix (Fin n) (Fin n) F) i j = 0 :=
      (TauCeti.normalizedAbsoluteValue F).eq_zero.mp <| nonpos_iff_eq_zero.mp <| by
        simpa [h0] using hmax (i, j) (Finset.mem_univ _)
    have h1 := congrFun (congrFun (gl_mul_inv g) hne.some) hne.some
    simp [Matrix.mul_apply, hall0] at h1
  let c : Fˣ := Units.mk0 ((g : Matrix (Fin n) (Fin n) F) r₀ c₀) hne0
  let k : GL (Fin n) F := (scalar (Fin n) c)⁻¹ * g
  have hk_mem : k ∈ integralSubgroup (Fin n) 𝒪[F] := ⟨fun i j ↦ by
    have hkij : (k : Matrix (Fin n) (Fin n) F) i j = (g : Matrix (Fin n) (Fin n) F) i j / c := by
      change ((scalar (Fin n) c⁻¹ * g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j = _
      rw [Units.val_mul, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]
      simp [div_eq_inv_mul]
    rw [hkij, TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, map_div₀]
    exact (div_le_one ((TauCeti.normalizedAbsoluteValue F).pos hne0)).mpr
      (hmax (i, j) (Finset.mem_univ _)), fun i j ↦ by
    have hinv : (↑k⁻¹ : Matrix (Fin n) (Fin n) F) i j =
        (c : F) * (↑g⁻¹ : Matrix (Fin n) (Fin n) F) i j := by
      rw [show k⁻¹ = g⁻¹ * scalar (Fin n) c by simp [k], Units.val_mul, coe_scalar,
        Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    exact hinv ▸ hprod r₀ c₀ i j⟩
  rw [show g = scalar (Fin n) c * k by simp [k]]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (TauCeti.scalar_mem_center c))
    (Subgroup.mem_sup_right hk_mem)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma conj_matrix_mem_of_conj_integral {n : ℕ} (h : GL (Fin n) F)
    (hh : ∀ x ∈ integralSubgroup (Fin n) 𝒪[F], h * x * h⁻¹ ∈ integralSubgroup (Fin n) 𝒪[F])
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ integralMatrixSubring F n) :
    (h : Matrix (Fin n) (Fin n) F) * M * (↑h⁻¹ : Matrix (Fin n) (Fin n) F) ∈
      integralMatrixSubring F n := by
  classical
  have hconj_off (a b : Fin n) (hab : a ≠ b) :
      (h : Matrix (Fin n) (Fin n) F) * Matrix.single a b (1 : F) *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n := by
    let x : GL (Fin n) F := transvection a b hab (1 : F)
    have hx : x ∈ integralSubgroup (Fin n) 𝒪[F] := ⟨fun r c ↦ by
      simp only [x, transvection, Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      exact add_mem ((integralMatrixSubring F n).one_mem r c)
        (by split_ifs <;> [exact one_mem _; exact zero_mem _]), fun r c ↦ by
      change (Matrix.transvection a b (-1 : F)) r c ∈ 𝒪[F]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
      exact add_mem ((integralMatrixSubring F n).one_mem r c)
        (by split_ifs <;> [exact neg_mem (one_mem _); exact zero_mem _])⟩
    rw [show (h : Matrix (Fin n) (Fin n) F) * Matrix.single a b (1 : F) *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) F) =
        ((h * x * h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) - 1 by
      change _ = (h : Matrix (Fin n) (Fin n) F) * (1 + Matrix.single a b (1 : F)) *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) F) - 1; simp [mul_add, add_mul]]
    exact fun r c ↦ sub_mem ((hh x hx).1 r c) ((integralMatrixSubring F n).one_mem r c)
  have hconj_elem (j k : Fin n) :
      (h : Matrix (Fin n) (Fin n) F) * Matrix.single j k (1 : F) *
        (↑h⁻¹ : Matrix (Fin n) (Fin n) F) ∈ integralMatrixSubring F n := by
    by_cases hjk : j = k
    · subst hjk; by_cases hn1 : ∃ l : Fin n, l ≠ j
      · obtain ⟨l, hlj⟩ := hn1
        have hEq : ((h : Matrix (Fin n) (Fin n) F) * Matrix.single j l (1 : F) *
              (↑h⁻¹ : Matrix (Fin n) (Fin n) F)) *
            ((h : Matrix (Fin n) (Fin n) F) * Matrix.single l j (1 : F) *
              (↑h⁻¹ : Matrix (Fin n) (Fin n) F)) =
            (h : Matrix (Fin n) (Fin n) F) * Matrix.single j j (1 : F) *
              (↑h⁻¹ : Matrix (Fin n) (Fin n) F) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (↑h⁻¹ : Matrix (Fin n) (Fin n) F)
              (h : Matrix (Fin n) (Fin n) F), gl_inv_mul h, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.single j l 1), Matrix.single_mul_single_same, one_mul]
        exact hEq ▸ (integralMatrixSubring F n).mul_mem (hconj_off j l hlj.symm)
          (hconj_off l j hlj)
      · push Not at hn1
        have hE1 : Matrix.single j j (1 : F) = 1 := by
          ext r c; rw [Matrix.single_apply, Matrix.one_apply, hn1 r, hn1 c]; simp
        rw [hE1, Matrix.mul_one, gl_mul_inv h]; exact (integralMatrixSubring F n).one_mem
    · exact hconj_off j k hjk
  rw [Matrix.matrix_eq_sum_single M, Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun k _ ↦ ?_
  rw [show Matrix.single j k (M j k) = M j k • Matrix.single j k (1 : F) by
    ext r c; simp [Matrix.single_apply], Matrix.mul_smul, Matrix.smul_mul]
  exact fun r c ↦ mul_mem (hM j k) (hconj_elem j k r c)

/-- For `n ≥ 1`, the normalizer of `GL_n(𝒪[F])` in `GL_n(F)` equals `Z(GL_n(F)) · GL_n(𝒪[F])`. -/
theorem normalizer_integralSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.normalizer (integralSubgroup (Fin n) 𝒪[F]) =
      Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F] := by
  refine le_antisymm (fun g hg ↦ mem_center_sup_integral_of_mem_adjointStabilizer hn ?_)
    (sup_le (fun _ hz ↦ (Subgroup.mem_normalizer_iff).mpr fun x ↦ by
      rw [← Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]) Subgroup.le_normalizer)
  rw [Subgroup.mem_normalizer_iff] at hg
  change g ∈ (adjointStabilizer F n : Set (GL (Fin n) F)); rw [adjointStabilizer_def]
  exact fun M hM ↦ ⟨conj_matrix_mem_of_conj_integral g (fun x hx ↦ (hg x).mp hx) hM, by
    simpa [inv_inv] using conj_matrix_mem_of_conj_integral g⁻¹ (fun x hx ↦ by
      have hconj := (hg (g⁻¹ * x * g)).mpr
      rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at hconj
      simpa [inv_inv] using hconj hx) hM⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For `n = 0`, `GL_0(𝒪[F])` is the trivial subsingleton group, so its normalizer is `⊤`. -/
theorem normalizer_integralSubgroup_zero :
    Subgroup.normalizer (integralSubgroup (Fin 0) 𝒪[F] : Set (GL (Fin 0) F)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ by rw [Subsingleton.elim g 1]; exact Subgroup.one_mem _

/-- For `n ≥ 1`, the adjoint stabilizer of `M_n(𝒪[F])` in `GL_n(F)` equals
`Z(GL_n(F)) · GL_n(𝒪[F])`. -/
theorem adjointStabilizer_eq {n : ℕ} (hn : 1 ≤ n) :
    adjointStabilizer F n = Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F] :=
  le_antisymm (fun _ hg ↦ mem_center_sup_integral_of_mem_adjointStabilizer hn hg)
    (fun _ hg ↦ mem_adjointStabilizer_of_mem_center_sup_integral hg)

private lemma normalizedValuation_det_of_mem_integral {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    TauCeti.normalizedValuation F (det k) = 1 := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  have hdet_eq : (det k : Fˣ) = Units.map (algebraMap 𝒪[F] F).toMonoidHom (det k0) := by
    apply Units.ext
    have hk0 : (k : Matrix (Fin n) (Fin n) F) =
        (k0 : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) := by
      ext i j
      exact (equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j).symm
    change (k : Matrix (Fin n) (Fin n) F).det = ((det k0 : 𝒪[F]) : F)
    rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdet_eq, TauCeti.normalizedValuation_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp (det k0).isUnit

/-- For `n ≥ 1`, the adjoint stabilizer of `M_n(𝒪[F])` in `GL_n(F)` is self-normalizing. -/
theorem normalizer_adjointStabilizer {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.normalizer (adjointStabilizer F n) = adjointStabilizer F n := by
  rw [adjointStabilizer_eq hn]; refine le_antisymm ?_ Subgroup.le_normalizer
  intro g hg; rw [Subgroup.mem_normalizer_iff] at hg
  have hmem_of_conj (h : GL (Fin n) F)
      (hh : ∀ y ∈ integralSubgroup (Fin n) 𝒪[F],
        h * y * h⁻¹ ∈ Subgroup.center (GL (Fin n) F) ⊔ integralSubgroup (Fin n) 𝒪[F])
      {y : GL (Fin n) F} (hy : y ∈ integralSubgroup (Fin n) 𝒪[F]) :
      h * y * h⁻¹ ∈ integralSubgroup (Fin n) 𝒪[F] := by
    obtain ⟨z, hz, k, hk, hzk⟩ := Subgroup.mem_sup_of_normal_left.mp (hh y hy)
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz; obtain ⟨c, rfl⟩ := hz
    have hc : scalar (Fin n) c⁻¹ * (h * y * h⁻¹) ∈ integralSubgroup (Fin n) 𝒪[F] := by
      rwa [← hzk, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hval1 : TauCeti.normalizedValuation F ((c⁻¹) ^ n * det y) = 1 := by
      rw [← show det (scalar (Fin n) c⁻¹ * (h * y * h⁻¹)) = (c⁻¹) ^ n * det y by
        rw [map_mul, map_mul, map_mul, det_scalar, Fintype.card_fin, map_inv,
          mul_right_comm (det h), mul_inv_cancel, one_mul]]
      exact normalizedValuation_det_of_mem_integral hc
    rw [map_mul, map_pow, normalizedValuation_det_of_mem_integral hy, mul_one] at hval1
    have hc_val : TauCeti.normalizedValuation F c = 1 := by
      have hadd := congrArg Multiplicative.toAdd hval1
      rw [toAdd_pow, map_inv, toAdd_inv, toAdd_one, smul_neg, nsmul_eq_mul, neg_eq_zero] at hadd
      exact Multiplicative.toAdd.injective
        ((mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr (by omega)))
    rw [← hzk]; refine (integralSubgroup (Fin n) 𝒪[F]).mul_mem ?_ hk
    simpa [scalar] using diag_mem_integral (fun _ ↦ c) (fun _ ↦ by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
        hc_val, toAdd_one, neg_zero]
      exact ⟨le_rfl, le_rfl⟩)
  rw [← normalizer_integralSubgroup hn, Subgroup.mem_normalizer_iff]; intro x
  refine ⟨fun hx ↦ hmem_of_conj g (fun y hy ↦ (hg y).mp (Subgroup.mem_sup_right hy)) hx,
    fun hgx ↦ ?_⟩
  have hx' := hmem_of_conj g⁻¹ (fun y hy ↦ by
    have hconj := (hg (g⁻¹ * y * g)).mpr
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at hconj
    simpa [inv_inv] using hconj (Subgroup.mem_sup_right hy)) hgx
  rwa [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at hx'

end NormalizerCalculation

end CompactOpenAndNormalizer

section IwasawaAndCoweights

section IwasawaDecomp

variable {F : Type*} [Field F] [ValuativeRel F]

private lemma permMatrix_mem_integral {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := F) σ ∈ integralSubgroup (Fin n) 𝒪[F] := by
  have hmem (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
      (TauCeti.permutationGL (k := F) τ : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    rw [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    split_ifs <;> [exact one_mem _; exact zero_mem _]
  exact ⟨hmem σ, by simpa [← map_inv] using hmem σ⁻¹⟩

private lemma blockEmbed_init_integral {n : ℕ} (k : GL (Fin n) F)
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    ∃ K' : GL (Fin (n + 1)) F, K' ∈ integralSubgroup (Fin (n + 1)) 𝒪[F] ∧
      (↑K'⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
        Matrix.of (fun i j ↦ Fin.lastCases (if j = Fin.last n then 1 else 0)
          (fun i' ↦ Fin.lastCases 0 (fun j' ↦ (↑k⁻¹ : Matrix (Fin n) (Fin n) F) i' j') j) i) := by
  let emb (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ Fin.lastCases (if j = Fin.last n then 1 else 0)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ M i' j') j) i
  have hemb_mul (A B : Matrix (Fin n) (Fin n) F) : emb A * emb B = emb (A * B) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
      simp [emb, Fin.castSucc_ne_last, Matrix.mul_apply]
  have hemb_one : emb 1 = 1 := by
    ext i j; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
      simp [emb, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _), Matrix.one_apply,
        Fin.castSucc_inj]
  have hmem_emb {M : Matrix (Fin n) (Fin n) F} (hM : ∀ i' j', M i' j' ∈ 𝒪[F]) (i j) :
      emb M i j ∈ 𝒪[F] := by
    refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases (by simp [emb])
      (fun j' ↦ by simpa [emb] using hM i' j') j) i
    simp only [emb, Matrix.of_apply, Fin.lastCases_last]
    split_ifs <;> [exact one_mem _; exact zero_mem _]
  exact ⟨⟨emb k, emb (↑k⁻¹ : Matrix (Fin n) (Fin n) F),
    by rw [hemb_mul, gl_mul_inv k, hemb_one], by rw [hemb_mul, gl_inv_mul k, hemb_one]⟩,
    ⟨hmem_emb hk.1, hmem_emb hk.2⟩, rfl⟩

private lemma elimRow_last {n : ℕ} (c : Fin n → F) (hc : ∀ i, c i ∈ 𝒪[F]) :
    ∃ R : GL (Fin (n + 1)) F, R ∈ integralSubgroup (Fin (n + 1)) 𝒪[F] ∧
      (R : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = Matrix.of fun i j ↦
        if i = j then 1 else if i = Fin.last n then Fin.lastCases 0 c j else 0 := by
  let mkMat (f : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = Fin.last n then Fin.lastCases 0 f j else 0
  have hmul (f g : Fin n → F) (hfg : ∀ j', f j' + g j' = 0) : mkMat f * mkMat g = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [mkMat, Fin.castSucc_ne_last]
    · simp only [mkMat, Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte,
        Ne.symm (Fin.castSucc_ne_last _)]
      rw [Finset.sum_eq_single j' (fun k _ hkj ↦ by simp [Fin.castSucc_inj.ne.mpr hkj]) (by simp)]
      simp [hfg j']
    · simp [mkMat, Fin.castSucc_ne_last]
    · simp only [mkMat, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
      rw [Finset.sum_eq_single i' (fun k _ hki ↦ by simp [hki.symm]) (by simp)]
      by_cases hij : i' = j' <;> simp [hij]
  have hmem {f : Fin n → F} (hf : ∀ j', f j' ∈ 𝒪[F]) (i j : Fin (n + 1)) :
      mkMat f i j ∈ 𝒪[F] := by
    dsimp [mkMat]; split_ifs
    · exact one_mem _
    · induction j using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact zero_mem _
      | cast j' => rw [Fin.lastCases_castSucc]; exact hf j'
    · exact zero_mem _
  exact ⟨⟨mkMat c, mkMat (-c), hmul c (-c) (fun _ ↦ add_neg_cancel _),
    hmul (-c) c (fun _ ↦ neg_add_cancel _)⟩, ⟨hmem hc, hmem (fun j' ↦ neg_mem (hc j'))⟩, rfl⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem exists_iwasawa_upper_aux :
    ∀ {n : ℕ} (g : GL (Fin n) F),
      ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) F, ∃ k ∈ integralSubgroup (Fin n) 𝒪[F], g = b * k
  | 0, g => ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim g (1 * 1)⟩
  | n + 1, g => by
    classical
    obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (n + 1) ↦ TauCeti.normalizedAbsoluteValue F
        ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j)) Finset.univ_nonempty
    have hj₀_ne : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j₀ ≠ 0 := fun h0 ↦ by
      have hrow (j : Fin (n + 1)) :
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j = 0 :=
        (TauCeti.normalizedAbsoluteValue F).eq_zero.mp <| nonpos_iff_eq_zero.mp <| by
          simpa [h0] using hj₀_max j (Finset.mem_univ j)
      have h1 := congrFun (congrFun (gl_mul_inv g) (Fin.last n)) (Fin.last n)
      simp [Matrix.mul_apply, hrow] at h1
    let σ := Equiv.swap (Fin.last n) j₀; let P : GL (Fin (n + 1)) F := TauCeti.permutationGL σ
    let g₁ : GL (Fin (n + 1)) F := g * P
    have hg₁ (i j) : (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j =
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i (σ j) :=
      TauCeti.coe_mul_permutationGL_apply g σ i j
    have hg₁_last :
        (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) (Fin.last n) ≠ 0 := by
      simpa [hg₁, σ] using hj₀_ne
    let c : Fin n → F := fun j' ↦
      -((g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j'.castSucc /
        (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) (Fin.last n))
    have hc_mem (j' : Fin n) : c j' ∈ 𝒪[F] := by
      refine neg_mem ?_; rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, map_div₀]
      refine (div_le_one ((TauCeti.normalizedAbsoluteValue F).pos hg₁_last)).mpr ?_
      rw [hg₁, hg₁]; simp only [σ, Equiv.swap_apply_left]
      exact hj₀_max (Equiv.swap (Fin.last n) j₀ j'.castSucc) (Finset.mem_univ _)
    obtain ⟨R, hR_mem, hR_eq⟩ := elimRow_last c hc_mem
    let g₂ : GL (Fin (n + 1)) F := g₁ * R
    have hg₂_last_col (j' : Fin n) :
        (g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j'.castSucc = 0 := by
      rw [Units.val_mul, hR_eq, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single j' (fun k _ hkj ↦ by simp [Fin.castSucc_inj.ne.mpr hkj]) (by simp),
        ite_eq_left rfl, mul_one, ite_eq_right fun h ↦ (Ne.symm (Fin.castSucc_ne_last j') h).elim]
      dsimp [c]; rw [mul_neg, mul_div_cancel₀ _ hg₁_last, add_neg_cancel]
    have hg₂inv_last_col (j' : Fin n) :
        (↑g₂⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j'.castSucc = 0 := by
      have h1 := congrFun (congrFun (gl_mul_inv g₂) (Fin.last n)) j'.castSucc
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j')),
        Fin.sum_univ_castSucc] at h1
      simp only [hg₂_last_col, zero_mul, Finset.sum_const_zero, zero_add] at h1
      have hg₂_nn :
          (g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) (Fin.last n) ≠ 0 := fun h0 ↦ by
        have h1' := congrFun (congrFun (gl_mul_inv g₂) (Fin.last n)) (Fin.last n)
        simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂_last_col, h0] at h1'
      exact (mul_eq_zero.mp h1).resolve_left hg₂_nn
    let g' : GL (Fin n) F :=
      ⟨Matrix.of fun i' j' ↦ (g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc j'.castSucc,
       Matrix.of fun i' j' ↦
         (↑g₂⁻¹ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc j'.castSucc,
       by ext i' j'; have h1 := congrFun (congrFun (gl_mul_inv g₂) i'.castSucc) j'.castSucc
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂inv_last_col, mul_zero, add_zero] at h1
          simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using h1,
       by ext i' j'; have h1 := congrFun (congrFun (gl_inv_mul g₂) i'.castSucc) j'.castSucc
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂_last_col, mul_zero, add_zero] at h1
          simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using h1⟩
    obtain ⟨b', hb'_mem, k', hk'_mem, hg'_eq⟩ := exists_iwasawa_upper_aux g'
    obtain ⟨K', hK'_mem, hK'inv_eq⟩ := blockEmbed_init_integral k' hk'_mem
    refine ⟨g₂ * K'⁻¹, TauCeti.UpperTriangularGroup.mem_iff.mpr fun i j hij ↦ ?_,
      K' * (R⁻¹ * P⁻¹), (integralSubgroup (Fin (n + 1)) 𝒪[F]).mul_mem hK'_mem
        ((integralSubgroup (Fin (n + 1)) 𝒪[F]).mul_mem
          ((integralSubgroup (Fin (n + 1)) 𝒪[F]).inv_mem hR_mem)
          ((integralSubgroup (Fin (n + 1)) 𝒪[F]).inv_mem (permMatrix_mem_integral σ))),
      by change g = (g * P * R * K'⁻¹) * (K' * (R⁻¹ * P⁻¹)); group⟩
    change ((g₂ * K'⁻¹ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j = 0
    rw [Units.val_mul, hK'inv_eq, Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j' => simp [hg₂_last_col, Fin.castSucc_ne_last]
    | cast i' =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (Fin.castSucc_lt_last i').not_gt
      | cast j' =>
        have hb'_eq : (g' : Matrix (Fin n) (Fin n) F) * (↑k'⁻¹ : Matrix (Fin n) (Fin n) F) =
            (b' : Matrix (Fin n) (Fin n) F) := by
          rw [hg'_eq, Units.val_mul, Matrix.mul_assoc, gl_mul_inv k', Matrix.mul_one]
        simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
          Fin.castSucc_ne_last, ↓reduceIte, mul_zero, add_zero]
        rw [show (∑ x : Fin n, (g₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc x.castSucc
            * (↑k'⁻¹ : Matrix (Fin n) (Fin n) F) x j') =
            ((g' : Matrix (Fin n) (Fin n) F) * (↑k'⁻¹ : Matrix (Fin n) (Fin n) F)) i' j'
            from rfl, hb'_eq]
        exact (TauCeti.UpperTriangularGroup.mem_iff.mp hb'_mem)
          (by simpa [Fin.castSucc_lt_castSucc_iff] using hij)

variable (F) in
/-- Iwasawa decomposition for `GL_n(F)`: every `g : GL (Fin n) F` factors as `b * k` with `b`
upper triangular and `k ∈ GL_n(𝒪[F])`. -/
theorem exists_iwasawa_upper (n : ℕ) (g : GL (Fin n) F) :
    ∃ b ∈ TauCeti.upperTriangularGroup (Fin n) F,
      ∃ k ∈ integralSubgroup (Fin n) 𝒪[F], g = b * k :=
  exists_iwasawa_upper_aux g

end IwasawaDecomp

section CoweightHom

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable (F) in
/-- The coweight homomorphism `B →* Multiplicative (Fin n → ℤ)` on the upper triangular Borel
subgroup, evaluating `normalizedValuation F` along the diagonal entries. -/
noncomputable def coweightHom (n : ℕ) :
    TauCeti.upperTriangularGroup (Fin n) F →* Multiplicative (Fin n → ℤ) where
  toFun b := Multiplicative.ofAdd fun i ↦
    Multiplicative.toAdd (TauCeti.normalizedValuation F (TauCeti.UpperTriangularGroup.diag b i))
  map_one' := by ext i; simp [map_one]
  map_mul' a b := by ext i; simp [map_mul]

/-- Pointwise evaluation of `Matrix.GeneralLinearGroup.coweightHom`. -/
theorem coweightHom_apply {n : ℕ} (b : TauCeti.upperTriangularGroup (Fin n) F) (i : Fin n) :
    Multiplicative.toAdd (coweightHom F n b) i =
      Multiplicative.toAdd
        (TauCeti.normalizedValuation F (TauCeti.UpperTriangularGroup.diag b i)) := by
  simp [coweightHom]

/-- Diagonal matrices with entries in `𝒪[F]` and unit determinant have trivial coweight, i.e.,
`GL_n(𝒪[F]) ∩ B ≤ ker (coweightHom F n)`. -/
theorem integralSubgroup_le_ker_coweightHom (n : ℕ) :
    (integralSubgroup (Fin n) 𝒪[F]).subgroupOf (TauCeti.upperTriangularGroup (Fin n) F) ≤
      (coweightHom F n).ker := by
  intro b hb; rw [Subgroup.mem_subgroupOf, mem_integralSubgroup_iff] at hb
  rw [MonoidHom.mem_ker, Multiplicative.ext_iff]; ext i
  rw [coweightHom_apply, toAdd_one, Pi.zero_apply]
  have hdiag : ((TauCeti.UpperTriangularGroup.diag b i : Fˣ) : F) ∈ 𝒪[F] := by
    rw [TauCeti.UpperTriangularGroup.diag_apply_val]; exact hb.1 i i
  have hinv_diag : ((↑(TauCeti.UpperTriangularGroup.diag b i)⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
    rw [show (TauCeti.UpperTriangularGroup.diag b i)⁻¹ =
      TauCeti.UpperTriangularGroup.diag b⁻¹ i from
      (MonoidHom.map_inv TauCeti.UpperTriangularGroup.diag b).symm ▸ rfl,
      TauCeti.UpperTriangularGroup.diag_apply_val]
    exact hb.2 i i
  rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg] at hdiag hinv_diag
  rw [map_inv, toAdd_inv] at hinv_diag; omega

end CoweightHom

end IwasawaAndCoweights

end Matrix.GeneralLinearGroup

namespace HeckeCosetModule

section DominantCoweights

/-- Left `S_n`-action on `Multiplicative (Fin n → ℤ)` by `(w • ν)_i = ν_{w⁻¹ i}`. -/
scoped instance instMulDistribMulActionPermMultiplicativePi (n : ℕ) :
    MulDistribMulAction (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) where
  smul w ν := Multiplicative.ofAdd ((Multiplicative.toAdd ν) ∘ ⇑w⁻¹)
  one_smul ν := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd ν) ∘ ⇑(1 : Equiv.Perm (Fin n))⁻¹) = ν; simp
  mul_smul w₁ w₂ ν := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd ν) ∘ ⇑(w₁ * w₂)⁻¹) =
      Multiplicative.ofAdd ((Multiplicative.toAdd ν) ∘ ⇑w₂⁻¹ ∘ ⇑w₁⁻¹)
    rw [_root_.mul_inv_rev]; rfl
  smul_mul _ _ _ := by ext i; rfl
  smul_one _ := by ext i; rfl

/-- Evaluation of the `Equiv.Perm (Fin n)` action on `Multiplicative (Fin n → ℤ)`. -/
@[scoped simp]
theorem perm_smul_multiplicative_apply {n : ℕ} (w : Equiv.Perm (Fin n))
    (ν : Multiplicative (Fin n → ℤ)) (i : Fin n) :
    Multiplicative.toAdd (w • ν) i = Multiplicative.toAdd ν (w⁻¹ i) := rfl

/-- The type of dominant coweights `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}` in `Multiplicative (Fin n → ℤ)`,
packaged as a wrapper so its dominance partial order never collides with pointwise order. -/
@[ext]
structure DominantCoweight (n : ℕ) where
  /-- The underlying coweight in `Multiplicative (Fin n → ℤ)`. -/
  val : Multiplicative (Fin n → ℤ)
  /-- Antitonicity `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}`. -/
  antitone : Antitone (Multiplicative.toAdd val)

/-- Coercion from `HeckeCosetModule.DominantCoweight n` to `Multiplicative (Fin n → ℤ)`. -/
instance instCoeDominantCoweight (n : ℕ) :
    CoeOut (DominantCoweight n) (Multiplicative (Fin n → ℤ)) where
  coe := DominantCoweight.val

/-- The subset `{lam : Multiplicative (Fin n → ℤ) | Antitone (Multiplicative.toAdd lam)}` of
dominant coweights for `HeckeCosetModule.orbitSumBasis` and `HeckeCosetModule.satakeAlgEquiv`. -/
def dominantCoweightSet (n : ℕ) : Set (Multiplicative (Fin n → ℤ)) :=
  {lam | Antitone (Multiplicative.toAdd lam)}

/-- Equivalence between `DominantCoweight n` and `dominantCoweightSet n`. -/
def dominantCoweightEquivSet (n : ℕ) : DominantCoweight n ≃ dominantCoweightSet n where
  toFun lam := ⟨lam.val, lam.antitone⟩
  invFun lam := ⟨lam.1, lam.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_Iic_succ {m : ℕ} (k : Fin m) (f : Fin (m + 1) → ℤ) :
    ∑ j ≤ k.succ, f j = (∑ j ≤ k.castSucc, f j) + f k.succ := by
  have hsub : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := Finset.ext fun x ↦ by
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]
    exact ⟨fun hx ↦ (lt_or_eq_of_le hx).elim (Or.inr ∘ Nat.le_of_lt_succ) Or.inl,
      fun h ↦ h.elim le_of_eq Nat.le_succ_of_le⟩
  rw [hsub, Finset.sum_insert (by simp [Fin.le_def]), add_comm]

private lemma sum_Iic_zero_eq {m : ℕ} (f : Fin (m + 1) → ℤ) :
    ∑ j ≤ (0 : Fin (m + 1)), f j = f 0 := by
  rw [show Finset.Iic (0 : Fin (m + 1)) = {0} from Finset.ext fun _ ↦ by simp,
    Finset.sum_singleton]

/-- Dominance partial order on `DominantCoweight n`: `μ ≤ λ` iff they have equal total sum and
every prefix sum `∑_{i ≤ r} μ_i ≤ ∑_{i ≤ r} λ_i`. -/
instance instPartialOrderDominantCoweight (n : ℕ) :
    PartialOrder (DominantCoweight n) where
  le μ lam :=
    (∑ i : Fin n, Multiplicative.toAdd μ.val i = ∑ i : Fin n, Multiplicative.toAdd lam.val i) ∧
      ∀ r : Fin n, ∑ i ≤ r, Multiplicative.toAdd μ.val i ≤
        ∑ i ≤ r, Multiplicative.toAdd lam.val i
  le_refl _ := ⟨rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun r ↦ le_trans (hab.2 r) (hbc.2 r)⟩
  le_antisymm a b hab hba :=
      DominantCoweight.ext <| Multiplicative.toAdd.injective <| funext fun i ↦ by
    have heq (r : Fin n) :
        ∑ j ≤ r, Multiplicative.toAdd a.val j = ∑ j ≤ r, Multiplicative.toAdd b.val j :=
      le_antisymm (hab.2 r) (hba.2 r)
    rcases n with _ | m
    · exact i.elim0
    · induction i using Fin.induction with
      | zero => simpa [sum_Iic_zero_eq] using heq 0
      | succ k _ =>
        have hsucc := heq k.succ; rw [sum_Iic_succ, sum_Iic_succ, heq k.castSucc] at hsucc
        linarith

/-- Characterization of dominance `μ ≤ lam` on `DominantCoweight n`. -/
theorem dominantCoweight_le_iff {n : ℕ} {μ lam : DominantCoweight n} :
    μ ≤ lam ↔
      (∑ i : Fin n, Multiplicative.toAdd μ.val i = ∑ i : Fin n, Multiplicative.toAdd lam.val i) ∧
        ∀ r : Fin n, ∑ i ≤ r, Multiplicative.toAdd μ.val i ≤
          ∑ i ≤ r, Multiplicative.toAdd lam.val i := Iff.rfl

/-- Dominance partial order transported to `dominantCoweightSet n` (explicit `def` so it
never conflicts with `Subtype.partialOrder` on `Set (Multiplicative (Fin n → ℤ))`). -/
@[instance_reducible]
def dominancePartialOrder (n : ℕ) : PartialOrder (dominantCoweightSet n) :=
  PartialOrder.lift (fun x : dominantCoweightSet n ↦ (dominantCoweightEquivSet n).symm x)
    (dominantCoweightEquivSet n).symm.injective

/-- Every `S_n`-orbit in `Multiplicative (Fin n → ℤ)` contains a unique dominant coweight. -/
theorem existsUnique_perm_smul_eq_of_dominant (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    ∃! lam : DominantCoweight n, ∃ w : Equiv.Perm (Fin n), w • lam.val = ν := by
  let f : Fin n → ℤ := Multiplicative.toAdd ν
  refine ⟨⟨Multiplicative.ofAdd (f ∘ Tuple.sortDesc f), Tuple.antitone_sortDesc f⟩,
    ⟨Tuple.sortDesc f, by ext i; simp [f]⟩, fun μ ⟨w, hw⟩ ↦ ?_⟩
  apply DominantCoweight.ext; apply Multiplicative.toAdd.injective
  have hμ : (Multiplicative.toAdd μ.val : Fin n → ℤ) = f ∘ w := by
    ext i; simpa [f] using
      congrArg (fun x : Multiplicative (Fin n → ℤ) ↦ Multiplicative.toAdd x (w i)) hw
  rw [hμ]; exact Tuple.unique_antitone (hμ ▸ μ.antitone) (Tuple.antitone_sortDesc f)

/-- Every `S_n`-orbit in `Multiplicative (Fin n → ℤ)` meets `dominantCoweightSet n` uniquely. -/
theorem existsUnique_perm_smul_eq_of_dominantSet (n : ℕ) (ν : Multiplicative (Fin n → ℤ)) :
    ∃! lam : dominantCoweightSet n,
      ∃ w : Equiv.Perm (Fin n), w • (lam : Multiplicative (Fin n → ℤ)) = ν := by
  obtain ⟨lam, hlam, huniq⟩ := existsUnique_perm_smul_eq_of_dominant n ν
  exact ⟨dominantCoweightEquivSet n lam, hlam,
    fun μ hμ ↦ (dominantCoweightEquivSet n).symm.injective (huniq _ hμ)⟩

/-- For every dominant coweight `lam : DominantCoweight n`, the set `{μ | μ ≤ lam}` is finite. -/
theorem finite_dominantCoweight_le {n : ℕ} (lam : DominantCoweight n) :
    {μ : DominantCoweight n | μ ≤ lam}.Finite := by
  rcases n with _ | m
  · exact (Set.finite_singleton lam).subset fun μ _ ↦
      DominantCoweight.ext (Multiplicative.toAdd.injective (Subsingleton.elim _ _))
  · let a0 := Multiplicative.toAdd lam.val (Fin.last m); let b0 := Multiplicative.toAdd lam.val 0
    have hbounds (μ : DominantCoweight (m + 1)) (hμ : μ ≤ lam) (i : Fin (m + 1)) :
        a0 ≤ Multiplicative.toAdd μ.val i ∧ Multiplicative.toAdd μ.val i ≤ b0 := by
      rw [dominantCoweight_le_iff] at hμ
      have h0 := hμ.2 0; rw [sum_Iic_zero_eq, sum_Iic_zero_eq] at h0
      refine ⟨?_, le_trans (μ.antitone (Fin.zero_le i)) h0⟩
      have hle_last := μ.antitone (Fin.le_last i)
      rcases m with _ | m'
      · have heq := hμ.1; rw [Subsingleton.elim (α := Fin 1) i 0]
        change Multiplicative.toAdd lam.val (Fin.last 0) ≤ Multiplicative.toAdd μ.val 0
        simpa using heq.symm.le
      · have htot := hμ.1; have hprev := hμ.2 (Fin.castSucc (Fin.last m'))
        have hsplit (f : Fin (m' + 2) → ℤ) : ∑ j : Fin (m' + 2), f j =
            (∑ j ≤ Fin.castSucc (Fin.last m'), f j) + f (Fin.last (m' + 1)) := by
          rw [← Finset.Iic_top, show (⊤ : Fin (m' + 2)) = (Fin.last m').succ from rfl,
            sum_Iic_succ]; rfl
        rw [hsplit, hsplit] at htot; exact le_trans (by dsimp [a0]; linarith) hle_last
    have hfin_box : {f : Fin (m + 1) → ℤ | ∀ i, a0 ≤ f i ∧ f i ≤ b0}.Finite := by
      rw [show {f : Fin (m + 1) → ℤ | ∀ i, a0 ≤ f i ∧ f i ≤ b0} =
          Set.univ.pi fun _ ↦ Set.Icc a0 b0 by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]]
      exact Set.Finite.pi fun _ ↦ Set.finite_Icc a0 b0
    exact Set.Finite.of_finite_image (hfin_box.subset fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hbounds μ hμ)
      (fun _ _ _ _ hab ↦ DominantCoweight.ext (Multiplicative.toAdd.injective hab))

/-- Characterization of dominance on `dominantCoweightSet n` under `dominancePartialOrder n`. -/
theorem dominancePartialOrder_le_iff {n : ℕ} {μ lam : dominantCoweightSet n} :
    @LE.le _ (dominancePartialOrder n).toLE μ lam ↔
      (dominantCoweightEquivSet n).symm μ ≤ (dominantCoweightEquivSet n).symm lam := Iff.rfl

/-- Finiteness of lower dominance intervals `{μ | μ ≤ lam}` under `dominancePartialOrder n`. -/
theorem finite_dominantCoweightSet_le {n : ℕ} (lam : dominantCoweightSet n) :
    {μ : dominantCoweightSet n | @LE.le _ (dominancePartialOrder n).toLE μ lam}.Finite := by
  refine Set.Finite.of_finite_image ((finite_dominantCoweight_le
      ((dominantCoweightEquivSet n).symm lam)).subset ?_)
    (dominantCoweightEquivSet n).symm.injective.injOn
  rintro _ ⟨μ, hμ, rfl⟩; exact dominancePartialOrder_le_iff.mp hμ

end DominantCoweights

end HeckeCosetModule

namespace Matrix.GeneralLinearGroup

section CartanAndTriangularity

section CartanDiag

variable {F : Type*} [Field F]

/-- Diagonal Cartan matrix `π^λ := diag(π^{λ_0}, ..., π^{λ_{n-1}})` in `GL (Fin n) F`. -/
def cartanDiag {n : ℕ} (π : Fˣ) (lam : Multiplicative (Fin n → ℤ)) : GL (Fin n) F :=
  TauCeti.diagGL fun i ↦ π ^ (Multiplicative.toAdd lam i)

/-- Entry formula for `Matrix.GeneralLinearGroup.cartanDiag`. -/
@[simp, grind =]
theorem coe_cartanDiag {n : ℕ} (π : Fˣ) (lam : Multiplicative (Fin n → ℤ)) :
    (cartanDiag π lam : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal fun i ↦ (π : F) ^ (Multiplicative.toAdd lam i) := by
  ext i j; simp [cartanDiag, Matrix.diagonal_apply]

/-- Multiplicativity of `cartanDiag` in the coweight argument. -/
@[simp]
theorem cartanDiag_mul {n : ℕ} (π : Fˣ) (lam μ : Multiplicative (Fin n → ℤ)) :
    cartanDiag π (lam * μ) = cartanDiag π lam * cartanDiag π μ := by
  ext i j; simp only [coe_cartanDiag, Units.val_mul, Matrix.diagonal_mul_diagonal, toAdd_mul,
    Pi.add_apply, zpow_add₀ π.ne_zero]

/-- Identity law for `cartanDiag`. -/
@[simp]
theorem cartanDiag_one {n : ℕ} (π : Fˣ) : cartanDiag (n := n) π 1 = 1 := by
  ext i j; simp [cartanDiag]

/-- Inverse law for `cartanDiag`. -/
@[simp]
theorem cartanDiag_inv {n : ℕ} (π : Fˣ) (lam : Multiplicative (Fin n → ℤ)) :
    (cartanDiag π lam)⁻¹ = cartanDiag π lam⁻¹ :=
  mul_eq_one_iff_inv_eq.mp (by rw [← cartanDiag_mul, mul_inv_cancel, cartanDiag_one])

end CartanDiag

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma exists_common_denom {n : ℕ} (g : GL (Fin n) F) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    ∃ m : ℕ, ∀ i j : Fin n, ((π : F) ^ m) * (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  classical
  have hπ_val := (TauCeti.isUniformizer_def π).mp hπ
  have h_one (i j : Fin n) :
      ∃ m : ℕ, ((π : F) ^ m) * (g : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
    by_cases hij : (g : Matrix (Fin n) (Fin n) F) i j = 0
    · exact ⟨0, by simp [hij]⟩
    · let u := Units.mk0 ((g : Matrix (Fin n) (Fin n) F) i j) hij
      let k := Multiplicative.toAdd (TauCeti.normalizedValuation F u)
      refine ⟨(-k).toNat, ?_⟩
      have hne : ((π : F) ^ (-k).toNat) * (u : F) ≠ 0 := mul_ne_zero (pow_ne_zero _ π.ne_zero) hij
      change (Units.mk0 (((π : F) ^ (-k).toNat) * (u : F)) hne : F) ∈ 𝒪[F]
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        show Units.mk0 (((π : F) ^ (-k).toNat) * (u : F)) hne = π ^ (-k).toNat * u from
          Units.ext rfl,
        map_mul, toAdd_mul, map_pow, toAdd_pow, hπ_val, toAdd_ofAdd, nsmul_eq_mul, _root_.mul_one]
      change 0 ≤ ((-k).toNat : ℤ) + k; omega
  choose m hm using h_one
  refine ⟨Finset.univ.sup (fun p : Fin n × Fin n ↦ m p.1 p.2), fun i j ↦ ?_⟩
  have hle := Finset.le_sup (f := fun p : Fin n × Fin n ↦ m p.1 p.2) (Finset.mem_univ (i, j))
  rw [show ((π : F) ^ Finset.univ.sup (fun p : Fin n × Fin n ↦ m p.1 p.2)) *
      (g : Matrix (Fin n) (Fin n) F) i j =
      (π : F) ^ (Finset.univ.sup (fun p : Fin n × Fin n ↦ m p.1 p.2) - m i j) *
        (((π : F) ^ m i j) * (g : Matrix (Fin n) (Fin n) F) i j) by
      rw [← _root_.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hπ_val, toAdd_ofAdd]; omega
  exact (𝒪[F]).mul_mem ((𝒪[F]).pow_mem hπ_int _) (hm i j)

private lemma exists_unit_mul_zpow_of_ne_zero {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (x : Fˣ) :
    ∃ u : 𝒪[F]ˣ, (x : F) = (u : F) *
      (π : F) ^ (Multiplicative.toAdd (TauCeti.normalizedValuation F x)) := by
  let k := Multiplicative.toAdd (TauCeti.normalizedValuation F x); let uF : Fˣ := x * (π ^ k)⁻¹
  have huF_val : TauCeti.normalizedValuation F uF = 1 := Multiplicative.toAdd.injective (by
    dsimp [uF]; rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
    exact add_neg_cancel _)
  have huF_int : (uF : F) ∈ 𝒪[F] ∧ (↑uF⁻¹ : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv, huF_val,
      toAdd_one, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  let u : 𝒪[F]ˣ := ⟨⟨(uF : F), huF_int.1⟩, ⟨(↑uF⁻¹ : F), huF_int.2⟩,
    Subtype.ext (Units.mul_inv uF), Subtype.ext (Units.inv_mul uF)⟩
  have hback : (x : F) = (uF : F) * ((π ^ k : Fˣ) : F) := by
    rw [← Units.val_mul]; exact congrArg Units.val (by simp [uF])
  exact ⟨u, by simpa [u, Units.val_zpow_eq_zpow_val] using hback⟩

private lemma addVal_eq_toNat_normalizedValuation {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {ϖ : 𝒪[F]} (hϖ_irr : Irreducible ϖ)
    (hϖ_eq : (ϖ : F) = (π : F)) (u : 𝒪[F]) (x : Fˣ) (hx : (u : F) = (x : F)) :
    _root_.IsDiscreteValuationRing.addVal 𝒪[F] u =
      ((Multiplicative.toAdd (TauCeti.normalizedValuation F x)).toNat : ℕ∞) := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_mul_zpow_of_ne_zero hπ x
  have hnn : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation F x) := by
    rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, ← hx]; exact u.2
  have hu_eq : u =
      (u₀ : 𝒪[F]) * ϖ ^ (Multiplicative.toAdd (TauCeti.normalizedValuation F x)).toNat :=
    Subtype.ext (by
      change (u : F) = ((u₀ : 𝒪[F]) : F) * (ϖ : F) ^ _
      rw [hx, hu₀, hϖ_eq, ← zpow_natCast, Int.toNat_of_nonneg hnn])
  rw [hu_eq, (_root_.IsDiscreteValuationRing.addVal 𝒪[F]).map_mul,
    AddValuation.map_eq_zero_of_isUnit (fun _ ↦ bot_le) u₀.isUnit, zero_add,
    _root_.IsDiscreteValuationRing.addVal_pow,
    _root_.IsDiscreteValuationRing.addVal_uniformizer hϖ_irr, nsmul_eq_mul, _root_.mul_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma integral_mat_of_mem {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    ∃ K0 : Matrix (Fin n) (Fin n) 𝒪[F],
      IsUnit K0.det ∧ K0.map (algebraMap 𝒪[F] F) = (k : Matrix (Fin n) (Fin n) F) := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  refine ⟨k0, (Matrix.isUnit_iff_isUnit_det _).mp k0.isUnit, ?_⟩
  ext i j; exact equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma mat_unit_integral_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪[F])
    (hM : IsUnit M.det) :
    (equivIntegralSubgroup (Fin n) 𝒪[F] (Matrix.nonsingInvUnit M hM)).1⁻¹ ∈
      integralSubgroup (Fin n) 𝒪[F] ∧
    ((equivIntegralSubgroup (Fin n) 𝒪[F] (Matrix.nonsingInvUnit M hM)).1 :
      Matrix (Fin n) (Fin n) F) = M.map (algebraMap 𝒪[F] F) := by
  refine ⟨(integralSubgroup (Fin n) 𝒪[F]).inv_mem
    (equivIntegralSubgroup (Fin n) 𝒪[F] (Matrix.nonsingInvUnit M hM)).2, ?_⟩
  ext i j; exact equivIntegralSubgroup_apply_val (n := Fin n) (O := 𝒪[F]) _ i j

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma revPerm_conj_diagonal {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R) :
    ((TauCeti.permutationGL (k := R) Fin.revPerm : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
      Matrix.diagonal (fun i ↦ d (Fin.rev i)) *
      (((TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) = Matrix.diagonal d := by
  have hW : ((TauCeti.permutationGL (k := R) Fin.revPerm : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Fin.revPerm.permMatrix R := by
    rw [TauCeti.permutationGL_coe]; rfl
  have hWi : (((TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = Fin.revPerm.permMatrix R := by
    rw [show (TauCeti.permutationGL (k := R) Fin.revPerm)⁻¹ =
      TauCeti.permutationGL (k := R) Fin.revPerm⁻¹ from
      (MonoidHom.map_inv (TauCeti.permutationGL (k := R)) Fin.revPerm).symm,
      TauCeti.permutationGL_coe, inv_inv]
  rw [hW, hWi]; ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.diagonal_apply]
  have h1 (x : Fin n) : (∑ k : Fin n, (if Fin.revPerm i = k then (1 : R) else 0) *
      (if k = x then d (Fin.rev k) else 0)) =
      if x = Fin.rev i then d (Fin.rev (Fin.rev i)) else 0 := by
    rw [Finset.sum_eq_single (Fin.rev i) (fun k _ hk ↦ by simp [Fin.revPerm, eq_comm, hk])
      (by simp)]
    by_cases hx : x = Fin.rev i <;> simp [Fin.revPerm, hx, eq_comm]
  simp_rw [h1]
  rw [Finset.sum_eq_single (Fin.rev i) (fun x _ hx ↦ by simp [hx]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp [Fin.rev_rev, show Fin.revPerm (Fin.rev i) = i from Fin.rev_rev i]
  · simp [hij]

/-- **Cartan Decomposition for `GL_n(F)`**: for any uniformizer `π`, every `g : GL (Fin n) F`
lies in `K₀ * cartanDiag π lam.val * K₀` for some dominant coweight `lam`. -/
theorem exists_cartan_decomp {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (g : GL (Fin n) F) :
    ∃ (lam : HeckeCosetModule.DominantCoweight n),
      g ∈ DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) := by
  obtain ⟨m, hm⟩ := exists_common_denom g hπ
  let A : Matrix (Fin n) (Fin n) 𝒪[F] :=
    Matrix.of fun i j ↦ ⟨((π : F) ^ m) * (g : Matrix (Fin n) (Fin n) F) i j, hm i j⟩
  obtain ⟨L0, Q0, s, hL0, hQ0, hs_dvd, hSNF⟩ :=
    Matrix.exists_smith_normal_form_of_isDiscreteValuationRing A
  have hAe : A.map (algebraMap 𝒪[F] F) = ((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F) := rfl
  have hdetA : A.det ≠ 0 := fun h0 ↦ by
    have hAmap : (A.map (algebraMap 𝒪[F] F)).det =
        ((π : F) ^ m) ^ n * (g : Matrix (Fin n) (Fin n) F).det := by
      rw [hAe, Matrix.det_smul, Fintype.card_fin]
    rw [show (A.map (algebraMap 𝒪[F] F)).det = 0 by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]] at hAmap
    exact absurd hAmap.symm
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ π.ne_zero)) (det g).ne_zero)
  have hs_nz (i : Fin n) : (s i : F) ≠ 0 := fun hi ↦ by
    have hdet_eq : L0.det * A.det * Q0.det = ∏ j : Fin n, s j := by
      simpa [Matrix.det_mul, Matrix.det_diagonal] using congrArg Matrix.det hSNF
    exact mul_ne_zero (mul_ne_zero hL0.ne_zero hdetA) hQ0.ne_zero
      (hdet_eq.trans (Finset.prod_eq_zero (Finset.mem_univ i) (Subtype.ext hi)))
  let s_u (i : Fin n) : Fˣ := Units.mk0 (s i : F) (hs_nz i)
  let lam : HeckeCosetModule.DominantCoweight n := ⟨Multiplicative.ofAdd (fun i ↦
    Multiplicative.toAdd (TauCeti.normalizedValuation F (s_u (Fin.rev i))) - (m : ℤ)),
    fun _ _ hij ↦ sub_le_sub_right ((TauCeti.dvd_iff_toAdd_normalizedValuation_le
      (hs_nz _) (hs_nz _)).mp (hs_dvd (Fin.rev_le_rev.mpr hij))) _⟩
  choose u_rev hu_rev using fun i : Fin n ↦ exists_unit_mul_zpow_of_ne_zero hπ (s_u i)
  let uF (i : Fin n) : Fˣ := Units.map (algebraMap 𝒪[F] F).toMonoidHom (u_rev i)
  let U_diag : GL (Fin n) F := TauCeti.diagGL uF
  have hU_mem : U_diag ∈ integralSubgroup (Fin n) 𝒪[F] :=
    diag_mem_integral uF fun i ↦ ⟨(u_rev i).1.2, (u_rev i)⁻¹.1.2⟩
  let W₀ : GL (Fin n) F := TauCeti.permutationGL Fin.revPerm
  let Lgl := (equivIntegralSubgroup (Fin n) 𝒪[F] (Matrix.nonsingInvUnit L0 hL0)).1
  let Qgl := (equivIntegralSubgroup (Fin n) 𝒪[F] (Matrix.nonsingInvUnit Q0 hQ0)).1
  obtain ⟨hLgl_inv, hLgl_map⟩ := mat_unit_integral_inv L0 hL0
  obtain ⟨hQgl_inv, hQgl_map⟩ := mat_unit_integral_inv Q0 hQ0
  have hSNF_F : (Lgl : Matrix (Fin n) (Fin n) F) *
      (((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F)) *
      (Qgl : Matrix (Fin n) (Fin n) F) = Matrix.diagonal (fun i ↦ (s i : F)) := by
    have hmap := congrArg (Matrix.map · (algebraMap 𝒪[F] F)) hSNF
    rw [Matrix.map_mul, Matrix.map_mul, ← hLgl_map, ← hQgl_map, hAe] at hmap
    exact hmap.trans (by ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> rfl)
  have hdiag_eq : Matrix.diagonal (fun i ↦ (s i : F)) =
      (U_diag : Matrix (Fin n) (Fin n) F) *
        ((W₀ * cartanDiag π lam.val * W₀⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        (Matrix.diagonal (fun _ : Fin n ↦ (π : F) ^ m)) := by
    dsimp only [cartanDiag]
    rw [TauCeti.permutationGL_mul_diagGL_mul_inv Fin.revPerm _]; ext i j
    simp only [Matrix.diagonal_apply, Matrix.mul_diagonal, U_diag, TauCeti.diagGL_coe]
    split_ifs with hij
    · subst hij
      have hlam_i : (π : F) ^ (Multiplicative.toAdd lam.val (Fin.revPerm⁻¹ i)) * (π : F) ^ m =
          (π : F) ^ (Multiplicative.toAdd (TauCeti.normalizedValuation F (s_u i))) := by
        rw [show Fin.revPerm⁻¹ i = Fin.rev i from rfl]
        simp only [lam, toAdd_ofAdd]; rw [← zpow_natCast, ← zpow_add₀ π.ne_zero, Fin.rev_rev]
        congr 1; omega
      rw [Units.val_zpow_eq_zpow_val, _root_.mul_assoc, hlam_i]
      exact hu_rev i
    · simp
  refine ⟨lam, DoubleCoset.mem_doubleCoset.mpr ⟨Lgl⁻¹ * U_diag * W₀,
    (integralSubgroup (Fin n) 𝒪[F]).mul_mem ((integralSubgroup (Fin n) 𝒪[F]).mul_mem
      hLgl_inv hU_mem) (permMatrix_mem_integral Fin.revPerm), W₀⁻¹ * Qgl⁻¹,
    (integralSubgroup (Fin n) 𝒪[F]).mul_mem
      ((integralSubgroup (Fin n) 𝒪[F]).inv_mem (permMatrix_mem_integral Fin.revPerm)) hQgl_inv,
    Units.ext ?_⟩⟩
  have hmain : (Lgl : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) *
      (Qgl : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun _ : Fin n ↦ (π : F) ^ m) =
      (U_diag : Matrix (Fin n) (Fin n) F) *
        ((W₀ * cartanDiag π lam.val * W₀⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun _ : Fin n ↦ (π : F) ^ m) := by
    rw [show (Lgl : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) *
        (Qgl : Matrix (Fin n) (Fin n) F) * Matrix.diagonal (fun _ : Fin n ↦ (π : F) ^ m) =
        (Lgl : Matrix (Fin n) (Fin n) F) *
          (((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F)) * (Qgl : Matrix (Fin n) (Fin n) F) by
        ext i j; simp [Matrix.mul_diagonal, mul_comm], hSNF_F, hdiag_eq]
  have hcancel : (Lgl : Matrix (Fin n) (Fin n) F) * (g : Matrix (Fin n) (Fin n) F) *
      (Qgl : Matrix (Fin n) (Fin n) F) = (U_diag : Matrix (Fin n) (Fin n) F) *
        ((W₀ * cartanDiag π lam.val * W₀⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
    simpa [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, pow_ne_zero m π.ne_zero] using
      congrArg (· * Matrix.diagonal (fun _ : Fin n ↦ ((π : F) ^ m)⁻¹)) hmain
  simpa [Matrix.mul_assoc, Units.val_mul, gl_inv_mul Lgl, gl_mul_inv Qgl] using
    congrArg (fun M ↦ (↑Lgl⁻¹ : Matrix (Fin n) (Fin n) F) * M *
      (↑Qgl⁻¹ : Matrix (Fin n) (Fin n) F)) hcancel

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma exists_shift_integral_diagonal {n : ℕ} {π : Fˣ} (ϖ : 𝒪[F])
    (hϖ_eq : (ϖ : F) = (π : F)) (m : ℕ) {lam : Multiplicative (Fin n → ℤ)}
    (hm : ∀ i, 0 ≤ Multiplicative.toAdd lam i + (m : ℤ)) :
    ∃ d : Fin n → 𝒪[F], (∀ i, (d i : F) = (π : F) ^ (Multiplicative.toAdd lam i + (m : ℤ))) ∧
      (Matrix.diagonal d).map (algebraMap 𝒪[F] F) =
        ((π : F) ^ m) • (cartanDiag π lam : Matrix (Fin n) (Fin n) F) := by
  have hpow_int (i : Fin n) : (π : F) ^ (Multiplicative.toAdd lam i + (m : ℤ)) ∈ 𝒪[F] := by
    rw [← show (π : F) ^ (((Multiplicative.toAdd lam i + (m : ℤ)).toNat : ℕ) : ℤ) = _ from
      congrArg ((π : F) ^ ·) (Int.toNat_of_nonneg (hm i)), zpow_natCast]
    exact (𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) _
  refine ⟨fun i ↦ ⟨_, hpow_int i⟩, fun _ ↦ rfl, ?_⟩
  ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    coe_cartanDiag]
  split_ifs with hij
  · subst hij; change (π : F) ^ (Multiplicative.toAdd lam i + (m : ℤ)) =
      (π : F) ^ m * (π : F) ^ (Multiplicative.toAdd lam i)
    rw [← zpow_natCast, ← zpow_add₀ π.ne_zero]; congr 1; omega
  · simp

private lemma addVal_prefix_eq_of_mem_doubleCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ϖ : 𝒪[F]) (hϖ_irr : Irreducible ϖ)
    (hϖ_eq : (ϖ : F) = (π : F)) {lam : HeckeCosetModule.DominantCoweight n}
    {g : GL (Fin n) F}
    (hg : g ∈ DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]))
    {m : ℕ} (hm : ∀ i, 0 ≤ Multiplicative.toAdd lam.val i + (m : ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) 𝒪[F],
      M.map (algebraMap 𝒪[F] F) = ((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F) ∧
      ∀ (k : ℕ) (hk : k ≤ n),
        (∃ f₁ g₁ : Fin k → Fin n,
          _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix f₁ g₁).det =
            (∑ i : Fin k, ((Multiplicative.toAdd lam.val
              (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞)) ∧
        ∀ f₁ g₁ : Fin k → Fin n,
          (∑ i : Fin k, ((Multiplicative.toAdd lam.val
            (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞) ≤
              _root_.IsDiscreteValuationRing.addVal 𝒪[F] (M.submatrix f₁ g₁).det := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hdiag⟩ := DoubleCoset.mem_doubleCoset.mp hg
  obtain ⟨K₁, hK₁, hK₁m⟩ := integral_mat_of_mem hk₁
  obtain ⟨K₂, hK₂, hK₂m⟩ := integral_mat_of_mem hk₂
  obtain ⟨d, hd_val, hd_mat⟩ := exists_shift_integral_diagonal ϖ hϖ_eq m hm
  let Wgl : GL (Fin n) 𝒪[F] := TauCeti.permutationGL (k := 𝒪[F]) Fin.revPerm
  let d_rev : Fin n → 𝒪[F] := fun i ↦ d (Fin.rev i)
  let M : Matrix (Fin n) (Fin n) 𝒪[F] := K₁ * Matrix.diagonal d * K₂
  have hM_O : M = K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]) * Matrix.diagonal d_rev *
      (↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂ := by
    have hconj := revPerm_conj_diagonal (R := 𝒪[F]) d
    change K₁ * Matrix.diagonal d * K₂ = _
    rw [← hconj]; simp only [Matrix.mul_assoc]; rfl
  have hM_map : M.map (algebraMap 𝒪[F] F) = ((π : F) ^ m) • (g : Matrix (Fin n) (Fin n) F) := by
    rw [Matrix.map_mul, Matrix.map_mul, hd_mat, hK₁m, hK₂m,
      congrArg (fun X : GL (Fin n) F ↦ (X : Matrix (Fin n) (Fin n) F)) hdiag]
    simp only [Units.val_mul, Matrix.mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hKW_det : IsUnit (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F])).det :=
    Matrix.det_mul K₁ _ ▸ hK₁.mul ((Matrix.isUnit_iff_isUnit_det _).mp Wgl.isUnit)
  have hWK_det : IsUnit ((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂).det :=
    Matrix.det_mul _ K₂ ▸ ((Matrix.isUnit_iff_isUnit_det _).mp Wgl⁻¹.isUnit).mul hK₂
  let L := (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]))⁻¹
  let Q := ((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂)⁻¹
  have hL_unit : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hKW_det))
  have hQ_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hWK_det))
  have hsnf_eq : L * M * Q = Matrix.diagonal d_rev := by
    calc L * M * Q =
        (L * (K₁ * (Wgl : Matrix (Fin n) (Fin n) 𝒪[F]))) * Matrix.diagonal d_rev *
          (((↑Wgl⁻¹ : Matrix (Fin n) (Fin n) 𝒪[F]) * K₂) * Q) := by
          rw [hM_O]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d_rev := by
          rw [Matrix.nonsing_inv_mul _ hKW_det, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hWK_det, Matrix.mul_one]
  have hv_d (i : Fin n) : _root_.IsDiscreteValuationRing.addVal 𝒪[F] (d_rev i) =
      ((Multiplicative.toAdd lam.val (Fin.rev i) + m).toNat : ℕ∞) := by
    have hx := addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq (d_rev i)
      (π ^ (Multiplicative.toAdd lam.val (Fin.rev i) + m)) (by simp [d_rev, hd_val])
    rwa [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one] at hx
  have hd_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → d_rev i ∣ d_rev j := fun i j hij ↦ by
    rw [← _root_.IsDiscreteValuationRing.addVal_le_iff_dvd, hv_d i, hv_d j]
    exact Nat.cast_le.mpr (by have := lam.antitone (Fin.rev_le_rev.mpr hij); omega)
  have hv_sum (k : ℕ) (hk : k ≤ n) :
      (TauCeti.prefixSum k fun i ↦ _root_.IsDiscreteValuationRing.addVal 𝒪[F] (d_rev i)) =
        (∑ i : Fin k,
          ((Multiplicative.toAdd lam.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℕ∞) := by
    rw [TauCeti.prefixSum_eq_sum_castLE hk]; exact Finset.sum_congr rfl fun i _ ↦ hv_d _
  refine ⟨M, hM_map, fun k hk ↦ ⟨?_, fun f₁ g₁ ↦ ?_⟩⟩
  · obtain ⟨f₁, g₁, hfg⟩ :=
      Matrix.exists_valuation_det_submatrix_eq_prefixSum_of_mul_mul_eq_diagonal
        (v := _root_.IsDiscreteValuationRing.addVal 𝒪[F]) (fun _ ↦ bot_le)
        hL_unit hQ_unit hd_dvd hsnf_eq hk
    exact ⟨f₁, g₁, hfg.trans (hv_sum k hk)⟩
  · rw [← hv_sum k hk]
    exact Matrix.prefixSum_le_valuation_det_submatrix_of_mul_mul_eq_diagonal
      (v := _root_.IsDiscreteValuationRing.addVal 𝒪[F]) (fun _ ↦ bot_le)
      hL_unit hQ_unit hd_dvd hsnf_eq hk f₁ g₁

/-- **Disjointness of Cartan Double Cosets**: for dominant coweights `μ, lam` and a uniformizer
`π`, `K₀ π^μ K₀ = K₀ π^lam K₀` iff `μ = lam`. -/
theorem cartan_eq_iff {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    {μ lam : HeckeCosetModule.DominantCoweight n} :
    DoubleCoset.doubleCoset (cartanDiag π μ.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) =
      DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) ↔ μ = lam := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmem : (cartanDiag π μ.val : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
    hEq ▸ DoubleCoset.mem_doubleCoset_self _ _ _
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  let fsup (i : Fin n) : ℕ :=
    max (-Multiplicative.toAdd μ.val i).toNat (-Multiplicative.toAdd lam.val i).toNat
  let m : ℕ := Finset.univ.sup fsup
  have hmμ (i : Fin n) : 0 ≤ Multiplicative.toAdd μ.val i + (m : ℤ) := by
    have := le_trans (le_max_left _ _) (Finset.le_sup (f := fsup) (Finset.mem_univ i)); omega
  have hmlam (i : Fin n) : 0 ≤ Multiplicative.toAdd lam.val i + (m : ℤ) := by
    have := le_trans (le_max_right _ _) (Finset.le_sup (f := fsup) (Finset.mem_univ i)); omega
  obtain ⟨M₁, hM₁_map, hprefix_μ⟩ := addVal_prefix_eq_of_mem_doubleCoset hπ ϖ hϖ_irr hϖ_eq
    (DoubleCoset.mem_doubleCoset_self _ _ _) hmμ
  obtain ⟨M₂, hM₂_map, hprefix_lam⟩ := addVal_prefix_eq_of_mem_doubleCoset hπ ϖ hϖ_irr hϖ_eq
    hmem hmlam
  obtain rfl : M₁ = M₂ := Matrix.map_injective (FaithfulSMul.algebraMap_injective 𝒪[F] F)
    (hM₁_map.trans hM₂_map.symm)
  have hsum_eq (k : ℕ) (hk : k ≤ n) :
      (∑ i : Fin k, ((Multiplicative.toAdd μ.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ)) =
      (∑ i : Fin k,
        ((Multiplicative.toAdd lam.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ)) := by
    obtain ⟨f₁, g₁, hf₁⟩ := (hprefix_μ k hk).1; obtain ⟨f₂, g₂, hf₂⟩ := (hprefix_lam k hk).1
    have h1 := (hprefix_lam k hk).2 f₁ g₁; have h2 := (hprefix_μ k hk).2 f₂ g₂
    rw [hf₁] at h1; rw [hf₂] at h2
    have hnat := le_antisymm h2 h1
    rwa [← Nat.cast_sum, ← Nat.cast_sum, Nat.cast_inj] at hnat
  apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective; ext i
  suffices hrev : ∀ j : Fin n, Multiplicative.toAdd μ.val (Fin.rev j) =
      Multiplicative.toAdd lam.val (Fin.rev j) by simpa [Fin.rev_rev] using hrev (Fin.rev i)
  intro j; have heq_next := hsum_eq (j.1 + 1) j.isLt; have heq_prev := hsum_eq j.1 j.isLt.le
  have hsplit (f : Fin n → ℕ) : (∑ t : Fin (j.1 + 1), f (Fin.castLE j.isLt t)) =
      (∑ t : Fin j.1, f (Fin.castLE j.isLt.le t)) + f j := by rw [Fin.sum_univ_castSucc]; rfl
  rw [hsplit (fun t ↦ (Multiplicative.toAdd μ.val (Fin.rev t) + m).toNat),
    hsplit (fun t ↦ (Multiplicative.toAdd lam.val (Fin.rev t) + m).toNat), heq_prev] at heq_next
  have hnat_eq := Nat.add_left_cancel heq_next
  have hμj := hmμ (Fin.rev j); have hlamj := hmlam (Fin.rev j); omega

/-- Canonical Cartan double coset `K₀ π^lam K₀` for
`lam : HeckeCosetModule.dominantCoweightSet n`. -/
noncomputable def cartanDoubleCoset {n : ℕ} (π : Fˣ)
    (lam : HeckeCosetModule.dominantCoweightSet n) :
    HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
  HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
    ⟨cartanDiag π lam.1, Submonoid.mem_top _⟩

/-- Injectivity of `cartanDoubleCoset` on dominant coweights. -/
theorem cartanDoubleCoset_injective {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    Function.Injective (cartanDoubleCoset (n := n) (F := F) π) := fun μ lam h ↦ by
  rw [cartanDoubleCoset, cartanDoubleCoset, HeckeCoset.eq_iff] at h
  exact Subtype.ext (congrArg HeckeCosetModule.DominantCoweight.val
    ((cartan_eq_iff hπ (μ := ⟨μ.1, μ.2⟩) (lam := ⟨lam.1, lam.2⟩)).mp h))

/-- Surjectivity of `cartanDoubleCoset` onto all `K₀ \ GL_n(F) / K₀` double cosets. -/
theorem cartanDoubleCoset_surjective {n : ℕ} {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π) :
    Function.Surjective (cartanDoubleCoset (n := n) (F := F) π) := fun D ↦
  HeckeCoset.induction (motive := fun D ↦ ∃ lam, cartanDoubleCoset π lam = D) (fun g ↦ by
    obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ (g : GL (Fin n) F)
    refine ⟨⟨lam.val, lam.antitone⟩, ?_⟩
    rw [cartanDoubleCoset, HeckeCoset.eq_iff]
    exact (DoubleCoset.doubleCoset_eq_of_mem hlam).symm) D

/-- Equivalence between `dominantCoweightSet n` and `K₀ \ GL_n(F) / K₀` double cosets. -/
noncomputable def cartanDoubleCosetEquiv {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    HeckeCosetModule.dominantCoweightSet n ≃
      HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
  Equiv.ofBijective (cartanDoubleCoset π)
    ⟨cartanDoubleCoset_injective hπ, cartanDoubleCoset_surjective hπ⟩

/-- Cartan basis of the spherical Hecke algebra `𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ R` indexed
by dominant coweights `HeckeCosetModule.dominantCoweightSet n`. -/
noncomputable def cartanBasis (n : ℕ) (R : Type*) [CommRing R] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    Module.Basis (HeckeCosetModule.dominantCoweightSet n) R
      (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) R) :=
  let ofEquiv : (HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) →₀ R) ≃ₗ[R]
      𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) R :=
    { HeckeCosetModule.of with
      map_add' := fun _ _ ↦ by ext; simp [HeckeCosetModule.of_apply]
      map_smul' := fun _ _ ↦ by ext; simp [HeckeCosetModule.of_apply] }
  Module.Basis.ofRepr (ofEquiv.symm.trans (Finsupp.domLCongr (cartanDoubleCosetEquiv hπ).symm))

/-- Evaluation of `cartanBasis` at a dominant coweight `lam`: it equals `[K₀ π^lam K₀]`. -/
@[simp]
theorem cartanBasis_apply {n : ℕ} (R : Type*) [CommRing R] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.dominantCoweightSet n) :
    cartanBasis n R hπ lam =
      HeckeCosetModule.single R (cartanDoubleCoset (F := F) π lam) 1 := by
  ext D; classical
  change HeckeCosetModule.of
    ((Finsupp.domLCongr (cartanDoubleCosetEquiv hπ).symm).symm (Finsupp.single lam 1)) D = _
  rw [HeckeCosetModule.of_apply, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
    Equiv.symm_symm, Finsupp.single_apply, HeckeCosetModule.single_apply]; rfl

private lemma toAdd_coweightHom_prefix_le_of_mem_doubleCoset {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {lam : HeckeCosetModule.DominantCoweight n}
    {b : TauCeti.upperTriangularGroup (Fin n) F}
    {g : GL (Fin n) F} (hg : (b : GL (Fin n) F) = g)
    (hmem : g ∈ DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin n) F)
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    (∑ i : Fin n, Multiplicative.toAdd (coweightHom F n b) i =
      ∑ i : Fin n, Multiplicative.toAdd lam.val i) ∧
    ∀ r : Fin n, ∑ i ≤ r, Multiplicative.toAdd (coweightHom F n b) i ≤
      ∑ i ≤ r, Multiplicative.toAdd lam.val i := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hbg⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have hdet_eq : TauCeti.normalizedValuation F (det (b : GL (Fin n) F)) =
      TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin n) F)) := by
    rw [hg, hbg, map_mul, map_mul, map_mul, map_mul, normalizedValuation_det_of_mem_integral hk₁,
      normalizedValuation_det_of_mem_integral hk₂, one_mul, mul_one]
  have hdet_b : Multiplicative.toAdd (TauCeti.normalizedValuation F (det (b : GL (Fin n) F))) =
      ∑ i : Fin n, Multiplicative.toAdd (coweightHom F n b) i := by
    have hdet_u : det (b : GL (Fin n) F) = ∏ i : Fin n, TauCeti.UpperTriangularGroup.diag b i :=
      Units.ext (by
        simp only [Units.coe_prod]; change ((b : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = _
        rw [Matrix.det_of_isUpperTriangular (TauCeti.UpperTriangularGroup.isUpperTriangular b)]
        exact Finset.prod_congr rfl fun i _ ↦
          (TauCeti.UpperTriangularGroup.diag_apply_val b i).symm)
    rw [hdet_u, map_prod, toAdd_prod]
    exact Finset.sum_congr rfl fun i _ ↦ (coweightHom_apply b i).symm
  have hdet_lam : Multiplicative.toAdd
      (TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin n) F))) =
      ∑ i : Fin n, Multiplicative.toAdd lam.val i := by
    have hdet_u : det (cartanDiag π lam.val : GL (Fin n) F) =
        ∏ i : Fin n, π ^ (Multiplicative.toAdd lam.val i) := Units.ext (by
      simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
      change (cartanDiag π lam.val : Matrix (Fin n) (Fin n) F).det = _
      rw [coe_cartanDiag, Matrix.det_diagonal])
    rw [hdet_u, map_prod, toAdd_prod]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        _root_.mul_one]
  refine ⟨by rw [← hdet_b, ← hdet_lam, hdet_eq], fun r ↦ ?_⟩
  let lam_neg : HeckeCosetModule.DominantCoweight n :=
    ⟨Multiplicative.ofAdd (fun i ↦ -Multiplicative.toAdd lam.val (Fin.rev i)), fun i j hij ↦ by
      simp only [toAdd_ofAdd, neg_le_neg_iff]; exact lam.antitone (Fin.rev_le_rev.mpr hij)⟩
  let Wgl : GL (Fin n) F := TauCeti.permutationGL Fin.revPerm
  have hW_conj : (cartanDiag π lam.val)⁻¹ = Wgl * cartanDiag π lam_neg.val * Wgl⁻¹ := by
    rw [cartanDiag_inv]; dsimp only [cartanDiag]
    rw [TauCeti.permutationGL_mul_diagGL_mul_inv (k := F) Fin.revPerm]
    congr 1; ext i; simp [lam_neg, Fin.revPerm, Fin.rev_rev]
  have hbinv_mem : ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π lam_neg.val : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) := by
    refine DoubleCoset.mem_doubleCoset.mpr ⟨k₂⁻¹ * Wgl,
      (integralSubgroup (Fin n) 𝒪[F]).mul_mem ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk₂)
        (permMatrix_mem_integral Fin.revPerm), Wgl⁻¹ * k₁⁻¹,
      (integralSubgroup (Fin n) 𝒪[F]).mul_mem
        ((integralSubgroup (Fin n) 𝒪[F]).inv_mem (permMatrix_mem_integral Fin.revPerm))
        ((integralSubgroup (Fin n) 𝒪[F]).inv_mem hk₁), ?_⟩
    change (b : GL (Fin n) F)⁻¹ = _; rw [hg, hbg, _root_.mul_inv_rev, _root_.mul_inv_rev,
      hW_conj]; group
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  let m : ℕ := Finset.univ.sup (fun i : Fin n ↦ (-Multiplicative.toAdd lam_neg.val i).toNat)
  have hm (i : Fin n) : 0 ≤ Multiplicative.toAdd lam_neg.val i + (m : ℤ) := by
    have := Finset.le_sup (f := fun i : Fin n ↦ (-Multiplicative.toAdd lam_neg.val i).toNat)
      (Finset.mem_univ i); omega
  obtain ⟨M, hM_map, hprefix⟩ :=
    addVal_prefix_eq_of_mem_doubleCoset hπ ϖ hϖ_irr hϖ_eq hbinv_mem hm
  let k : ℕ := r.1 + 1; have hk : k ≤ n := r.isLt
  let b_mat := (((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) :
    Matrix (Fin n) (Fin n) F)
  have hminor_sum : ∏ i : Fin k,
      ((TauCeti.UpperTriangularGroup.diag b⁻¹ (Fin.castLE hk i) : Fˣ) : F) =
      (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    have hup : (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
      fun _ _ hij ↦ TauCeti.UpperTriangularGroup.isUpperTriangular b⁻¹ hij
    rw [Matrix.det_of_isUpperTriangular hup]
    exact Finset.prod_congr rfl fun i _ ↦
      TauCeti.UpperTriangularGroup.diag_apply_val b⁻¹ (Fin.castLE hk i)
  have hle_minor := (hprefix k hk).2 (Fin.castLE hk) (Fin.castLE hk)
  let x : Fˣ := (π ^ m) ^ k * ∏ i : Fin k, TauCeti.UpperTriangularGroup.diag b⁻¹ (Fin.castLE hk i)
  have hx_eq : (((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det : 𝒪[F]) : F) = (x : F) := by
    rw [show (((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det : 𝒪[F]) : F) =
      ((M.submatrix (Fin.castLE hk) (Fin.castLE hk)).map (algebraMap 𝒪[F] F)).det by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl,
      show (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).map (algebraMap 𝒪[F] F) =
        ((π : F) ^ m) • (b_mat.submatrix (Fin.castLE hk) (Fin.castLE hk)) by
        ext i j; exact congrArg (fun X : Matrix (Fin n) (Fin n) F ↦ X _ _) hM_map,
      Matrix.det_smul, Fintype.card_fin, ← hminor_sum]; simp [x]
  rw [addVal_eq_toNat_normalizedValuation hπ hϖ_irr hϖ_eq _ x hx_eq,
    ← Nat.cast_sum, Nat.cast_le] at hle_minor
  have hx_nn : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation F x) := by
    rw [← TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, ← hx_eq]; exact Subtype.prop _
  have hx_add : Multiplicative.toAdd (TauCeti.normalizedValuation F x) =
      ∑ i : Fin k, (Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) + (m : ℤ)) := by
    simp only [x, map_mul, map_pow, map_prod, toAdd_mul, toAdd_pow, toAdd_prod,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, nsmul_eq_mul, _root_.mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, add_comm]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ (coweightHom_apply b⁻¹ _).symm)
  have hle_int :
      (∑ i : Fin k, (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m)) ≤
      ∑ i : Fin k, (Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) + (m : ℤ)) := by
    have hnat_l :
        (∑ i : Fin k, (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m)) =
        ((∑ i : Fin k,
          (Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) + m).toNat : ℕ) : ℤ) := by
      push_cast; exact Finset.sum_congr rfl fun i _ ↦ (Int.toNat_of_nonneg (hm _)).symm
    rw [hnat_l, ← hx_add, ← Int.toNat_of_nonneg hx_nn]; exact Int.ofNat_le.mpr hle_minor
  have hneg_le : (∑ i : Fin k, (-Multiplicative.toAdd lam.val (Fin.castLE hk i))) ≤
      (∑ i : Fin k, (-Multiplicative.toAdd (coweightHom F n b) (Fin.castLE hk i))) := by
    simp_rw [show ∀ i : Fin k, Multiplicative.toAdd lam_neg.val (Fin.rev (Fin.castLE hk i)) =
        -Multiplicative.toAdd lam.val (Fin.castLE hk i) from
          fun i ↦ by simp [lam_neg, Fin.rev_rev],
      show ∀ i : Fin k, Multiplicative.toAdd (coweightHom F n b⁻¹) (Fin.castLE hk i) =
        -Multiplicative.toAdd (coweightHom F n b) (Fin.castLE hk i) from fun i ↦ by
          rw [map_inv, toAdd_inv, Pi.neg_apply], Finset.sum_add_distrib] at hle_int
    linarith
  let e : Fin k ≃ Finset.Iic r :=
    { toFun i := ⟨Fin.castLE hk i, by simpa [Fin.le_def] using Nat.lt_succ_iff.mp i.isLt⟩
      invFun y := ⟨y.1.1, Nat.lt_succ_iff.mpr (Fin.le_def.mp (Finset.mem_Iic.mp y.2))⟩
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl }
  have hsum_cast (f : Fin n → ℤ) : (∑ i : Fin k, f (Fin.castLE hk i)) = ∑ i ≤ r, f i := by
    rw [← Finset.sum_coe_sort (Finset.Iic r)]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp_rw [Finset.sum_neg_distrib] at hneg_le
  rw [hsum_cast (fun i ↦ Multiplicative.toAdd lam.val i),
    hsum_cast (fun i ↦ Multiplicative.toAdd (coweightHom F n b) i)] at hneg_le
  linarith

/-- **Dominance Triangularity (`hsupp`)**: for dominant coweights `lam, μ`, if the `μ`-coefficient
of `satakeTransform` on `cartanBasis n R hπ lam` is nonzero, then `μ ≤ lam` in dominance order. -/
theorem satakeTransform_coeff_mem_le {n : ℕ} {R : Type*} [CommRing R] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (δ : Multiplicative (Fin n → ℤ) →* Rˣ)
    (lam μ : HeckeCosetModule.dominantCoweightSet n)
    (hcoeff : (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) δ (cartanBasis n R hπ lam)).coeff
        (μ : Multiplicative (Fin n → ℤ)) ≠ 0) :
    @LE.le _ (HeckeCosetModule.dominancePartialOrder n).toLE μ lam := by
  classical
  rw [cartanBasis_apply, cartanDoubleCoset, HeckeCosetModule.satakeTransform_single, one_smul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoeff
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hi
  by_cases heq : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨(i.out : GL (Fin n) F) *
        (cartanDiag π lam.1 : GL (Fin n) F), Submonoid.mem_top _⟩) =
      (μ : Multiplicative (Fin n → ℤ))
  · let x : GL (Fin n) F := (i.out : GL (Fin n) F) * (cartanDiag π lam.1 : GL (Fin n) F)
    obtain ⟨b, hb_mem, k, hk_mem, hx_eq⟩ := exists_iwasawa_upper F n x
    have hb_eq := (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) hb_mem hk_mem hx_eq).symm.trans heq
    have hb_in : b ∈ DoubleCoset.doubleCoset (cartanDiag π lam.1 : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) :=
      DoubleCoset.mem_doubleCoset.mpr ⟨i.out.1, i.out.2, k⁻¹,
        (integralSubgroup (Fin n) 𝒪[F]).inv_mem hk_mem,
        by change b = x * k⁻¹; rw [hx_eq, mul_inv_cancel_right]⟩
    have hdom := toAdd_coweightHom_prefix_le_of_mem_doubleCoset hπ (lam := ⟨lam.1, lam.2⟩)
      (b := ⟨b, hb_mem⟩) rfl hb_in
    rwa [hb_eq] at hdom
  · exact absurd (ite_eq_right heq) hi

private lemma isUnit_satakeTransform_single_coeff_of_eq {n : ℕ} {R : Type*} [CommRing R]
    (hdiv : ∀ m : ℕ, 0 < m → IsUnit (m : R)) (g : (⊤ : Submonoid (GL (Fin n) F)))
    (δ : Multiplicative (Fin n → ℤ) →* Rˣ) (ν : Multiplicative (Fin n → ℤ))
    (h1 : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨((QuotientGroup.mk 1 : DoubleCoset.DecompQuotient (integralSubgroup (Fin n) 𝒪[F])
            (integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F)).out : GL (Fin n) F) *
          (g : GL (Fin n) F), Submonoid.mem_top _⟩) = ν) :
    IsUnit ((HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) δ (HeckeCosetModule.single R
        (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F]) g)
        1)).coeff ν) := by
  classical
  rw [HeckeCosetModule.satakeTransform_single, one_smul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  have hcongr : (∑ i : DoubleCoset.DecompQuotient (integralSubgroup (Fin n) 𝒪[F])
        (integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F),
      (MonoidAlgebra.single (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n)
        (coweightHom F n) (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
          ⟨(i.out : GL (Fin n) F) * (g : GL (Fin n) F), Submonoid.mem_top _⟩))
        (δ (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
          (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
            ⟨(i.out : GL (Fin n) F) * (g : GL (Fin n) F), Submonoid.mem_top _⟩)) : R)).coeff ν) =
      ∑ i : DoubleCoset.DecompQuotient (integralSubgroup (Fin n) 𝒪[F])
          (integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F),
        if HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
            (HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
              ⟨(i.out : GL (Fin n) F) * (g : GL (Fin n) F), Submonoid.mem_top _⟩) = ν
        then (δ ν : R) else 0 := Finset.sum_congr rfl fun i _ ↦ by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs with h
    · exact congrArg (fun x ↦ (δ x : R)) h
    · rfl
  rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  exact (hdiv _ (Finset.card_pos.mpr ⟨QuotientGroup.mk 1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)).mul (δ ν).isUnit

/-- **Invertible Leading Coefficient (`hlead`)**: over any commutative ring `R` where every
positive natural number is a unit (such as a characteristic-zero field, e.g. `ℂ`), the leading
coefficient at `lam` of `satakeTransform` on `cartanBasis n R hπ lam` is a unit. -/
theorem isUnit_satakeTransform_coeff_self {n : ℕ} {R : Type*} [CommRing R]
    (hdiv : ∀ m : ℕ, 0 < m → IsUnit (m : R)) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (δ : Multiplicative (Fin n → ℤ) →* Rˣ)
    (lam : HeckeCosetModule.dominantCoweightSet n) :
    IsUnit ((HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) δ (cartanBasis n R hπ lam)).coeff
        (lam : Multiplicative (Fin n → ℤ))) := by
  rw [cartanBasis_apply, cartanDoubleCoset]
  refine isUnit_satakeTransform_single_coeff_of_eq hdiv
    (⟨cartanDiag π lam.1, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin n) F)))
    δ (lam : Multiplicative (Fin n → ℤ)) ?_
  set q0 := (QuotientGroup.mk 1 : DoubleCoset.DecompQuotient (integralSubgroup (Fin n) 𝒪[F])
    (integralSubgroup (Fin n) 𝒪[F])
    ((⟨cartanDiag π lam.1, Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin n) F))) :
      GL (Fin n) F))
  have hq0 : q0.out⁻¹ * (1 : integralSubgroup (Fin n) 𝒪[F]) ∈
      (ConjAct.toConjAct (cartanDiag π lam.1 : GL (Fin n) F) •
        integralSubgroup (Fin n) 𝒪[F]).subgroupOf (integralSubgroup (Fin n) 𝒪[F]) := by
    rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' q0
  have hk'_mem : (cartanDiag π lam.1 : GL (Fin n) F)⁻¹ *
      ((q0.out : GL (Fin n) F) * (cartanDiag π lam.1 : GL (Fin n) F)) ∈
      integralSubgroup (Fin n) 𝒪[F] := by
    have hconj : (cartanDiag π lam.1 : GL (Fin n) F)⁻¹ * ((q0.out : GL (Fin n) F)⁻¹ * 1) *
        (cartanDiag π lam.1 : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] :=
      DoubleCoset.conj_mem_of_stabilizer _ ⟨_, hq0⟩
    rw [show (cartanDiag π lam.1 : GL (Fin n) F)⁻¹ *
        ((q0.out : GL (Fin n) F) * (cartanDiag π lam.1 : GL (Fin n) F)) =
        ((cartanDiag π lam.1 : GL (Fin n) F)⁻¹ * ((q0.out : GL (Fin n) F)⁻¹ * 1) *
        (cartanDiag π lam.1 : GL (Fin n) F))⁻¹ by group]
    exact (integralSubgroup (Fin n) 𝒪[F]).inv_mem hconj
  let b0 : TauCeti.upperTriangularGroup (Fin n) F :=
    TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd lam.1 i)
  have hmul_eq : (q0.out : GL (Fin n) F) * (cartanDiag π lam.1 : GL (Fin n) F) =
      (b0 : GL (Fin n) F) * ((cartanDiag π lam.1 : GL (Fin n) F)⁻¹ *
        ((q0.out : GL (Fin n) F) * (cartanDiag π lam.1 : GL (Fin n) F))) := by
    rw [TauCeti.UpperTriangularGroup.coe_diagonalHom]; change _ = cartanDiag π lam.1 * _; group
  refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
    (integralSubgroup_le_ker_coweightHom (F := F) n) b0.2 hk'_mem hmul_eq).trans ?_
  ext i
  rw [coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom, map_zpow, toAdd_zpow,
    (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]

end CartanAndTriangularity
end Matrix.GeneralLinearGroup
