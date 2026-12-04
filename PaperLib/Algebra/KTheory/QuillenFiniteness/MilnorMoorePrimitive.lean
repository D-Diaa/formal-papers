module
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Sigma
public import Mathlib.RingTheory.Bialgebra.Primitive
/-!
# Milnor–Moore Primitives, Indecomposables, and Borel's Even-Degree Vanishing
Weighted exterior algebra `WeightedExterior V`, total-degree grading `GradedComponent V`,
decomposables, indecomposables, exterior Hopf coproduct, dual primitives `PrimitiveSubspace V m`,
Milnor–Moore duality (Milnor–Moore 1965), Borel's even-degree primitive vanishing (Borel 1974),
Cartan–Serre Hurewicz bridge (Cartan–Serre 1952), Poincaré/Euler totals, and sharpness witnesses.
-/
public section
open scoped DirectSum Finset _root_.TensorProduct
namespace PaperLib.Algebra.KTheory.MilnorMoore
universe u v
variable (V : ℕ → Type u) [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)]
/-! ### 1. Weighted Exterior Algebra and Total-Degree Grading -/
/-- The weighted exterior algebra over `ℚ` on the graded vector space `⨁ k : ℕ, V k`. -/
abbrev WeightedExterior : Type u := ExteriorAlgebra ℚ (⨁ k : ℕ, V k)
/-- Word-length `r` exterior power. -/
abbrev ExtPow (r : ℕ) : Submodule ℚ (WeightedExterior V) := ⋀[ℚ]^r (⨁ k : ℕ, V k)
/-- Degree-`k` generator map. -/
noncomputable def gen (k : ℕ) : V k →ₗ[ℚ] WeightedExterior V :=
  (ExteriorAlgebra.ι ℚ).comp (DirectSum.lof ℚ ℕ V k)
theorem gen_apply (k : ℕ) (x : V k) :
    gen V k x = ExteriorAlgebra.ι ℚ (DirectSum.lof ℚ ℕ V k x) := by rfl
@[scoped simp] theorem gen_sq_zero (k : ℕ) (x : V k) : gen V k x * gen V k x = 0 :=
  ExteriorAlgebra.ι_sq_zero _
@[scoped simp] theorem gen_add_mul_swap (k₁ k₂ : ℕ) (x₁ : V k₁) (x₂ : V k₂) :
    gen V k₁ x₁ * gen V k₂ x₂ + gen V k₂ x₂ * gen V k₁ x₁ = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
/-- Generator tuple. -/
noncomputable def wordVector {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j)) (j : Fin r) :
    ⨁ k : ℕ, V k := DirectSum.lof ℚ ℕ V (d j) (v j)
/-- Wedge monomial. -/
noncomputable def wordMonomial (r : ℕ) (d : Fin r → ℕ) (v : (j : Fin r) → V (d j)) :
    WeightedExterior V := ExteriorAlgebra.ιMulti ℚ r (wordVector V d v)
@[scoped simp] theorem wordMonomial_zero (d : Fin 0 → ℕ) (v : (j : Fin 0) → V (d j)) :
    wordMonomial V 0 d v = 1 := ExteriorAlgebra.ιMulti_zero_apply _
theorem wordMonomial_succ {r : ℕ} (d : Fin (r + 1) → ℕ) (v : (j : Fin (r + 1)) → V (d j)) :
    wordMonomial V (r + 1) d v =
      gen V (d 0) (v 0) * wordMonomial V r (fun j ↦ d j.succ) (fun j ↦ v j.succ) :=
  ExteriorAlgebra.ιMulti_succ_apply (wordVector V d v)
@[scoped simp] theorem wordMonomial_one (d : Fin 1 → ℕ) (v : (j : Fin 1) → V (d j)) :
    wordMonomial V 1 d v = gen V (d 0) (v 0) := by simp [wordMonomial_succ]
theorem wordMonomial_cons (k : ℕ) (x : V k) {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j)) :
    gen V k x * wordMonomial V r d v = wordMonomial V (r + 1) (Fin.cons k d) (Fin.cons x v) :=
  (wordMonomial_succ V (Fin.cons k d) (Fin.cons x v)).symm
theorem wordMonomial_eq_zero_of_entry_eq_zero {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j))
    (j₀ : Fin r) (hj₀ : v j₀ = 0) : wordMonomial V r d v = 0 :=
  (ExteriorAlgebra.ιMulti ℚ r).map_coord_zero j₀ (by simp only [wordVector, hj₀, map_zero])
theorem wordMonomial_mem_exteriorPower (r : ℕ) (d : Fin r → ℕ) (v : (j : Fin r) → V (d j)) :
    wordMonomial V r d v ∈ ExtPow V r := ExteriorAlgebra.ιMulti_range ℚ r (Set.mem_range_self _)
/-- Degree-`m` word set. -/
def homogeneousWordSet (m : ℕ) : Set (WeightedExterior V) :=
  { x | ∃ (r : ℕ) (d : Fin r → ℕ) (v : (j : Fin r) → V (d j)),
      (∑ j : Fin r, d j) = m ∧ wordMonomial V r d v = x }
/-- The total-degree `m` submodule `GradedComponent V m` of `WeightedExterior V`. -/
noncomputable def GradedComponent (m : ℕ) : Submodule ℚ (WeightedExterior V) :=
  Submodule.span ℚ (homogeneousWordSet V m)
/-- Subtype carrier of `GradedComponent V m`. -/
abbrev GradedPiece (m : ℕ) : Type u := ↥(GradedComponent V m)
theorem wordMonomial_mem_gradedComponent {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j))
    {m : ℕ} (hm : (∑ j : Fin r, d j) = m) : wordMonomial V r d v ∈ GradedComponent V m :=
  Submodule.subset_span ⟨r, d, v, hm, rfl⟩
theorem one_mem_gradedComponent_zero : (1 : WeightedExterior V) ∈ GradedComponent V 0 := by
  have h := wordMonomial_mem_gradedComponent V (fun _ ↦ 0) (fun j : Fin 0 ↦ j.elim0)
    (Fin.sum_univ_zero _)
  rwa [wordMonomial_zero] at h
theorem gen_mem_gradedComponent (k : ℕ) (x : V k) : gen V k x ∈ GradedComponent V k := by
  have hsum : (∑ _ : Fin 1, k) = k := by simp
  have h := wordMonomial_mem_gradedComponent V (fun _ ↦ k) (fun _ ↦ x) hsum
  rwa [wordMonomial_one] at h
theorem gen_mul_mem_gradedComponent (k : ℕ) (x : V k) {m : ℕ} {y : WeightedExterior V}
    (hy : y ∈ GradedComponent V m) : gen V k x * y ∈ GradedComponent V (k + m) := by
  induction hy using Submodule.span_induction with
  | mem _ hz =>
    rcases hz with ⟨_, d, v, hd, rfl⟩
    rw [wordMonomial_cons]
    exact wordMonomial_mem_gradedComponent V (Fin.cons k d) (Fin.cons x v)
      (by rw [Fin.sum_cons, hd])
  | zero => simpa only [mul_zero] using Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => simpa only [mul_add] using Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => simpa only [mul_smul_comm] using Submodule.smul_mem _ c ih
theorem wordMonomial_mul_mem_gradedComponent {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j))
    {m₁ m₂ : ℕ} (hm₁ : (∑ j : Fin r, d j) = m₁) {b : WeightedExterior V}
    (hb : b ∈ GradedComponent V m₂) : wordMonomial V r d v * b ∈ GradedComponent V (m₁ + m₂) := by
  induction r generalizing m₁ with
  | zero =>
    simp only [Fin.sum_univ_zero] at hm₁
    subst hm₁
    simpa only [wordMonomial_zero, one_mul, zero_add] using hb
  | succ r ih =>
    rw [wordMonomial_succ, mul_assoc]
    have hcons := gen_mul_mem_gradedComponent V (d 0) (v 0)
      (ih (fun j ↦ d j.succ) (fun j ↦ v j.succ) rfl)
    have hdeg : d 0 + ((∑ j : Fin r, d j.succ) + m₂) = m₁ + m₂ := by
      rw [← add_assoc, ← Fin.sum_univ_succ d, hm₁]
    exact hdeg ▸ hcons
theorem mul_mem_gradedComponent {m₁ m₂ : ℕ} {a b : WeightedExterior V}
    (ha : a ∈ GradedComponent V m₁) (hb : b ∈ GradedComponent V m₂) :
    a * b ∈ GradedComponent V (m₁ + m₂) := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨_, d₁, v₁, hd₁, rfl⟩
    exact wordMonomial_mul_mem_gradedComponent V d₁ v₁ hd₁ hb
  | zero => simpa only [zero_mul] using Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => simpa only [add_mul] using Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c ih
local instance instGradedMonoidGradedComponent : SetLike.GradedMonoid (GradedComponent V) where
  one_mem := one_mem_gradedComponent_zero V
  mul_mem _ _ _ _ ha hb := mul_mem_gradedComponent V ha hb
/-- Piece map. -/
noncomputable def ιTotalGradedPiece (k : ℕ) : V k →ₗ[ℚ] ⨁ m : ℕ, GradedPiece V m :=
  (DirectSum.lof ℚ ℕ (GradedPiece V) k).comp
    ((gen V k).codRestrict (GradedComponent V k) (gen_mem_gradedComponent V k))
/-- Graded generator map. -/
noncomputable def ιTotalGraded : (⨁ k : ℕ, V k) →ₗ[ℚ] ⨁ m : ℕ, GradedPiece V m :=
  DirectSum.toModule ℚ ℕ (⨁ m : ℕ, GradedPiece V m) (ιTotalGradedPiece V)
theorem ιTotalGraded_lof (k : ℕ) (x : V k) : ιTotalGraded V (DirectSum.lof ℚ ℕ V k x) =
      DirectSum.of (GradedPiece V) k ⟨gen V k x, gen_mem_gradedComponent V k x⟩ := by
  rw [ιTotalGraded, DirectSum.toModule_lof, ιTotalGradedPiece, LinearMap.comp_apply,
    DirectSum.lof_eq_of]
  rfl
theorem ιTotalGraded_add_mul_swap (u₁ u₂ : ⨁ k : ℕ, V k) :
    ιTotalGraded V u₁ * ιTotalGraded V u₂ + ιTotalGraded V u₂ * ιTotalGraded V u₁ = 0 := by
  have haddL : ∀ a b w : ⨁ k : ℕ, V k,
      ιTotalGraded V a * ιTotalGraded V w + ιTotalGraded V w * ιTotalGraded V a = 0 →
      ιTotalGraded V b * ιTotalGraded V w + ιTotalGraded V w * ιTotalGraded V b = 0 →
      ιTotalGraded V (a + b) * ιTotalGraded V w + ιTotalGraded V w * ιTotalGraded V (a + b) = 0 :=
    fun a b w ha hb ↦ by
      have hexp : ιTotalGraded V (a + b) * ιTotalGraded V w +
          ιTotalGraded V w * ιTotalGraded V (a + b) =
          (ιTotalGraded V a * ιTotalGraded V w + ιTotalGraded V w * ιTotalGraded V a) +
          (ιTotalGraded V b * ιTotalGraded V w + ιTotalGraded V w * ιTotalGraded V b) := by
        simp only [map_add, add_mul, mul_add]
        abel
      rw [hexp, ha, hb, add_zero]
  induction u₁ using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => exact haddL a b u₂ ha hb
  | of k₁ x₁ =>
    induction u₂ using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [add_comm (ιTotalGraded V (DirectSum.of V k₁ x₁) * _)]
      exact haddL a b (DirectSum.of V k₁ x₁) (by rwa [add_comm]) (by rwa [add_comm])
    | of k₂ x₂ =>
      rw [← DirectSum.lof_eq_of ℚ, ← DirectSum.lof_eq_of ℚ, ιTotalGraded_lof, ιTotalGraded_lof,
        DirectSum.of_mul_of, DirectSum.of_mul_of]
      let g₁ : GradedPiece V k₁ := ⟨gen V k₁ x₁, gen_mem_gradedComponent V k₁ x₁⟩
      let g₂ : GradedPiece V k₂ := ⟨gen V k₂ x₂, gen_mem_gradedComponent V k₂ x₂⟩
      let g₂₁ : GradedPiece V (k₁ + k₂) :=
        ⟨gen V k₂ x₂ * gen V k₁ x₁, add_comm k₂ k₁ ▸ mul_mem_gradedComponent V g₂.2 g₁.2⟩
      have hswap : DirectSum.of (GradedPiece V) (k₂ + k₁)
            (@GradedMonoid.GMul.mul ℕ (GradedPiece V) _ _ k₂ k₁ g₂ g₁) =
          DirectSum.of (GradedPiece V) (k₁ + k₂) g₂₁ :=
        DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm k₂ k₁) rfl)
      rw [hswap, ← map_add]
      have hzero : @GradedMonoid.GMul.mul ℕ (GradedPiece V) _ _ k₁ k₂ g₁ g₂ + g₂₁ = 0 :=
        Subtype.ext (gen_add_mul_swap V k₁ k₂ x₁ x₂)
      rw [hzero, map_zero]
theorem ιTotalGraded_sq_zero (u : ⨁ k : ℕ, V k) : ιTotalGraded V u * ιTotalGraded V u = 0 := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [← DirectSum.lof_eq_of ℚ, ιTotalGraded_lof, DirectSum.of_mul_of]
    let g : GradedPiece V k := ⟨gen V k x, gen_mem_gradedComponent V k x⟩
    have hzero : @GradedMonoid.GMul.mul ℕ (GradedPiece V) _ _ k k g g = 0 :=
      Subtype.ext (gen_sq_zero V k x)
    rw [hzero, map_zero]
  | add u₁ u₂ hu₁ hu₂ =>
    have hexp : ιTotalGraded V (u₁ + u₂) * ιTotalGraded V (u₁ + u₂) =
        ιTotalGraded V u₁ * ιTotalGraded V u₁ +
          (ιTotalGraded V u₁ * ιTotalGraded V u₂ + ιTotalGraded V u₂ * ιTotalGraded V u₁) +
          ιTotalGraded V u₂ * ιTotalGraded V u₂ := by
      simp only [map_add, mul_add, add_mul]
      abel
    rw [hexp, hu₁, ιTotalGraded_add_mul_swap V u₁ u₂, hu₂, add_zero, add_zero]
/-- Grading lift. -/
noncomputable def liftTotalGraded : WeightedExterior V →ₐ[ℚ] ⨁ m : ℕ, GradedPiece V m :=
  ExteriorAlgebra.lift ℚ ⟨ιTotalGraded V, ιTotalGraded_sq_zero V⟩
@[scoped simp] theorem liftTotalGraded_gen (k : ℕ) (x : V k) : liftTotalGraded V (gen V k x) =
      DirectSum.of (GradedPiece V) k ⟨gen V k x, gen_mem_gradedComponent V k x⟩ := by
  change ExteriorAlgebra.lift ℚ ⟨ιTotalGraded V, ιTotalGraded_sq_zero V⟩
      (ExteriorAlgebra.ι ℚ (DirectSum.lof ℚ ℕ V k x)) = _
  rw [ExteriorAlgebra.lift_ι_apply, ιTotalGraded_lof]
theorem liftTotalGraded_wordMonomial_eq {r : ℕ} (d : Fin r → ℕ) (v : (j : Fin r) → V (d j))
    {m : ℕ} (hm : (∑ j : Fin r, d j) = m) :
    liftTotalGraded V (wordMonomial V r d v) = DirectSum.of (GradedPiece V) m ⟨wordMonomial V r d v,
        wordMonomial_mem_gradedComponent V d v hm⟩ := by
  induction r generalizing m with
  | zero =>
    simp only [Fin.sum_univ_zero] at hm
    subst hm
    simp only [wordMonomial_zero, map_one]
    rfl
  | succ r ih =>
    have h1 := wordMonomial_succ V d v
    calc
      liftTotalGraded V (wordMonomial V (r + 1) d v) = liftTotalGraded V (gen V (d 0) (v 0)) *
            liftTotalGraded V (wordMonomial V r (fun j ↦ d j.succ) (fun j ↦ v j.succ)) := by
        rw [h1, map_mul]
      _ = DirectSum.of (GradedPiece V) (d 0) ⟨gen V (d 0) (v 0),
            gen_mem_gradedComponent V (d 0) (v 0)⟩ *
          DirectSum.of (GradedPiece V) (∑ j : Fin r, d j.succ)
            ⟨wordMonomial V r (fun j ↦ d j.succ) (fun j ↦ v j.succ),
              wordMonomial_mem_gradedComponent V _ _ rfl⟩ := by
        rw [liftTotalGraded_gen, ih (fun j ↦ d j.succ) (fun j ↦ v j.succ) rfl]
      _ = DirectSum.of (GradedPiece V) m ⟨wordMonomial V (r + 1) d v,
            wordMonomial_mem_gradedComponent V d v hm⟩ := by
        rw [DirectSum.of_mul_of]
        have hsum : d 0 + ∑ j : Fin r, d j.succ = m := by rw [← Fin.sum_univ_succ d, hm]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext hsum h1.symm)
theorem liftTotalGraded_right_inv :
    (DirectSum.coeAlgHom (GradedComponent V)).comp (liftTotalGraded V) =
      AlgHom.id ℚ (WeightedExterior V) := by
  refine ExteriorAlgebra.hom_ext (DFinsupp.lhom_ext' fun k ↦ LinearMap.ext fun x ↦ ?_)
  change DirectSum.coeAlgHom (GradedComponent V) (liftTotalGraded V (gen V k x)) = gen V k x
  rw [liftTotalGraded_gen, DirectSum.coeAlgHom_of]
theorem liftTotalGraded_left_inv (m : ℕ) (z : GradedPiece V m) :
    liftTotalGraded V (z : WeightedExterior V) = DirectSum.of (GradedPiece V) m z := by
  rcases z with ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨_, d, v, hm, rfl⟩
    exact liftTotalGraded_wordMonomial_eq V d v hm
  | zero => exact (map_zero (liftTotalGraded V)).trans (map_zero _).symm
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    exact (map_add (liftTotalGraded V) x₁ x₂).trans
      ((congr_arg₂ (· + ·) ih₁ ih₂).trans
        (map_add (DirectSum.of (GradedPiece V) m) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).symm)
  | smul c x₁ hx₁ ih₁ =>
    change liftTotalGraded V (c • x₁) = DirectSum.of (GradedPiece V) m (c • ⟨x₁, hx₁⟩)
    rw [AlgHom.map_smul_of_tower, ih₁, ← DirectSum.lof_eq_of ℚ, ← map_smul, DirectSum.lof_eq_of ℚ]
/-- Grading instance. -/
noncomputable local instance instGradedAlgebraGradedComponent : GradedAlgebra (GradedComponent V) :=
  GradedAlgebra.ofAlgHom (GradedComponent V) (liftTotalGraded V)
    (liftTotalGraded_right_inv V) (liftTotalGraded_left_inv V)
/-- Canonical `ℚ`-algebra isomorphism `WeightedExterior V ≃ₐ[ℚ] ⨁ m, GradedComponent V m`. -/
noncomputable def weightedDecomposeAlgEquiv :
    WeightedExterior V ≃ₐ[ℚ] ⨁ m : ℕ, ↥(GradedComponent V m) :=
  DirectSum.decomposeAlgEquiv (GradedComponent V)
/-- Degree-`m` projection. -/
noncomputable def totalProj (m : ℕ) : WeightedExterior V →ₗ[ℚ] ↥(GradedComponent V m) :=
  (DFinsupp.lapply m).comp (weightedDecomposeAlgEquiv V).toLinearMap
@[scoped simp] theorem totalProj_coe_same (m : ℕ) (x : ↥(GradedComponent V m)) :
    totalProj V m (x : WeightedExterior V) = x := by simp [totalProj, weightedDecomposeAlgEquiv]
theorem totalProj_of_mem_ne {m n : ℕ} {x : WeightedExterior V}
    (hx : x ∈ GradedComponent V m) (hmn : m ≠ n) : totalProj V n x = 0 := by
  lift x to GradedPiece V m using hx
  change ((DirectSum.decompose (GradedComponent V) (x : WeightedExterior V)) :
      ⨁ i : ℕ, GradedPiece V i) n = 0
  rw [DirectSum.decompose_coe]
  exact @DirectSum.of_eq_of_ne ℕ (GradedPiece V) _ _ m n x hmn.symm
@[scoped simp] theorem totalProj_one_zero :
    totalProj V 0 (1 : WeightedExterior V) = ⟨1, one_mem_gradedComponent_zero V⟩ :=
  totalProj_coe_same V 0 ⟨1, one_mem_gradedComponent_zero V⟩
/-- Bilinear wedge product on graded components. -/
noncomputable def gradedMulMap (p q : ℕ) :
    ↥(GradedComponent V p) ⊗[ℚ] ↥(GradedComponent V q) →ₗ[ℚ] ↥(GradedComponent V (p + q)) :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ ℚ
    (fun a b ↦ ⟨(a : WeightedExterior V) * (b : WeightedExterior V),
      mul_mem_gradedComponent V a.2 b.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun c _ _ ↦ Subtype.ext (smul_mul_assoc c _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun c _ _ ↦ Subtype.ext (mul_smul_comm c _ _))
/-- Connectedness isomorphism `GradedComponent V 0 ≃ₗ[ℚ] ℚ` when `Subsingleton (V 0)`. -/
noncomputable def gradedComponentZeroEquiv [Subsingleton (V 0)] : ↥(GradedComponent V 0) ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofLinearMap
    (ExteriorAlgebra.algebraMapInv.toLinearMap.comp (GradedComponent V 0).subtype)
    (LinearMap.id.smulRight (⟨1, one_mem_gradedComponent_zero V⟩ : ↥(GradedComponent V 0)))
    (LinearMap.ext fun _ ↦ by simp [ExteriorAlgebra.algebraMapInv])
    (LinearMap.ext fun ⟨x, hx⟩ ↦ by
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.smulRight_apply,
        LinearMap.id_apply]
      apply Subtype.ext
      dsimp only [SetLike.val_smul, OneMemClass.coe_one]
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨r, d, v, hd, rfl⟩
        cases r with
        | zero => simp [ExteriorAlgebra.algebraMapInv]
        | succ r =>
          have hle := Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (0 : Fin (r + 1)))
          have hd0 : d 0 = 0 := by omega
          have hsub0 : Subsingleton (V (d 0)) := hd0.symm ▸ (inferInstance : Subsingleton (V 0))
          simp [wordMonomial_eq_zero_of_entry_eq_zero V d v 0 (hsub0.elim _ _)]
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add, add_smul, ih₁, ih₂]
      | smul _ _ _ ih =>
        rw [AlgHom.toLinearMap_apply, AlgHom.map_smul_of_tower, smul_assoc,
          ← AlgHom.toLinearMap_apply, ih])
theorem eq_algebraMap_of_mem_gradedComponent_zero [Subsingleton (V 0)] {x : WeightedExterior V}
    (hx : x ∈ GradedComponent V 0) :
    x = algebraMap ℚ (WeightedExterior V) (ExteriorAlgebra.algebraMapInv x) := by
  have hval := congr_arg Subtype.val ((gradedComponentZeroEquiv V).symm_apply_apply ⟨x, hx⟩)
  simpa [gradedComponentZeroEquiv, Algebra.algebraMap_eq_smul_one] using hval.symm
@[scoped simp] theorem finrank_gradedComponent_zero [Subsingleton (V 0)] :
    Module.finrank ℚ ↥(GradedComponent V 0) = 1 := by
  rw [(gradedComponentZeroEquiv V).finrank_eq, Module.finrank_self]
/-! ### 2. Augmentation Ideal, Decomposables, and Indecomposable Quotients -/
/-- Augmentation map. -/
noncomputable def augmentation : WeightedExterior V →ₐ[ℚ] ℚ := ExteriorAlgebra.algebraMapInv
@[scoped simp] theorem augmentation_one : augmentation V 1 = 1 := map_one (augmentation V)
@[scoped simp] theorem augmentation_gen (k : ℕ) (x : V k) : augmentation V (gen V k x) = 0 := by
  simp [augmentation, ExteriorAlgebra.algebraMapInv, gen]
theorem augmentation_eq_zero_of_mem_pos {m : ℕ} (hm : 1 ≤ m) {x : WeightedExterior V}
    (hx : x ∈ GradedComponent V m) : augmentation V x = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨r, d, v, hd, rfl⟩
    cases r with
    | zero =>
      simp only [Fin.sum_univ_zero] at hd
      omega
    | succ _ => rw [wordMonomial_succ, map_mul, augmentation_gen, zero_mul]
  | zero => exact map_zero _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [AlgHom.map_smul_of_tower, ih, smul_zero]
/-- The augmentation ideal `I = ker ε` of `WeightedExterior V`. -/
noncomputable def AugmentationIdeal : Ideal (WeightedExterior V) :=
  RingHom.ker (augmentation V).toRingHom
theorem augmentationIdeal_eq_iSup_pos [Subsingleton (V 0)] :
    (AugmentationIdeal V).restrictScalars ℚ = ⨆ m : { m : ℕ // 1 ≤ m }, GradedComponent V m.1 := by
  classical
  refine le_antisymm ?_ (iSup_le fun m _ hx ↦ augmentation_eq_zero_of_mem_pos V m.2 hx)
  intro x hx
  have hsum := DirectSum.sum_support_decompose (GradedComponent V) x
  rw [← hsum]
  have h0 : ((DirectSum.decompose (GradedComponent V) x 0 : GradedPiece V 0) :
      WeightedExterior V) = 0 := by
    have hmem0 := (DirectSum.decompose (GradedComponent V) x 0).2
    have haug0 : augmentation V ((DirectSum.decompose (GradedComponent V) x 0 : GradedPiece V 0) :
          WeightedExterior V) = 0 := by
      have htot : augmentation V x = 0 := hx
      rw [← hsum, map_sum] at htot
      rw [← htot]
      symm
      refine Finset.sum_eq_single 0 (fun m _ hm0 ↦ ?_) (fun hnotmem ↦ ?_)
      · exact augmentation_eq_zero_of_mem_pos V (Nat.one_le_iff_ne_zero.mpr hm0)
          (DirectSum.decompose (GradedComponent V) x m).2
      · simp [DFinsupp.notMem_support_iff.mp hnotmem]
    rw [eq_algebraMap_of_mem_gradedComponent_zero V hmem0]
    change algebraMap ℚ (WeightedExterior V)
        (augmentation V (DirectSum.decompose (GradedComponent V) x 0)) = 0
    rw [haug0, map_zero]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    simpa only [h0] using Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem ⟨m, Nat.one_le_iff_ne_zero.mpr hm0⟩
      (DirectSum.decompose (GradedComponent V) x m).2
/-- Cast product. -/
noncomputable def decomposableProduct {p q m : ℕ} (hpq : p + q = m)
    (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)) : ↥(GradedComponent V m) :=
  ⟨(a : WeightedExterior V) * (b : WeightedExterior V), hpq ▸ mul_mem_gradedComponent V a.2 b.2⟩
@[scoped simp] theorem coe_decomposableProduct {p q m : ℕ} (hpq : p + q = m)
    (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)) :
    (decomposableProduct V hpq a b : WeightedExterior V) =
      (a : WeightedExterior V) * (b : WeightedExterior V) := by rfl
/-- Decomposable set. -/
def decomposableGeneratorSet (m : ℕ) : Set ↥(GradedComponent V m) :=
  { z | ∃ (p q : ℕ), 1 ≤ p ∧ 1 ≤ q ∧ ∃ (hpq : p + q = m)
      (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)), decomposableProduct V hpq a b = z }
/-- The decomposable subspace `(I²)^m` inside `GradedComponent V m`. -/
noncomputable def DecomposableSubmodule (m : ℕ) : Submodule ℚ ↥(GradedComponent V m) :=
  Submodule.span ℚ (decomposableGeneratorSet V m)
theorem decomposableProduct_mem {p q m : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = m)
    (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)) :
    decomposableProduct V hpq a b ∈ DecomposableSubmodule V m :=
  Submodule.subset_span ⟨p, q, hp, hq, hpq, a, b, rfl⟩
/-- The degree-`m` indecomposable quotient `GradedComponent V m ⧸ DecomposableSubmodule V m`. -/
abbrev IndecomposableQuotient (m : ℕ) : Type u := ↥(GradedComponent V m) ⧸ DecomposableSubmodule V m
/-! ### 3. Exterior Hopf Coalgebra and Graded Dual Primitive Duality -/
/-- Coproduct generator. -/
noncomputable def exteriorComulGen : (⨁ k : ℕ, V k) →ₗ[ℚ] (ExtPow V ᵍ⊗[ℚ] ExtPow V) :=
  (GradedTensorProduct.includeLeft (ExtPow V) (ExtPow V)).toLinearMap.comp (ExteriorAlgebra.ι ℚ) +
    (GradedTensorProduct.includeRight (ExtPow V) (ExtPow V)).toLinearMap.comp (ExteriorAlgebra.ι ℚ)
theorem exteriorComulGen_sq_zero (u : ⨁ k : ℕ, V k) :
    exteriorComulGen V u * exteriorComulGen V u = 0 := by
  let a : ExtPow V 1 := ⟨ExteriorAlgebra.ι ℚ u, by simp⟩
  have h : exteriorComulGen V u = a.val ᵍ⊗ₜ[ℚ] 1 + 1 ᵍ⊗ₜ[ℚ] a.val := rfl
  rw [h, add_mul, mul_add, mul_add, GradedTensorProduct.tmul_one_mul_coe_tmul,
    GradedTensorProduct.tmul_one_mul_one_tmul, GradedTensorProduct.tmul_coe_mul_coe_tmul,
    GradedTensorProduct.tmul_coe_mul_one_tmul]
  simp [a, mul_one, one_mul, Units.neg_smul, one_smul, GradedTensorProduct.tmul,
    _root_.TensorProduct.zero_tmul, _root_.TensorProduct.tmul_zero, map_zero]
/-- Graded coproduct. -/
noncomputable def exteriorGradedComul : WeightedExterior V →ₐ[ℚ] (ExtPow V ᵍ⊗[ℚ] ExtPow V) :=
  ExteriorAlgebra.lift ℚ ⟨exteriorComulGen V, exteriorComulGen_sq_zero V⟩
/-- Exterior Hopf coproduct on `WeightedExterior V`. -/
noncomputable def exteriorComul :
    WeightedExterior V →ₗ[ℚ] WeightedExterior V ⊗[ℚ] WeightedExterior V :=
  (GradedTensorProduct.of ℚ (ExtPow V) (ExtPow V)).symm.toLinearMap.comp
    (exteriorGradedComul V).toLinearMap
@[scoped simp] theorem exteriorComul_one :
    exteriorComul V 1 = (1 : WeightedExterior V) ⊗ₜ[ℚ] (1 : WeightedExterior V) := by
  rw [exteriorComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    LinearEquiv.coe_toLinearMap, GradedTensorProduct.of_symm_one]
  rfl
@[scoped simp] theorem exteriorComul_gen (k : ℕ) (x : V k) : exteriorComul V (gen V k x) =
      gen V k x ⊗ₜ[ℚ] (1 : WeightedExterior V) + (1 : WeightedExterior V) ⊗ₜ[ℚ] gen V k x := by
  simp [exteriorComul, exteriorGradedComul, exteriorComulGen, gen, GradedTensorProduct.tmul]
/-- Homology `H_m`. -/
abbrev HomologyComponent (m : ℕ) : Type u := Module.Dual ℚ ↥(GradedComponent V m)
/-- Dual coproduct. -/
noncomputable def dualComulComponent {p q m : ℕ} (hpq : p + q = m) : HomologyComponent V m →ₗ[ℚ]
      Module.Dual ℚ (↥(GradedComponent V p) ⊗[ℚ] ↥(GradedComponent V q)) :=
  LinearMap.lcomp ℚ ℚ (hpq ▸ gradedMulMap V p q)
@[scoped simp] theorem dualComulComponent_apply_tmul {p q m : ℕ} (hpq : p + q = m)
    (φ : HomologyComponent V m) (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)) :
    dualComulComponent V hpq φ (a ⊗ₜ[ℚ] b) = φ (decomposableProduct V hpq a b) := by
  subst hpq
  simp [dualComulComponent, gradedMulMap, decomposableProduct]
/-- Extended class. -/
noncomputable def extendHomologyClass (m : ℕ) (φ : HomologyComponent V m) :
    Module.Dual ℚ (WeightedExterior V) := φ.comp (totalProj V m)
theorem extendHomologyClass_of_mem_ne {p m : ℕ} (φ : HomologyComponent V m)
    {a : WeightedExterior V} (ha : a ∈ GradedComponent V p) (hpm : p ≠ m) :
    extendHomologyClass V m φ a = 0 := by
  simp [extendHomologyClass, totalProj_of_mem_ne V ha hpm]
/-- Unital edge term. -/
noncomputable def unitalComulTerm (m p q : ℕ) (φ : HomologyComponent V m) :
    Module.Dual ℚ (↥(GradedComponent V p) ⊗[ℚ] ↥(GradedComponent V q)) :=
  _root_.TensorProduct.dualDistrib ℚ ↥(GradedComponent V p) ↥(GradedComponent V q)
    (((extendHomologyClass V m φ).comp (GradedComponent V p).subtype) ⊗ₜ[ℚ]
      ((augmentation V).toLinearMap.comp (GradedComponent V q).subtype) +
      ((augmentation V).toLinearMap.comp (GradedComponent V p).subtype) ⊗ₜ[ℚ]
      ((extendHomologyClass V m φ).comp (GradedComponent V q).subtype))
@[scoped simp] theorem unitalComulTerm_apply_tmul (m p q : ℕ) (φ : HomologyComponent V m)
    (a : ↥(GradedComponent V p)) (b : ↥(GradedComponent V q)) :
    unitalComulTerm V m p q φ (a ⊗ₜ[ℚ] b) =
      extendHomologyClass V m φ (a : WeightedExterior V) * augmentation V (b : WeightedExterior V) +
      augmentation V (a : WeightedExterior V) *
        extendHomologyClass V m φ (b : WeightedExterior V) :=
  by simp [unitalComulTerm]
/-- Hopf primitive law. -/
def IsHopfPrimitive (m : ℕ) (φ : HomologyComponent V m) : Prop :=
  ∀ (p q : ℕ) (hpq : p + q = m), dualComulComponent V hpq φ = unitalComulTerm V m p q φ
/-- Reduced coproduct zero. -/
def IsReducedCoproductZero (m : ℕ) (φ : HomologyComponent V m) : Prop :=
  ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → ∀ (hpq : p + q = m), dualComulComponent V hpq φ = 0
/-- The primitive subspace `PrimitiveSubspace V m ≤ HomologyComponent V m`. -/
noncomputable def PrimitiveSubspace (m : ℕ) : Submodule ℚ (HomologyComponent V m) where
  carrier := { φ | IsHopfPrimitive V m φ }
  zero_mem' _ _ _ := _root_.TensorProduct.ext' fun _ _ ↦ by simp [extendHomologyClass]
  add_mem' {φ₁ φ₂} h₁ h₂ p q hpq := _root_.TensorProduct.ext' fun a b ↦ by
    have e₁ := congr_arg (fun f ↦ f (a ⊗ₜ[ℚ] b)) (h₁ p q hpq)
    have e₂ := congr_arg (fun f ↦ f (a ⊗ₜ[ℚ] b)) (h₂ p q hpq)
    simp only [dualComulComponent_apply_tmul, LinearMap.add_apply, unitalComulTerm_apply_tmul,
      extendHomologyClass, LinearMap.comp_apply] at e₁ e₂ ⊢
    linarith
  smul_mem' c {φ} hφ p q hpq := _root_.TensorProduct.ext' fun a b ↦ by
    have e := congr_arg (fun f ↦ f (a ⊗ₜ[ℚ] b)) (hφ p q hpq)
    simp only [dualComulComponent_apply_tmul, LinearMap.smul_apply, unitalComulTerm_apply_tmul,
      extendHomologyClass, LinearMap.comp_apply, smul_eq_mul] at e ⊢
    linear_combination c * e
theorem counit_eq_zero_of_mem_primitiveSubspace_zero {φ : HomologyComponent V 0}
    (hφ : φ ∈ PrimitiveSubspace V 0) : φ ⟨1, one_mem_gradedComponent_zero V⟩ = 0 := by
  let u₀ : GradedPiece V 0 := ⟨1, one_mem_gradedComponent_zero V⟩
  have h00 := congr_arg (fun f ↦ f (u₀ ⊗ₜ[ℚ] u₀)) (hφ 0 0 rfl)
  have hprod : decomposableProduct V (rfl : 0 + 0 = 0) u₀ u₀ = u₀ := Subtype.ext (mul_one 1)
  simp only [dualComulComponent_apply_tmul, hprod, unitalComulTerm_apply_tmul, u₀,
    augmentation_one, mul_one, one_mul, extendHomologyClass, LinearMap.comp_apply,
    totalProj_one_zero] at h00
  linarith
@[scoped simp]
theorem primitiveSubspace_zero_eq_bot [Subsingleton (V 0)] : PrimitiveSubspace V 0 = ⊥ := by
  ext φ
  simp only [Submodule.mem_bot]
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ by simp [hφ]⟩
  have hone := counit_eq_zero_of_mem_primitiveSubspace_zero V hφ
  ext x
  have hx : x = augmentation V (x : WeightedExterior V) •
      (⟨1, one_mem_gradedComponent_zero V⟩ : GradedPiece V 0) := Subtype.ext (by
      simpa [augmentation, Algebra.algebraMap_eq_smul_one] using
        eq_algebraMap_of_mem_gradedComponent_zero V x.2)
  rw [hx, map_smul, hone, smul_zero, LinearMap.zero_apply]
local instance instSubsingletonPrimitiveZero [Subsingleton (V 0)] :
    Subsingleton ↥(PrimitiveSubspace V 0) := (primitiveSubspace_zero_eq_bot V).symm ▸ inferInstance
theorem mem_primitiveSubspace_iff_reducedCoproduct_zero [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m)
    (φ : HomologyComponent V m) : φ ∈ PrimitiveSubspace V m ↔ IsReducedCoproductZero V m φ := by
  refine ⟨fun hφ p q hp hq hpq ↦ _root_.TensorProduct.ext' fun a b ↦ ?_, fun hred p q hpq ↦ ?_⟩
  · have heq := congr_arg (fun f ↦ f (a ⊗ₜ[ℚ] b)) (hφ p q hpq)
    simp only [unitalComulTerm_apply_tmul, extendHomologyClass_of_mem_ne V φ a.2 (by omega),
      extendHomologyClass_of_mem_ne V φ b.2 (by omega),
      augmentation_eq_zero_of_mem_pos V hq b.2, augmentation_eq_zero_of_mem_pos V hp a.2,
      mul_zero, add_zero] at heq
    simpa using heq
  · by_cases hp0 : p = 0
    · subst hp0
      have hqm : q = m := by omega
      subst hqm
      refine _root_.TensorProduct.ext' fun a b ↦ ?_
      have hprod : decomposableProduct V hpq a b =
          augmentation V (a : WeightedExterior V) • b := Subtype.ext <|
        (congr_arg (· * (b : WeightedExterior V))
          (eq_algebraMap_of_mem_gradedComponent_zero V a.2)).trans (Algebra.smul_def _ _).symm
      have hb0 := augmentation_eq_zero_of_mem_pos V hm b.2
      simp [hprod, hb0, extendHomologyClass, totalProj_coe_same]
    · by_cases hq0 : q = 0
      · subst hq0
        have hpm : p = m := by omega
        subst hpm
        refine _root_.TensorProduct.ext' fun a b ↦ ?_
        have hb := eq_algebraMap_of_mem_gradedComponent_zero V b.2
        have hprod : decomposableProduct V hpq a b =
            augmentation V (b : WeightedExterior V) • a := Subtype.ext <| by
          calc
            (a : WeightedExterior V) * (b : WeightedExterior V) = (a : WeightedExterior V) *
                  algebraMap ℚ (WeightedExterior V) (augmentation V (b : WeightedExterior V)) :=
              congr_arg ((a : WeightedExterior V) * ·) hb
            _ = augmentation V (b : WeightedExterior V) • (a : WeightedExterior V) := by
              rw [← Algebra.commutes, Algebra.smul_def]
        have ha0 := augmentation_eq_zero_of_mem_pos V hm a.2
        simp [hprod, ha0, extendHomologyClass, totalProj_coe_same, mul_comm]
      · rw [hred p q (Nat.one_le_iff_ne_zero.mpr hp0) (Nat.one_le_iff_ne_zero.mpr hq0) hpq]
        refine _root_.TensorProduct.ext' fun a b ↦ ?_
        simp [extendHomologyClass_of_mem_ne V φ a.2 (by omega),
          extendHomologyClass_of_mem_ne V φ b.2 (by omega),
          augmentation_eq_zero_of_mem_pos V (Nat.one_le_iff_ne_zero.mpr hq0) b.2,
          augmentation_eq_zero_of_mem_pos V (Nat.one_le_iff_ne_zero.mpr hp0) a.2]
theorem mem_primitiveSubspace_iff_le_ker [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m)
    (φ : HomologyComponent V m) :
    φ ∈ PrimitiveSubspace V m ↔ DecomposableSubmodule V m ≤ LinearMap.ker φ := by
  rw [mem_primitiveSubspace_iff_reducedCoproduct_zero V hm φ, DecomposableSubmodule,
    Submodule.span_le]
  refine ⟨fun hred z hz ↦ ?_, fun hker p q hp hq hpq ↦ _root_.TensorProduct.ext' fun a b ↦ ?_⟩
  · rcases hz with ⟨p, q, hp, hq, hpq, a, b, rfl⟩
    simpa using congr_arg (fun f ↦ f (a ⊗ₜ[ℚ] b)) (hred p q hp hq hpq)
  · rw [dualComulComponent_apply_tmul, LinearMap.zero_apply]
    exact hker ⟨p, q, hp, hq, hpq, a, b, rfl⟩
/-- Exact Milnor–Moore duality `PrimitiveSubspace V m ≃ₗ[ℚ] Dual ℚ (IndecomposableQuotient V m)`. -/
noncomputable def primitiveEquivDualIndecomposable [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    ↥(PrimitiveSubspace V m) ≃ₗ[ℚ] Module.Dual ℚ (IndecomposableQuotient V m) where
  toFun φ := Submodule.liftQ (DecomposableSubmodule V m) φ.1
    ((mem_primitiveSubspace_iff_le_ker V hm φ.1).mp φ.2)
  map_add' _ _ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
  invFun ψ := ⟨ψ.comp (DecomposableSubmodule V m).mkQ,
    (mem_primitiveSubspace_iff_le_ker V hm _).mpr fun _ hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]⟩
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
/-- Duality pairing. -/
noncomputable def primitiveIndecomposablePairing [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    ↥(PrimitiveSubspace V m) →ₗ[ℚ] IndecomposableQuotient V m →ₗ[ℚ] ℚ :=
  (primitiveEquivDualIndecomposable V hm).toLinearMap
theorem primitiveIndecomposablePairing_nondegenerate [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    (primitiveIndecomposablePairing V hm).Nondegenerate := by
  refine ⟨fun φ hφ ↦ (primitiveEquivDualIndecomposable V hm).injective
      (LinearMap.ext fun q ↦ by simpa [primitiveIndecomposablePairing] using hφ q),
    fun q hq ↦ (Module.forall_dual_apply_eq_zero_iff ℚ q).mp fun ψ ↦ ?_⟩
  simpa [primitiveIndecomposablePairing] using hq ((primitiveEquivDualIndecomposable V hm).symm ψ)
theorem finrank_primitiveSubspace_eq_finrank_indecomposableQuotient [Subsingleton (V 0)]
    {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℚ ↥(PrimitiveSubspace V m) = Module.finrank ℚ (IndecomposableQuotient V m) := by
  rw [(primitiveEquivDualIndecomposable V hm).finrank_eq, Subspace.dual_finrank_eq]
/-! ### 4. Word-Length Projection and Master Indecomposable Structure Theorem -/
/-- Indecomposable map. -/
noncomputable def toIndecomposable (m : ℕ) : V m →ₗ[ℚ] IndecomposableQuotient V m :=
  (DecomposableSubmodule V m).mkQ.comp
    ((gen V m).codRestrict (GradedComponent V m) (gen_mem_gradedComponent V m))
@[scoped simp] theorem toIndecomposable_apply (m : ℕ) (v : V m) :
    toIndecomposable V m v = Submodule.Quotient.mk ⟨gen V m v, gen_mem_gradedComponent V m v⟩ := by
      rfl
/-- Word-`1` projection. -/
noncomputable def linearGeneratorProj (m : ℕ) : WeightedExterior V →ₗ[ℚ] V m :=
  (DirectSum.component ℚ ℕ V m).comp (ExteriorAlgebra.ιInv.comp (GradedAlgebra.proj (ExtPow V) 1))
@[scoped simp] theorem linearGeneratorProj_gen_same (m : ℕ) (v : V m) :
    linearGeneratorProj V m (gen V m v) = v := by
  have hmem1 : gen V m v ∈ ExtPow V 1 := by simp [ExtPow, gen]
  have hproj : GradedAlgebra.proj (ExtPow V) 1 (gen V m v) = gen V m v := by
    rw [GradedAlgebra.proj_apply]
    exact DirectSum.decompose_of_mem_same _ hmem1
  rw [linearGeneratorProj, LinearMap.comp_apply, LinearMap.comp_apply, hproj,
    gen_apply, ExteriorAlgebra.ι_leftInverse]
  simp
theorem wordLength_one_proj_eq_zero_of_mul_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a b : WeightedExterior V} (ha : a ∈ GradedComponent V p) (hb : b ∈ GradedComponent V q) :
    GradedAlgebra.proj (ExtPow V) 1 (a * b) = 0 := by
  have hpos_len : ∀ {r m : ℕ} {d : Fin r → ℕ}, 1 ≤ m → (∑ j, d j) = m → 1 ≤ r :=
    fun {r} _ _ hm hd ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp at hd
        omega
      · exact hpos
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, add_zero]
  | smul _ _ _ ih => rw [smul_mul_assoc, map_smul, ih, smul_zero]
  | mem _ hx =>
    rcases hx with ⟨r₁, d₁, v₁, hd₁, rfl⟩
    have hr₁ := hpos_len hp hd₁
    induction hb using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
    | smul _ _ _ ih => rw [mul_smul_comm, map_smul, ih, smul_zero]
    | mem _ hy =>
      rcases hy with ⟨r₂, d₂, v₂, hd₂, rfl⟩
      have hr₂ := hpos_len hq hd₂
      rw [GradedAlgebra.proj_apply]
      exact DirectSum.decompose_of_mem_ne _
        (SetLike.GradedMul.mul_mem (wordMonomial_mem_exteriorPower V r₁ d₁ v₁)
          (wordMonomial_mem_exteriorPower V r₂ d₂ v₂)) (by omega)
theorem decomposableSubmodule_le_ker_linearGeneratorProj (m : ℕ) : DecomposableSubmodule V m ≤
      LinearMap.ker ((linearGeneratorProj V m).comp (GradedComponent V m).subtype) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, _, hp, hq, _, a, b, rfl⟩
  simp [linearGeneratorProj, wordLength_one_proj_eq_zero_of_mul_pos V hp hq a.2 b.2]
/-- Quotient inverse. -/
noncomputable def fromIndecomposable (m : ℕ) : IndecomposableQuotient V m →ₗ[ℚ] V m :=
  Submodule.liftQ (DecomposableSubmodule V m)
    ((linearGeneratorProj V m).comp (GradedComponent V m).subtype)
    (decomposableSubmodule_le_ker_linearGeneratorProj V m)
@[scoped simp] theorem fromIndecomposable_comp_toIndecomposable (m : ℕ) :
    (fromIndecomposable V m).comp (toIndecomposable V m) = LinearMap.id :=
  LinearMap.ext (linearGeneratorProj_gen_same V m)
theorem toIndecomposable_injective (m : ℕ) : Function.Injective (toIndecomposable V m) := by
  intro v₁ v₂ hv
  have h := congr_arg (fromIndecomposable V m) hv
  have h₁ := DFunLike.congr_fun (fromIndecomposable_comp_toIndecomposable V m) v₁
  have h₂ := DFunLike.congr_fun (fromIndecomposable_comp_toIndecomposable V m) v₂
  exact h₁.symm.trans (h.trans h₂)
theorem toIndecomposable_surjective [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (toIndecomposable V m) := by
  intro q
  refine Submodule.Quotient.induction_on (DecomposableSubmodule V m) q fun ⟨x, hx⟩ ↦ ?_
  change ((DecomposableSubmodule V m).mkQ ⟨x, hx⟩) ∈ LinearMap.range (toIndecomposable V m)
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨r, d, v, hd, rfl⟩
    cases r with
    | zero =>
      simp only [Fin.sum_univ_zero] at hd
      omega
    | succ r =>
      cases r with
      | zero =>
        have hd0 : d 0 = m := by simpa using hd
        cases hd0
        refine ⟨v 0, ?_⟩
        rw [Submodule.mkQ_apply, toIndecomposable_apply]
        exact congr_arg Submodule.Quotient.mk (Subtype.ext (wordMonomial_one V d v).symm)
      | succ r =>
        by_cases hex0 : ∃ j : Fin (r + 2), d j = 0
        · rcases hex0 with ⟨j₀, hj₀⟩
          have hsub0 : Subsingleton (V (d j₀)) := hj₀.symm ▸ (inferInstance : Subsingleton (V 0))
          exact ⟨0, by simp [wordMonomial_eq_zero_of_entry_eq_zero V d v j₀ (hsub0.elim _ _)]⟩
        · push Not at hex0
          have hp : 1 ≤ d 0 := Nat.one_le_iff_ne_zero.mpr (hex0 0)
          have hq : 1 ≤ ∑ j : Fin (r + 1), d j.succ := by
            have h0s : 1 ≤ d (Fin.succ 0) := Nat.one_le_iff_ne_zero.mpr (hex0 (Fin.succ 0))
            have hle := Finset.single_le_sum (f := fun j : Fin (r + 1) ↦ d j.succ)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (r + 1)))
            omega
          have hpq : d 0 + ∑ j : Fin (r + 1), d j.succ = m := by rw [← Fin.sum_univ_succ d, hd]
          have hdecomp : (⟨wordMonomial V (r + 2) d v,
              wordMonomial_mem_gradedComponent V d v hd⟩ : GradedPiece V m) =
              decomposableProduct V hpq ⟨gen V (d 0) (v 0), gen_mem_gradedComponent V (d 0) (v 0)⟩
                ⟨wordMonomial V (r + 1) (fun j ↦ d j.succ) (fun j ↦ v j.succ),
                  wordMonomial_mem_gradedComponent V _ _ rfl⟩ :=
            Subtype.ext (wordMonomial_succ V d v)
          refine ⟨0, ?_⟩
          rw [map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hdecomp]
          exact decomposableProduct_mem V hp hq hpq _ _
  | zero => exact ⟨0, by simp⟩
  | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
    change (DecomposableSubmodule V m).mkQ (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩) ∈ _
    simpa only [map_add] using Submodule.add_mem _ ih₁ ih₂
  | smul c x₁ hx₁ ih₁ =>
    change (DecomposableSubmodule V m).mkQ (c • ⟨x₁, hx₁⟩) ∈ _
    simpa only [map_smul] using Submodule.smul_mem _ c ih₁
/-- Master indecomposable structure theorem: `IndecomposableQuotient V m ≃ₗ[ℚ] V m` (`m ≥ 1`). -/
noncomputable def indecomposableQuotientEquiv [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    IndecomposableQuotient V m ≃ₗ[ℚ] V m := (LinearEquiv.ofBijective (toIndecomposable V m)
    ⟨toIndecomposable_injective V m, toIndecomposable_surjective V hm⟩).symm
/-- Generator duality. -/
noncomputable def primitiveSubspaceEquivDualGen [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    ↥(PrimitiveSubspace V m) ≃ₗ[ℚ] Module.Dual ℚ (V m) :=
  (primitiveEquivDualIndecomposable V hm).trans (indecomposableQuotientEquiv V hm).symm.dualMap
theorem finrank_primitiveSubspace_eq_finrank_gen [Subsingleton (V 0)] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℚ ↥(PrimitiveSubspace V m) = Module.finrank ℚ (V m) := by
  rw [(primitiveSubspaceEquivDualGen V hm).finrank_eq, Subspace.dual_finrank_eq]
/-! ### 5. Borel's Even-Degree Primitive Vanishing and Odd-Degree Rank Theorems -/
omit [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)] in
/-- Predicate asserting that `V` is purely odd-graded (`V (2 * i)` is trivial for every `i : ℕ`). -/
@[expose]
def IsPurelyOddGraded : Prop := ∀ i : ℕ, Subsingleton (V (2 * i))
variable {V}
omit [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)] in
theorem IsPurelyOddGraded.subsingleton_zero (hodd : IsPurelyOddGraded V) :
    Subsingleton (V 0) := by simpa using hodd 0
theorem decomposableSubmodule_even_eq_top_of_odd_generators (hodd : IsPurelyOddGraded V) {i : ℕ}
    (hi : 1 ≤ i) : DecomposableSubmodule V (2 * i) = ⊤ := Submodule.Quotient.subsingleton_iff.mp <|
    @Equiv.subsingleton _ _
      ((@indecomposableQuotientEquiv V _ _ hodd.subsingleton_zero (2 * i) (by omega)).toEquiv)
      (hodd i)
theorem subsingleton_indecomposable_even_of_odd_generators (hodd : IsPurelyOddGraded V) {i : ℕ}
    (hi : 1 ≤ i) : Subsingleton (IndecomposableQuotient V (2 * i)) :=
  Submodule.Quotient.subsingleton_iff.mpr
    (decomposableSubmodule_even_eq_top_of_odd_generators hodd hi)
theorem subsingleton_primitive_even_of_odd_generators (hodd : IsPurelyOddGraded V) (i : ℕ) :
    Subsingleton ↥(PrimitiveSubspace V (2 * i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using @instSubsingletonPrimitiveZero V _ _ hodd.subsingleton_zero
  · have hdual : Subsingleton (Module.Dual ℚ (IndecomposableQuotient V (2 * i))) :=
      (Module.subsingleton_dual_iff ℚ).mpr
        (subsingleton_indecomposable_even_of_odd_generators hodd hi)
    exact @Equiv.subsingleton _ _
      ((@primitiveEquivDualIndecomposable V _ _ hodd.subsingleton_zero (2 * i) (by omega)).toEquiv)
      hdual
theorem finrank_primitive_even_eq_zero_of_odd_generators (hodd : IsPurelyOddGraded V) (i : ℕ) :
    Module.finrank ℚ ↥(PrimitiveSubspace V (2 * i)) = 0 := by
  have hsub := subsingleton_primitive_even_of_odd_generators hodd i
  exact Module.finrank_zero_of_subsingleton
/-- Odd indecomposables. -/
noncomputable def indecomposableQuotientOddEquiv (hodd : IsPurelyOddGraded V)
    (i : ℕ) : IndecomposableQuotient V (2 * i + 1) ≃ₗ[ℚ] V (2 * i + 1) :=
  @indecomposableQuotientEquiv V _ _ hodd.subsingleton_zero (2 * i + 1) (by omega)
/-- Odd primitives. -/
noncomputable def primitiveSubspaceOddEquivDual (hodd : IsPurelyOddGraded V)
    (i : ℕ) : ↥(PrimitiveSubspace V (2 * i + 1)) ≃ₗ[ℚ] Module.Dual ℚ (V (2 * i + 1)) :=
  @primitiveSubspaceEquivDualGen V _ _ hodd.subsingleton_zero (2 * i + 1) (by omega)
theorem finrank_primitive_odd_eq_of_odd_generators (hodd : IsPurelyOddGraded V) (i : ℕ) :
    Module.finrank ℚ ↥(PrimitiveSubspace V (2 * i + 1)) = Module.finrank ℚ (V (2 * i + 1)) :=
  @finrank_primitiveSubspace_eq_finrank_gen V _ _ hodd.subsingleton_zero (2 * i + 1) (by omega)
/-! ### 6. Cartan–Serre / Milnor–Moore Rational Hurewicz Bridge -/
/-- Cartan–Serre / Milnor–Moore rational Hurewicz bridge into `PrimitiveSubspace V m`. -/
structure MilnorMooreHurewiczBridge (V : ℕ → Type u)
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)] where
  /-- Homotopy groups `π_m`. -/
  homotopyGroup : ℕ → Type v
  /-- Group structure. -/
  [instAddCommGroup : ∀ m, AddCommGroup (homotopyGroup m)]
  /-- Hurewicz equiv. -/
  hurewiczEquiv : ∀ m : ℕ, (ℚ ⊗[ℤ] homotopyGroup m) ≃ₗ[ℚ] ↥(PrimitiveSubspace V m)
attribute [local instance] MilnorMooreHurewiczBridge.instAddCommGroup
theorem moduleFinite_ratTensor_of_intFinite (M : Type v) [AddCommGroup M] [Module.Finite ℤ M] :
    Module.Finite ℚ (ℚ ⊗[ℤ] M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ M
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] M) :=
    { toFun := fun c ↦ ∑ j : Fin n, c j ⊗ₜ[ℤ] f (Pi.single j 1)
      map_add' := fun _ _ ↦ by
        simp_rw [Pi.add_apply, _root_.TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul]
        exact (_root_.TensorProduct.smul_tmul' r (c j) (f (Pi.single j 1))).symm }
  refine Module.Finite.of_surjective Φ fun z ↦ ?_
  refine _root_.TensorProduct.inductionOn z (fun q m ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · obtain ⟨a, rfl⟩ := hf m
    refine ⟨fun j ↦ (a j : ℚ) * q, ?_⟩
    have ha : a = ∑ j : Fin n, a j • Pi.single j (1 : ℤ) :=
      funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [ha, map_sum, _root_.TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← _root_.TensorProduct.smul_tmul]
    simp [mul_comm]
  · rcases ih₁ with ⟨c₁, rfl⟩
    rcases ih₂ with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, map_add Φ c₁ c₂⟩
theorem finite_of_subsingleton_ratTensor (M : Type v) [AddCommGroup M] [Module.Finite ℤ M]
    (hsub : Subsingleton (ℚ ⊗[ℤ] M)) : Finite M := by
  classical
  have hfg : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, hι, p, hp, e, ⟨equiv⟩⟩ := @AddCommGroup.equiv_free_prod_directSum_zmod M _ hfg
  cases n with
  | zero =>
    have hfinZMod : ∀ i : ι, Finite (ZMod (p i ^ e i)) := fun i ↦
      @Finite.of_fintype _ (@ZMod.fintype (p i ^ e i) ⟨pow_ne_zero (e i) (hp i).ne_zero⟩)
    have hfinPi : Finite ((i : ι) → ZMod (p i ^ e i)) :=
      @Pi.finite ι _ (@Finite.of_fintype ι hι) hfinZMod
    let surj : ((i : ι) → ZMod (p i ^ e i)) → M := fun g ↦
      equiv.symm (0, ∑ i ∈ hι.elems, DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i (g i))
    refine @Finite.of_surjective _ M hfinPi surj fun m ↦ ⟨fun i ↦ (equiv m).2 i, ?_⟩
    have hfst : (equiv m).1 = 0 := Subsingleton.elim _ _
    have hsnd : ∑ i ∈ hι.elems, DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i ((equiv m).2 i) =
        (equiv m).2 := by
      generalize (equiv m).2 = d
      induction d using DirectSum.induction_on with
      | zero =>
        change ∑ i ∈ hι.elems, DirectSum.of (fun j ↦ ZMod (p j ^ e j)) i 0 = 0
        simp only [map_zero, Finset.sum_const_zero]
      | of i₀ x₀ =>
        rw [Finset.sum_eq_single i₀]
        · simp [DirectSum.of_eq_same]
        · intro j _ hj
          have hcomp : (DirectSum.of (fun l ↦ ZMod (p l ^ e l)) i₀ x₀) j = 0 :=
            @DirectSum.of_eq_of_ne ι (fun l ↦ ZMod (p l ^ e l)) _ _ i₀ j x₀ hj
          rw [hcomp, map_zero]
        · exact fun hnot ↦ (hnot (hι.complete i₀)).elim
      | add x y ihx ihy => simp_rw [DirectSum.add_apply, map_add, Finset.sum_add_distrib, ihx, ihy]
    dsimp only [surj]
    rw [hsnd, ← hfst, Prod.mk.eta, equiv.symm_apply_apply]
  | succ n =>
    let projInt : M →ₗ[ℤ] ℤ :=
      { toFun := fun m ↦ (equiv m).1 0, map_add' := by simp, map_smul' := by simp }
    let liftRat : (ℚ ⊗[ℤ] M) →ₗ[ℚ] ℚ := _root_.TensorProduct.AlgebraTensorModule.lift <|
        LinearMap.mk₂' ℚ ℤ (fun q m ↦ q * (projInt m : ℚ))
          (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
          (fun _ _ _ ↦ by
            simp only [map_add, Int.cast_add]
            ring)
          (fun _ _ _ ↦ by
            simp only [map_smul, smul_eq_mul, Int.cast_mul]
            ring)
    let m₀ : M := equiv.symm (Finsupp.single 0 1, 0)
    have h1 : liftRat ((1 : ℚ) ⊗ₜ[ℤ] m₀) = 1 := by simp [liftRat, projInt, m₀]
    have h0 : liftRat ((1 : ℚ) ⊗ₜ[ℤ] m₀) = 0 := by rw [hsub.elim ((1 : ℚ) ⊗ₜ[ℤ] m₀) 0, map_zero]
    exact absurd (h1.symm.trans h0) one_ne_zero
theorem finite_of_finrank_ratTensor_eq_zero (M : Type v) [AddCommGroup M] [Module.Finite ℤ M]
    (hfinrank : Module.finrank ℚ (ℚ ⊗[ℤ] M) = 0) : Finite M := by
  have hfin : Module.Finite ℚ (ℚ ⊗[ℤ] M) := moduleFinite_ratTensor_of_intFinite M
  exact finite_of_subsingleton_ratTensor M ((Module.finrank_zero_iff (R := ℚ)).mp hfinrank)
theorem MilnorMooreHurewiczBridge.subsingleton_ratHomotopy_even (B : MilnorMooreHurewiczBridge V)
    (hodd : IsPurelyOddGraded V) (i : ℕ) : Subsingleton (ℚ ⊗[ℤ] B.homotopyGroup (2 * i)) :=
  @Equiv.subsingleton _ _ (B.hurewiczEquiv (2 * i)).toEquiv
    (subsingleton_primitive_even_of_odd_generators hodd i)
theorem MilnorMooreHurewiczBridge.finrank_ratHomotopy_even_eq_zero
    (B : MilnorMooreHurewiczBridge V) (hodd : IsPurelyOddGraded V) (i : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] B.homotopyGroup (2 * i)) = 0 := by
  rw [(B.hurewiczEquiv (2 * i)).finrank_eq]
  exact finrank_primitive_even_eq_zero_of_odd_generators hodd i
theorem MilnorMooreHurewiczBridge.finite_homotopy_even_of_fg (B : MilnorMooreHurewiczBridge V)
    (hodd : IsPurelyOddGraded V) (i : ℕ) [Module.Finite ℤ (B.homotopyGroup (2 * i))] :
    Finite (B.homotopyGroup (2 * i)) := finite_of_subsingleton_ratTensor (B.homotopyGroup (2 * i))
    (B.subsingleton_ratHomotopy_even hodd i)
/-- Odd Hurewicz equiv. -/
noncomputable def MilnorMooreHurewiczBridge.ratHomotopyOddEquivDual
    (B : MilnorMooreHurewiczBridge V) (hodd : IsPurelyOddGraded V) (i : ℕ) :
    (ℚ ⊗[ℤ] B.homotopyGroup (2 * i + 1)) ≃ₗ[ℚ] Module.Dual ℚ (V (2 * i + 1)) :=
  (B.hurewiczEquiv (2 * i + 1)).trans (primitiveSubspaceOddEquivDual hodd i)
theorem MilnorMooreHurewiczBridge.finrank_ratHomotopy_odd_eq (B : MilnorMooreHurewiczBridge V)
    (hodd : IsPurelyOddGraded V) (i : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] B.homotopyGroup (2 * i + 1)) = Module.finrank ℚ (V (2 * i + 1)) := by
  rw [(B.hurewiczEquiv (2 * i + 1)).finrank_eq]
  exact finrank_primitive_odd_eq_of_odd_generators hodd i
/-! ### 7. Homogeneous Exterior Basis, Total Dimension, and Graded Euler Characteristic -/
section PoincareAndEuler
variable (V)
/-- Basis index. -/
abbrev GenIdx (K : ℕ) : Type := _root_.Lex (Σ k : Fin K, Fin (Module.finrank ℚ (V k.1)))
/-- Homogeneous degree of a basis index `u : GenIdx V K`. -/
abbrev genIdxDeg {K : ℕ} (u : GenIdx V K) : ℕ := (ofLex u).1.1
theorem card_genIdx_odd {N : ℕ} (hodd : IsPurelyOddGraded V) :
    Fintype.card (GenIdx V (2 * N)) = ∑ k ∈ Finset.range N, Module.finrank ℚ (V (2 * k + 1)) := by
  change Fintype.card (Σ k : Fin (2 * N), Fin (Module.finrank ℚ (V k.1))) = _
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k ↦ Module.finrank ℚ (V k)) (2 * N)]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hsub := hodd n
    have h0 : Module.finrank ℚ (V (2 * n)) = 0 := Module.finrank_zero_of_subsingleton
    rw [h0, add_zero]
theorem sum_genIdxDeg_eq (K : ℕ) :
    (∑ u : GenIdx V K, genIdxDeg V u) = ∑ k ∈ Finset.range K, k * Module.finrank ℚ (V k) := by
  change (∑ u : Σ k : Fin K, Fin (Module.finrank ℚ (V k.1)), u.1.1) = _
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ k * Module.finrank ℚ (V k)) K
/-- Bounded sum equiv. -/
noncomputable def boundedDirectSumEquiv {K : ℕ} (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) :
    (⨁ k : ℕ, V k) ≃ₗ[ℚ] ((k : Fin K) → V k.1) where
  toFun u k := u k.1
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun g := ∑ k : Fin K, DirectSum.lof ℚ ℕ V k.1 (g k)
  left_inv u := by
    induction u using DirectSum.induction_on with
    | zero =>
      change ∑ k : Fin K, DirectSum.lof ℚ ℕ V k.1 0 = 0
      simp only [map_zero, Finset.sum_const_zero]
    | of k x =>
      rw [← DirectSum.lof_eq_of ℚ]
      by_cases hk : k < K
      · dsimp only
        symm
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin K)]
        · simp [DirectSum.lof_eq_of]
        · intro j _ hj
          have hcomp : (DirectSum.lof ℚ ℕ V k x) j.1 = 0 :=
            @DirectSum.of_eq_of_ne ℕ V _ _ k j.1 x (fun heq ↦ hj (Fin.ext heq))
          rw [hcomp, map_zero]
        · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
      · have hx0 : x = 0 := (hsupp k (Nat.le_of_not_lt hk)).elim x 0
        subst hx0
        simp
    | add x y ih₁ ih₂ => simp_rw [DirectSum.add_apply, map_add, Finset.sum_add_distrib, ih₁, ih₂]
  right_inv g := by
    ext k
    change DirectSum.component ℚ ℕ V k.1 (∑ j : Fin K, DirectSum.lof ℚ ℕ V j.1 (g j)) = g k
    rw [map_sum]
    refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)).trans ?_
    · exact @DirectSum.of_eq_of_ne ℕ V _ _ j.1 k.1 (g j) (fun heq ↦ hj (Fin.ext heq.symm))
    · simp
/-- Generator basis. -/
noncomputable def homogeneousGenBasis [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) : Module.Basis (GenIdx V K) ℚ (⨁ k : ℕ, V k) :=
  ((Pi.basis fun k : Fin K ↦ Module.finBasis ℚ (V k.1)).reindex toLex).map
    (boundedDirectSumEquiv V hsupp).symm
theorem homogeneousGenBasis_apply [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) (u : GenIdx V K) : homogeneousGenBasis V hsupp u =
      DirectSum.lof ℚ ℕ V (genIdxDeg V u) (Module.finBasis ℚ (V (genIdxDeg V u)) (ofLex u).2) := by
  apply (boundedDirectSumEquiv V hsupp).injective
  rw [homogeneousGenBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.reindex_apply]
  ext k
  have h1 : (boundedDirectSumEquiv V hsupp)
      (DirectSum.lof ℚ ℕ V (genIdxDeg V u) (Module.finBasis ℚ (V (genIdxDeg V u)) (ofLex u).2)) k =
      (DirectSum.lof ℚ ℕ V (ofLex u).1.1 (Module.finBasis ℚ (V (ofLex u).1.1) (ofLex u).2)) k.1
  := by
    rfl
  rw [h1]
  change (Pi.basis fun j : Fin K ↦ Module.finBasis ℚ (V j.1)) (ofLex u) k = _
  rw [Pi.basis_apply]
  by_cases hk : k = (ofLex u).1
  · subst hk
    simp [DirectSum.lof_eq_of]
  · rw [Pi.single_eq_of_ne hk]
    exact (@DirectSum.of_eq_of_ne ℕ V _ _ (ofLex u).1.1 k.1 _ (fun heq ↦ hk (Fin.ext heq))).symm
/-- Exterior basis. -/
noncomputable def weightedExteriorBasis [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) :
    Module.Basis (Finset (GenIdx V K)) ℚ (WeightedExterior V) :=
  (homogeneousGenBasis V hsupp).ExteriorAlgebra
theorem weightedExteriorBasis_mem_gradedComponent [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) (s : Finset (GenIdx V K)) :
    weightedExteriorBasis V hsupp s ∈ GradedComponent V (∑ u ∈ s, genIdxDeg V u) := by
  let emb := s.orderEmbOfFin rfl
  have hval : weightedExteriorBasis V hsupp s = wordMonomial V #s (fun j ↦ genIdxDeg V (emb j))
      (fun j ↦ Module.finBasis ℚ (V (genIdxDeg V (emb j))) (ofLex (emb j)).2) := by
    rw [weightedExteriorBasis, ExteriorAlgebra.basis_apply]
    change ExteriorAlgebra.ιMulti ℚ #s (homogeneousGenBasis V hsupp ∘
      Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2) = _
    have hemb : (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.prodEquiv.symm s).2 :
        Fin #s → GenIdx V K) = emb := by rfl
    rw [hemb, wordMonomial]
    exact congr_arg (ExteriorAlgebra.ιMulti ℚ #s)
      (funext fun j ↦ homogeneousGenBasis_apply V hsupp (emb j))
  rw [hval]
  refine wordMonomial_mem_gradedComponent V _ _ ?_
  calc
    (∑ j : Fin #s, genIdxDeg V (emb j)) = ∑ j : Fin #s, genIdxDeg V (s.orderIsoOfFin rfl j).1 := by
      rfl
    _ = ∑ u : ↥s, genIdxDeg V u.1 :=
      Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv (fun u : ↥s ↦ genIdxDeg V u.1)
    _ = ∑ u ∈ s, genIdxDeg V u := Finset.sum_coe_sort s (genIdxDeg V)
/-- Explicit `ℚ`-basis of `GradedComponent V m` indexed by subsets `s` of total degree `m`. -/
noncomputable def gradedComponentBasis [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) (m : ℕ) :
    Module.Basis { s : Finset (GenIdx V K) // (∑ u ∈ s, genIdxDeg V u) = m } ℚ
      ↥(GradedComponent V m) := Module.Basis.mk
    (v := fun ⟨s, hs⟩ ↦ ⟨weightedExteriorBasis V hsupp s,
      hs ▸ weightedExteriorBasis_mem_gradedComponent V hsupp s⟩)
    (LinearIndependent.of_comp (GradedComponent V m).subtype
      ((weightedExteriorBasis V hsupp).linearIndependent.comp _ Subtype.val_injective))
    (by
      intro z _
      have hproj := congr_arg (totalProj V m)
        ((weightedExteriorBasis V hsupp).sum_repr (z : WeightedExterior V))
      rw [map_sum, totalProj_coe_same] at hproj
      rw [← hproj]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      rw [LinearMap.map_smul]
      by_cases hsm : (∑ u ∈ s, genIdxDeg V u) = m
      · rw [totalProj_coe_same V m ⟨weightedExteriorBasis V hsupp s,
          hsm ▸ weightedExteriorBasis_mem_gradedComponent V hsupp s⟩]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hsm⟩, rfl⟩)
      · rw [totalProj_of_mem_ne V (weightedExteriorBasis_mem_gradedComponent V hsupp s) hsm,
          smul_zero]
        exact Submodule.zero_mem _)
theorem finrank_gradedComponent_eq_card [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) (m : ℕ) : Module.finrank ℚ ↥(GradedComponent V m) =
      #{s : Finset (GenIdx V K) | (∑ u ∈ s, genIdxDeg V u) = m} := by
  rw [Module.finrank_eq_card_basis (gradedComponentBasis V hsupp m), Fintype.card_of_subtype]
  intro _
  simp
theorem finrank_homologyComponent_eq_card [∀ k, Module.Finite ℚ (V k)] {K : ℕ}
    (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) (m : ℕ) : Module.finrank ℚ (HomologyComponent V m) =
      #{s : Finset (GenIdx V K) | (∑ u ∈ s, genIdxDeg V u) = m} := by
  exact Subspace.dual_finrank_eq.trans (finrank_gradedComponent_eq_card V hsupp m)
theorem finrank_gradedComponent_top_eq_one [∀ k, Module.Finite ℚ (V k)] [Subsingleton (V 0)]
    {K : ℕ} (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) :
    Module.finrank ℚ ↥(GradedComponent V (∑ k ∈ Finset.range K, k * Module.finrank ℚ (V k))) =
      1 := by
  rw [finrank_gradedComponent_eq_card V hsupp, ← sum_genIdxDeg_eq V K]
  have hfilter : ({s : Finset (GenIdx V K) |
      (∑ u ∈ s, genIdxDeg V u) = ∑ u : GenIdx V K, genIdxDeg V u} :
        Finset (Finset (GenIdx V K))) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hsum ↦ ?_, fun hs ↦ by rw [hs]⟩
    by_contra hne
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : GenIdx V K, u₀ ∉ s := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_of_forall hall)
    have hpos : 1 ≤ genIdxDeg V u₀ := by
      rcases Nat.eq_zero_or_pos (genIdxDeg V u₀) with h0 | hp
      · have hfin0 : Module.finrank ℚ (V (genIdxDeg V u₀)) = 0 := by
          rw [h0]
          exact Module.finrank_zero_of_subsingleton
        exact Fin.elim0 (hfin0 ▸ (ofLex u₀).2)
      · exact hp
    have hins : (∑ u ∈ insert u₀ s, genIdxDeg V u) ≤ ∑ u : GenIdx V K, genIdxDeg V u :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [Finset.sum_insert hu₀] at hins
    omega
  rw [hfilter, Finset.card_singleton]
theorem finrank_homologyComponent_top_eq_one [∀ k, Module.Finite ℚ (V k)] [Subsingleton (V 0)]
    {K : ℕ} (hsupp : ∀ k, K ≤ k → Subsingleton (V k)) :
    Module.finrank ℚ (HomologyComponent V (∑ k ∈ Finset.range K, k * Module.finrank ℚ (V k))) =
      1 := by
  rw [finrank_homologyComponent_eq_card V hsupp, ← finrank_gradedComponent_eq_card V hsupp]
  exact finrank_gradedComponent_top_eq_one V hsupp
theorem sum_genIdxDeg_mem_range {K D : ℕ}
    (hD : (∑ k ∈ Finset.range K, k * Module.finrank ℚ (V k)) ≤ D) (s : Finset (GenIdx V K)) :
    (∑ u ∈ s, genIdxDeg V u) ∈ Finset.range (D + 1) := by
  rw [Finset.mem_range]
  have hle : (∑ u ∈ s, genIdxDeg V u) ≤ ∑ u : GenIdx V K, genIdxDeg V u :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [sum_genIdxDeg_eq] at hle
  omega
theorem sum_finrank_homologyComponent_eq_two_pow [∀ k, Module.Finite ℚ (V k)] {N D : ℕ}
    (hodd : IsPurelyOddGraded V) (hsupp : ∀ k, 2 * N ≤ k → Subsingleton (V k))
    (hD : (∑ k ∈ Finset.range (2 * N), k * Module.finrank ℚ (V k)) ≤ D) :
    (∑ m ∈ Finset.range (D + 1), Module.finrank ℚ (HomologyComponent V m)) =
      2 ^ (∑ k ∈ Finset.range N, Module.finrank ℚ (V (2 * k + 1))) := by
  simp_rw [finrank_homologyComponent_eq_card V hsupp]
  have hmaps : ((Finset.univ : Finset (Finset (GenIdx V (2 * N)))) :
      Set (Finset (GenIdx V (2 * N)))).MapsTo
        (fun s ↦ ∑ u ∈ s, genIdxDeg V u) (Finset.range (D + 1)) :=
    fun s _ ↦ Finset.mem_coe.mpr (sum_genIdxDeg_mem_range V hD s)
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_univ, Fintype.card_finset,
    card_genIdx_odd V hodd]
theorem euler_characteristic_eq_zero [∀ k, Module.Finite ℚ (V k)] {N D : ℕ}
    (hodd : IsPurelyOddGraded V) (hsupp : ∀ k, 2 * N ≤ k → Subsingleton (V k))
    (hpos : 1 ≤ ∑ k ∈ Finset.range N, Module.finrank ℚ (V (2 * k + 1)))
    (hD : (∑ k ∈ Finset.range (2 * N), k * Module.finrank ℚ (V k)) ≤ D) :
    (∑ m ∈ Finset.range (D + 1),
      (-1 : ℤ) ^ m * (Module.finrank ℚ (HomologyComponent V m) : ℤ)) = 0 := by
  simp_rw [finrank_homologyComponent_eq_card V hsupp]
  have hfib : (∑ m ∈ Finset.range (D + 1),
        (-1 : ℤ) ^ m * (#{s : Finset (GenIdx V (2 * N)) | (∑ u ∈ s, genIdxDeg V u) = m} : ℤ)) =
        ∑ s ∈ (Finset.univ : Finset (Finset (GenIdx V (2 * N)))),
          (-1 : ℤ) ^ (∑ u ∈ s, genIdxDeg V u) := by
    rw [← Finset.sum_fiberwise_of_maps_to fun s _ ↦ sum_genIdxDeg_mem_range V hD s]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst : (∑ s ∈ {s : Finset (GenIdx V (2 * N)) | (∑ u ∈ s, genIdxDeg V u) = m},
        (-1 : ℤ) ^ (∑ u ∈ s, genIdxDeg V u)) =
        ∑ _ ∈ {s : Finset (GenIdx V (2 * N)) | (∑ u ∈ s, genIdxDeg V u) = m}, (-1 : ℤ) ^ m :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfib]
  have hcard : 1 ≤ Fintype.card (GenIdx V (2 * N)) := by rwa [card_genIdx_odd V hodd]
  obtain ⟨u₀⟩ : Nonempty (GenIdx V (2 * N)) := Fintype.card_pos_iff.mp (by omega)
  have hu₀_odd : Odd (genIdxDeg V u₀) := by
    rcases Nat.even_or_odd (genIdxDeg V u₀) with ⟨q, hq⟩ | hodd_u
    · have h0 : Module.finrank ℚ (V (genIdxDeg V u₀)) = 0 := by
        rw [hq, ← two_mul]
        have hsub := hodd q
        exact Module.finrank_zero_of_subsingleton
      exact Fin.elim0 (h0 ▸ (ofLex u₀).2)
    · exact hodd_u
  let toggle : Finset (GenIdx V (2 * N)) → Finset (GenIdx V (2 * N)) :=
    fun s ↦ if u₀ ∈ s then s.erase u₀ else insert u₀ s
  refine Finset.sum_ninvolution toggle (fun s ↦ ?_) (fun s _ ↦ ?_) (fun _ ↦ Finset.mem_univ _)
    (fun s ↦ ?_)
  · dsimp only [toggle]
    split_ifs with hmem
    · rw [← Finset.sum_erase_add _ _ hmem, pow_add, hu₀_odd.neg_one_pow]
      ring
    · rw [Finset.sum_insert hmem, pow_add, hu₀_odd.neg_one_pow]
      ring
  · dsimp only [toggle]
    intro heq
    split_ifs at heq with hmem
    · exact (Finset.notMem_erase u₀ s) (heq.symm ▸ hmem)
    · exact hmem (heq ▸ Finset.mem_insert_self u₀ s)
  · dsimp only [toggle]
    by_cases hmem : u₀ ∈ s
    · simp [hmem, Finset.insert_erase hmem]
    · simp [hmem]
end PoincareAndEuler
/-! ### 8. Concrete Witnesses: `S³` and `SU(3)` (`H_8 ≠ 0` vs `Prim_8 = 0`) -/
/-- Spectrum space. -/
abbrev SpectrumSpace (S : Finset ℕ) (k : ℕ) : Type := Fin (if k ∈ S then 1 else 0) → ℚ
theorem subsingleton_spectrumSpace_of_notMem {S : Finset ℕ} {k : ℕ} (hk : k ∉ S) :
    Subsingleton (SpectrumSpace S k) := ⟨fun _ _ ↦ funext fun ⟨i, hi⟩ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim] at hi
    exact (Nat.not_lt_zero i hi).elim⟩
theorem finrank_spectrumSpace (S : Finset ℕ) (k : ℕ) :
    Module.finrank ℚ (SpectrumSpace S k) = if k ∈ S then 1 else 0 := by simp
theorem isPurelyOddGraded_spectrumSpace {S : Finset ℕ} (hS : ∀ k ∈ S, Odd k) :
    IsPurelyOddGraded (SpectrumSpace S) := fun i ↦
  subsingleton_spectrumSpace_of_notMem fun hmem ↦ by
    rcases hS (2 * i) hmem with ⟨q, hq⟩
    omega
/-- Unit vector. -/
def spectrumGenVec (S : Finset ℕ) (k : ℕ) : SpectrumSpace S k := fun _ ↦ 1
/-- Spectrum generator. -/
noncomputable def spectrumGen (S : Finset ℕ) (k : ℕ) : WeightedExterior (SpectrumSpace S) :=
  gen (SpectrumSpace S) k (spectrumGenVec S k)
/-- Spectrum coordinate. -/
noncomputable def spectrumCoord (S : Finset ℕ) {k : ℕ} (hk : k ∈ S) :
    (⨁ n : ℕ, SpectrumSpace S n) →ₗ[ℚ] ℚ :=
  (LinearMap.proj (R := ℚ) (⟨0, by simp [hk]⟩ : Fin (if k ∈ S then 1 else 0))).comp
    (DirectSum.component ℚ ℕ (SpectrumSpace S) k)
theorem spectrumGen_mul_ne_zero (S : Finset ℕ) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    spectrumGen S p * spectrumGen S q ≠ 0 := by
  let π₂ : (⨁ n : ℕ, SpectrumSpace S n) →ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearMap.pi ![spectrumCoord S hp, spectrumCoord S hq]
  let b₂ := Pi.basisFun ℚ (Fin 2)
  have map_p : π₂ (DirectSum.lof ℚ ℕ (SpectrumSpace S) p (spectrumGenVec S p)) = b₂ 0 := by
    ext i
    fin_cases i
    · simp [π₂, b₂, spectrumCoord, spectrumGenVec]
    · simp [π₂, b₂, spectrumCoord, DirectSum.component.of, hpq]
  have map_q : π₂ (DirectSum.lof ℚ ℕ (SpectrumSpace S) q (spectrumGenVec S q)) = b₂ 1 := by
    ext i
    fin_cases i
    · simp [π₂, b₂, spectrumCoord, DirectSum.component.of, hpq.symm]
    · simp [π₂, b₂, spectrumCoord, spectrumGenVec]
  intro hmul
  have himg := congr_arg (ExteriorAlgebra.map π₂) hmul
  rw [map_mul, map_zero] at himg
  change ExteriorAlgebra.map π₂ (ExteriorAlgebra.ι ℚ _) *
      ExteriorAlgebra.map π₂ (ExteriorAlgebra.ι ℚ _) = 0 at himg
  rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, map_p, map_q] at himg
  let s₀ : Set.powersetCard (Fin 2) 1 := ⟨{0}, rfl⟩
  let s₁ : Set.powersetCard (Fin 2) 1 := ⟨{1}, rfl⟩
  have hb₀ : b₂.ExteriorAlgebra s₀.1 = ExteriorAlgebra.ι ℚ (b₂ 0) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    change ExteriorAlgebra.ιMulti ℚ 1 _ = _
    have h0 := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem s₀.val s₀.prop 0)
    simp [ExteriorAlgebra.ιMulti_succ_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, h0]
  have hb₁ : b₂.ExteriorAlgebra s₁.1 = ExteriorAlgebra.ι ℚ (b₂ 1) := by
    rw [ExteriorAlgebra.basis_apply_powersetCard]
    change ExteriorAlgebra.ιMulti ℚ 1 _ = _
    have h1 := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem s₁.val s₁.prop 0)
    simp [ExteriorAlgebra.ιMulti_succ_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, h1]
  have hdisj : Disjoint s₀.1 s₁.1 := by decide
  rw [← hb₀, ← hb₁, ExteriorAlgebra.basis_mul_of_disjoint b₂ s₀ s₁ hdisj] at himg
  let u := Equiv.Perm.sign (Set.powersetCard.permOfDisjoint hdisj)
  have hbz : b₂.ExteriorAlgebra (Set.powersetCard.disjUnion hdisj).1 = 0 := by
    simpa [u, smul_smul] using congr_arg (u⁻¹ • ·) himg
  exact b₂.ExteriorAlgebra.ne_zero _ hbz
/-- **Witness 1 (`S³`)**: Graded generator space concentrated in degree `3`. -/
abbrev S3Generators : ℕ → Type := SpectrumSpace {3}
theorem isPurelyOddGraded_S3 : IsPurelyOddGraded S3Generators :=
  isPurelyOddGraded_spectrumSpace fun _ hk ↦ Finset.mem_singleton.mp hk ▸ ⟨1, rfl⟩
theorem supp_S3 : ∀ k, 2 * 2 ≤ k → Subsingleton (S3Generators k) := fun k hk ↦
  subsingleton_spectrumSpace_of_notMem fun hmem ↦ by
    have heq := Finset.mem_singleton.mp hmem
    omega
theorem total_and_euler_S3 :
    (∑ m ∈ Finset.range 4, Module.finrank ℚ (HomologyComponent S3Generators m)) = 2 ∧
      (∑ m ∈ Finset.range 4,
        (-1 : ℤ) ^ m * (Module.finrank ℚ (HomologyComponent S3Generators m) : ℤ)) = 0 := by
  have hsum : (∑ k ∈ Finset.range 2, Module.finrank ℚ (S3Generators (2 * k + 1))) = 1 := by
    simp only [finrank_spectrumSpace]
    decide
  have hD : (∑ k ∈ Finset.range (2 * 2), k * Module.finrank ℚ (S3Generators k)) ≤ 3 := by
    simp only [finrank_spectrumSpace]
    decide
  refine ⟨?_, euler_characteristic_eq_zero S3Generators isPurelyOddGraded_S3 supp_S3 (by omega) hD⟩
  rw [sum_finrank_homologyComponent_eq_two_pow S3Generators isPurelyOddGraded_S3 supp_S3 hD, hsum]
  rfl
theorem zmod2_two_zsmul (a : ZMod 2) : (2 : ℤ) • a = 0 := by
  revert a
  decide
theorem subsingleton_ratTensor_of_two_torsion {M : Type*} [AddCommGroup M]
    (h2 : ∀ t : M, (2 : ℤ) • t = 0) : Subsingleton (ℚ ⊗[ℤ] M) := ⟨fun x y ↦ by
  suffices h0 : ∀ z : ℚ ⊗[ℤ] M, z = 0 from (h0 x).trans (h0 y).symm
  intro z
  refine _root_.TensorProduct.inductionOn z (fun q t ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
  · have hdiv : q = (2 : ℤ) • (q / 2) := by
      rw [zsmul_eq_mul]
      ring
    rw [hdiv, _root_.TensorProduct.smul_tmul, h2 t, _root_.TensorProduct.tmul_zero]
  · rw [ih₁, ih₂, add_zero]⟩
/-- Torsion-free tensor. -/
noncomputable def ratTensorFreeProdTwoTorsionEquiv (n : ℕ) :
    (ℚ ⊗[ℤ] ((Fin n → ℤ) × ZMod 2)) ≃ₗ[ℚ] (Fin n → ℚ) :=
  LinearEquiv.ofLinearMap
    (_root_.TensorProduct.AlgebraTensorModule.lift <|
      LinearMap.mk₂' ℚ ℤ (fun q x i ↦ q * (x.1 i : ℚ))
        (fun _ _ _ ↦ funext fun _ ↦ add_mul _ _ _) (fun _ _ _ ↦ funext fun _ ↦ mul_assoc _ _ _)
        (fun _ _ _ ↦ funext fun _ ↦ by
          simp only [Prod.fst_add, Pi.add_apply, Int.cast_add]
          ring)
        (fun _ _ _ ↦ funext fun _ ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
          ring))
    { toFun := fun g ↦ ∑ i : Fin n, g i ⊗ₜ[ℤ] (Pi.single i 1, 0)
      map_add' := fun _ _ ↦ by
        simp_rw [Pi.add_apply, _root_.TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul]
        exact (_root_.TensorProduct.smul_tmul' r (g i) _).symm }
    (LinearMap.ext fun g ↦ funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply])
    (LinearMap.ext fun z ↦ by
      refine _root_.TensorProduct.inductionOn z (fun q x ↦ ?_) (fun _ _ ih₁ ih₂ ↦ ?_)
      · rcases x with ⟨f, t⟩
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          _root_.TensorProduct.AlgebraTensorModule.lift_apply]
        have htor : q ⊗ₜ[ℤ] ((0 : Fin n → ℤ), t) = 0 := by
          have hdiv : q = (2 : ℤ) • (q / 2) := by
            rw [zsmul_eq_mul]
            ring
          have h2t : (2 : ℤ) • ((0 : Fin n → ℤ), t) = 0 := Prod.ext (by simp) (zmod2_two_zsmul t)
          rw [hdiv, _root_.TensorProduct.smul_tmul, h2t, _root_.TensorProduct.tmul_zero]
        have hsplit : (f, t) = (f, 0) + (0, t) := by simp
        rw [hsplit, _root_.TensorProduct.tmul_add, htor, add_zero]
        have hf : (f, (0 : ZMod 2)) = ∑ i : Fin n, f i • (Pi.single i 1, (0 : ZMod 2)) := by
          refine Prod.ext (funext fun i ↦ ?_) ?_
          · rw [Prod.fst_sum, Finset.sum_apply]
            simp [Pi.single_apply]
          · rw [Prod.snd_sum]
            simp
        conv_rhs => rw [hf, _root_.TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← _root_.TensorProduct.smul_tmul]
        simp [zsmul_eq_mul, mul_comm]
      · simp only [map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂])
/-- `S³` homotopy model. -/
abbrev S3ModelHomotopy (m : ℕ) : Type := (Fin (if m ∈ ({3} : Finset ℕ) then 1 else 0) → ℤ) × ZMod 2
/-- Concrete `MilnorMooreHurewiczBridge` witness on `S3Generators` with `ZMod 2` torsion. -/
noncomputable def S3HurewiczBridge : MilnorMooreHurewiczBridge S3Generators where
  homotopyGroup := S3ModelHomotopy
  hurewiczEquiv m :=
    if hm : 1 ≤ m then
      (ratTensorFreeProdTwoTorsionEquiv _).trans <|
        (Pi.basisFun ℚ (Fin (if m ∈ ({3} : Finset ℕ) then 1 else 0))).toDualEquiv.trans
          (@primitiveSubspaceEquivDualGen S3Generators _ _
            isPurelyOddGraded_S3.subsingleton_zero m hm).symm
    else
      have hnot3 : m ∉ ({3} : Finset ℕ) := fun h3 ↦ by
        have heq := Finset.mem_singleton.mp h3
        omega
      have hsubL : Subsingleton (ℚ ⊗[ℤ] S3ModelHomotopy m) :=
        @Equiv.subsingleton _ _ (ratTensorFreeProdTwoTorsionEquiv _).toEquiv
          (subsingleton_spectrumSpace_of_notMem (S := {3}) hnot3)
      have hsubR : Subsingleton ↥(PrimitiveSubspace S3Generators m) := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · exact subsingleton_primitive_even_of_odd_generators isPurelyOddGraded_S3 0
        · omega
      { toFun := 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp, invFun := 0,
        left_inv := fun x ↦ hsubL.elim _ x, right_inv := fun y ↦ hsubR.elim _ y }
theorem finrank_S3Bridge_three_and_four :
    Module.finrank ℚ (ℚ ⊗[ℤ] S3HurewiczBridge.homotopyGroup 3) = 1 ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] S3HurewiczBridge.homotopyGroup 4) = 0 := by
  refine ⟨?_, S3HurewiczBridge.finrank_ratHomotopy_even_eq_zero isPurelyOddGraded_S3 2⟩
  rw [S3HurewiczBridge.finrank_ratHomotopy_odd_eq isPurelyOddGraded_S3 1, finrank_spectrumSpace]
  decide
/-- **Witness 2 (`SU(3)`)**: Graded generator space in degrees `3` and `5`. -/
abbrev SU3Generators : ℕ → Type := SpectrumSpace {3, 5}
theorem isPurelyOddGraded_SU3 : IsPurelyOddGraded SU3Generators :=
  isPurelyOddGraded_spectrumSpace fun _ hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk5
    · exact ⟨1, rfl⟩
    · exact Finset.mem_singleton.mp hk5 ▸ ⟨2, rfl⟩
theorem supp_SU3 : ∀ k, 2 * 3 ≤ k → Subsingleton (SU3Generators k) := fun k hk ↦
  subsingleton_spectrumSpace_of_notMem fun hmem ↦ by
    rcases Finset.mem_insert.mp hmem with rfl | hk5
    · omega
    · have h5 := Finset.mem_singleton.mp hk5
      omega
theorem total_finrank_and_euler_SU3 :
    (∑ m ∈ Finset.range 9, Module.finrank ℚ (HomologyComponent SU3Generators m)) = 4 ∧
      (∑ m ∈ Finset.range 9,
        (-1 : ℤ) ^ m * (Module.finrank ℚ (HomologyComponent SU3Generators m) : ℤ)) = 0 := by
  have hsum : (∑ k ∈ Finset.range 3, Module.finrank ℚ (SU3Generators (2 * k + 1))) = 2 := by
    simp only [finrank_spectrumSpace]
    decide
  have hD : (∑ k ∈ Finset.range (2 * 3), k * Module.finrank ℚ (SU3Generators k)) ≤ 8 := by
    simp only [finrank_spectrumSpace]
    decide
  refine ⟨?_, euler_characteristic_eq_zero SU3Generators isPurelyOddGraded_SU3 supp_SU3
    (by omega) hD⟩
  rw [sum_finrank_homologyComponent_eq_two_pow SU3Generators isPurelyOddGraded_SU3 supp_SU3 hD,
    hsum]
  rfl
/-- `SU(3)` degree-`8` class. -/
noncomputable def su3Class8 : ↥(GradedComponent SU3Generators 8) :=
  decomposableProduct SU3Generators (rfl : 3 + 5 = 8)
    ⟨spectrumGen {3, 5} 3, gen_mem_gradedComponent _ _ _⟩
    ⟨spectrumGen {3, 5} 5, gen_mem_gradedComponent _ _ _⟩
theorem su3Class8_ne_zero_and_decomposable :
    su3Class8 ≠ 0 ∧ su3Class8 ∈ DecomposableSubmodule SU3Generators 8 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : (su3Class8 : WeightedExterior SU3Generators) = 0 := congr_arg Subtype.val h0
    rw [su3Class8, coe_decomposableProduct] at hval
    exact spectrumGen_mul_ne_zero {3, 5} (p := 3) (q := 5) (by decide) (by decide) (by decide) hval
  · rw [su3Class8]
    exact decomposableProduct_mem SU3Generators (p := 3) (q := 5) (m := 8)
      (by decide) (by decide) rfl _ _
theorem finrank_SU3_homology_eight_and_primitive_zero :
    Module.finrank ℚ (HomologyComponent SU3Generators 8) = 1 ∧
      Module.finrank ℚ ↥(PrimitiveSubspace SU3Generators 8) = 0 := by
  refine ⟨?_, finrank_primitive_even_eq_zero_of_odd_generators isPurelyOddGraded_SU3 4⟩
  have htop : (∑ k ∈ Finset.range (2 * 3), k * Module.finrank ℚ (SU3Generators k)) = 8 := by
    simp only [finrank_spectrumSpace]
    decide
  have h0 : Subsingleton (SU3Generators 0) := isPurelyOddGraded_SU3.subsingleton_zero
  exact (congr_arg (fun d ↦ Module.finrank ℚ (HomologyComponent SU3Generators d)) htop.symm).trans
    (finrank_homologyComponent_top_eq_one SU3Generators supp_SU3)
/-! ### 9. Sharpness Counterexamples -/
/-- **Counterexample 1 (`EvenDeg2Generators`)**: Degree-`2` generator breaks even vanishing. -/
abbrev EvenDeg2Generators : ℕ → Type := SpectrumSpace {2}
local instance instSubsingletonEvenDeg2Zero : Subsingleton (EvenDeg2Generators 0) :=
  subsingleton_spectrumSpace_of_notMem (by decide)
theorem finrank_evenDeg2_indecomposable_and_primitive_two :
    Module.finrank ℚ (IndecomposableQuotient EvenDeg2Generators 2) = 1 ∧
      Module.finrank ℚ ↥(PrimitiveSubspace EvenDeg2Generators 2) = 1 := by
  have hind : Module.finrank ℚ (IndecomposableQuotient EvenDeg2Generators 2) = 1 := by
    rw [(indecomposableQuotientEquiv EvenDeg2Generators (m := 2) (by decide)).finrank_eq,
      finrank_spectrumSpace]
    decide
  have hprim : Module.finrank ℚ ↥(PrimitiveSubspace EvenDeg2Generators 2) = 1 := by
    rw [finrank_primitiveSubspace_eq_finrank_gen EvenDeg2Generators (m := 2) (by decide),
      finrank_spectrumSpace]
    decide
  exact ⟨hind, hprim⟩
theorem euler_characteristic_evenDeg2_eq_two : (∑ m ∈ Finset.range 3,
      (-1 : ℤ) ^ m * (Module.finrank ℚ (HomologyComponent EvenDeg2Generators m) : ℤ)) = 2 := by
  have hsupp : ∀ k, 3 ≤ k → Subsingleton (EvenDeg2Generators k) := fun k hk ↦
    subsingleton_spectrumSpace_of_notMem fun h ↦ by
      have h2 := Finset.mem_singleton.mp h
      omega
  have h0 : Module.finrank ℚ (HomologyComponent EvenDeg2Generators 0) = 1 :=
    Subspace.dual_finrank_eq.trans (finrank_gradedComponent_zero _)
  have h1 : Module.finrank ℚ (HomologyComponent EvenDeg2Generators 1) = 0 := by
    rw [finrank_homologyComponent_eq_card EvenDeg2Generators hsupp 1, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro s _ hsum
    have h2 : ∀ u ∈ s, genIdxDeg EvenDeg2Generators u = 2 := fun u _ ↦ by
      by_contra hne2
      have h0fin : Module.finrank ℚ (EvenDeg2Generators (genIdxDeg EvenDeg2Generators u)) = 0 := by
        rw [finrank_spectrumSpace]
        exact ite_eq_right_iff.mpr fun hmem ↦ (hne2 (Finset.mem_singleton.mp hmem)).elim
      exact Fin.elim0 (h0fin ▸ (ofLex u).2)
    rw [Finset.sum_const_nat h2] at hsum
    omega
  have h2 : Module.finrank ℚ (HomologyComponent EvenDeg2Generators 2) = 1 := by
    have htop : (∑ k ∈ Finset.range 3, k * Module.finrank ℚ (EvenDeg2Generators k)) = 2 := by
      simp only [finrank_spectrumSpace]
      decide
    exact (congr_arg (fun d ↦ Module.finrank ℚ (HomologyComponent EvenDeg2Generators d))
      htop.symm).trans (finrank_homologyComponent_top_eq_one EvenDeg2Generators hsupp)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
  norm_num
/-- **Counterexample 2 (`InfiniteTwoTorsionGroup`)**: Infinitely generated `2`-torsion `ℕ →₀ ZMod 2`
satisfies `Subsingleton (ℚ ⊗[ℤ] M)` (`finrank = 0`) yet is infinite. -/
abbrev InfiniteTwoTorsionGroup : Type := ℕ →₀ ZMod 2
theorem subsingleton_and_not_finite_infiniteTwoTorsion :
    Subsingleton (ℚ ⊗[ℤ] InfiniteTwoTorsionGroup) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] InfiniteTwoTorsionGroup) = 0 ∧ ¬ Finite InfiniteTwoTorsionGroup := by
  have hsub : Subsingleton (ℚ ⊗[ℤ] InfiniteTwoTorsionGroup) :=
    subsingleton_ratTensor_of_two_torsion fun a ↦ Finsupp.ext fun n ↦ zmod2_two_zsmul (a n)
  have hfinrank : Module.finrank ℚ (ℚ ⊗[ℤ] InfiniteTwoTorsionGroup) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hnotfin : ¬ Finite InfiniteTwoTorsionGroup := fun hfin ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2)) := fun m n hmn ↦ by
      by_contra hne
      have hm := congr_arg (fun f : ℕ →₀ ZMod 2 ↦ f m) hmn
      simp [Ne.symm hne] at hm
    have hfinNat : Finite ℕ := @Finite.of_injective _ _ hfin _ hinj
    exact not_finite ℕ
  exact ⟨hsub, hfinrank, hnotfin⟩
end PaperLib.Algebra.KTheory.MilnorMoore
