module

public import PaperLib.Combinatorics.MatroidHodge.SemiSmallChow

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Hodge–Riemann Relations and Lorentzian Signature for Matroid Chow Rings

Proves the mixed degree-1 Hodge–Riemann relation (`sigPos = 1`) for arbitrary tuples of ample
classes on finite products of matroid Chow rings, and passes to the nef boundary via closedness
of `sigPos ≤ 1` (`LinearMap.BilinForm.sigPos_le_of_tendsto`) to obtain the Lorentzian signature
bound for `(β_M, α_M)`.

## Main declarations
- `Matroid.sigPos_mixedWeightBilin_bergmanBeta_bergmanAlpha_le_one`: for every finite loopless
  matroid `M` of rank `d + 1`, `t ≥ 0`, and `k + 2 ≤ d`, the mixed-weight bilinear form
  `mixedWeightBilin (chowPiece ℝ M) d (chowDeg M hd) (β_M + t • α_M) α_M k hk` has `sigPos ≤ 1`.
-/

open Set Finset Filter Topology GradedAlgebra
open scoped TensorProduct

namespace Matroid

attribute [local instance] gradedAlgebraChowPiece

/-! ### 1. Bilinear Signature, Affine Product Continuity, and Tensor Contractions -/

section AuxHelpers

private lemma bilin_nonpos_and_eq_zero_of_sigPos_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsig : sigPos B.toQuadraticMap = 1) {w : V} (hw : 0 < B w w) {v : V} (hv : B w v = 0) :
    B v v ≤ 0 ∧ (B v v = 0 → v = 0) := by
  have hnonpos : ∀ u : V, B w u = 0 → B u u ≤ 0 := fun u hu ↦ by
    have hcs := B.mul_self_le_sq_of_sigPos_le_one hB hsig.le hw.le (y := u)
    rw [hu] at hcs
    by_contra hlt
    have hpos : 0 < B w w * B u u := mul_pos hw (not_le.mp hlt)
    linarith
  refine ⟨hnonpos v hv, fun hv0 ↦ ?_⟩
  by_contra hvne
  have hne0 : ∃ x : V, B v x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvne (hnd.1 v hall)
  obtain ⟨x, hx⟩ := hne0
  let x' : V := x - (B w x / B w w) • w
  have hwx' : B w x' = 0 := by
    simp only [x', map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne', sub_self]
  have hvx' : B v x' = B v x := by
    simp only [x', map_sub, map_smul, smul_eq_mul, hB.eq v w, hv, mul_zero, sub_zero]
  have hvx'_ne : B v x' ≠ 0 := hvx' ▸ hx
  let c : ℝ := (1 - B x' x') / (2 * B v x')
  let u : V := c • v + x'
  have hwu : B w u = 0 := by
    simp only [u, map_add, map_smul, smul_eq_mul, hv, hwx', mul_zero, add_zero]
  have huu : B u u = 1 := by
    have hsym : B x' v = B v x' := hB.eq x' v
    have h2 : 2 * B v x' ≠ 0 := mul_ne_zero two_ne_zero hvx'_ne
    have hc : (2 * B v x') * c = 1 - B x' x' := mul_div_cancel₀ _ h2
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv0, hsym]
    linarith
  linarith [hnonpos u hwu]

private lemma continuous_linearMap_finset_prod_affine {R : Type*} [CommRing R] [Algebra ℝ R]
    {ι : Type*} (s : Finset ι) (a b : ι → R) :
    ∀ (f : R →ₗ[ℝ] ℝ) (w : R),
      Continuous (fun t : ℝ ↦ f ((∏ j ∈ s, (a j + t • b j)) * w)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f w
    simp only [Finset.prod_empty, one_mul]
    exact continuous_const
  | insert j s hj ih =>
    intro f w
    have heq : (fun t : ℝ ↦ f ((∏ k ∈ insert j s, (a k + t • b k)) * w)) =
        fun t : ℝ ↦ f ((∏ k ∈ s, (a k + t • b k)) * (a j * w)) +
          t * f ((∏ k ∈ s, (a k + t • b k)) * (b j * w)) := by
      funext t
      rw [Finset.prod_insert hj, show (a j + t • b j) * (∏ k ∈ s, (a k + t • b k)) * w =
          (∏ k ∈ s, (a k + t • b k)) * (a j * w) +
            t • ((∏ k ∈ s, (a k + t • b k)) * (b j * w)) by
          rw [Algebra.smul_def, Algebra.smul_def]; ring,
        map_add, map_smul, smul_eq_mul]
    rw [heq]
    exact (ih f (a j * w)).add (continuous_id.mul (ih f (b j * w)))

private noncomputable def contractLeft {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] ℝ) : A ⊗[ℝ] B →ₗ[ℝ] B :=
  (TensorProduct.lid ℝ B).toLinearMap.comp (TensorProduct.map f LinearMap.id)

private lemma contractLeft_tmul {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] ℝ) (a : A) (b : B) :
    contractLeft f (a ⊗ₜ[ℝ] b) = f a • b := by
  simp [contractLeft]

private lemma contractLeft_mul_one_tmul {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (f : A →ₗ[ℝ] ℝ) (x : A ⊗[ℝ] B) (b : B) :
    contractLeft f (x * (1 ⊗ₜ[ℝ] b)) = contractLeft f x * b := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  | tmul a c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, contractLeft_tmul, contractLeft_tmul,
      smul_mul_assoc]

private lemma eq_zero_of_forall_contractLeft {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {z : A ⊗[ℝ] B}
    (hz : ∀ f : A →ₗ[ℝ] ℝ, contractLeft f z = 0) : z = 0 := by
  let bA := Module.Basis.ofVectorSpace ℝ A
  let bB := Module.Basis.ofVectorSpace ℝ B
  apply (bA.tensorProduct bB).repr.injective
  ext ⟨i, j⟩
  have hcomp : (bA.tensorProduct bB).coord (i, j) =
      (bB.coord j).comp (contractLeft (bA.coord i)) := by
    apply TensorProduct.ext'
    intro a b
    simp [Module.Basis.coord_apply, contractLeft_tmul, mul_comm]
  change (bA.tensorProduct bB).coord (i, j) z = 0
  rw [hcomp, LinearMap.comp_apply, hz (bA.coord i), map_zero]

private noncomputable def contractRight {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (g : B →ₗ[ℝ] ℝ) : A ⊗[ℝ] B →ₗ[ℝ] A :=
  (TensorProduct.rid ℝ A).toLinearMap.comp (TensorProduct.map LinearMap.id g)

private lemma contractRight_tmul {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (g : B →ₗ[ℝ] ℝ) (a : A) (b : B) :
    contractRight g (a ⊗ₜ[ℝ] b) = g b • a := by
  simp [contractRight]

private lemma contractRight_mul_tmul_one {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (g : B →ₗ[ℝ] ℝ) (x : A ⊗[ℝ] B) (a : A) :
    contractRight g (x * (a ⊗ₜ[ℝ] 1)) = contractRight g x * a := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  | tmul c b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, contractRight_tmul, contractRight_tmul,
      smul_mul_assoc]

private lemma eq_zero_of_forall_contractRight {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {z : A ⊗[ℝ] B}
    (hz : ∀ g : B →ₗ[ℝ] ℝ, contractRight g z = 0) : z = 0 := by
  let bA := Module.Basis.ofVectorSpace ℝ A
  let bB := Module.Basis.ofVectorSpace ℝ B
  apply (bA.tensorProduct bB).repr.injective
  ext ⟨i, j⟩
  have hcomp : (bA.tensorProduct bB).coord (i, j) =
      (bA.coord i).comp (contractRight (bB.coord j)) := by
    apply TensorProduct.ext'
    intro a b
    simp [Module.Basis.coord_apply, contractRight_tmul]
  change (bA.tensorProduct bB).coord (i, j) z = 0
  rw [hcomp, LinearMap.comp_apply, hz (bB.coord j), map_zero]

private lemma tensorPiece_zero_eq_span_one {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (hA0 : 𝒜 0 = Submodule.span ℝ {(1 : A)}) (hB0 : ℬ 0 = Submodule.span ℝ {(1 : B)}) :
    tensorPiece 𝒜 ℬ 0 = Submodule.span ℝ {(1 : A ⊗[ℝ] B)} := by
  apply le_antisymm
  · intro z hz
    refine Submodule.span_induction
      (p := fun u _ ↦ u ∈ Submodule.span ℝ {(1 : A ⊗[ℝ] B)})
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
      (fun r _ _ hu ↦ Submodule.smul_mem _ r hu) hz
    rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi; subst hj
    rw [hA0, Submodule.mem_span_singleton] at ha
    rw [hB0, Submodule.mem_span_singleton] at hb
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      ← Algebra.TensorProduct.one_def]
    exact Submodule.smul_mem _ (r * s) (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact SetLike.GradedOne.one_mem

private lemma tensorDegFull_eq_zero_of_mem_ne {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ k : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) (hk : k ≠ d₁ + d₂)
    {z : A ⊗[ℝ] B} (hz : z ∈ tensorPiece 𝒜 ℬ k) :
    tensorDegFull 𝒜 ℬ degA degB z = 0 := by
  refine Submodule.span_induction (p := fun u _ ↦ tensorDegFull 𝒜 ℬ degA degB u = 0)
    ?_ (map_zero _) (fun _ _ _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun r _ _ hu ↦ by rw [map_smul, hu, smul_zero]) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [tensorDegFull_tmul]
  by_cases hi : i = d₁
  · have hj : j ≠ d₂ := by omega
    rw [gradedProj_of_mem_ne ℬ hb hj, map_zero, mul_zero]
  · rw [gradedProj_of_mem_ne 𝒜 ha hi, map_zero, zero_mul]

private lemma tensorDegFull_eq_tensorDeg_gradedProj {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) (z : A ⊗[ℝ] B) :
    let _ := tensorGradedAlgebra 𝒜 ℬ
    tensorDegFull 𝒜 ℬ degA degB z =
      tensorDeg 𝒜 ℬ degA degB (gradedProj (tensorPiece 𝒜 ℬ) (d₁ + d₂) z) := by
  classical
  dsimp only
  let _ := tensorGradedAlgebra 𝒜 ℬ
  have hdec : z = ∑ k ∈ (DirectSum.decompose (tensorPiece 𝒜 ℬ) z).support,
      ((DirectSum.decompose (tensorPiece 𝒜 ℬ) z k : tensorPiece 𝒜 ℬ k) : A ⊗[ℝ] B) :=
    (DirectSum.sum_support_decompose (tensorPiece 𝒜 ℬ) z).symm
  conv_lhs => rw [hdec]
  rw [map_sum]
  by_cases hd_mem : d₁ + d₂ ∈ (DirectSum.decompose (tensorPiece 𝒜 ℬ) z).support
  · rw [Finset.sum_eq_single (d₁ + d₂)]
    · rfl
    · intro k _ hkd
      exact tensorDegFull_eq_zero_of_mem_ne 𝒜 ℬ degA degB hkd
        (DirectSum.decompose (tensorPiece 𝒜 ℬ) z k).2
    · intro h; exact (h hd_mem).elim
  · rw [Finset.sum_eq_zero]
    · have h0 : gradedProj (tensorPiece 𝒜 ℬ) (d₁ + d₂) z = 0 := by
        change DirectSum.decompose (tensorPiece 𝒜 ℬ) z (d₁ + d₂) = 0
        simpa [DFinsupp.mem_support_toFun] using hd_mem
      rw [h0, map_zero]
    · intro k hk
      have hkd : k ≠ d₁ + d₂ := fun h ↦ hd_mem (h ▸ hk)
      exact tensorDegFull_eq_zero_of_mem_ne 𝒜 ℬ degA degB hkd
        (DirectSum.decompose (tensorPiece 𝒜 ℬ) z k).2

private lemma exists_properFlat_of_one_le_d {α : Type*} (M : Matroid α) [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) (hd1 : 1 ≤ d) : Nonempty M.ProperFlat := by
  have hEne : M.E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hr0 : M.rank = 0 := by rw [← M.rk_ground, h, M.rk_empty]
    omega
  obtain ⟨e, he⟩ := hEne
  refine ⟨⟨Flat.ofClosure M {e}, ?_, ?_⟩⟩
  · refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h0 : M.closure {e} = ∅ := by
      have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq.symm
      simpa [Flat.coe_bot, loops_eq_empty] using this
    exact (h0 ▸ M.subset_closure {e} (Set.singleton_subset_iff.mpr he) (Set.mem_singleton e) :
      e ∈ (∅ : Set α))
  · refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have htop : M.closure {e} = M.E := by
      have := congrArg (fun K : M.Flat ↦ (K : Set α)) hEq
      simpa [Flat.coe_top] using this
    have hr1 : M.rank ≤ 1 := by
      rw [← M.rk_ground, ← htop, M.rk_closure_eq]
      exact (M.rk_le_ncard (Set.finite_singleton e)).trans (by simp)
    omega

end AuxHelpers

/-! ### 2. Finite Products of Matroid Chow Rings (`ChowProd`) -/

universe u

private inductive ChowProd (α : Type u)
  | single (M : Matroid α) [M.Finite] [M.Loopless] (d : ℕ) (hd : M.rank = d + 1)
  | prod (P Q : ChowProd α)

private structure RingPack.{v} where
  carrier : Type v
  commRing : CommRing carrier
  algebra : @Algebra ℝ carrier _ commRing.toSemiring

private abbrev ChowProd.topDeg {α : Type u} : ChowProd α → ℕ
  | single _ d _ => d
  | prod P Q => P.topDeg + Q.topDeg

private noncomputable abbrev ChowProd.pack {α : Type u} : ChowProd α → RingPack.{u}
  | single M _ _ => ⟨ChowRing ℝ M, inferInstance, inferInstance⟩
  | prod P Q =>
    let _ := P.pack.commRing
    let _ := P.pack.algebra
    let _ := Q.pack.commRing
    let _ := Q.pack.algebra
    ⟨P.pack.carrier ⊗[ℝ] Q.pack.carrier, inferInstance, inferInstance⟩

private abbrev ChowProd.Ring {α : Type u} (P : ChowProd α) : Type u :=
  P.pack.carrier

noncomputable local instance ChowProd.instCommRing {α : Type u} (P : ChowProd α) :
    CommRing P.Ring :=
  P.pack.commRing

noncomputable local instance ChowProd.instAlgebra {α : Type u} (P : ChowProd α) :
    Algebra ℝ P.Ring :=
  P.pack.algebra

private noncomputable abbrev ChowProd.piece {α : Type u} :
    (P : ChowProd α) → ℕ → Submodule ℝ P.Ring
  | single M _ _ => chowPiece ℝ M
  | prod P Q => tensorPiece P.piece Q.piece

noncomputable local instance ChowProd.instGradedAlgebra {α : Type u} :
    (P : ChowProd α) → GradedAlgebra P.piece
  | single M _ _ => gradedAlgebraChowPiece ℝ M
  | prod P Q =>
    let _ := P.instGradedAlgebra
    let _ := Q.instGradedAlgebra
    tensorGradedAlgebra P.piece Q.piece

local instance ChowProd.instFiniteDimensional {α : Type u} :
    (P : ChowProd α) → ∀ k, FiniteDimensional ℝ (P.piece k)
  | single M _ _ => finiteDimensional_chowPiece M
  | prod P Q =>
    let _ := P.instFiniteDimensional
    let _ := Q.instFiniteDimensional
    fun k ↦ instFiniteDimensionalTensorPiece P.piece Q.piece k

private lemma ChowProd.vanish {α : Type u} :
    ∀ (P : ChowProd α) (k : ℕ), P.topDeg < k → P.piece k = ⊥
  | single M _ hd, k, hk => chowPiece_vanish M hd k hk
  | prod P Q, _, hk => tensorPiece_eq_bot_of_gt P.vanish Q.vanish hk

private lemma ChowProd.piece_zero_eq_span_one {α : Type u} :
    ∀ (P : ChowProd α), P.piece 0 = Submodule.span ℝ {(1 : P.Ring)}
  | single M _ _ => chowPiece_zero_eq_span_one M
  | prod P Q => tensorPiece_zero_eq_span_one P.piece_zero_eq_span_one Q.piece_zero_eq_span_one

private noncomputable def ChowProd.counit {α : Type u} :
    (P : ChowProd α) → P.Ring →ₗ[ℝ] ℝ
  | single M _ _ =>
    (chowPieceZeroLinearEquiv ℝ M).symm.toLinearMap.comp (gradedProj (chowPiece ℝ M) 0)
  | prod P Q => tensorMulLinear P.counit Q.counit

private lemma ChowProd.counit_one {α : Type u} :
    ∀ (P : ChowProd α), P.counit 1 = 1
  | single M _ _ => by
    change (chowPieceZeroLinearEquiv ℝ M).symm (gradedProj (chowPiece ℝ M) 0 1) = 1
    rw [gradedProj_of_mem (chowPiece ℝ M) SetLike.GradedOne.one_mem]
    simpa using chowPieceZeroLinearEquiv_symm_algebraMap ℝ M 1
  | prod P Q => by
    change tensorMulLinear P.counit Q.counit (1 : P.Ring ⊗[ℝ] Q.Ring) = 1
    rw [Algebra.TensorProduct.one_def, tensorMulLinear_tmul, P.counit_one, Q.counit_one, mul_one]

local instance ChowProd.instNontrivial {α : Type u} (P : ChowProd α) : Nontrivial P.Ring :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by rw [← map_zero P.counit, h, P.counit_one])⟩⟩

private noncomputable def ChowProd.deg {α : Type u} :
    (P : ChowProd α) → P.piece P.topDeg →ₗ[ℝ] ℝ
  | single M _ hd => chowDeg M hd
  | prod P Q => tensorDeg P.piece Q.piece P.deg Q.deg

private noncomputable def ChowProd.degFull {α : Type u} :
    (P : ChowProd α) → P.Ring →ₗ[ℝ] ℝ
  | single M _ hd => chowDegFull M hd
  | prod P Q => tensorDegFull P.piece Q.piece P.deg Q.deg

private lemma ChowProd.deg_eq_degFull {α : Type u} :
    ∀ (P : ChowProd α) (z : P.piece P.topDeg), P.deg z = P.degFull z.1
  | single M _ hd, z => chowDeg_apply M hd z
  | prod _ _, _ => rfl

private lemma ChowProd.degFull_eq_deg_gradedProj {α : Type u} :
    ∀ (P : ChowProd α) (x : P.Ring), P.degFull x = P.deg (gradedProj P.piece P.topDeg x)
  | single M _ hd, x => chowDegFull_eq_chowDeg_gradedProj M hd x
  | prod P Q, z => tensorDegFull_eq_tensorDeg_gradedProj P.piece Q.piece P.deg Q.deg z

private lemma ChowProd.degFull_prod_tmul {α : Type u} (P Q : ChowProd α)
    (a : P.Ring) (b : Q.Ring) :
    (ChowProd.prod P Q).degFull (a ⊗ₜ[ℝ] b) = P.degFull a * Q.degFull b := by
  change tensorDegFull P.piece Q.piece P.deg Q.deg (a ⊗ₜ[ℝ] b) = P.degFull a * Q.degFull b
  rw [tensorDegFull_tmul, P.degFull_eq_deg_gradedProj, Q.degFull_eq_deg_gradedProj]

private def ChowProd.IsAmple {α : Type u} : (P : ChowProd α) → P.Ring → Prop
  | single M _ _, ℓ => IsAmpleChowClass M ℓ
  | prod P Q, ℓ => ∃ ℓP ℓQ, P.IsAmple ℓP ∧ Q.IsAmple ℓQ ∧ ℓ = ℓP ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓQ

private lemma ChowProd.IsAmple.mem_piece_one {α : Type u} :
    ∀ {P : ChowProd α} {ℓ : P.Ring}, P.IsAmple ℓ → ℓ ∈ P.piece 1
  | single _ _ _, _, h => h.mem_chowPiece_one
  | prod _ _, _, ⟨_, _, hP, hQ, rfl⟩ => tensorClass_mem_one hP.mem_piece_one hQ.mem_piece_one

private lemma ChowProd.IsAmple.add {α : Type u} :
    ∀ {P : ChowProd α} {ℓ₁ ℓ₂ : P.Ring}, P.IsAmple ℓ₁ → P.IsAmple ℓ₂ → P.IsAmple (ℓ₁ + ℓ₂)
  | single _ _ _, _, _, h₁, h₂ => IsAmpleChowClass.add h₁ h₂
  | prod _ _, _, _, ⟨a₁, b₁, ha₁, hb₁, rfl⟩, ⟨a₂, b₂, ha₂, hb₂, rfl⟩ =>
    ⟨a₁ + a₂, b₁ + b₂, ha₁.add ha₂, hb₁.add hb₂, by
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel⟩

private lemma ChowProd.IsAmple.smul {α : Type u} :
    ∀ {P : ChowProd α} {ℓ : P.Ring} {t : ℝ}, 0 < t → P.IsAmple ℓ → P.IsAmple (t • ℓ)
  | single _ _ _, _, _, ht, h => IsAmpleChowClass.smul ht h
  | prod _ _, _, t, ht, ⟨a, b, ha, hb, rfl⟩ =>
    ⟨t • a, t • b, ha.smul ht, hb.smul ht, by
      rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]⟩

private lemma ChowProd.IsAmple.convex_comb {α : Type u} {P : ChowProd α} {ℓ₁ ℓ₂ : P.Ring}
    (h₁ : P.IsAmple ℓ₁) (h₂ : P.IsAmple ℓ₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    P.IsAmple ((1 - t) • ℓ₁ + t • ℓ₂) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using h₁
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using h₂
    · exact (h₁.smul (by linarith)).add (h₂.smul ht0)

private lemma ChowProd.exists_isAmple {α : Type u} :
    ∀ (P : ChowProd α), ∃ ℓ : P.Ring, P.IsAmple ℓ
  | single M _ _ => exists_isAmpleChowClass M
  | prod P Q => by
    obtain ⟨ℓP, hP⟩ := P.exists_isAmple
    obtain ⟨ℓQ, hQ⟩ := Q.exists_isAmple
    exact ⟨ℓP ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓQ, ℓP, ℓQ, hP, hQ, rfl⟩

private theorem ChowProd.satisfiesKahlerPackage {α : Type u} :
    ∀ {P : ChowProd α} {ℓ : P.Ring} (hℓ : P.IsAmple ℓ),
      SatisfiesKahlerPackage P.piece P.topDeg P.deg hℓ.mem_piece_one
  | single _ _ hd, _, hℓ => satisfiesKahlerPackage_of_isAmpleChowClass hd hℓ
  | prod P Q, _, ⟨_, _, hP, hQ, rfl⟩ =>
    (P.satisfiesKahlerPackage hP).tensorProduct P.vanish Q.vanish (Q.satisfiesKahlerPackage hQ)

/-! ### 3. Positive Divisor Expansion on `ChowProd` -/

private lemma prod_annihilate_of_left {α : Type u} {P Q : ChowProd α} {ι : Type*}
    {D : ι → P.Ring}
    (hann : ∀ k, 1 ≤ k → ∀ y ∈ P.piece k, ∀ x : P.Ring, (∀ j, x * D j = 0) → x * y = 0)
    {k : ℕ} (hk : 1 ≤ k) {a : P.Ring} (ha : a ∈ P.piece k) (b : Q.Ring)
    {x : P.Ring ⊗[ℝ] Q.Ring} (hx : ∀ j, x * (D j ⊗ₜ[ℝ] (1 : Q.Ring)) = 0) :
    x * (a ⊗ₜ[ℝ] b) = 0 := by
  have h1 : x * (a ⊗ₜ[ℝ] (1 : Q.Ring)) = 0 := by
    refine eq_zero_of_forall_contractRight fun g ↦ ?_
    rw [contractRight_mul_tmul_one]
    refine hann k hk a ha (contractRight g x) fun j ↦ ?_
    rw [← contractRight_mul_tmul_one, hx j, map_zero]
  have hab : a ⊗ₜ[ℝ] b = (a ⊗ₜ[ℝ] (1 : Q.Ring)) * ((1 : P.Ring) ⊗ₜ[ℝ] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hab, ← mul_assoc, h1, zero_mul]

private lemma prod_annihilate_of_right {α : Type u} {P Q : ChowProd α} {ι : Type*}
    {D : ι → Q.Ring}
    (hann : ∀ k, 1 ≤ k → ∀ y ∈ Q.piece k, ∀ x : Q.Ring, (∀ j, x * D j = 0) → x * y = 0)
    {k : ℕ} (hk : 1 ≤ k) (a : P.Ring) {b : Q.Ring} (hb : b ∈ Q.piece k)
    {x : P.Ring ⊗[ℝ] Q.Ring} (hx : ∀ j, x * ((1 : P.Ring) ⊗ₜ[ℝ] D j) = 0) :
    x * (a ⊗ₜ[ℝ] b) = 0 := by
  have h1 : x * ((1 : P.Ring) ⊗ₜ[ℝ] b) = 0 := by
    refine eq_zero_of_forall_contractLeft fun f ↦ ?_
    rw [contractLeft_mul_one_tmul]
    refine hann k hk b hb (contractLeft f x) fun j ↦ ?_
    rw [← contractLeft_mul_one_tmul, hx j, map_zero]
  have hab : a ⊗ₜ[ℝ] b = ((1 : P.Ring) ⊗ₜ[ℝ] b) * (a ⊗ₜ[ℝ] (1 : Q.Ring)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hab, ← mul_assoc, h1, zero_mul]

private theorem ChowProd.exists_pos_divisor_decomp {α : Type u} :
    ∀ (P : ChowProd α) (_hd : 1 ≤ P.topDeg) {ℓ : P.Ring} (_hℓ : P.IsAmple ℓ),
      ∃ (ι : Type u) (_ : Fintype ι) (_ : Nonempty ι)
        (c : ι → ℝ) (Q : ι → ChowProd α) (D : ι → P.Ring)
        (φ : ∀ j, P.Ring →ₐ[ℝ] (Q j).Ring) (γ : ∀ j, (Q j).Ring →ₗ[ℝ] P.Ring),
        (∀ j, 0 < c j) ∧
        (∀ j, (Q j).topDeg = P.topDeg - 1) ∧
        (∀ j, D j ∈ P.piece 1) ∧
        (∀ j k a, a ∈ P.piece k → φ j a ∈ (Q j).piece k) ∧
        (∀ j a, P.IsAmple a → (Q j).IsAmple (φ j a)) ∧
        (∀ j a, P.degFull (a * D j) = (Q j).degFull (φ j a)) ∧
        (∀ j a, a * D j = γ j (φ j a)) ∧
        (ℓ = ∑ j : ι, c j • D j) ∧
        (∀ k, 1 ≤ k → ∀ y ∈ P.piece k, ∀ x : P.Ring, (∀ j, x * D j = 0) → x * y = 0)
  | single M d hd, hd1, ℓ, hℓ => by
    let _ := Fintype.ofFinite M.ProperFlat
    have hne : Nonempty M.ProperFlat := exists_properFlat_of_one_le_d M hd hd1
    obtain ⟨c₀, hc₀, rfl⟩ := hℓ
    obtain ⟨c, hc_pos, hℓ_exp⟩ := exists_pos_expansion_of_isStrictlySubmodular M hc₀
    let hdL : ∀ G : M.ProperFlat, (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 :=
      fun G ↦ by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
    let hdR : ∀ G : M.ProperFlat,
        (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 :=
      fun G ↦ by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
    let Q : M.ProperFlat → ChowProd α := fun G ↦
      let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
      let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
      ChowProd.prod (ChowProd.single (M ↾ (G : Set α)) (M.rk (G : Set α) - 1) (hdL G))
        (ChowProd.single (M ／ (G : Set α)) (M.rank - M.rk (G : Set α) - 1) (hdR G))
    refine ⟨M.ProperFlat, Fintype.ofFinite M.ProperFlat, hne, c, Q,
      fun G ↦ chowFlatClass ℝ M G, fun G ↦ chowDivisorMap G, fun G ↦ chowGysinMap G,
      hc_pos, fun G ↦ ?_, fun G ↦ chowFlatClass_mem_chowPiece_one ℝ M G,
      fun G k a ha ↦ chowDivisorMap_mem_tensorPiece G ha, fun G a ha ↦ ?_,
      fun G a ↦ ?_, fun G a ↦ ?_, hℓ_exp, fun k hk y hy x hx ↦ ?_⟩
    · change (M.rk (G : Set α) - 1) + (M.rank - M.rk (G : Set α) - 1) = d - 1
      have := G.one_le_rk; have := G.rk_lt_rank; omega
    · obtain ⟨ca, hca, rfl⟩ := ha
      obtain ⟨cL, cR, hcL, hcR, heq⟩ := chowDivisorMap_chowSubmodClass G hca
      exact ⟨chowSubmodClass (M ↾ (G : Set α)) cL, chowSubmodClass (M ／ (G : Set α)) cR,
        ⟨cL, hcL, rfl⟩, ⟨cR, hcR, rfl⟩, heq⟩
    · change chowDegFull M hd (a * chowFlatClass ℝ M G) =
        tensorDegFull (chowPiece ℝ (M ↾ (G : Set α))) (chowPiece ℝ (M ／ (G : Set α)))
          (chowDeg (M ↾ (G : Set α)) (hdL G)) (chowDeg (M ／ (G : Set α)) (hdR G))
          (chowDivisorMap G a)
      rw [chowDegFull_mul_chowFlatClass M hd G,
        tensorMulLinear_chowDegFull_eq_tensorDegFull _ _ (hdL G) (hdR G)]
    · dsimp only
      rw [← chowGysinMap_one_tmul_one G, mul_chowGysinMap,
        ← Algebra.TensorProduct.one_def, mul_one]
    · change y ∈ chowPiece ℝ M k at hy
      rw [chowPiece_eq_span_flagMonomials] at hy
      refine Submodule.span_induction (p := fun u _ ↦ x * u = 0) ?_ (mul_zero _)
        (fun _ _ _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
        (fun r _ _ ha ↦ by rw [mul_smul_comm, ha, smul_zero]) hy
      rintro _ ⟨s, _, hcard, rfl⟩
      classical
      obtain ⟨G, hGs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      rw [chowFlagMonomial_def, ← Finset.mul_prod_erase s _ hGs]
      calc x * (chowFlatClass ℝ M G * ∏ F ∈ s.erase G, chowFlatClass ℝ M F)
          = (x * chowFlatClass ℝ M G) * ∏ F ∈ s.erase G, chowFlatClass ℝ M F := by ring
        _ = 0 := by rw [hx G, zero_mul]
  | prod P Q, hd1, ℓ, hℓ => by
    obtain ⟨ℓP, ℓQ, hℓP, hℓQ, rfl⟩ := hℓ
    by_cases hP0 : P.topDeg = 0
    · have hQ1 : 1 ≤ Q.topDeg := by change 1 ≤ P.topDeg + Q.topDeg at hd1; omega
      have hℓP0 : ℓP = 0 := by
        have hmem := hℓP.mem_piece_one
        rw [P.vanish 1 (by omega), Submodule.mem_bot] at hmem
        exact hmem
      obtain ⟨ιQ, hfinQ, hneQ, cQ, Q', DQ, φQ, γQ, hcQ, hdegQ, hDQ, hφQ_mem, hφQ_amp,
        hφQ_deg, hγQ, hℓQ_exp, hannQ⟩ := Q.exists_pos_divisor_decomp hQ1 hℓQ
      let Qnew : ιQ → ChowProd α := fun j ↦ ChowProd.prod P (Q' j)
      let Dnew : ιQ → (ChowProd.prod P Q).Ring := fun j ↦ (1 : P.Ring) ⊗ₜ[ℝ] DQ j
      let φnew : ∀ j, (ChowProd.prod P Q).Ring →ₐ[ℝ] (Qnew j).Ring := fun j ↦
        Algebra.TensorProduct.map (AlgHom.id ℝ P.Ring) (φQ j)
      let γnew : ∀ j, (Qnew j).Ring →ₗ[ℝ] (ChowProd.prod P Q).Ring := fun j ↦
        TensorProduct.map LinearMap.id (γQ j)
      refine ⟨ιQ, hfinQ, hneQ, cQ, Qnew, Dnew, φnew, γnew, hcQ, fun j ↦ ?_, fun j ↦ ?_,
        fun j k z hz ↦ ?_, fun j a ha ↦ ?_, fun j z ↦ ?_, fun j z ↦ ?_, ?_,
        fun k hk y hy x hx ↦ ?_⟩
      · change P.topDeg + (Q' j).topDeg = P.topDeg + Q.topDeg - 1
        have := hdegQ j; omega
      · exact tmul_mem_tensorPiece_of_eq (zero_add 1) SetLike.GradedOne.one_mem (hDQ j)
      · refine Submodule.span_induction (p := fun u _ ↦ φnew j u ∈ (Qnew j).piece k)
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hz
        rintro _ ⟨i, m, him, a, ha, b, hb, rfl⟩
        exact tmul_mem_tensorPiece_of_eq him ha (hφQ_mem j m b hb)
      · obtain ⟨aP, aQ, haP, haQ, rfl⟩ := ha
        refine ⟨aP, φQ j aQ, haP, hφQ_amp j aQ haQ, ?_⟩
        dsimp only [φnew]
        rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, AlgHom.id_apply, map_one]
      · induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
        | tmul a b =>
          change (ChowProd.prod P Q).degFull ((a ⊗ₜ[ℝ] b) * ((1 : P.Ring) ⊗ₜ[ℝ] DQ j)) =
            (ChowProd.prod P (Q' j)).degFull (a ⊗ₜ[ℝ] φQ j b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ChowProd.degFull_prod_tmul,
            ChowProd.degFull_prod_tmul, hφQ_deg j b]
      · induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
        | tmul a b =>
          change (a ⊗ₜ[ℝ] b) * ((1 : P.Ring) ⊗ₜ[ℝ] DQ j) = a ⊗ₜ[ℝ] γQ j (φQ j b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hγQ j b]
      · rw [hℓP0, TensorProduct.zero_tmul, zero_add, hℓQ_exp, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.tmul_smul]
      · refine Submodule.span_induction (p := fun u _ ↦ x * u = 0) ?_ (mul_zero _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
          (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hy
        rintro _ ⟨i, m, him, a, ha, b, hb, rfl⟩
        by_cases hi : i = 0
        · exact prod_annihilate_of_right hannQ (by omega) a hb hx
        · rw [P.vanish i (by omega), Submodule.mem_bot] at ha
          rw [ha, TensorProduct.zero_tmul, mul_zero]
    · by_cases hQ0 : Q.topDeg = 0
      · have hP1 : 1 ≤ P.topDeg := by omega
        have hℓQ0 : ℓQ = 0 := by
          have hmem := hℓQ.mem_piece_one
          rw [Q.vanish 1 (by omega), Submodule.mem_bot] at hmem
          exact hmem
        obtain ⟨ιP, hfinP, hneP, cP, P', DP, φP, γP, hcP, hdegP, hDP, hφP_mem, hφP_amp,
          hφP_deg, hγP, hℓP_exp, hannP⟩ := P.exists_pos_divisor_decomp hP1 hℓP
        let Qnew : ιP → ChowProd α := fun i ↦ ChowProd.prod (P' i) Q
        let Dnew : ιP → (ChowProd.prod P Q).Ring := fun i ↦ DP i ⊗ₜ[ℝ] (1 : Q.Ring)
        let φnew : ∀ i, (ChowProd.prod P Q).Ring →ₐ[ℝ] (Qnew i).Ring := fun i ↦
          Algebra.TensorProduct.map (φP i) (AlgHom.id ℝ Q.Ring)
        let γnew : ∀ i, (Qnew i).Ring →ₗ[ℝ] (ChowProd.prod P Q).Ring := fun i ↦
          TensorProduct.map (γP i) LinearMap.id
        refine ⟨ιP, hfinP, hneP, cP, Qnew, Dnew, φnew, γnew, hcP, fun i ↦ ?_, fun i ↦ ?_,
          fun i k z hz ↦ ?_, fun i a ha ↦ ?_, fun i z ↦ ?_, fun i z ↦ ?_, ?_,
          fun k hk y hy x hx ↦ ?_⟩
        · change (P' i).topDeg + Q.topDeg = P.topDeg + Q.topDeg - 1
          have := hdegP i; omega
        · exact tmul_mem_tensorPiece_of_eq (add_zero 1) (hDP i) SetLike.GradedOne.one_mem
        · refine Submodule.span_induction (p := fun u _ ↦ φnew i u ∈ (Qnew i).piece k)
            ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
            (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hz
          rintro _ ⟨i', m, him, a, ha, b, hb, rfl⟩
          exact tmul_mem_tensorPiece_of_eq him (hφP_mem i i' a ha) hb
        · obtain ⟨aP, aQ, haP, haQ, rfl⟩ := ha
          refine ⟨φP i aP, aQ, hφP_amp i aP haP, haQ, ?_⟩
          dsimp only [φnew]
          rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
            AlgHom.id_apply, AlgHom.id_apply, map_one]
        · induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | tmul a b =>
            change (ChowProd.prod P Q).degFull ((a ⊗ₜ[ℝ] b) * (DP i ⊗ₜ[ℝ] (1 : Q.Ring))) =
              (ChowProd.prod (P' i) Q).degFull (φP i a ⊗ₜ[ℝ] b)
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ChowProd.degFull_prod_tmul,
              ChowProd.degFull_prod_tmul, hφP_deg i a]
        · induction z using TensorProduct.inductionOn with
          | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
          | tmul a b =>
            change (a ⊗ₜ[ℝ] b) * (DP i ⊗ₜ[ℝ] (1 : Q.Ring)) = γP i (φP i a) ⊗ₜ[ℝ] b
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hγP i a]
        · rw [hℓQ0, TensorProduct.tmul_zero, add_zero, hℓP_exp, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← TensorProduct.smul_tmul']
        · refine Submodule.span_induction (p := fun u _ ↦ x * u = 0) ?_ (mul_zero _)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
            (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hy
          rintro _ ⟨i', m, him, a, ha, b, hb, rfl⟩
          by_cases hm : m = 0
          · exact prod_annihilate_of_left hannP (by omega) ha b hx
          · rw [Q.vanish m (by omega), Submodule.mem_bot] at hb
            rw [hb, TensorProduct.tmul_zero, mul_zero]
      · have hP1 : 1 ≤ P.topDeg := by omega
        have hQ1 : 1 ≤ Q.topDeg := by omega
        obtain ⟨ιP, hfinP, hneP, cP, P', DP, φP, γP, hcP, hdegP, hDP, hφP_mem, hφP_amp,
          hφP_deg, hγP, hℓP_exp, hannP⟩ := P.exists_pos_divisor_decomp hP1 hℓP
        obtain ⟨ιQ, hfinQ, _, cQ, Q', DQ, φQ, γQ, hcQ, hdegQ, hDQ, hφQ_mem, hφQ_amp,
          hφQ_deg, hγQ, hℓQ_exp, hannQ⟩ := Q.exists_pos_divisor_decomp hQ1 hℓQ
        let cnew : ιP ⊕ ιQ → ℝ := Sum.elim cP cQ
        let Qnew : ιP ⊕ ιQ → ChowProd α := fun
          | Sum.inl i => ChowProd.prod (P' i) Q
          | Sum.inr j => ChowProd.prod P (Q' j)
        let Dnew : ιP ⊕ ιQ → (ChowProd.prod P Q).Ring := fun
          | Sum.inl i => DP i ⊗ₜ[ℝ] (1 : Q.Ring)
          | Sum.inr j => (1 : P.Ring) ⊗ₜ[ℝ] DQ j
        let φnew : ∀ s, (ChowProd.prod P Q).Ring →ₐ[ℝ] (Qnew s).Ring := fun
          | Sum.inl i => Algebra.TensorProduct.map (φP i) (AlgHom.id ℝ Q.Ring)
          | Sum.inr j => Algebra.TensorProduct.map (AlgHom.id ℝ P.Ring) (φQ j)
        let γnew : ∀ s, (Qnew s).Ring →ₗ[ℝ] (ChowProd.prod P Q).Ring := fun
          | Sum.inl i => TensorProduct.map (γP i) LinearMap.id
          | Sum.inr j => TensorProduct.map LinearMap.id (γQ j)
        refine ⟨ιP ⊕ ιQ, inferInstance, ⟨Sum.inl hneP.some⟩, cnew, Qnew, Dnew, φnew, γnew,
          (fun | Sum.inl i => hcP i | Sum.inr j => hcQ j),
          fun s ↦ by
            rcases s with i | j
            · change (P' i).topDeg + Q.topDeg = P.topDeg + Q.topDeg - 1
              have := hdegP i; omega
            · change P.topDeg + (Q' j).topDeg = P.topDeg + Q.topDeg - 1
              have := hdegQ j; omega,
          fun s ↦ by
            rcases s with i | j
            · exact tmul_mem_tensorPiece_of_eq (add_zero 1) (hDP i) SetLike.GradedOne.one_mem
            · exact tmul_mem_tensorPiece_of_eq (zero_add 1) SetLike.GradedOne.one_mem (hDQ j),
          fun s k z hz ↦ ?_, fun s a ha ↦ ?_, fun s z ↦ ?_, fun s z ↦ ?_, ?_,
          fun k hk y hy x hx ↦ ?_⟩
        · rcases s with i | j
          · refine Submodule.span_induction
              (p := fun u _ ↦ φnew (Sum.inl i) u ∈ (Qnew (Sum.inl i)).piece k)
              ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
              (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hz
            rintro _ ⟨i', m, him, a, ha, b, hb, rfl⟩
            exact tmul_mem_tensorPiece_of_eq him (hφP_mem i i' a ha) hb
          · refine Submodule.span_induction
              (p := fun u _ ↦ φnew (Sum.inr j) u ∈ (Qnew (Sum.inr j)).piece k)
              ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
              (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hz
            rintro _ ⟨i', m, him, a, ha, b, hb, rfl⟩
            exact tmul_mem_tensorPiece_of_eq him ha (hφQ_mem j m b hb)
        · obtain ⟨aP, aQ, haP, haQ, rfl⟩ := ha
          rcases s with i | j
          · refine ⟨φP i aP, aQ, hφP_amp i aP haP, haQ, ?_⟩
            dsimp only [φnew]
            rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
              AlgHom.id_apply, AlgHom.id_apply, map_one]
          · refine ⟨aP, φQ j aQ, haP, hφQ_amp j aQ haQ, ?_⟩
            dsimp only [φnew]
            rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
              AlgHom.id_apply, AlgHom.id_apply, map_one]
        · rcases s with i | j
          · induction z using TensorProduct.inductionOn with
            | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
            | tmul a b =>
              change (ChowProd.prod P Q).degFull ((a ⊗ₜ[ℝ] b) * (DP i ⊗ₜ[ℝ] (1 : Q.Ring))) =
                (ChowProd.prod (P' i) Q).degFull (φP i a ⊗ₜ[ℝ] b)
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ChowProd.degFull_prod_tmul,
                ChowProd.degFull_prod_tmul, hφP_deg i a]
          · induction z using TensorProduct.inductionOn with
            | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
            | tmul a b =>
              change (ChowProd.prod P Q).degFull ((a ⊗ₜ[ℝ] b) * ((1 : P.Ring) ⊗ₜ[ℝ] DQ j)) =
                (ChowProd.prod P (Q' j)).degFull (a ⊗ₜ[ℝ] φQ j b)
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ChowProd.degFull_prod_tmul,
                ChowProd.degFull_prod_tmul, hφQ_deg j b]
        · rcases s with i | j
          · induction z using TensorProduct.inductionOn with
            | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
            | tmul a b =>
              change (a ⊗ₜ[ℝ] b) * (DP i ⊗ₜ[ℝ] (1 : Q.Ring)) = γP i (φP i a) ⊗ₜ[ℝ] b
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hγP i a]
          · induction z using TensorProduct.inductionOn with
            | add z₁ z₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
            | tmul a b =>
              change (a ⊗ₜ[ℝ] b) * ((1 : P.Ring) ⊗ₜ[ℝ] DQ j) = a ⊗ₜ[ℝ] γQ j (φQ j b)
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hγQ j b]
        · rw [Fintype.sum_sum_type, hℓP_exp, hℓQ_exp, TensorProduct.sum_tmul,
            TensorProduct.tmul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · dsimp only [cnew, Dnew, Sum.elim_inl]
            rw [← TensorProduct.smul_tmul']
          · dsimp only [cnew, Dnew, Sum.elim_inr]
            rw [TensorProduct.tmul_smul]
        · refine Submodule.span_induction (p := fun u _ ↦ x * u = 0) ?_ (mul_zero _)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
            (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hy
          rintro _ ⟨i', m, him, a, ha, b, hb, rfl⟩
          by_cases hi : 1 ≤ i'
          · exact prod_annihilate_of_left hannP hi ha b (fun i ↦ hx (Sum.inl i))
          · exact prod_annihilate_of_right hannQ (by omega) a hb (fun j ↦ hx (Sum.inr j))

/-! ### 4. Mixed Top Positivity and Mixed Degree-1 Hodge–Riemann Relations -/

private theorem ChowProd.degFull_prod_pos {α : Type u} :
    ∀ (d : ℕ) (P : ChowProd α), P.topDeg = d →
      ∀ (ℓs : Fin d → P.Ring), (∀ j, P.IsAmple (ℓs j)) →
        0 < P.degFull (∏ j : Fin d, ℓs j)
  | 0, P, hd, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    obtain ⟨ℓ₀, hℓ₀⟩ := P.exists_isAmple
    have hKP := P.satisfiesKahlerPackage hℓ₀
    have hpos := deg_pow_pos_of_satisfiesKahlerPackage P.piece P.topDeg
      (P.vanish (P.topDeg + 1) (Nat.lt_succ_self _)) hKP
    simpa [P.deg_eq_degFull, hd, pow_zero] using hpos
  | d + 1, P, hd, ℓs, hℓs => by
    obtain ⟨ι, hfin, hne, c, Q, D, φ, _, hc_pos, hQdeg, _, _, hφ_amp, hφ_deg, _, hℓ_exp, _⟩ :=
      P.exists_pos_divisor_decomp (by omega) (hℓs (Fin.last d))
    rw [Fin.prod_univ_castSucc, hℓ_exp, Finset.mul_sum, map_sum]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    rw [mul_smul_comm, map_smul, smul_eq_mul, hφ_deg j, map_prod]
    have hQpos : 0 < (Q j).degFull (∏ m : Fin d, φ j (ℓs m.castSucc)) :=
      ChowProd.degFull_prod_pos d (Q j) (by have := hQdeg j; omega)
        (fun m ↦ φ j (ℓs m.castSucc)) (fun m ↦ hφ_amp j _ (hℓs m.castSucc))
    exact mul_pos (hc_pos j) hQpos

private noncomputable def ChowProd.mixedBilin {α : Type u} (P : ChowProd α)
    (ℓs : Fin (P.topDeg - 2) → P.Ring) : LinearMap.BilinForm ℝ (P.piece 1) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ P.degFull ((∏ j : Fin (P.topDeg - 2), ℓs j) * (u.1 * v.1)))
    (fun u₁ u₂ v ↦ by
      rw [← map_add]; congr 1; simp only [Submodule.coe_add]; ring)
    (fun r u v ↦ by
      rw [← map_smul]; congr 1
      change (∏ j, ℓs j) * ((r • u.1) * v.1) = r • ((∏ j, ℓs j) * (u.1 * v.1))
      rw [smul_mul_assoc, mul_smul_comm])
    (fun u v₁ v₂ ↦ by
      rw [← map_add]; congr 1; simp only [Submodule.coe_add]; ring)
    (fun r u v ↦ by
      rw [← map_smul]; congr 1
      change (∏ j, ℓs j) * (u.1 * (r • v.1)) = r • ((∏ j, ℓs j) * (u.1 * v.1))
      rw [mul_smul_comm, mul_smul_comm])

private lemma ChowProd.mixedBilin_isSymm {α : Type u} (P : ChowProd α)
    (ℓs : Fin (P.topDeg - 2) → P.Ring) : (P.mixedBilin ℓs).IsSymm :=
  ⟨fun u v ↦ by
    change P.degFull ((∏ j, ℓs j) * (u.1 * v.1)) = P.degFull ((∏ j, ℓs j) * (v.1 * u.1))
    rw [mul_comm u.1 v.1]⟩

private lemma ChowProd.mixedBilin_const_eq_lefschetzBilin {α : Type u} (P : ChowProd α)
    (hd2 : 2 ≤ P.topDeg) {ℓ : P.Ring} (hℓ : ℓ ∈ P.piece 1) :
    P.mixedBilin (fun _ ↦ ℓ) =
      lefschetzBilin P.piece P.topDeg P.deg hℓ 1 (by omega) := by
  ext u v
  rw [lefschetzBilin_apply, P.deg_eq_degFull]
  change P.degFull ((∏ _ : Fin (P.topDeg - 2), ℓ) * (u.1 * v.1)) =
    P.degFull (ℓ ^ (P.topDeg - 2 * 1) * (u.1 * v.1))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.mul_one]

private theorem ChowProd.mixedHR1 {α : Type u} :
    ∀ (d : ℕ), 2 ≤ d → ∀ (P : ChowProd α), P.topDeg = d →
      ∀ (ℓs : Fin (P.topDeg - 2) → P.Ring), (∀ j, P.IsAmple (ℓs j)) →
        (P.mixedBilin ℓs).Nondegenerate ∧
        sigPos (P.mixedBilin ℓs).toQuadraticMap = 1 ∧
        sigNeg (P.mixedBilin ℓs).toQuadraticMap + 1 = Module.finrank ℝ (P.piece 1)
  | 0, hd2, _, _, _, _ => absurd hd2 (by omega)
  | 1, hd2, _, _, _, _ => absurd hd2 (by omega)
  | 2, _, P, hd, ℓs, _ => by
    obtain ⟨ℓ₀, hℓ₀⟩ := P.exists_isAmple
    have hKP := P.satisfiesKahlerPackage hℓ₀
    have hEq : P.mixedBilin ℓs =
        lefschetzBilin P.piece P.topDeg P.deg hℓ₀.mem_piece_one 1 (by omega) := by
      have h0 : P.topDeg - 2 = 0 := by omega
      have hcon : ℓs = fun _ ↦ ℓ₀ := by funext j; exact absurd j.2 (by omega)
      rw [hcon]
      exact P.mixedBilin_const_eq_lefschetzBilin (by omega) hℓ₀.mem_piece_one
    rw [hEq]
    refine ⟨lefschetzBilin_nondegenerate_of_poincare_hardLefschetz P.piece P.topDeg hKP.1 hKP.2.1
        1 (by omega),
      sigPos_lefschetzBilin_one_eq_one P.piece P.topDeg P.piece_zero_eq_span_one
        (P.vanish (P.topDeg + 1) (Nat.lt_succ_self _)) (by omega) hKP,
      sigNeg_lefschetzBilin_one_add_one_eq_finrank P.piece P.topDeg P.piece_zero_eq_span_one
        (P.vanish (P.topDeg + 1) (Nat.lt_succ_self _)) (by omega) hKP⟩
  | d + 3, _, P, hd, ℓs, hℓs => by
    have hnd_all : ∀ (ℓs' : Fin (P.topDeg - 2) → P.Ring), (∀ j, P.IsAmple (ℓs' j)) →
        (P.mixedBilin ℓs').Nondegenerate := fun ℓs' hℓs' ↦ by
      suffices hleft : (P.mixedBilin ℓs').SeparatingLeft from
        ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [(P.mixedBilin_isSymm ℓs').eq]; exact hy x⟩
      intro u hu
      have hlen : P.topDeg - 2 = d + 1 := by omega
      let lastIdx : Fin (P.topDeg - 2) := ⟨d, by omega⟩
      let ℓlast : P.Ring := ℓs' lastIdx
      obtain ⟨ι, hfin, hne, c, Q, D, φ, γ, hc_pos, hQdeg, hD_mem, hφ_mem, hφ_amp, hφ_deg,
        hγ, hℓ_exp, hann⟩ := P.exists_pos_divisor_decomp (by omega) (hℓs' lastIdx)
      let ℓinit : Fin d → P.Ring := fun m ↦ ℓs' ⟨m.1, by omega⟩
      have hprod_split : (∏ j : Fin (P.topDeg - 2), ℓs' j) =
          (∏ m : Fin d, ℓinit m) * ℓlast := by
        let e : Fin (d + 1) ≃ Fin (P.topDeg - 2) := finCongr hlen.symm
        rw [← Fintype.prod_equiv e (fun m ↦ ℓs' (e m)) ℓs' (fun _ ↦ rfl), Fin.prod_univ_castSucc]
        rfl
      have hB_props : ∀ j : ι,
          let ℓsQ : Fin ((Q j).topDeg - 2) → (Q j).Ring :=
            fun m ↦ φ j (ℓinit ⟨m.1, by have := hQdeg j; omega⟩)
          let uQ : (Q j).piece 1 := ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩
          (Q j).mixedBilin ℓsQ uQ uQ ≤ 0 ∧ ((Q j).mixedBilin ℓsQ uQ uQ = 0 → uQ = 0) := fun j ↦ by
        have hQtop : (Q j).topDeg = d + 2 := by have := hQdeg j; omega
        let ℓsQ : Fin ((Q j).topDeg - 2) → (Q j).Ring :=
          fun m ↦ φ j (ℓinit ⟨m.1, by omega⟩)
        have hℓsQ : ∀ m, (Q j).IsAmple (ℓsQ m) := fun m ↦ hφ_amp j _ (hℓs' _)
        obtain ⟨hndQ, hsigQ, _⟩ := ChowProd.mixedHR1 (d + 2) (by omega) (Q j) hQtop ℓsQ hℓsQ
        let wQ : (Q j).piece 1 := ⟨φ j ℓlast, hφ_mem j 1 ℓlast (hℓs' lastIdx).mem_piece_one⟩
        let uQ : (Q j).piece 1 := ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩
        have hwpos : 0 < (Q j).mixedBilin ℓsQ wQ wQ := by
          let ℓall : Fin (d + 2) → (Q j).Ring := fun m ↦
            if h : m.1 < d then φ j (ℓinit ⟨m.1, h⟩) else φ j ℓlast
          have hall_amp : ∀ m, (Q j).IsAmple (ℓall m) := fun m ↦ by
            dsimp only [ℓall]
            split_ifs with hm
            · exact hφ_amp j _ (hℓs' _)
            · exact hφ_amp j _ (hℓs' lastIdx)
          have hpos := ChowProd.degFull_prod_pos (d + 2) (Q j) hQtop ℓall hall_amp
          have hpeq : (∏ m : Fin (d + 2), ℓall m) =
              (∏ m : Fin ((Q j).topDeg - 2), ℓsQ m) * (wQ.1 * wQ.1) := by
            rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
            have h1 : ℓall (Fin.last (d + 1)) = wQ.1 := by simp [ℓall, wQ]
            have h2 : ℓall (Fin.last d).castSucc = wQ.1 := by simp [ℓall, wQ]
            have h3 : (∏ m : Fin d, ℓall m.castSucc.castSucc) =
                ∏ m : Fin ((Q j).topDeg - 2), ℓsQ m := by
              let eQ : Fin d ≃ Fin ((Q j).topDeg - 2) := finCongr (by omega)
              refine Fintype.prod_equiv eQ _ _ fun m ↦ ?_
              simp [ℓall, ℓsQ, eQ, m.2]
            rw [h1, h2, h3, mul_assoc]
          change 0 < (Q j).degFull ((∏ m : Fin ((Q j).topDeg - 2), ℓsQ m) * (wQ.1 * wQ.1))
          rwa [← hpeq]
        have hwu : (Q j).mixedBilin ℓsQ wQ uQ = 0 := by
          have hprodQ : (∏ m : Fin ((Q j).topDeg - 2), ℓsQ m) =
              φ j (∏ m : Fin d, ℓinit m) := by
            rw [map_prod]
            let eQ : Fin ((Q j).topDeg - 2) ≃ Fin d := finCongr (by omega)
            exact Fintype.prod_equiv eQ _ _ fun _ ↦ rfl
          change (Q j).degFull ((∏ m, ℓsQ m) * (φ j ℓlast * φ j u.1)) = 0
          rw [hprodQ, ← map_mul, ← map_mul, ← hφ_deg j,
            show (∏ m : Fin d, ℓinit m) * (ℓlast * u.1) * D j =
              ((∏ m : Fin d, ℓinit m) * ℓlast) * (u.1 * D j) by ring,
            ← hprod_split]
          exact hu ⟨D j, hD_mem j⟩
        exact bilin_nonpos_and_eq_zero_of_sigPos_eq_one ((Q j).mixedBilin_isSymm ℓsQ)
          hndQ hsigQ hwpos hwu
      have hsum_zero : ∑ j : ι, c j * (Q j).mixedBilin
          (fun m ↦ φ j (ℓinit ⟨m.1, by have := hQdeg j; omega⟩))
          ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ = 0 := by
        have heq : ∀ j : ι,
            (Q j).mixedBilin (fun m ↦ φ j (ℓinit ⟨m.1, by have := hQdeg j; omega⟩))
              ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ =
            P.degFull ((∏ m : Fin d, ℓinit m) * (u.1 * u.1) * D j) := fun j ↦ by
          have hQtop : (Q j).topDeg = d + 2 := by have := hQdeg j; omega
          have hprodQ : (∏ m : Fin ((Q j).topDeg - 2),
                φ j (ℓinit ⟨m.1, by omega⟩)) = φ j (∏ m : Fin d, ℓinit m) := by
            rw [map_prod]
            let eQ : Fin ((Q j).topDeg - 2) ≃ Fin d := finCongr (by omega)
            exact Fintype.prod_equiv eQ _ _ fun _ ↦ rfl
          change (Q j).degFull ((∏ m : Fin ((Q j).topDeg - 2),
              φ j (ℓinit ⟨m.1, by omega⟩)) * (φ j u.1 * φ j u.1)) = _
          rw [hprodQ, ← map_mul, ← map_mul, ← hφ_deg j]
        simp_rw [heq]
        have hsum_eq : ∑ j : ι, c j * P.degFull ((∏ m : Fin d, ℓinit m) * (u.1 * u.1) * D j) =
            P.mixedBilin ℓs' u u := by
          change _ = P.degFull ((∏ j, ℓs' j) * (u.1 * u.1))
          rw [hprod_split, show (∏ m : Fin d, ℓinit m) * ℓlast * (u.1 * u.1) =
            (∏ m : Fin d, ℓinit m) * (u.1 * u.1) * ℓlast by ring]
          dsimp only [ℓlast]
          rw [hℓ_exp, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, map_smul, smul_eq_mul]
        rw [hsum_eq]
        exact hu u
      have hφ_zero : ∀ j : ι, φ j u.1 = 0 := fun j ↦ by
        have hneg_sum : ∑ m : ι, -(c m * (Q m).mixedBilin
            (fun r ↦ φ m (ℓinit ⟨r.1, by have := hQdeg m; omega⟩))
            ⟨φ m u.1, hφ_mem m 1 u.1 u.2⟩ ⟨φ m u.1, hφ_mem m 1 u.1 u.2⟩) = 0 := by
          rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ by
          have := (hB_props m).1
          have := (hc_pos m).le
          nlinarith)).mp hneg_sum j (Finset.mem_univ j)
        have hmul0 : c j * (Q j).mixedBilin
            (fun r ↦ φ j (ℓinit ⟨r.1, by have := hQdeg j; omega⟩))
            ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ ⟨φ j u.1, hφ_mem j 1 u.1 u.2⟩ = 0 := by linarith
        have hb0 := (mul_eq_zero.mp hmul0).resolve_left (hc_pos j).ne'
        exact congrArg Subtype.val ((hB_props j).2 hb0)
      have huD : ∀ j : ι, u.1 * D j = 0 := fun j ↦ by rw [hγ j u.1, hφ_zero j, map_zero]
      obtain ⟨ℓ₀, hℓ₀⟩ := P.exists_isAmple
      have hPD := (P.satisfiesKahlerPackage hℓ₀).1
      refine (hPD 1 (by omega)).1 ?_
      ext y
      rw [poincarePairing_apply, P.deg_eq_degFull, map_zero, LinearMap.zero_apply]
      change P.degFull (u.1 * y.1) = 0
      rw [hann (P.topDeg - 1) (by omega) y.1 y.2 u.1 huD, map_zero]
    obtain ⟨ℓ₀, hℓ₀⟩ := P.exists_isAmple
    have hKP := P.satisfiesKahlerPackage hℓ₀
    let B : ℝ → LinearMap.BilinForm ℝ (P.piece 1) :=
      fun t ↦ P.mixedBilin (fun j ↦ (1 - t) • ℓ₀ + t • ℓs j)
    have hcont : ∀ x y : P.piece 1, ContinuousOn (fun t ↦ B t x y) (Set.Icc 0 1) := fun x y ↦ by
      have hEq : (fun t : ℝ ↦ B t x y) = fun t : ℝ ↦
          P.degFull ((∏ j : Fin (P.topDeg - 2), (ℓ₀ + t • (ℓs j - ℓ₀))) * (x.1 * y.1)) := by
        funext t
        change P.degFull ((∏ j, ((1 - t) • ℓ₀ + t • ℓs j)) * (x.1 * y.1)) = _
        congr 2
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hEq]
      exact (continuous_linearMap_finset_prod_affine Finset.univ (fun _ ↦ ℓ₀)
        (fun j ↦ ℓs j - ℓ₀) P.degFull (x.1 * y.1)).continuousOn
    have hsig := LinearMap.BilinForm.sigPos_and_sigNeg_eq_of_continuousOn_nondegenerate B hcont
      (fun t _ ↦ P.mixedBilin_isSymm _)
      (fun t ht ↦ hnd_all _ fun j ↦ hℓ₀.convex_comb (hℓs j) ht)
    have hB0 : B 0 = lefschetzBilin P.piece P.topDeg P.deg hℓ₀.mem_piece_one 1 (by omega) := by
      have h0 : B 0 = P.mixedBilin (fun _ ↦ ℓ₀) := by simp [B]
      rw [h0]
      exact P.mixedBilin_const_eq_lefschetzBilin (by omega) hℓ₀.mem_piece_one
    have hB1 : B 1 = P.mixedBilin ℓs := by simp [B]
    rw [hB1, hB0] at hsig
    refine ⟨hnd_all ℓs hℓs, ?_, ?_⟩
    · rw [hsig.1]
      exact sigPos_lefschetzBilin_one_eq_one P.piece P.topDeg P.piece_zero_eq_span_one
        (P.vanish (P.topDeg + 1) (Nat.lt_succ_self _)) (by omega) hKP
    · rw [hsig.2]
      exact sigNeg_lefschetzBilin_one_add_one_eq_finrank P.piece P.topDeg P.piece_zero_eq_span_one
        (P.vanish (P.topDeg + 1) (Nat.lt_succ_self _)) (by omega) hKP

/-! ### 5. Lorentzian Signature Bound for `(β_M, α_M)` -/

public section

/-- **Lorentzian Signature Bound for `(β_M, α_M)`**: for every finite loopless matroid `M` of
rank `d + 1`, `t ≥ 0`, and `k + 2 ≤ d`, the mixed-weight bilinear form
`mixedWeightBilin (chowPiece ℝ M) d (chowDeg M hd) (β_M + t • α_M) α_M k hk` has `sigPos ≤ 1`. -/
theorem sigPos_mixedWeightBilin_bergmanBeta_bergmanAlpha_le_one
    {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : k + 2 ≤ d) :
    sigPos (mixedWeightBilin (chowPiece ℝ M) d (chowDeg M hd)
      (Submodule.add_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ M)
        (Submodule.smul_mem _ t (bergmanAlphaClass_mem_chowPiece_one ℝ M)))
      (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk).toQuadraticMap ≤ 1 := by
  let _ := finiteDimensional_chowPiece M
  have hEne : M.E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hr0 : M.rank = 0 := by rw [← M.rk_ground, h, M.rk_empty]
    omega
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_isAmpleChowClass M
  let P : ChowProd α := ChowProd.single M d hd
  let a : Fin (d - 2) → ChowRing ℝ M := fun j ↦
    if j.1 < d - 2 - k then
      bergmanBetaClass ℝ M + t • bergmanAlphaClass ℝ M
    else bergmanAlphaClass ℝ M
  let ℓs : ℝ → Fin (d - 2) → ChowRing ℝ M := fun ε j ↦ a j + ε • ℓ₀
  let B : ℕ → LinearMap.BilinForm ℝ (chowPiece ℝ M 1) :=
    fun n ↦ P.mixedBilin (ℓs ((1 : ℝ) / ((n : ℝ) + 1)))
  let B₀ : LinearMap.BilinForm ℝ (chowPiece ℝ M 1) :=
    mixedWeightBilin (chowPiece ℝ M) d (chowDeg M hd)
      (Submodule.add_mem _ (bergmanBetaClass_mem_chowPiece_one ℝ M)
        (Submodule.smul_mem _ t (bergmanAlphaClass_mem_chowPiece_one ℝ M)))
      (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk
  have hB0_eq : P.mixedBilin (ℓs 0) = B₀ := by
    ext u v
    dsimp only [B₀]
    rw [mixedWeightBilin_apply, chowDeg_apply]
    change chowDegFull M hd ((∏ j : Fin (d - 2), (a j + (0 : ℝ) • ℓ₀)) * (u.1 * v.1)) =
      chowDegFull M hd ((bergmanBetaClass ℝ M + t • bergmanAlphaClass ℝ M) ^ (d - 2 - k) *
        bergmanAlphaClass ℝ M ^ k * (u.1 * v.1))
    congr 2
    simp only [zero_smul, add_zero]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k)]
    have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k), a j =
        (bergmanBetaClass ℝ M + t • bergmanAlphaClass ℝ M) ^ (d - 2 - k) := by
      have hcon : ∏ j ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k), a j =
          ∏ _ ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k),
            (bergmanBetaClass ℝ M + t • bergmanAlphaClass ℝ M) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [a, (Finset.mem_filter.mp hj).2]
      rw [hcon, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k)).card =
          d - 2 - k := by
        calc (Finset.univ.filter (fun j : Fin (d - 2) ↦ j.1 < d - 2 - k)).card
            = (Finset.range (d - 2 - k)).card := by
              refine Finset.card_bij (fun j _ ↦ j.1)
                (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
              have hm' := Finset.mem_range.mp hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          _ = d - 2 - k := Finset.card_range _
      exact hcard
    have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ ¬ j.1 < d - 2 - k), a j =
        bergmanAlphaClass ℝ M ^ k := by
      have hcon : ∏ j ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ ¬ j.1 < d - 2 - k), a j =
          ∏ _ ∈ Finset.univ.filter (fun j : Fin (d - 2) ↦ ¬ j.1 < d - 2 - k),
            bergmanAlphaClass ℝ M :=
        Finset.prod_congr rfl fun j hj ↦ by simp [a, (Finset.mem_filter.mp hj).2]
      rw [hcon, Finset.prod_const]
      congr 1
      calc (Finset.univ.filter (fun j : Fin (d - 2) ↦ ¬ j.1 < d - 2 - k)).card
          = (Finset.range k).card := by
            refine Finset.card_bij (fun j _ ↦ j.1 - (d - 2 - k))
              (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
              (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
                have h₁ := (Finset.mem_filter.mp hj₁).2
                have h₂ := (Finset.mem_filter.mp hj₂).2
                omega))
              (fun m hm ↦ ?_)
            have hm' := Finset.mem_range.mp hm
            exact ⟨⟨d - 2 - k + m, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        _ = k := Finset.card_range _
    rw [h1, h2]
  have htend : ∀ x y : chowPiece ℝ M 1, Tendsto (fun n ↦ B n x y) atTop (nhds (B₀ x y)) := by
    intro x y
    rw [← hB0_eq]
    have hcont := continuous_linearMap_finset_prod_affine (s := Finset.univ) a (fun _ ↦ ℓ₀)
      P.degFull (x.1 * y.1)
    exact (hcont.continuousAt (x := 0)).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hle : ∀ᶠ n in atTop, sigPos (B n).toQuadraticMap ≤ 1 := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hamp : ∀ j : Fin (P.topDeg - 2), P.IsAmple (ℓs ((1 : ℝ) / ((n : ℝ) + 1)) j) := fun j ↦ by
      dsimp only [ℓs, a]
      change M.IsAmpleChowClass _
      split_ifs
      · simpa only [one_smul] using
          isAmpleChowClass_combo_bergman M hEne zero_le_one ht hε hℓ₀
      · simpa only [zero_smul, zero_add, one_smul] using
          isAmpleChowClass_combo_bergman M hEne le_rfl zero_le_one hε hℓ₀
    exact (ChowProd.mixedHR1 d (by omega) P rfl _ hamp).2.1.le
  exact LinearMap.BilinForm.sigPos_le_of_tendsto htend hle

end

end Matroid
