module

public import PaperLib.GroupTheory.Finite.Quasirandom
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Jacobson.Radical

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Small.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Gowers's Quasirandom Mixing Inequality and Semisimple Quotient Conjecture

This module builds on `PaperLib.GroupTheory.Finite.Quasirandom` (`Group.IsQuasirandom`)
to prove Gowers's product-free triple mixing inequality
(`Group.gowers_productFree_triple_bound`) and its single-set specialization
(`Group.gowers_productFree_set_bound`), together with real-threshold ceiling equivalence,
abelian and cyclic non-quasirandomness witnesses, and Pratt's semisimple group-algebra
quotient conjecture (`Group.QuasirandomSemisimpleQuotientConjecture`) under standard Lean
axioms.

For a finite $d$-quasirandom group $G$ and subsets $A, B, C \subseteq G$ with no solutions
to $abc = 1$ ($a \in A$, $b \in B$, $c \in C$), analyzing the right-convolution operator
$(R_B f)(x) = \sum_{b \in B} f(x b)$ on $\ell^2(G)$ and the spectral decomposition of
$R_B^* R_B$ on the zero-sum hyperplane $W = \{f \mid \sum_{x \in G} f(x) = 0\}$ shows that
left-translation invariance forces every eigenspace of $T_W$ to have dimension at least $d$,
yielding $d |A| |B| |C| \le |G|^3$.

## Main declarations

- `Group.isQuasirandom_ceil_iff`: equivalence between `Group.IsQuasirandom G ⌈D⌉₊` and real
  dimension lower bounds `D ≤ (n : ℝ)` on nontrivial complex representations.
- `Group.gowers_productFree_triple_bound`, `Group.gowers_productFree_set_bound`:
  Gowers's mixing inequality $d |A| |B| |C| \le |G|^3$ for product-free triples and the
  single-set product-free specialization $d |A|^3 \le |G|^3$.
- `Group.not_isQuasirandom_two_of_finite_isMulCommutative`,
  `Group.not_isQuasirandom_two_zmod`,
  `Group.gowers_productFree_triple_bound_zmod_two_witness`:
  non-vacuity and sharpness witnesses on nontrivial finite abelian groups and
  $\mathbb{Z}/2\mathbb{Z}$.
- `Group.QuasirandomSemisimpleQuotientConjecture`,
  `Group.quasirandomSemisimpleQuotientConjecture_def`,
  `Group.quasirandomSemisimpleQuotientConjecture_iff`,
  `Group.QuasirandomSemisimpleQuotientConjecture.finrank_quotient_jacobson_ge`:
  Pratt's conjecture (2022) on the dimension of $K[G] / J(K[G])$ for
  $|G|^{\varepsilon}$-quasirandom finite groups uniformly over all fields $K$, and its
  universe-polymorphic consequence.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Group

/-- A group `G` is `⌈D⌉₊`-quasirandom if and only if every nontrivial complex representation
of `G` on `ℂ^n` satisfies the real dimension bound `D ≤ (n : ℝ)`. -/
theorem isQuasirandom_ceil_iff {G : Type*} [Group G] (D : ℝ) :
    IsQuasirandom G ⌈D⌉₊ ↔
      ∀ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ¬ ρ.IsTrivial → D ≤ (n : ℝ) := by
  simp only [isQuasirandom_def, Nat.ceil_le]

section GowersMixing

private abbrev L2Group (G : Type*) := EuclideanSpace ℂ G

private noncomputable def leftTrans {G : Type*} [Group G] (g : G) :
    L2Group G →ₗ[ℂ] L2Group G where
  toFun f := WithLp.toLp 2 (fun x ↦ f (g⁻¹ * x))
  map_add' f₁ f₂ := by ext x; rfl
  map_smul' c f := by ext x; rfl

private lemma leftTrans_apply {G : Type*} [Group G]
    (g : G) (f : L2Group G) (x : G) : leftTrans g f x = f (g⁻¹ * x) := rfl

private noncomputable def leftRep {G : Type*} [Group G] :
    Representation ℂ G (L2Group G) where
  toFun := leftTrans
  map_one' := by
    ext f x
    simp [leftTrans_apply]
  map_mul' g₁ g₂ := by
    ext f x
    simp [leftTrans_apply, mul_inv_rev, mul_assoc]

private lemma leftRep_apply {G : Type*} [Group G]
    (g : G) (f : L2Group G) (x : G) : leftRep g f x = f (g⁻¹ * x) := rfl

private noncomputable def rightConv {G : Type*} [Group G] (B : Finset G) :
    L2Group G →ₗ[ℂ] L2Group G where
  toFun f := WithLp.toLp 2 (fun x ↦ ∑ b ∈ B, f (x * b))
  map_add' f₁ f₂ := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp [Finset.mul_sum]

private lemma rightConv_apply {G : Type*} [Group G]
    (B : Finset G) (f : L2Group G) (x : G) :
    rightConv B f x = ∑ b ∈ B, f (x * b) := rfl

private noncomputable def rightConvAdj {G : Type*} [Group G] (B : Finset G) :
    L2Group G →ₗ[ℂ] L2Group G where
  toFun f := WithLp.toLp 2 (fun x ↦ ∑ b ∈ B, f (x * b⁻¹))
  map_add' f₁ f₂ := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp [Finset.mul_sum]

private lemma rightConvAdj_apply {G : Type*} [Group G]
    (B : Finset G) (f : L2Group G) (x : G) :
    rightConvAdj B f x = ∑ b ∈ B, f (x * b⁻¹) := rfl

private noncomputable def convOp {G : Type*} [Group G] (B : Finset G) :
    L2Group G →ₗ[ℂ] L2Group G :=
  rightConvAdj B ∘ₗ rightConv B

private lemma rightConv_comm_leftRep {G : Type*} [Group G]
    (B : Finset G) (g : G) :
    rightConv B ∘ₗ leftRep g = leftRep g ∘ₗ rightConv B := by
  ext f x
  simp [rightConv_apply, leftRep_apply, mul_assoc]

private lemma rightConvAdj_comm_leftRep {G : Type*} [Group G]
    (B : Finset G) (g : G) :
    rightConvAdj B ∘ₗ leftRep g = leftRep g ∘ₗ rightConvAdj B := by
  ext f x
  simp [rightConvAdj_apply, leftRep_apply, mul_assoc]

private lemma convOp_comm_leftRep {G : Type*} [Group G]
    (B : Finset G) (g : G) :
    convOp B ∘ₗ leftRep g = leftRep g ∘ₗ convOp B := by
  calc convOp B ∘ₗ leftRep g
      = rightConvAdj B ∘ₗ (rightConv B ∘ₗ leftRep g) := rfl
    _ = rightConvAdj B ∘ₗ (leftRep g ∘ₗ rightConv B) := by rw [rightConv_comm_leftRep]
    _ = (rightConvAdj B ∘ₗ leftRep g) ∘ₗ rightConv B := rfl
    _ = (leftRep g ∘ₗ rightConvAdj B) ∘ₗ rightConv B := by rw [rightConvAdj_comm_leftRep]
    _ = leftRep g ∘ₗ convOp B := rfl

private lemma inner_rightConvAdj {G : Type*} [Group G] [Fintype G]
    (B : Finset G) (f g : L2Group G) :
    inner ℂ (rightConvAdj B f) g = inner ℂ f (rightConv B g) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, rightConvAdj_apply, rightConv_apply,
    map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans Finset.sum_comm
  refine Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ fun x ↦ ?_
  simp

private lemma inner_convOp_eq {G : Type*} [Group G] [Fintype G]
    (B : Finset G) (f g : L2Group G) :
    inner ℂ (convOp B f) g = inner ℂ (rightConv B f) (rightConv B g) :=
  inner_rightConvAdj B (rightConv B f) g

private lemma convOp_isSymmetric {G : Type*} [Group G] [Fintype G] (B : Finset G) :
    (convOp B).IsSymmetric := by
  intro f g
  calc inner ℂ (convOp B f) g
      = inner ℂ (rightConv B f) (rightConv B g) := inner_convOp_eq B f g
    _ = starRingEnd ℂ (inner ℂ (rightConv B g) (rightConv B f)) :=
        (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ (inner ℂ (convOp B g) f) := by rw [← inner_convOp_eq B g f]
    _ = inner ℂ f (convOp B g) := inner_conj_symm _ _

private lemma inner_convOp_right {G : Type*} [Group G] [Fintype G]
    (B : Finset G) (f g : L2Group G) :
    inner ℂ f (convOp B g) = inner ℂ (rightConv B f) (rightConv B g) := by
  rw [← convOp_isSymmetric B f g, inner_convOp_eq]

private noncomputable def onesVec (G : Type*) : L2Group G :=
  WithLp.toLp 2 (fun _ : G ↦ (1 : ℂ))

private lemma onesVec_apply {G : Type*} (x : G) :
    onesVec G x = 1 := rfl

private noncomputable def sumLinear (G : Type*) [Fintype G] : L2Group G →ₗ[ℂ] ℂ where
  toFun f := ∑ x : G, f x
  map_add' f₁ f₂ := Finset.sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum]

private noncomputable def sumZeroSubmodule (G : Type*) [Fintype G] :
    Submodule ℂ (L2Group G) :=
  LinearMap.ker (sumLinear G)

private lemma mem_sumZeroSubmodule_iff {G : Type*} [Fintype G] {f : L2Group G} :
    f ∈ sumZeroSubmodule G ↔ ∑ x : G, f x = 0 :=
  Iff.rfl

private lemma inner_onesVec_eq_sum {G : Type*} [Fintype G] (f : L2Group G) :
    inner ℂ (onesVec G) f = ∑ x : G, f x := by
  simp [PiLp.inner_apply, onesVec_apply]

private lemma inner_onesVec_eq_zero_of_mem {G : Type*} [Fintype G] {f : L2Group G}
    (hf : f ∈ sumZeroSubmodule G) : inner ℂ (onesVec G) f = 0 := by
  rw [inner_onesVec_eq_sum]
  exact hf

private lemma leftRep_mem_sumZeroSubmodule {G : Type*} [Group G] [Fintype G]
    (g : G) {f : L2Group G} (hf : f ∈ sumZeroSubmodule G) :
    leftRep g f ∈ sumZeroSubmodule G := by
  rw [mem_sumZeroSubmodule_iff] at hf ⊢
  simpa [leftRep_apply] using
    (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x ↦ rfl).trans hf

private lemma rightConv_mem_sumZeroSubmodule {G : Type*} [Group G] [Fintype G]
    (B : Finset G) {f : L2Group G} (hf : f ∈ sumZeroSubmodule G) :
    rightConv B f ∈ sumZeroSubmodule G := by
  rw [mem_sumZeroSubmodule_iff] at hf ⊢
  simp_rw [rightConv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  exact (Fintype.sum_equiv (Equiv.mulRight b) _ _ fun x ↦ rfl).trans hf

private lemma rightConvAdj_mem_sumZeroSubmodule {G : Type*} [Group G] [Fintype G]
    (B : Finset G) {f : L2Group G} (hf : f ∈ sumZeroSubmodule G) :
    rightConvAdj B f ∈ sumZeroSubmodule G := by
  rw [mem_sumZeroSubmodule_iff] at hf ⊢
  simp_rw [rightConvAdj_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  exact (Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ fun x ↦ rfl).trans hf

private lemma convOp_mem_sumZeroSubmodule {G : Type*} [Group G] [Fintype G]
    (B : Finset G) {f : L2Group G} (hf : f ∈ sumZeroSubmodule G) :
    convOp B f ∈ sumZeroSubmodule G :=
  rightConvAdj_mem_sumZeroSubmodule B (rightConv_mem_sumZeroSubmodule B hf)

private lemma rightConv_onesVec {G : Type*} [Group G] (B : Finset G) :
    rightConv B (onesVec G) = (B.card : ℂ) • onesVec G := by
  ext x
  simp [rightConv_apply, onesVec_apply]

private lemma rightConvAdj_onesVec {G : Type*} [Group G] (B : Finset G) :
    rightConvAdj B (onesVec G) = (B.card : ℂ) • onesVec G := by
  ext x
  simp [rightConvAdj_apply, onesVec_apply]

private lemma convOp_onesVec {G : Type*} [Group G] (B : Finset G) :
    convOp B (onesVec G) = ((B.card : ℂ) ^ 2) • onesVec G := by
  calc convOp B (onesVec G)
      = rightConvAdj B ((B.card : ℂ) • onesVec G) := by
        rw [convOp, LinearMap.comp_apply, rightConv_onesVec]
    _ = (B.card : ℂ) • ((B.card : ℂ) • onesVec G) := by
        rw [map_smul, rightConvAdj_onesVec]
    _ = ((B.card : ℂ) ^ 2) • onesVec G := by
        rw [smul_smul, sq]

private lemma isCompl_span_onesVec_sumZero {G : Type*} [Group G] [Fintype G] :
    IsCompl (ℂ ∙ onesVec G) (sumZeroSubmodule G) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
    rw [SetLike.mem_coe, mem_sumZeroSubmodule_iff] at hx2
    have hsum : ∑ _ : G, c = 0 := by simpa [onesVec_apply] using hx2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero, hcard,
      false_or] at hsum
    simp [hsum]
  · rw [eq_top_iff]
    intro x _
    let c : ℂ := (∑ g : G, x g) / (Fintype.card G : ℂ)
    have hx_eq : x = c • onesVec G + (x - c • onesVec G) := by abel
    rw [hx_eq]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ?_
    rw [mem_sumZeroSubmodule_iff]
    simp [c, onesVec_apply, Finset.sum_sub_distrib, mul_div_cancel₀ _ hcard]

private lemma trace_convOp_eq {G : Type*} [Group G] [Fintype G] (B : Finset G) :
    LinearMap.trace ℂ (L2Group G) (convOp B) = (Fintype.card G : ℂ) * (B.card : ℂ) := by
  classical
  let b := EuclideanSpace.basisFun G ℂ
  rw [LinearMap.trace_eq_sum_inner (convOp B) b]
  have hterm : ∀ g : G, inner ℂ (b g) (convOp B (b g)) = (B.card : ℂ) := by
    intro g
    rw [inner_convOp_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, rightConv_apply, b,
      EuclideanSpace.basisFun_apply]
    have hsingle : ∀ x : G, ∑ a ∈ B, EuclideanSpace.single g (1 : ℂ) (x * a) =
        if ∃ a ∈ B, x * a = g then 1 else 0 := by
      intro x
      have hite : ∀ a : G, EuclideanSpace.single g (1 : ℂ) (x * a) =
          if a = x⁻¹ * g then 1 else 0 := by
        intro a
        simp [PiLp.single_apply, eq_inv_mul_iff_mul_eq, eq_comm]
      simp_rw [hite, Finset.sum_ite_eq']
      by_cases hmem : x⁻¹ * g ∈ B
      · have hex : ∃ a ∈ B, x * a = g := ⟨x⁻¹ * g, hmem, mul_inv_cancel_left x g⟩
        simp [hmem, hex]
      · have hnex : ¬ ∃ a ∈ B, x * a = g := by
          rintro ⟨a, haB, hxa⟩
          have : a = x⁻¹ * g := eq_inv_mul_of_mul_eq hxa
          exact hmem (this ▸ haB)
        simp [hmem, hnex]
    simp_rw [hsingle]
    have hprod : ∀ x : G,
        (if ∃ a ∈ B, x * a = g then (1 : ℂ) else 0) *
          starRingEnd ℂ (if ∃ a ∈ B, x * a = g then (1 : ℂ) else 0) =
        if x ∈ B.image (fun b ↦ g * b⁻¹) then 1 else 0 := by
      intro x
      by_cases hex : ∃ a ∈ B, x * a = g
      · have hmem : x ∈ B.image (fun b ↦ g * b⁻¹) := by
          rcases hex with ⟨a, haB, hxa⟩
          refine Finset.mem_image.mpr ⟨a, haB, ?_⟩
          rw [← hxa, mul_inv_cancel_right]
        simp [hex, hmem]
      · have hnmem : x ∉ B.image (fun b ↦ g * b⁻¹) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, haB, rfl⟩
          exact hex ⟨a, haB, inv_mul_cancel_right g a⟩
        simp [hex, hnmem]
    simp_rw [hprod, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hinj : Function.Injective (fun b : G ↦ g * b⁻¹) := by
      intro b₁ b₂ h
      exact inv_injective (mul_left_cancel h)
    rw [Finset.card_image_of_injective B hinj]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma re_trace_convOp_restrict_le {G : Type*} [Group G] [Fintype G] (B : Finset G) :
    Complex.re (LinearMap.trace ℂ (sumZeroSubmodule G)
      ((convOp B).restrict (fun _ hv ↦ convOp_mem_sumZeroSubmodule B hv))) ≤
      (Fintype.card G : ℝ) * (B.card : ℝ) := by
  let K := (ℂ ∙ onesVec G)
  let W := sumZeroSubmodule G
  have hK_inv : ∀ v ∈ K, convOp B v ∈ K := by
    intro v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_smul, convOp_onesVec]
    exact Submodule.smul_mem K _ (Submodule.smul_mem K _ (Submodule.subset_span rfl))
  let T_K : K →ₗ[ℂ] K := (convOp B).restrict hK_inv
  let T_W : W →ₗ[ℂ] W := (convOp B).restrict (fun _ hv ↦ convOp_mem_sumZeroSubmodule B hv)
  let p := Submodule.prodEquivOfIsCompl K W isCompl_span_onesVec_sumZero
  let e : L2Group G ≃ₗ[ℂ] K × W := p.symm
  have hconj : e.conj (convOp B) = LinearMap.prodMap T_K T_W := by
    apply LinearMap.ext
    intro ⟨k, w⟩
    apply p.injective
    change p (e (convOp B (p (k, w)))) = p (T_K k, T_W w)
    rw [p.apply_symm_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_prodEquivOfIsCompl', map_add]
    rfl
  have htrace : LinearMap.trace ℂ (L2Group G) (convOp B) =
      LinearMap.trace ℂ K T_K + LinearMap.trace ℂ W T_W := by
    rw [← LinearMap.trace_conj' (convOp B) e, hconj, LinearMap.trace_prodMap']
  have hTK_eq : T_K = ((B.card : ℂ) ^ 2) • LinearMap.id := by
    apply LinearMap.ext
    intro ⟨v, hv⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    apply Subtype.ext
    change convOp B (c • onesVec G) = ((B.card : ℂ) ^ 2) • (c • onesVec G)
    rw [map_smul, convOp_onesVec, smul_comm]
  have hones_ne : onesVec G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : L2Group G ↦ f 1) h0
    simp [onesVec_apply] at h1
  have hfinK : Module.finrank ℂ K = 1 := finrank_span_singleton hones_ne
  have htraceK : LinearMap.trace ℂ K T_K = (B.card : ℂ) ^ 2 := by
    rw [hTK_eq, map_smul, LinearMap.trace_id, hfinK, Nat.cast_one, smul_eq_mul, mul_one]
  rw [trace_convOp_eq, htraceK] at htrace
  have hre := congrArg Complex.re htrace
  have hre_TW : Complex.re (LinearMap.trace ℂ W T_W) =
      (Fintype.card G : ℝ) * (B.card : ℝ) - (B.card : ℝ) ^ 2 := by
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero] at hre ⊢
    linarith
  rw [hre_TW]
  nlinarith [sq_nonneg (B.card : ℝ)]

private lemma rightConv_norm_sq_bound_of_mem {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : 0 < d) (hG : IsQuasirandom G d) (B : Finset G) {f : L2Group G}
    (hf : f ∈ sumZeroSubmodule G) :
    ‖rightConv B f‖ ^ 2 ≤ ((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * ‖f‖ ^ 2 := by
  have hD : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let W := sumZeroSubmodule G
  let hTW_inv : ∀ v ∈ W, convOp B v ∈ W := fun _ hv ↦ convOp_mem_sumZeroSubmodule B hv
  let T_W : W →ₗ[ℂ] W := (convOp B).restrict hTW_inv
  have hTW_symm : T_W.IsSymmetric := (convOp_isSymmetric B).restrict_invariant hTW_inv
  let m := Module.finrank ℂ W
  have hm_eq : Module.finrank ℂ W = m := rfl
  let bW := hTW_symm.eigenvectorBasis hm_eq
  let eigs := hTW_symm.eigenvalues hm_eq
  have hnn : ∀ x : W, 0 ≤ RCLike.re (inner ℂ x (T_W x)) := by
    intro x
    have h1 : inner ℂ x (T_W x) =
        inner ℂ (rightConv B (x : L2Group G)) (rightConv B (x : L2Group G)) :=
      inner_convOp_right B x x
    rw [h1, inner_self_eq_norm_sq]
    exact sq_nonneg _
  have heigs_nn : ∀ i : Fin m, 0 ≤ eigs i :=
    fun i ↦ eigenvalue_nonneg_of_nonneg (hTW_symm.hasEigenvalue_eigenvalues hm_eq i) hnn
  let hrep_W : Representation ℂ G W :=
    Representation.subrepresentation leftRep W (fun g _ hv ↦ leftRep_mem_sumZeroSubmodule g hv)
  have hTW_comm : ∀ g : G, T_W ∘ₗ hrep_W g = hrep_W g ∘ₗ T_W := by
    intro g
    apply LinearMap.ext
    intro ⟨v, hv⟩
    apply Subtype.ext
    exact DFunLike.congr_fun (convOp_comm_leftRep B g) v
  have heig_bound : ∀ i : Fin m, eigs i ≤ (Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ) := by
    intro i
    let μ := eigs i
    let E_μ := Module.End.eigenspace T_W (μ : ℂ)
    have hE_inv : ∀ g : G, ∀ v ∈ E_μ, hrep_W g v ∈ E_μ := by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      calc T_W (hrep_W g v)
          = hrep_W g (T_W v) := DFunLike.congr_fun (hTW_comm g) v
        _ = hrep_W g ((μ : ℂ) • v) := by rw [hv]
        _ = (μ : ℂ) • hrep_W g v := map_smul (hrep_W g) (μ : ℂ) v
    let rep_μ : Representation ℂ G E_μ :=
      Representation.subrepresentation hrep_W E_μ (fun g _ hv ↦ hE_inv g _ hv)
    have hhas : Module.End.HasEigenvalue T_W (μ : ℂ) :=
      hTW_symm.hasEigenvalue_eigenvalues hm_eq i
    have hE_ne : E_μ ≠ ⊥ := hhas
    have hnt_μ : ¬ rep_μ.IsTrivial := by
      intro htriv
      obtain ⟨⟨v, hvE⟩, hv0⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hE_ne)
      have hv_ne : (v : L2Group G) ≠ 0 := fun h ↦ hv0 (Subtype.ext (Subtype.ext h))
      have hconst : ∀ y : G, (v : L2Group G) y = (v : L2Group G) 1 := by
        intro y
        have hy := DFunLike.congr_fun (htriv.out y⁻¹) ⟨v, hvE⟩
        have hy1 := congrArg (fun z : E_μ ↦ ((z : W) : L2Group G) 1) hy
        dsimp [rep_μ, hrep_W] at hy1
        simpa [leftRep_apply] using hy1
      have hsum : ∑ y : G, (v : L2Group G) y = 0 := v.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rcases mul_eq_zero.mp hsum with hc | hv1
      · exact hcard hc
      · apply hv_ne
        ext y
        rw [hconst y, hv1]
        rfl
    have hD_le : (d : ℝ) ≤ (Module.finrank ℂ E_μ : ℝ) := by
      exact_mod_cast hG.le_finrank hnt_μ
    let S_μ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (eigs j : ℂ) = (μ : ℂ)
    have hcard_eq : S_μ.card = Module.finrank ℂ E_μ :=
      hTW_symm.card_filter_eigenvalues_eq hm_eq (μ : ℂ)
    have hμ_nn : 0 ≤ μ := heigs_nn i
    have hsum_le : μ * (d : ℝ) ≤ ∑ j : Fin m, eigs j := by
      calc μ * (d : ℝ)
          ≤ μ * (Module.finrank ℂ E_μ : ℝ) := mul_le_mul_of_nonneg_left hD_le hμ_nn
        _ = μ * (S_μ.card : ℝ) := by rw [← hcard_eq]
        _ = ∑ j ∈ S_μ, eigs j := by
            have hsum_μ : ∑ j ∈ S_μ, eigs j = ∑ _j ∈ S_μ, μ :=
              Finset.sum_congr rfl fun j hj ↦
                Complex.ofReal_inj.mp (Finset.mem_filter.mp hj).2
            rw [hsum_μ, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin m, eigs j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ ↦ heigs_nn j)
    have htr_le : ∑ j : Fin m, eigs j ≤ (Fintype.card G : ℝ) * (B.card : ℝ) := by
      rw [← hTW_symm.re_trace_eq_sum_eigenvalues hm_eq]
      exact re_trace_convOp_restrict_le B
    exact (le_div_iff₀ hD).mpr (by linarith)
  let fw : W := ⟨f, hf⟩
  have hinner_TW : RCLike.re (inner ℂ fw (T_W fw)) = ‖rightConv B f‖ ^ 2 := by
    have h1 : inner ℂ fw (T_W fw) = inner ℂ (rightConv B f) (rightConv B f) :=
      inner_convOp_right B f f
    rw [h1, inner_self_eq_norm_sq]
  have hspec : RCLike.re (inner ℂ fw (T_W fw)) = ∑ i : Fin m, eigs i * ‖bW.repr fw i‖ ^ 2 := by
    rw [← bW.repr.inner_map_map fw (T_W fw), PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTW_symm.eigenvectorBasis_apply_self_apply hm_eq fw i]
    dsimp only [bW, eigs]
    rw [← smul_eq_mul, inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K, sq]
  have hsum_bd : ∑ i : Fin m, eigs i * ‖bW.repr fw i‖ ^ 2 ≤
      ((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * ∑ i : Fin m, ‖bW.repr fw i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (heig_bound i) (sq_nonneg _)
  have hnorm_fw : ∑ i : Fin m, ‖bW.repr fw i‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq (bW.repr fw), bW.repr.norm_map]
    rfl
  rw [← hinner_TW, hspec, ← hnorm_fw]
  exact hsum_bd

private noncomputable def indicatorL2 {G : Type*} [DecidableEq G]
    (S : Finset G) : L2Group G :=
  WithLp.toLp 2 (fun x ↦ if x ∈ S then (1 : ℂ) else 0)

private lemma indicatorL2_apply {G : Type*} [DecidableEq G]
    (S : Finset G) (x : G) : indicatorL2 S x = if x ∈ S then 1 else 0 := rfl

private lemma indicatorL2_norm_sq {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) :
    ‖indicatorL2 S‖ ^ 2 = (S.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : G, ‖indicatorL2 S x‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [indicatorL2_apply, hx]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma indicatorL2_decomp_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) :
    indicatorL2 S - ((S.card : ℂ) / (Fintype.card G : ℂ)) • onesVec G ∈
      sumZeroSubmodule G := by
  rw [mem_sumZeroSubmodule_iff]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ x : G, indicatorL2 S x = (S.card : ℂ) := by
    have hite : ∀ x : G, indicatorL2 S x = if x ∈ S then (1 : ℂ) else 0 :=
      indicatorL2_apply S
    simp_rw [hite, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, mul_div_cancel₀ _ hcard, sub_self]

private lemma indicatorL2_proj_norm_sq_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) :
    ‖indicatorL2 S - ((S.card : ℂ) / (Fintype.card G : ℂ)) • onesVec G‖ ^ 2 ≤
      (S.card : ℝ) := by
  let α : ℂ := (S.card : ℂ) / (Fintype.card G : ℂ)
  let v := indicatorL2 S - α • onesVec G
  have hv_mem : v ∈ sumZeroSubmodule G := indicatorL2_decomp_mem S
  have hortho : inner ℂ (α • onesVec G) v = 0 := by
    rw [inner_smul_left, inner_onesVec_eq_zero_of_mem hv_mem, mul_zero]
  have hsum : α • onesVec G + v = indicatorL2 S := by simp [v]
  have hpyth : ‖α • onesVec G + v‖ ^ 2 = ‖α • onesVec G‖ ^ 2 + ‖v‖ ^ 2 := by
    simpa only [← sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • onesVec G) v hortho
  rw [hsum, indicatorL2_norm_sq] at hpyth
  linarith [sq_nonneg ‖α • onesVec G‖]

/-- **Gowers's Quasirandom Mixing / Product-Free Triple Bound**: if $G$ is a finite
$d$-quasirandom group and $A, B, C \subseteq G$ satisfy $a b c \neq 1$ for all
$a \in A$, $b \in B$, $c \in C$, then $d |A| |B| |C| \le |G|^3$. -/
theorem gowers_productFree_triple_bound {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hG : IsQuasirandom G d) (A B C : Finset G)
    (hPF : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a * b * c ≠ 1) :
    (d : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by
  classical
  have hG_nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hG3_nn : (0 : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := pow_nonneg hG_nn 3
  by_cases hd : 0 < d
  · have hD : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    by_cases hABC : A.card = 0 ∨ B.card = 0 ∨ C.card = 0
    · rcases hABC with hA | hB | hC
      · simp [hA]
      · simp [hB]
      · simp [hC]
    · push Not at hABC
      rcases hABC with ⟨hA, hB, hC⟩
      have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
      have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
      have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
      have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      let C' : Finset G := C.image Inv.inv
      have hC'_card : C'.card = C.card := Finset.card_image_of_injective C inv_injective
      have hinner_zero : inner ℂ (indicatorL2 A) (rightConv B (indicatorL2 C')) = 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, rightConv_apply, indicatorL2_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxA : x ∈ A
        · have hsumB : ∑ b ∈ B, (if x * b ∈ C' then (1 : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun b hbB ↦ ?_
            have hxb : x * b ∉ C' := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨c, hcC, hceq⟩
              apply hPF x hxA b hbB c hcC
              rw [← hceq, inv_mul_cancel]
            simp [hxb]
          simp [hsumB]
        · simp [hxA]
      let αA : ℂ := (A.card : ℂ) / (Fintype.card G : ℂ)
      let αC : ℂ := (C.card : ℂ) / (Fintype.card G : ℂ)
      let f : L2Group G := indicatorL2 A - αA • onesVec G
      let g : L2Group G := indicatorL2 C' - αC • onesVec G
      have hf_mem : f ∈ sumZeroSubmodule G := indicatorL2_decomp_mem A
      have hg_mem : g ∈ sumZeroSubmodule G := by
        dsimp only [g, αC]
        rw [← hC'_card]
        exact indicatorL2_decomp_mem C'
      have hA_eq : indicatorL2 A = αA • onesVec G + f := by simp [f]
      have hC'_eq : indicatorL2 C' = αC • onesVec G + g := by simp [g]
      have hRBg_mem : rightConv B g ∈ sumZeroSubmodule G :=
        rightConv_mem_sumZeroSubmodule B hg_mem
      have h12 : inner ℂ (αA • onesVec G) (rightConv B g) = 0 := by
        rw [inner_smul_left, inner_onesVec_eq_zero_of_mem hRBg_mem, mul_zero]
      have h21 : inner ℂ f (rightConv B (αC • onesVec G)) = 0 := by
        rw [map_smul, rightConv_onesVec, inner_smul_right, inner_smul_right,
          ← inner_conj_symm f (onesVec G), inner_onesVec_eq_zero_of_mem hf_mem,
          map_zero, mul_zero, mul_zero]
      have h11 : inner ℂ (αA • onesVec G) (rightConv B (αC • onesVec G)) =
          (((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
        rw [map_smul, rightConv_onesVec, inner_smul_left, inner_smul_right, inner_smul_right]
        have hones_inner : inner ℂ (onesVec G) (onesVec G) = (Fintype.card G : ℂ) := by
          rw [inner_onesVec_eq_sum]
          simp [onesVec_apply]
        rw [hones_inner]
        have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hstar : starRingEnd ℂ αA = αA := by
          dsimp only [αA]
          rw [map_div₀, Complex.conj_natCast, Complex.conj_natCast]
        rw [hstar]
        dsimp only [αA, αC]
        push_cast
        calc ((A.card : ℂ) / (Fintype.card G : ℂ)) *
              ((C.card : ℂ) / (Fintype.card G : ℂ) * ((B.card : ℂ) * (Fintype.card G : ℂ)))
            = ((A.card : ℂ) * (B.card : ℂ) * (C.card : ℂ) / (Fintype.card G : ℂ)) *
                ((Fintype.card G : ℂ) / (Fintype.card G : ℂ)) := by ring
          _ = (A.card : ℂ) * (B.card : ℂ) * (C.card : ℂ) / (Fintype.card G : ℂ) := by
              rw [div_self hG_ne, mul_one]
      have hsplit : inner ℂ (indicatorL2 A) (rightConv B (indicatorL2 C')) =
          inner ℂ (αA • onesVec G) (rightConv B (αC • onesVec G)) +
            inner ℂ f (rightConv B g) := by
        calc inner ℂ (indicatorL2 A) (rightConv B (indicatorL2 C'))
            = inner ℂ (αA • onesVec G + f)
                (rightConv B (αC • onesVec G) + rightConv B g) := by
              rw [hA_eq, hC'_eq, map_add]
          _ = inner ℂ (αA • onesVec G) (rightConv B (αC • onesVec G)) +
              inner ℂ (αA • onesVec G) (rightConv B g) +
              (inner ℂ f (rightConv B (αC • onesVec G)) +
                inner ℂ f (rightConv B g)) := by
              rw [inner_add_left, inner_add_right, inner_add_right]
          _ = inner ℂ (αA • onesVec G) (rightConv B (αC • onesVec G)) +
              inner ℂ f (rightConv B g) := by
              rw [h12, h21, add_zero, zero_add]
      rw [hsplit, h11] at hinner_zero
      have hfg_eq : inner ℂ f (rightConv B g) =
          -(((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) :=
        eq_neg_of_add_eq_zero_right hinner_zero
      have hcs : ‖inner ℂ f (rightConv B g)‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖rightConv B g‖ ^ 2 := by
        have hcs1 := norm_inner_le_norm (𝕜 := ℂ) f (rightConv B g)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hcs1 2
      have hnorm_lhs : ‖inner ℂ f (rightConv B g)‖ ^ 2 =
          ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 := by
        rw [hfg_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hf_le : ‖f‖ ^ 2 ≤ (A.card : ℝ) := indicatorL2_proj_norm_sq_le A
      have hg_le : ‖g‖ ^ 2 ≤ (C.card : ℝ) := by
        dsimp only [g, αC]
        rw [← hC'_card]
        exact indicatorL2_proj_norm_sq_le C'
      have hGBD_nn : 0 ≤ (Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ) :=
        div_nonneg (mul_nonneg hG_nn hB_pos.le) hD.le
      have hRBg_le : ‖rightConv B g‖ ^ 2 ≤
          ((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * (C.card : ℝ) :=
        (rightConv_norm_sq_bound_of_mem hd hG B hg_mem).trans
          (mul_le_mul_of_nonneg_left hg_le hGBD_nn)
      have hrhs_le : ‖f‖ ^ 2 * ‖rightConv B g‖ ^ 2 ≤
          (A.card : ℝ) * (((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * (C.card : ℝ)) :=
        mul_le_mul hf_le hRBg_le (sq_nonneg _) hA_pos.le
      have hineq :
          ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 ≤
            (A.card : ℝ) * (((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * (C.card : ℝ)) :=
        hnorm_lhs ▸ hcs.trans hrhs_le
      have hcleared :
          (d : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 ≤
            (Fintype.card G : ℝ) ^ 3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
        have hpos_den : 0 < (d : ℝ) * (Fintype.card G : ℝ) ^ 2 :=
          mul_pos hD (pow_pos hG_pos 2)
        have hmul_ineq := mul_le_mul_of_nonneg_left hineq hpos_den.le
        have hD_ne : (d : ℝ) ≠ 0 := hD.ne'
        have hG2_ne : (Fintype.card G : ℝ) ^ 2 ≠ 0 := (pow_pos hG_pos 2).ne'
        have hlhs_eq :
            (d : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 =
              ((d : ℝ) * (Fintype.card G : ℝ) ^ 2) *
                ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) /
                  (Fintype.card G : ℝ)) ^ 2 := by
          rw [div_pow, mul_assoc (d : ℝ), mul_div_cancel₀ _ hG2_ne]
        have hrhs_eq :
            ((d : ℝ) * (Fintype.card G : ℝ) ^ 2) *
                ((A.card : ℝ) * (((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) *
                  (C.card : ℝ))) =
              (Fintype.card G : ℝ) ^ 3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
          calc ((d : ℝ) * (Fintype.card G : ℝ) ^ 2) *
                ((A.card : ℝ) *
                  (((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ)) * (C.card : ℝ)))
              = ((d : ℝ) * ((Fintype.card G : ℝ) * (B.card : ℝ) / (d : ℝ))) *
                  ((Fintype.card G : ℝ) ^ 2 * (A.card : ℝ) * (C.card : ℝ)) := by ring
            _ = ((Fintype.card G : ℝ) * (B.card : ℝ)) *
                  ((Fintype.card G : ℝ) ^ 2 * (A.card : ℝ) * (C.card : ℝ)) := by
                  rw [mul_div_cancel₀ _ hD_ne]
            _ = (Fintype.card G : ℝ) ^ 3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
                  ring
        rw [hlhs_eq, ← hrhs_eq]
        exact hmul_ineq
      have hABC_pos : 0 < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) :=
        mul_pos (mul_pos hA_pos hB_pos) hC_pos
      exact le_of_mul_le_mul_right (by
        calc ((d : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) *
                ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ))
              = (d : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 := by ring
          _ ≤ (Fintype.card G : ℝ) ^ 3 * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) :=
              hcleared) hABC_pos
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    simp [hd0, hG3_nn]

/-- **Product-Free Set Specialization**: if $G$ is a finite $d$-quasirandom group and
$A \subseteq G$ is product-free ($a b \notin A$ for all $a, b \in A$), then
$d |A|^3 \le |G|^3$. -/
theorem gowers_productFree_set_bound {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hG : IsQuasirandom G d) (A : Finset G)
    (hPF : ∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) :
    (d : ℝ) * (A.card : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 := by
  classical
  let C : Finset G := A.image Inv.inv
  have hC_card : C.card = A.card := Finset.card_image_of_injective A inv_injective
  have htriple : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ C, a * b * c ≠ 1 := by
    intro a ha b hb c hc heq
    rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    have hab : a * b = c₀ := by
      calc a * b = (a * b * c₀⁻¹) * c₀ := by group
        _ = 1 * c₀ := by rw [heq]
        _ = c₀ := one_mul c₀
    exact hPF a ha b hb (hab ▸ hc₀)
  have hbd := gowers_productFree_triple_bound hG A A C htriple
  rw [hC_card] at hbd
  nlinarith [show (d : ℝ) * (A.card : ℝ) ^ 3 =
    (d : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) by ring]

end GowersMixing

section Witnesses

/-- Every nontrivial finite abelian group fails to be $2$-quasirandom. -/
theorem not_isQuasirandom_two_of_finite_isMulCommutative {G : Type*} [Group G] [Finite G]
    [Nontrivial G] [IsMulCommutative G] : ¬ IsQuasirandom G 2 := by
  classical
  intro hG
  let _ : Fintype G := Fintype.ofFinite G
  have hlarge : IsQuasirandom G (Fintype.card G + 1) := by
    rw [isQuasirandom_iff_forall_isIrreducible]
    intro n ρ hρ_irr hρ_nt
    have hn1 : Module.finrank ℂ (Fin n → ℂ) = 1 :=
      hρ_irr.finrank_eq_one_of_isMulCommutative
    rw [Module.finrank_fin_fun] at hn1
    have h2 : 2 ≤ n := (isQuasirandom_def.mp hG) n ρ hρ_nt
    omega
  let ρ : Representation ℂ G (G → ℂ) :=
    { toFun := fun g ↦
        { toFun := fun f x ↦ f (g⁻¹ * x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by ext f x; simp
      map_mul' := fun g₁ g₂ ↦ by ext f x; simp [mul_inv_rev, mul_assoc] }
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hnt : ¬ ρ.IsTrivial := by
    intro htriv
    let δ : G → ℂ := fun y ↦ if y = 1 then 1 else 0
    have hδ := congrFun (DFunLike.congr_fun (htriv.out g) δ) g
    simp [ρ, δ, hg] at hδ
  have hle : Fintype.card G + 1 ≤ Module.finrank ℂ (G → ℂ) := hlarge.le_finrank hnt
  rw [Module.finrank_fintype_fun_eq_card] at hle
  omega

/-- $\mathbb{Z}/2\mathbb{Z}$ (written multiplicatively) is not $2$-quasirandom. -/
theorem not_isQuasirandom_two_zmod : ¬ IsQuasirandom (Multiplicative (ZMod 2)) 2 :=
  not_isQuasirandom_two_of_finite_isMulCommutative

/-- Non-vacuity and sharpness witness for `Group.gowers_productFree_triple_bound` on
`Multiplicative (ZMod 2)` with `A = B = C = {Multiplicative.ofAdd 1}`. -/
theorem gowers_productFree_triple_bound_zmod_two_witness :
    let G := Multiplicative (ZMod 2)
    let A : Finset G := {Multiplicative.ofAdd (1 : ZMod 2)}
    IsQuasirandom G 1 ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a * b * c ≠ 1) ∧
      A.card = 1 ∧
      ((1 : ℕ) : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) ≤ (Fintype.card G : ℝ) ^ 3 := by
  intro G A
  have hqr : IsQuasirandom G 1 := isQuasirandom_one
  have hPF : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a * b * c ≠ 1 := by
    intro a ha b hb c hc
    simp only [A, Finset.mem_singleton] at ha hb hc
    subst ha; subst hb; subst hc
    decide
  refine ⟨hqr, hPF, Finset.card_singleton _, ?_⟩
  exact gowers_productFree_triple_bound hqr A A A hPF

end Witnesses

section SemisimpleQuotientConjecture

/-- Conjecture (Pratt, 2022) that for every $\varepsilon > 0$, there exists $c > 0$ such that
every finite $|G|^{\varepsilon}$-quasirandom group $G$ satisfies
$c |G| \le \dim_K (K[G] / J(K[G]))$ uniformly over all fields $K$. -/
def QuasirandomSemisimpleQuotientConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (G : Type) [Group G] [Finite G],
      IsQuasirandom G ⌈(Nat.card G : ℝ) ^ ε⌉₊ →
      ∀ (K : Type) [Field K],
        c * (Nat.card G : ℝ) ≤
          (Module.finrank K
            (MonoidAlgebra K G ⧸ Ring.jacobson (MonoidAlgebra K G)) : ℝ)

/-- Definitional equality for `Group.QuasirandomSemisimpleQuotientConjecture`. -/
theorem quasirandomSemisimpleQuotientConjecture_def :
    QuasirandomSemisimpleQuotientConjecture =
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ (G : Type) [Group G] [Finite G],
          IsQuasirandom G ⌈(Nat.card G : ℝ) ^ ε⌉₊ →
          ∀ (K : Type) [Field K],
            c * (Nat.card G : ℝ) ≤
              (Module.finrank K
                (MonoidAlgebra K G ⧸ Ring.jacobson (MonoidAlgebra K G)) : ℝ) := by
  rfl

/-- Characterization of `Group.QuasirandomSemisimpleQuotientConjecture`. -/
@[simp, grind =]
theorem quasirandomSemisimpleQuotientConjecture_iff :
    QuasirandomSemisimpleQuotientConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ (G : Type) [Group G] [Finite G],
          IsQuasirandom G ⌈(Nat.card G : ℝ) ^ ε⌉₊ →
          ∀ (K : Type) [Field K],
            c * (Nat.card G : ℝ) ≤
              (Module.finrank K
                (MonoidAlgebra K G ⧸ Ring.jacobson (MonoidAlgebra K G)) : ℝ) := by
  rfl

private lemma ringEquiv_mem_jacobson_iff {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (x : R) :
    e x ∈ Ring.jacobson S ↔ x ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  constructor
  · intro h y
    have hu : IsUnit (e (1 + x * y)) := by simpa [map_add, map_mul] using h (e y)
    simpa using hu.map e.symm.toRingHom
  · intro h z
    have hu : IsUnit (e (1 + x * e.symm z)) := (h (e.symm z)).map e.toRingHom
    simpa [map_add, map_mul] using hu

private lemma ringEquiv_map_jacobson {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.jacobson S = Ideal.map (e : R →+* S) (Ring.jacobson R) := by
  apply le_antisymm
  · intro y hy
    rw [← e.apply_symm_apply y]
    exact Ideal.mem_map_of_mem _ ((ringEquiv_mem_jacobson_iff e _).mp (by simpa using hy))
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (ringEquiv_mem_jacobson_iff e x).mpr hx

private lemma finrank_quotient_jacobson_congr_group {K G H : Type*} [Field K]
    [Group G] [Group H] (e : G ≃* H) :
    Module.finrank K (MonoidAlgebra K G ⧸ Ring.jacobson (MonoidAlgebra K G)) =
      Module.finrank K (MonoidAlgebra K H ⧸ Ring.jacobson (MonoidAlgebra K H)) := by
  let φ : MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K H := MonoidAlgebra.domCongr K K e
  let q := Ideal.quotientEquivAlg (Ring.jacobson (MonoidAlgebra K G))
    (Ring.jacobson (MonoidAlgebra K H)) φ (ringEquiv_map_jacobson φ.toRingEquiv)
  exact q.toLinearEquiv.finrank_eq

private inductive FieldExpr (ι : Type) : Type
  | var : ι → FieldExpr ι
  | zero : FieldExpr ι
  | one : FieldExpr ι
  | neg : FieldExpr ι → FieldExpr ι
  | inv : FieldExpr ι → FieldExpr ι
  | add : FieldExpr ι → FieldExpr ι → FieldExpr ι
  | mul : FieldExpr ι → FieldExpr ι → FieldExpr ι

private noncomputable def evalFieldExpr {ι : Type} {K : Type*} [Field K] (v : ι → K) :
    FieldExpr ι → K
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .neg a => -evalFieldExpr v a
  | .inv a => (evalFieldExpr v a)⁻¹
  | .add a b => evalFieldExpr v a + evalFieldExpr v b
  | .mul a b => evalFieldExpr v a * evalFieldExpr v b

private noncomputable def exprSubfield {ι : Type} {K : Type*} [Field K]
    (v : ι → K) : Subfield K where
  carrier := Set.range (evalFieldExpr v)
  zero_mem' := ⟨.zero, rfl⟩
  one_mem' := ⟨.one, rfl⟩
  neg_mem' := by rintro _ ⟨a, ha⟩; exact ⟨.neg a, by simp [evalFieldExpr, ha]⟩
  inv_mem' := by rintro _ ⟨a, ha⟩; exact ⟨.inv a, by simp [evalFieldExpr, ha]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨.add a b, by simp [evalFieldExpr, ha, hb]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨.mul a b, by simp [evalFieldExpr, ha, hb]⟩

private lemma small_exprSubfield {ι : Type} {K : Type*} [Field K] (v : ι → K) :
    Small.{0} (exprSubfield v) := by
  refine @small_of_surjective (FieldExpr ι) (exprSubfield v) _
    (fun a ↦ ⟨evalFieldExpr v a, ⟨a, rfl⟩⟩) ?_
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

private structure FinCarrier (n : ℕ) : Type where
  val : Fin n

private structure ShrinkCarrier (α : Type*) [Small.{0} α] : Type where
  val : Shrink.{0} α

private lemma isUnit_of_mapRingHom_field {F K H : Type*} [Field F] [Field K]
    [Group H] [Finite H] (f : F →+* K) {u : MonoidAlgebra F H}
    (hu : IsUnit (MonoidAlgebra.mapRingHom H f u)) : IsUnit u := by
  have : FiniteDimensional F (MonoidAlgebra F H) :=
    Module.Finite.of_basis (MonoidAlgebra.basis H F)
  let ι := MonoidAlgebra.mapRingHom H f
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    ext h
    exact f.injective (by simpa [ι] using congrArg (fun z : MonoidAlgebra K H ↦ z.coeff h) hxy)
  let mulLeft : MonoidAlgebra F H →ₗ[F] MonoidAlgebra F H := LinearMap.mulLeft F u
  have hinj : Function.Injective mulLeft := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    change u * z = 0 at hz
    apply hι_inj
    rw [map_zero]
    rcases hu with ⟨u₀, hu₀⟩
    have h0 : (u₀ : MonoidAlgebra K H) * ι z = 0 := by
      rw [hu₀, ← map_mul, hz, map_zero]
    have h1 := congrArg ((↑u₀⁻¹ : MonoidAlgebra K H) * ·) h0
    simpa [← mul_assoc] using h1
  have hsurj : Function.Surjective mulLeft := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv⟩ := hsurj 1
  change u * v = 1 at hv
  have hvu : v * u = 1 := by
    apply hι_inj
    rcases hu with ⟨u₀, hu₀⟩
    have huvK : (u₀ : MonoidAlgebra K H) * ι v = 1 := by
      rw [hu₀, ← map_mul, hv, map_one]
    calc ι (v * u)
        = ι v * (u₀ : MonoidAlgebra K H) := by rw [map_mul, hu₀]
      _ = ((↑u₀⁻¹ : MonoidAlgebra K H) * (u₀ : MonoidAlgebra K H)) *
            (ι v * (u₀ : MonoidAlgebra K H)) := by rw [Units.inv_mul, one_mul]
      _ = (↑u₀⁻¹ : MonoidAlgebra K H) * ((u₀ : MonoidAlgebra K H) * ι v) *
            (u₀ : MonoidAlgebra K H) := by simp only [mul_assoc]
      _ = 1 := by rw [huvK, mul_one, Units.inv_mul]
      _ = ι 1 := (map_one ι).symm
  exact ⟨⟨u, v, hv, hvu⟩, rfl⟩

private lemma finrank_quotient_jacobson_ge_of_type_zero_group
    {c : ℝ} (H : Type) [Group H] [Finite H]
    (hH : ∀ (F : Type) [Field F],
      c * (Nat.card H : ℝ) ≤
        (Module.finrank F (MonoidAlgebra F H ⧸ Ring.jacobson (MonoidAlgebra F H)) : ℝ))
    (K : Type*) [Field K] :
    c * (Nat.card H : ℝ) ≤
      (Module.finrank K (MonoidAlgebra K H ⧸ Ring.jacobson (MonoidAlgebra K H)) : ℝ) := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have : FiniteDimensional K (MonoidAlgebra K H) :=
    Module.Finite.of_basis (MonoidAlgebra.basis H K)
  let JK : Submodule K (MonoidAlgebra K H) :=
    (Ring.jacobson (MonoidAlgebra K H)).restrictScalars K
  let r := Module.finrank K JK
  let b : Module.Basis (Fin r) K JK := Module.finBasis K JK
  let v : Fin r × H → K := fun p ↦ (b p.1 : MonoidAlgebra K H).coeff p.2
  let L : Subfield K := exprSubfield v
  have : Small.{0} L := small_exprSubfield v
  let F : Type := ShrinkCarrier L
  let eS : F ≃ Shrink.{0} L := ⟨ShrinkCarrier.val, ShrinkCarrier.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let eL : F ≃ L := eS.trans (equivShrink L).symm
  let instF : Field F := eL.field
  let ψ : F ≃+* L := eL.ringEquiv
  let f : F →+* K := L.subtype.comp ψ.toRingHom
  have : FiniteDimensional F (MonoidAlgebra F H) :=
    Module.Finite.of_basis (MonoidAlgebra.basis H F)
  let ι := MonoidAlgebra.mapRingHom H f
  let varF : Fin r → H → F := fun i h ↦
    eL.symm ⟨(b i : MonoidAlgebra K H).coeff h, ⟨.var (i, h), rfl⟩⟩
  have hvarF : ∀ (i : Fin r) (h : H), f (varF i h) = (b i : MonoidAlgebra K H).coeff h := by
    intro i h
    change L.subtype (eL (eL.symm _)) = _
    rw [eL.apply_symm_apply]
    rfl
  let bF : Fin r → MonoidAlgebra F H := fun i ↦
    ∑ h : H, MonoidAlgebra.single h (varF i h)
  have hbF_map : ∀ i : Fin r, ι (bF i) = (b i : MonoidAlgebra K H) := by
    intro i
    ext h
    simp [ι, bF, hvarF]
  have hbF_mem : ∀ i : Fin r, bF i ∈ Ring.jacobson (MonoidAlgebra F H) := by
    intro i
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    apply isUnit_of_mapRingHom_field f
    change IsUnit (ι (1 + bF i * y))
    rw [map_add, map_one, map_mul, hbF_map i]
    exact TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp (b i).2 (ι y)
  let JF : Submodule F (MonoidAlgebra F H) :=
    (Ring.jacobson (MonoidAlgebra F H)).restrictScalars F
  let vF : Fin r → JF := fun i ↦ ⟨bF i, hbF_mem i⟩
  have hvF_li : LinearIndependent F vF := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ i : Fin r, g i • bF i = 0 := by
      simpa [vF] using congrArg Subtype.val hg
    have hmap : ι (∑ i : Fin r, g i • bF i) = 0 := by rw [hg0, map_zero]
    have hsmul : ∀ (c : F) (x : MonoidAlgebra F H), ι (c • x) = f c • ι x := by
      intro c x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      have hc : ι (algebraMap F (MonoidAlgebra F H) c) =
          algebraMap K (MonoidAlgebra K H) (f c) := by
        simp [ι]
      rw [hc]
    simp only [map_sum, hsmul, hbF_map] at hmap
    have hJK : ∑ i : Fin r, f (g i) • b i = 0 := Subtype.ext (by simpa using hmap)
    intro i
    apply f.injective
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ f (g j)) hJK i
  have hr_le : r ≤ Module.finrank F JF := by
    simpa using hvF_li.fintype_card_le_finrank
  have hfinK : Module.finrank K (MonoidAlgebra K H ⧸ JK) + r = Fintype.card H := by
    dsimp only [r]
    rw [Submodule.finrank_quotient_add_finrank,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis H K)]
  have hfinF : Module.finrank F (MonoidAlgebra F H ⧸ JF) + Module.finrank F JF =
      Fintype.card H := by
    rw [Submodule.finrank_quotient_add_finrank,
      Module.finrank_eq_card_basis (MonoidAlgebra.basis H F)]
  have hle_F : Module.finrank F (MonoidAlgebra F H ⧸ Ring.jacobson (MonoidAlgebra F H)) ≤
      Module.finrank K (MonoidAlgebra K H ⧸ Ring.jacobson (MonoidAlgebra K H)) := by
    change Module.finrank F (MonoidAlgebra F H ⧸ JF) ≤
      Module.finrank K (MonoidAlgebra K H ⧸ JK)
    omega
  have hFK : (Module.finrank F (MonoidAlgebra F H ⧸ Ring.jacobson (MonoidAlgebra F H)) : ℝ) ≤
      (Module.finrank K (MonoidAlgebra K H ⧸ Ring.jacobson (MonoidAlgebra K H)) : ℝ) := by
    exact_mod_cast hle_F
  exact (hH F).trans hFK

/-- Universe-polymorphic consequence of `Group.QuasirandomSemisimpleQuotientConjecture`:
the uniform linear dimension lower bound for $K[G] / J(K[G])$ holds for finite groups
`G : Type*` and fields `K : Type*` in arbitrary universes. -/
theorem QuasirandomSemisimpleQuotientConjecture.finrank_quotient_jacobson_ge
    (h : QuasirandomSemisimpleQuotientConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (G : Type*) [Group G] [Finite G],
        IsQuasirandom G ⌈(Nat.card G : ℝ) ^ ε⌉₊ →
        ∀ (K : Type*) [Field K],
          c * (Nat.card G : ℝ) ≤
            (Module.finrank K
              (MonoidAlgebra K G ⧸ Ring.jacobson (MonoidAlgebra K G)) : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := h ε hε
  refine ⟨c, hc_pos, fun G _ _ hqr K _ ↦ ?_⟩
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G
  let H : Type := FinCarrier n
  let eFc : H ≃ Fin n := ⟨FinCarrier.val, FinCarrier.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let e : H ≃ G := eFc.trans e₀.symm
  have : Finite H := Finite.of_equiv G e.symm
  let instGrpH : Group H := e.group
  let φ : H ≃* G := e.mulEquiv
  have hcard : Nat.card H = Nat.card G := Nat.card_congr e
  have hqrH : IsQuasirandom H ⌈(Nat.card H : ℝ) ^ ε⌉₊ := by
    rw [hcard]
    exact φ.isQuasirandom_iff.mpr hqr
  have hHK : c * (Nat.card H : ℝ) ≤
      (Module.finrank K (MonoidAlgebra K H ⧸ Ring.jacobson (MonoidAlgebra K H)) : ℝ) :=
    finrank_quotient_jacobson_ge_of_type_zero_group H (hc H hqrH) K
  rw [← hcard, ← finrank_quotient_jacobson_congr_group φ]
  exact hHK

end SemisimpleQuotientConjecture

end Group

end
