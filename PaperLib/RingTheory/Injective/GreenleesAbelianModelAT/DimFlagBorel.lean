module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.GradedBorelSheaf
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Dimension-Stratified Borel Product Rings and Flag Borel Rings

This module constructs the dimension-stratified rational Borel product rings
`𝒪_d = DimBorelProduct r d` (`d : Fin (r + 1)`) and Greenlees–Shipley flag Borel rings
`FlagBorelRing r S` indexed by chains of connected closed subgroups over a nonempty dimension set
`S ⊆ {0, …, r}`, establishes central idempotent splittings and canonical boundary identifications
`𝒪_r ≃ₐ[ℚ] ℚ` and `𝒪_0 ≃ₐ[ℚ] 𝒪^{gr}_{ℱ/⊥}`, proves functoriality of flag inflation, and proves
flatness of `FlagBorelRing r S` over `DimBorelProduct r d` for every `d ∈ S`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.DimSubgroup` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.DimConnectedSubgroup`: closed and connected
  closed
  subgroups of `T^r` of exact dimension `d`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.DimBorelProduct`: the bounded-degree subalgebra
  `𝒪_d ⊆ ∏_{dim K = d} R_K`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.NonemptyDimFlag` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.DimFlagChain`: nonempty dimension subsets
  `S ⊆ {0, …, r}` and monotone chains of connected subgroups over `S` anchored at a base
  subgroup of dimension `min S`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.FlagBorelRing`,
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.flagBorelInflation`, and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimToFlagBorel`: bounded-degree flag Borel
  rings
  `𝒪_S` and functorial inflation homomorphisms.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimBorelTopEquivRat` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimBorelBotEquivGraded`: boundary
  identifications
  `𝒪_r ≃ₐ[ℚ] ℚ` and `𝒪_0 ≃ₐ[ℚ] 𝒪^{gr}_{ℱ/⊥}`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.dimToFlagBorel_flat`: `FlagBorelRing r S` is
  flat
  over `DimBorelProduct r d` for every `d ∈ S`.

## References

- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy I: Calculating groups of
  `G`-equivariant homotopy classes*, J. Pure Appl. Algebra 212 (2008), 72–98.
- J. P. C. Greenlees and B. Shipley, *An algebraic model for rational torus-equivariant spectra*,
  J. Topol. 11 (2018), 666–719.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

public section

/-! ### 1. Dimension-Stratified Borel Product Rings `DimBorelProduct r d` -/

/-- Closed subgroups `K ≤ T^r` of exact dimension `d`. -/
abbrev DimSubgroup (r : ℕ) (d : Fin (r + 1)) : Type := { K : ClosedTorusSubgroup r // K.dim = d.1 }

/-- Connected closed subgroups `H ≤ T^r` of exact dimension `d`. -/
abbrev DimConnectedSubgroup (r : ℕ) (d : Fin (r + 1)) : Type :=
  { H : ConnectedTorusSubgroup r // H.1.dim = d.1 }

/-- Bounded-degree subalgebra `𝒪_d ⊆ ∏_{dim K = d} R_K` with uniform polynomial degree bound. -/
def dimBorelSubalgebra (r : ℕ) (d : Fin (r + 1)) :
    Subalgebra ℚ (∀ K : DimSubgroup r d, RationalBorelRing K.1) where
  carrier := { f | ∃ D : ℕ, ∀ K, f K ∈ borelDegreeLe K.1 D }
  mul_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦
    ⟨df + dg, fun K ↦ mul_mem_borelDegreeLe K.1 (hf K) (hg K)⟩
  add_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦
    ⟨max df dg, fun K ↦ add_mem (borelDegreeLe_mono K.1 (le_max_left _ _) (hf K))
      (borelDegreeLe_mono K.1 (le_max_right _ _) (hg K))⟩
  one_mem' := ⟨0, fun K ↦ one_mem_borelDegreeLe K.1 0⟩
  zero_mem' := ⟨0, fun _ ↦ zero_mem _⟩
  algebraMap_mem' q := ⟨0, fun K ↦ algebraMap_mem_borelDegreeLe K.1 q 0⟩

/-- The dimension-stratified rational Borel product ring `𝒪_d` at dimension `d : Fin (r + 1)`. -/
structure DimBorelProduct (r : ℕ) (d : Fin (r + 1)) : Type where
  /-- Underlying uniformly degree-bounded family of rational Borel classes. -/
  val : ∀ K : DimSubgroup r d, RationalBorelRing K.1
  /-- Uniform polynomial degree bound membership in `dimBorelSubalgebra r d`. -/
  mem : val ∈ dimBorelSubalgebra r d

namespace DimBorelProduct

theorem val_injective {r : ℕ} {d : Fin (r + 1)} :
    Function.Injective (DimBorelProduct.val (r := r) (d := d)) := by
  intro x y h; cases x; cases y; simp only at h; subst h; rfl

@[ext] theorem ext {r : ℕ} {d : Fin (r + 1)} {x y : DimBorelProduct r d}
    (h : ∀ K, x.val K = y.val K) : x = y :=
  val_injective (funext h)

noncomputable instance instCommRing (r : ℕ) (d : Fin (r + 1)) : CommRing (DimBorelProduct r d) :=
  let _ : Zero (DimBorelProduct r d) := ⟨⟨0, zero_mem _⟩⟩
  let _ : One (DimBorelProduct r d) := ⟨⟨1, one_mem _⟩⟩
  let _ : Add (DimBorelProduct r d) := ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.mem y.mem⟩⟩
  let _ : Mul (DimBorelProduct r d) := ⟨fun x y ↦ ⟨x.val * y.val, mul_mem x.mem y.mem⟩⟩
  let _ : Neg (DimBorelProduct r d) := ⟨fun x ↦ ⟨-x.val, neg_mem x.mem⟩⟩
  let _ : Sub (DimBorelProduct r d) := ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.mem y.mem⟩⟩
  let _ : Pow (DimBorelProduct r d) ℕ := ⟨fun x n ↦ ⟨x.val ^ n, pow_mem x.mem n⟩⟩
  let _ : SMul ℕ (DimBorelProduct r d) := ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.mem n⟩⟩
  let _ : SMul ℤ (DimBorelProduct r d) := ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.mem n⟩⟩
  let _ : NatCast (DimBorelProduct r d) := ⟨fun n ↦ ⟨n, natCast_mem _ n⟩⟩
  let _ : IntCast (DimBorelProduct r d) := ⟨fun n ↦ ⟨n, intCast_mem _ n⟩⟩
  val_injective.commRing val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instAlgebraRat (r : ℕ) (d : Fin (r + 1)) :
    Algebra ℚ (DimBorelProduct r d) :=
  let _ : SMul ℚ (DimBorelProduct r d) := ⟨fun q x ↦ ⟨q • x.val, Subalgebra.smul_mem _ x.mem q⟩⟩
  { algebraMap :=
      { toFun := fun q ↦ ⟨algebraMap ℚ _ q, algebraMap_mem _ q⟩
        map_one' := val_injective (map_one (algebraMap ℚ _))
        map_mul' := fun a b ↦ val_injective (map_mul (algebraMap ℚ _) a b)
        map_zero' := val_injective (map_zero (algebraMap ℚ _))
        map_add' := fun a b ↦ val_injective (map_add (algebraMap ℚ _) a b) }
    commutes' := fun q x ↦ val_injective (Algebra.commutes q x.val)
    smul_def' := fun q x ↦ val_injective (Algebra.smul_def q x.val) }

@[simp] theorem val_zero {r : ℕ} {d : Fin (r + 1)} :
    (0 : DimBorelProduct r d).val = 0 := by rfl

@[simp] theorem val_one {r : ℕ} {d : Fin (r + 1)} :
    (1 : DimBorelProduct r d).val = 1 := by rfl

@[simp] theorem val_add {r : ℕ} {d : Fin (r + 1)} (x y : DimBorelProduct r d) :
    (x + y).val = x.val + y.val := by rfl

@[simp] theorem val_mul {r : ℕ} {d : Fin (r + 1)} (x y : DimBorelProduct r d) :
    (x * y).val = x.val * y.val := by rfl

@[simp] theorem val_neg {r : ℕ} {d : Fin (r + 1)} (x : DimBorelProduct r d) :
    (-x).val = -x.val := by rfl

@[simp] theorem val_sub {r : ℕ} {d : Fin (r + 1)} (x y : DimBorelProduct r d) :
    (x - y).val = x.val - y.val := by rfl

@[simp] theorem val_smul {r : ℕ} {d : Fin (r + 1)} (q : ℚ) (x : DimBorelProduct r d) :
    (q • x).val = q • x.val := by rfl

@[simp] theorem val_algebraMap {r : ℕ} {d : Fin (r + 1)} (q : ℚ) :
    (algebraMap ℚ (DimBorelProduct r d) q).val = algebraMap ℚ _ q := by rfl

end DimBorelProduct

section DimBorel
variable {r : ℕ} {d : Fin (r + 1)}

theorem mem_dimBorelSubalgebra_iff {f : ∀ K : DimSubgroup r d, RationalBorelRing K.1} :
    f ∈ dimBorelSubalgebra r d ↔ ∃ D : ℕ, ∀ K, f K ∈ borelDegreeLe K.1 D := by rfl

/-- Evaluation homomorphism `𝒪_d →ₐ[ℚ] R_K` at a closed subgroup `K` of dimension `d`. -/
noncomputable def dimBorelEval (K : DimSubgroup r d) :
    DimBorelProduct r d →ₐ[ℚ] RationalBorelRing K.1 where
  toFun f := f.val K
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem dimBorelEval_apply (K : DimSubgroup r d) (f : DimBorelProduct r d) :
    dimBorelEval K f = f.val K := by rfl

/-- Central idempotent `e_U ∈ 𝒪_d` supported on a subset `U ⊆ DimSubgroup r d`. -/
noncomputable def dimBorelSetIdempotent (U : Set (DimSubgroup r d)) : DimBorelProduct r d :=
  ⟨fun K ↦ by classical exact if K ∈ U then 1 else 0, ⟨0, fun K ↦ by
    classical by_cases hK : K ∈ U <;> simp [hK, one_mem_borelDegreeLe]⟩⟩

theorem dimBorelSetIdempotent_apply (U : Set (DimSubgroup r d)) (K : DimSubgroup r d) :
    (dimBorelSetIdempotent U).val K = by classical exact if K ∈ U then 1 else 0 := by rfl

/-- Single-subgroup central idempotent `e_K ∈ 𝒪_d` supported at `K : DimSubgroup r d`. -/
noncomputable def dimBorelIdempotent (K : DimSubgroup r d) : DimBorelProduct r d :=
  dimBorelSetIdempotent {K}

theorem dimBorelIdempotent_def (K : DimSubgroup r d) :
    dimBorelIdempotent K = dimBorelSetIdempotent {K} := by rfl

@[simp] theorem dimBorelIdempotent_self (K : DimSubgroup r d) :
    (dimBorelIdempotent K).val K = 1 := by
  classical simp [dimBorelIdempotent, dimBorelSetIdempotent]

@[simp] theorem dimBorelIdempotent_ne {K K' : DimSubgroup r d} (hne : K' ≠ K) :
    (dimBorelIdempotent K).val K' = 0 := by
  classical simp [dimBorelIdempotent, dimBorelSetIdempotent, hne]

@[simp] theorem dimBorelIdempotent_mul_self (K : DimSubgroup r d) :
    dimBorelIdempotent K * dimBorelIdempotent K = dimBorelIdempotent K := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem dimBorelIdempotent_mul_of_ne {K₁ K₂ : DimSubgroup r d} (hne : K₁ ≠ K₂) :
    dimBorelIdempotent K₁ * dimBorelIdempotent K₂ = 0 := by
  ext K'; rcases eq_or_ne K' K₁ with rfl | h <;> simp [*]

/-- Single-component embedding `R_K → 𝒪_d` supported at `K : DimSubgroup r d`. -/
noncomputable def dimBorelSingle (K : DimSubgroup r d) (a : RationalBorelRing K.1) :
    DimBorelProduct r d :=
  ⟨fun K' ↦ by classical exact if h : K' = K then h ▸ a else 0, by
    obtain ⟨D, hD⟩ := exists_mem_borelDegreeLe K.1 a
    exact ⟨D, fun K' ↦ by classical rcases eq_or_ne K' K with rfl | h <;> simp [*]⟩⟩

theorem dimBorelSingle_apply (K K' : DimSubgroup r d) (a : RationalBorelRing K.1) :
    (dimBorelSingle K a).val K' = by classical exact if h : K' = K then h ▸ a else 0 := by rfl

@[simp] theorem dimBorelSingle_self (K : DimSubgroup r d) (a : RationalBorelRing K.1) :
    (dimBorelSingle K a).val K = a := by classical simp [dimBorelSingle]

@[simp] theorem dimBorelSingle_ne {K K' : DimSubgroup r d} (hne : K' ≠ K)
    (a : RationalBorelRing K.1) : (dimBorelSingle K a).val K' = 0 := by
  classical simp [dimBorelSingle, hne]

@[simp] theorem dimBorelSingle_zero (K : DimSubgroup r d) : dimBorelSingle K 0 = 0 := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

@[simp] theorem dimBorelSingle_one (K : DimSubgroup r d) :
    dimBorelSingle K 1 = dimBorelIdempotent K := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem dimBorelSingle_add (K : DimSubgroup r d) (a b : RationalBorelRing K.1) :
    dimBorelSingle K (a + b) = dimBorelSingle K a + dimBorelSingle K b := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem dimBorelSingle_mul (K : DimSubgroup r d) (a b : RationalBorelRing K.1) :
    dimBorelSingle K (a * b) = dimBorelSingle K a * dimBorelSingle K b := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem dimBorelSingle_mul_eq_idempotent_mul (K : DimSubgroup r d) (f : DimBorelProduct r d) :
    dimBorelSingle K (f.val K) = dimBorelIdempotent K * f := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

/-- Connected-component central idempotent `e_H ∈ 𝒪_d` supported on `{K | K⁰ = H}`. -/
noncomputable def dimBorelConnectedIdempotent (H : DimConnectedSubgroup r d) :
    DimBorelProduct r d :=
  dimBorelSetIdempotent { K : DimSubgroup r d | K.1.identityComponent = H.1.1 }

theorem dimBorelConnectedIdempotent_def (H : DimConnectedSubgroup r d) :
    dimBorelConnectedIdempotent H =
      dimBorelSetIdempotent { K : DimSubgroup r d | K.1.identityComponent = H.1.1 } := by rfl

theorem dimBorelConnectedIdempotent_of_eq (H : DimConnectedSubgroup r d) {K : DimSubgroup r d}
    (hK : K.1.identityComponent = H.1.1) : (dimBorelConnectedIdempotent H).val K = 1 := by
  classical simp [dimBorelConnectedIdempotent, dimBorelSetIdempotent, hK]

theorem dimBorelConnectedIdempotent_of_ne (H : DimConnectedSubgroup r d) {K : DimSubgroup r d}
    (hK : K.1.identityComponent ≠ H.1.1) : (dimBorelConnectedIdempotent H).val K = 0 := by
  classical simp [dimBorelConnectedIdempotent, dimBorelSetIdempotent, hK]

@[simp] theorem dimBorelConnectedIdempotent_mul_self (H : DimConnectedSubgroup r d) :
    dimBorelConnectedIdempotent H * dimBorelConnectedIdempotent H =
      dimBorelConnectedIdempotent H := by
  ext K; by_cases hK : K.1.identityComponent = H.1.1
  · change (dimBorelConnectedIdempotent H).val K * _ = _
    rw [dimBorelConnectedIdempotent_of_eq H hK, mul_one]
  · change (dimBorelConnectedIdempotent H).val K * _ = _
    rw [dimBorelConnectedIdempotent_of_ne H hK, mul_zero]

theorem dimBorelConnectedIdempotent_mul_of_ne {H₁ H₂ : DimConnectedSubgroup r d} (hne : H₁ ≠ H₂) :
    dimBorelConnectedIdempotent H₁ * dimBorelConnectedIdempotent H₂ = 0 := by
  ext K; change (dimBorelConnectedIdempotent H₁).val K * (dimBorelConnectedIdempotent H₂).val K = 0
  by_cases h1 : K.1.identityComponent = H₁.1.1
  · rw [dimBorelConnectedIdempotent_of_ne H₂ (fun h2 ↦
      hne (Subtype.ext (Subtype.ext (h1.symm.trans h2)))), mul_zero]
  · rw [dimBorelConnectedIdempotent_of_ne H₁ h1, zero_mul]

/-- Surjective projection `𝒪_d →ₐ[ℚ] 𝒪^{gr}_{ℱ/H}` onto the `H`-connected component factor. -/
noncomputable def dimBorelConnectedProj (H : DimConnectedSubgroup r d) :
    DimBorelProduct r d →ₐ[ℚ] GradedBorelProduct H.1 where
  toFun f := ⟨fun K ↦ f.val ⟨K.1, by rw [← K.1.dim_identityComponent, K.2, H.2]⟩,
    mem_gradedBorelSubalgebra_iff.mpr <| let ⟨D, hD⟩ := mem_dimBorelSubalgebra_iff.mp f.mem
      ⟨D, fun K ↦ hD ⟨K.1, by rw [← K.1.dim_identityComponent, K.2, H.2]⟩⟩⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem dimBorelConnectedProj_apply (H : DimConnectedSubgroup r d)
    (f : DimBorelProduct r d) (K : ComponentTorusSubgroup H.1) :
    (dimBorelConnectedProj H f).1 K =
      f.val ⟨K.1, by rw [← K.1.dim_identityComponent, K.2, H.2]⟩ := by rfl

/-- Non-unital section `𝒪^{gr}_{ℱ/H} → 𝒪_d` splitting off the `H`-connected factor. -/
noncomputable def dimBorelConnectedIncl (H : DimConnectedSubgroup r d)
    (g : GradedBorelProduct H.1) : DimBorelProduct r d :=
  ⟨fun K ↦ by classical exact if hK : K.1.identityComponent = H.1.1 then g.1 ⟨K.1, hK⟩ else 0, by
    obtain ⟨D, hD⟩ := mem_gradedBorelSubalgebra_iff.mp g.2; refine ⟨D, fun K ↦ ?_⟩
    classical by_cases hK : K.1.identityComponent = H.1.1
    · simp only [hK, ↓reduceDIte]; exact hD ⟨K.1, hK⟩
    · simp only [hK, ↓reduceDIte]; exact zero_mem _⟩

theorem dimBorelConnectedIncl_apply (H : DimConnectedSubgroup r d) (g : GradedBorelProduct H.1)
    (K : DimSubgroup r d) :
    (dimBorelConnectedIncl H g).val K = by
      classical exact if hK : K.1.identityComponent = H.1.1 then g.1 ⟨K.1, hK⟩ else 0 := by
  rfl

theorem dimBorelConnectedProj_incl (H : DimConnectedSubgroup r d) (g : GradedBorelProduct H.1) :
    dimBorelConnectedProj H (dimBorelConnectedIncl H g) = g := by
  ext K; classical simp [dimBorelConnectedProj_apply, dimBorelConnectedIncl, K.2]

theorem dimBorelConnectedProj_surjective (H : DimConnectedSubgroup r d) :
    Function.Surjective (dimBorelConnectedProj H) :=
  fun g ↦ ⟨dimBorelConnectedIncl H g, dimBorelConnectedProj_incl H g⟩

theorem dimBorelConnectedIncl_proj (H : DimConnectedSubgroup r d) (f : DimBorelProduct r d) :
    dimBorelConnectedIncl H (dimBorelConnectedProj H f) =
      dimBorelConnectedIdempotent H * f := by
  ext K; classical by_cases hK : K.1.identityComponent = H.1.1
  · simp [dimBorelConnectedIncl, dimBorelConnectedProj_apply,
      dimBorelConnectedIdempotent_of_eq H hK, hK]
  · simp [dimBorelConnectedIncl, dimBorelConnectedIdempotent_of_ne H hK, hK]

/-- Canonical identification `𝒪_r ≃ₐ[ℚ] ℚ` at top dimension `d = r`. -/
noncomputable def dimBorelTopEquivRat (r : ℕ) : DimBorelProduct r (Fin.last r) ≃ₐ[ℚ] ℚ := by
  let K₀ : DimSubgroup r (Fin.last r) := ⟨⊤, ClosedTorusSubgroup.dim_top r⟩
  let eTop := rationalBorelRingTopEquivRat r
  refine AlgEquiv.ofAlgHom (eTop.toAlgHom.comp (dimBorelEval K₀))
    (Algebra.ofId ℚ (DimBorelProduct r (Fin.last r))) (by ext) ?_
  ext f K
  have hKeq : K = K₀ := Subtype.ext (ClosedTorusSubgroup.eq_of_le_of_dim_eq
    (ClosedTorusSubgroup.isConnected_top r) le_top (by rw [K.2, K₀.2]))
  subst hKeq; apply eTop.injective
  change eTop (algebraMap ℚ (RationalBorelRing (⊤ : ClosedTorusSubgroup r))
    (eTop (f.val K₀))) = _
  rw [AlgEquiv.commutes]; rfl

@[simp] theorem dimBorelTopEquivRat_apply (r : ℕ) (f : DimBorelProduct r (Fin.last r)) :
    dimBorelTopEquivRat r f =
      rationalBorelRingTopEquivRat r (f.val ⟨⊤, ClosedTorusSubgroup.dim_top r⟩) := by
  rfl

/-- Canonical identification `𝒪_0 ≃ₐ[ℚ] 𝒪^{gr}_{ℱ/⊥}` at dimension `0`. -/
noncomputable def dimBorelBotEquivGraded (r : ℕ) :
    DimBorelProduct r 0 ≃ₐ[ℚ]
      GradedBorelProduct (⟨⊥, ClosedTorusSubgroup.isConnected_bot r⟩ : ConnectedTorusSubgroup r) :=
  let H₀ : DimConnectedSubgroup r 0 :=
    ⟨⟨⊥, ClosedTorusSubgroup.isConnected_bot r⟩, ClosedTorusSubgroup.dim_bot r⟩
  AlgEquiv.ofAlgHom (dimBorelConnectedProj H₀)
    { toFun := fun g ↦ ⟨fun K ↦ g.1 ⟨K.1,
          (ClosedTorusSubgroup.dim_eq_zero_iff_identityComponent_eq_bot K.1).mp K.2⟩,
        let ⟨D, hD⟩ := mem_gradedBorelSubalgebra_iff.mp g.2
        ⟨D, fun K ↦ hD ⟨K.1,
          (ClosedTorusSubgroup.dim_eq_zero_iff_identityComponent_eq_bot K.1).mp K.2⟩⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    (by ext g K; rfl) (by ext f K; rfl)

@[simp] theorem dimBorelBotEquivGraded_apply (r : ℕ)
    (f : DimBorelProduct r 0)
    (K : ComponentTorusSubgroup
      (⟨⊥, ClosedTorusSubgroup.isConnected_bot r⟩ : ConnectedTorusSubgroup r)) :
    (dimBorelBotEquivGraded r f).1 K =
      f.val ⟨K.1, (ClosedTorusSubgroup.dim_eq_zero_iff_identityComponent_eq_bot K.1).mpr K.2⟩ := by
  rfl

end DimBorel

/-! ### 2. Flag Chains, `FlagBorelRing`, Inflation, and Flatness -/

/-- Nonempty dimension flags `S ⊆ {0, …, r}`. -/
abbrev NonemptyDimFlag (r : ℕ) : Type := { S : Finset (Fin (r + 1)) // S.Nonempty }

/-- Singleton dimension flag `{d}`. -/
def dimFlagSingle {r : ℕ} (d : Fin (r + 1)) : NonemptyDimFlag r :=
  ⟨{d}, Finset.singleton_nonempty d⟩

/-- Pair dimension flag `{d₁, d₂}` for `d₁ ≤ d₂`. -/
def dimFlagPair {r : ℕ} {d₁ d₂ : Fin (r + 1)} (_ : d₁ ≤ d₂) : NonemptyDimFlag r :=
  ⟨{d₁, d₂}, Finset.insert_nonempty d₁ {d₂}⟩

/-- Triple dimension flag `{d₁, d₂, d₃}` for `d₁ ≤ d₂ ≤ d₃`. -/
def dimFlagTriple {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (_ : d₁ ≤ d₂) (_ : d₂ ≤ d₃) :
    NonemptyDimFlag r := ⟨{d₁, d₂, d₃}, Finset.insert_nonempty d₁ {d₂, d₃}⟩

@[simp] theorem dimFlagSingle_val {r : ℕ} (d : Fin (r + 1)) : (dimFlagSingle d).1 = {d} := by rfl

@[simp] theorem dimFlagPair_val {r : ℕ} {d₁ d₂ : Fin (r + 1)} (h : d₁ ≤ d₂) :
    (dimFlagPair h).1 = {d₁, d₂} := by rfl

@[simp] theorem dimFlagTriple_val {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂)
    (h₂₃ : d₂ ≤ d₃) : (dimFlagTriple h₁₂ h₂₃).1 = {d₁, d₂, d₃} := by rfl

theorem dimFlagSingle_subset {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    (dimFlagSingle d).1 ⊆ S.1 := Finset.singleton_subset_iff.mpr hd

theorem pairLeft_subset_triple {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    (dimFlagPair h₁₂).1 ⊆ (dimFlagTriple h₁₂ h₂₃).1 := fun x hx ↦ by
  simp only [dimFlagPair_val, dimFlagTriple_val, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem pairRight_subset_triple {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    (dimFlagPair h₂₃).1 ⊆ (dimFlagTriple h₁₂ h₂₃).1 := fun x hx ↦ by
  simp only [dimFlagPair_val, dimFlagTriple_val, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem dimFlagSingle_min {r : ℕ} (d : Fin (r + 1)) :
    (dimFlagSingle d).1.min' (dimFlagSingle d).2 = d := Finset.min'_singleton d

theorem dimFlagPair_min {r : ℕ} {d₁ d₂ : Fin (r + 1)} (h : d₁ ≤ d₂) :
    (dimFlagPair h).1.min' (dimFlagPair h).2 = d₁ := by
  refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl; · exact le_rfl
  exact h

theorem dimFlagPair_max {r : ℕ} {d₁ d₂ : Fin (r + 1)} (h : d₁ ≤ d₂) :
    (dimFlagPair h).1.max' (dimFlagPair h).2 = d₂ := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ (by simp))
  simp only [dimFlagPair_val, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl; · exact h
  exact le_rfl

theorem dimFlagTriple_min {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂)
    (h₂₃ : d₂ ≤ d₃) : (dimFlagTriple h₁₂ h₂₃).1.min' (dimFlagTriple h₁₂ h₂₃).2 = d₁ := by
  refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  simp only [dimFlagTriple_val, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact le_rfl
  · exact h₁₂
  · exact le_trans h₁₂ h₂₃

theorem dimFlagTriple_max {r : ℕ} {d₁ d₂ d₃ : Fin (r + 1)} (h₁₂ : d₁ ≤ d₂)
    (h₂₃ : d₂ ≤ d₃) : (dimFlagTriple h₁₂ h₂₃).1.max' (dimFlagTriple h₁₂ h₂₃).2 = d₃ := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ (by simp))
  simp only [dimFlagTriple_val, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact le_trans h₁₂ h₂₃
  · exact h₂₃
  · exact le_rfl

/-- A flag chain of closed subgroups indexed by a nonempty dimension set `S ⊆ {0, …, r}`. -/
structure DimFlagChain (r : ℕ) (S : NonemptyDimFlag r) where
  /-- The base closed subgroup of dimension `min S`. -/
  base : DimSubgroup r (S.1.min' S.2)
  /-- The connected subgroup of dimension `d` for each `d ∈ S`. -/
  chain : ∀ d ∈ S.1, DimConnectedSubgroup r d
  /-- The minimal connected subgroup in the chain is the identity component of `base`. -/
  chain_min : (chain (S.1.min' S.2) (S.1.min'_mem S.2)).1.1 = base.1.identityComponent
  /-- Monotonicity of the connected chain along `S`. -/
  chain_mono : ∀ {d₁ d₂} (h₁ : d₁ ∈ S.1) (h₂ : d₂ ∈ S.1),
    d₁ ≤ d₂ → (chain d₁ h₁).1.1 ≤ (chain d₂ h₂).1.1

@[ext] theorem dimFlagChain_ext {r : ℕ} {S : NonemptyDimFlag r} {f₁ f₂ : DimFlagChain r S}
    (hbase : f₁.base = f₂.base) (hchain : ∀ d (hd : d ∈ S.1), f₁.chain d hd = f₂.chain d hd) :
    f₁ = f₂ := by
  cases f₁; cases f₂; simp only at hbase hchain; subst hbase; congr; funext d hd; exact hchain d hd

/-- Projection `DimFlagChain r S₂ → DimFlagChain r S₁` along `S₁ ⊆ S₂`. -/
def projFlag {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (f : DimFlagChain r S₂) : DimFlagChain r S₁ :=
  let m₁ := S₁.1.min' S₁.2; let hm₁₂ : m₁ ∈ S₂.1 := hsub (S₁.1.min'_mem S₁.2)
  let H₁ := f.chain m₁ hm₁₂
  have hle : f.base.1.identityComponent ≤ H₁.1.1 := by
    rw [← f.chain_min]; exact f.chain_mono (S₂.1.min'_mem S₂.2) hm₁₂ (S₂.1.min'_le m₁ hm₁₂)
  have hid : (f.base.1 ⊔ H₁.1.1).identityComponent = H₁.1.1 := by
    rw [ClosedTorusSubgroup.identityComponent_sup,
      (ClosedTorusSubgroup.isConnected_def H₁.1.1).mp H₁.1.2, sup_eq_right.mpr hle]
  { base := ⟨f.base.1 ⊔ H₁.1.1, by rw [← (f.base.1 ⊔ H₁.1.1).dim_identityComponent, hid, H₁.2]⟩
    chain := fun d hd ↦ f.chain d (hsub hd), chain_min := hid.symm
    chain_mono := fun h₁ h₂ hle ↦ f.chain_mono (hsub h₁) (hsub h₂) hle }

theorem projFlag_base_val {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (f : DimFlagChain r S₂) : (projFlag hsub f).base.1 =
      f.base.1 ⊔ (f.chain (S₁.1.min' S₁.2) (hsub (S₁.1.min'_mem S₁.2))).1.1 := by rfl

theorem projFlag_base_le {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (f : DimFlagChain r S₂) : f.base.1 ≤ (projFlag hsub f).base.1 := le_sup_left

@[simp] theorem projFlag_chain {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (f : DimFlagChain r S₂) (d : Fin (r + 1)) (hd : d ∈ S₁.1) :
    (projFlag hsub f).chain d hd = f.chain d (hsub hd) := by rfl

@[simp] theorem projFlag_refl {r : ℕ} (S : NonemptyDimFlag r) (f : DimFlagChain r S) :
    projFlag (Finset.Subset.refl S.1) f = f := by
  refine dimFlagChain_ext (Subtype.ext ?_) fun _ _ ↦ rfl
  rw [projFlag_base_val, f.chain_min, sup_eq_left.mpr f.base.1.identityComponent_le]

theorem projFlag_comp {r : ℕ} {S₁ S₂ S₃ : NonemptyDimFlag r}
    (h₁₂ : S₁.1 ⊆ S₂.1) (h₂₃ : S₂.1 ⊆ S₃.1) (f : DimFlagChain r S₃) :
    projFlag h₁₂ (projFlag h₂₃ f) = projFlag (h₁₂.trans h₂₃) f := by
  refine dimFlagChain_ext (Subtype.ext ?_) fun _ _ ↦ rfl
  rw [projFlag_base_val, projFlag_base_val, projFlag_base_val]
  have hle : (f.chain (S₂.1.min' S₂.2) (h₂₃ (S₂.1.min'_mem S₂.2))).1.1 ≤
      (f.chain (S₁.1.min' S₁.2) (h₂₃ (h₁₂ (S₁.1.min'_mem S₁.2)))).1.1 :=
    f.chain_mono _ _ (S₂.1.min'_le _ (h₁₂ (S₁.1.min'_mem S₁.2)))
  change (f.base.1 ⊔ (f.chain (S₂.1.min' S₂.2) (h₂₃ (S₂.1.min'_mem S₂.2))).1.1) ⊔
      (f.chain (S₁.1.min' S₁.2) (h₂₃ (h₁₂ (S₁.1.min'_mem S₁.2)))).1.1 = _
  rw [sup_assoc, sup_eq_right.mpr hle]

/-- Bounded-degree subalgebra `𝒪_S ⊆ ∏_{f : DimFlagChain r S} R_{f.base}`. -/
def flagBorelSubalgebra (r : ℕ) (S : NonemptyDimFlag r) :
    Subalgebra ℚ (∀ f : DimFlagChain r S, RationalBorelRing f.base.1) where
  carrier := { g | ∃ D : ℕ, ∀ f, g f ∈ borelDegreeLe f.base.1 D }
  mul_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦
    ⟨df + dg, fun f ↦ mul_mem_borelDegreeLe f.base.1 (hf f) (hg f)⟩
  add_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦
    ⟨max df dg, fun f ↦ add_mem (borelDegreeLe_mono f.base.1 (le_max_left _ _) (hf f))
      (borelDegreeLe_mono f.base.1 (le_max_right _ _) (hg f))⟩
  one_mem' := ⟨0, fun f ↦ one_mem_borelDegreeLe f.base.1 0⟩
  zero_mem' := ⟨0, fun _ ↦ zero_mem _⟩
  algebraMap_mem' q := ⟨0, fun f ↦ algebraMap_mem_borelDegreeLe f.base.1 q 0⟩

/-- The flag-stratified bounded-degree rational Borel ring `FlagBorelRing r S`. -/
structure FlagBorelRing (r : ℕ) (S : NonemptyDimFlag r) : Type where
  /-- Underlying uniformly degree-bounded family of rational Borel classes along flag chains. -/
  val : ∀ f : DimFlagChain r S, RationalBorelRing f.base.1
  /-- Uniform polynomial degree bound membership in `flagBorelSubalgebra r S`. -/
  mem : val ∈ flagBorelSubalgebra r S

namespace FlagBorelRing

theorem val_injective {r : ℕ} {S : NonemptyDimFlag r} :
    Function.Injective (FlagBorelRing.val (r := r) (S := S)) := by
  intro x y h; cases x; cases y; simp only at h; subst h; rfl

@[ext] theorem ext {r : ℕ} {S : NonemptyDimFlag r} {x y : FlagBorelRing r S}
    (h : ∀ f, x.val f = y.val f) : x = y :=
  val_injective (funext h)

noncomputable instance instCommRing (r : ℕ) (S : NonemptyDimFlag r) :
    CommRing (FlagBorelRing r S) :=
  let _ : Zero (FlagBorelRing r S) := ⟨⟨0, zero_mem _⟩⟩
  let _ : One (FlagBorelRing r S) := ⟨⟨1, one_mem _⟩⟩
  let _ : Add (FlagBorelRing r S) := ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.mem y.mem⟩⟩
  let _ : Mul (FlagBorelRing r S) := ⟨fun x y ↦ ⟨x.val * y.val, mul_mem x.mem y.mem⟩⟩
  let _ : Neg (FlagBorelRing r S) := ⟨fun x ↦ ⟨-x.val, neg_mem x.mem⟩⟩
  let _ : Sub (FlagBorelRing r S) := ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.mem y.mem⟩⟩
  let _ : Pow (FlagBorelRing r S) ℕ := ⟨fun x n ↦ ⟨x.val ^ n, pow_mem x.mem n⟩⟩
  let _ : SMul ℕ (FlagBorelRing r S) := ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.mem n⟩⟩
  let _ : SMul ℤ (FlagBorelRing r S) := ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.mem n⟩⟩
  let _ : NatCast (FlagBorelRing r S) := ⟨fun n ↦ ⟨n, natCast_mem _ n⟩⟩
  let _ : IntCast (FlagBorelRing r S) := ⟨fun n ↦ ⟨n, intCast_mem _ n⟩⟩
  val_injective.commRing val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

noncomputable instance instAlgebraRat (r : ℕ) (S : NonemptyDimFlag r) :
    Algebra ℚ (FlagBorelRing r S) :=
  let _ : SMul ℚ (FlagBorelRing r S) := ⟨fun q x ↦ ⟨q • x.val, Subalgebra.smul_mem _ x.mem q⟩⟩
  { algebraMap :=
      { toFun := fun q ↦ ⟨algebraMap ℚ _ q, algebraMap_mem _ q⟩
        map_one' := val_injective (map_one (algebraMap ℚ _))
        map_mul' := fun a b ↦ val_injective (map_mul (algebraMap ℚ _) a b)
        map_zero' := val_injective (map_zero (algebraMap ℚ _))
        map_add' := fun a b ↦ val_injective (map_add (algebraMap ℚ _) a b) }
    commutes' := fun q x ↦ val_injective (Algebra.commutes q x.val)
    smul_def' := fun q x ↦ val_injective (Algebra.smul_def q x.val) }

@[simp] theorem val_zero {r : ℕ} {S : NonemptyDimFlag r} :
    (0 : FlagBorelRing r S).val = 0 := by rfl

@[simp] theorem val_one {r : ℕ} {S : NonemptyDimFlag r} :
    (1 : FlagBorelRing r S).val = 1 := by rfl

@[simp] theorem val_add {r : ℕ} {S : NonemptyDimFlag r} (x y : FlagBorelRing r S) :
    (x + y).val = x.val + y.val := by rfl

@[simp] theorem val_mul {r : ℕ} {S : NonemptyDimFlag r} (x y : FlagBorelRing r S) :
    (x * y).val = x.val * y.val := by rfl

@[simp] theorem val_neg {r : ℕ} {S : NonemptyDimFlag r} (x : FlagBorelRing r S) :
    (-x).val = -x.val := by rfl

@[simp] theorem val_sub {r : ℕ} {S : NonemptyDimFlag r} (x y : FlagBorelRing r S) :
    (x - y).val = x.val - y.val := by rfl

@[simp] theorem val_smul {r : ℕ} {S : NonemptyDimFlag r} (q : ℚ) (x : FlagBorelRing r S) :
    (q • x).val = q • x.val := by rfl

@[simp] theorem val_algebraMap {r : ℕ} {S : NonemptyDimFlag r} (q : ℚ) :
    (algebraMap ℚ (FlagBorelRing r S) q).val = algebraMap ℚ _ q := by rfl

end FlagBorelRing

theorem mem_flagBorelSubalgebra_iff {r : ℕ} {S : NonemptyDimFlag r}
    {g : ∀ f : DimFlagChain r S, RationalBorelRing f.base.1} :
    g ∈ flagBorelSubalgebra r S ↔ ∃ D : ℕ, ∀ f, g f ∈ borelDegreeLe f.base.1 D := by rfl

/-- Evaluation homomorphism `FlagBorelRing r S →ₐ[ℚ] R_{f.base}` at a flag chain `f`. -/
noncomputable def flagBorelEval {r : ℕ} {S : NonemptyDimFlag r} (f : DimFlagChain r S) :
    FlagBorelRing r S →ₐ[ℚ] RationalBorelRing f.base.1 where
  toFun g := g.val f
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem flagBorelEval_apply {r : ℕ} {S : NonemptyDimFlag r} (f : DimFlagChain r S)
    (g : FlagBorelRing r S) : flagBorelEval f g = g.val f := by rfl

/-- Canonical bijection between `DimFlagChain r {d}` and `DimSubgroup r d`. -/
@[expose] def dimFlagSingleChainEquiv (r : ℕ) (d : Fin (r + 1)) :
    DimFlagChain r (dimFlagSingle d) ≃ DimSubgroup r d where
  toFun f := ⟨f.base.1, by simpa [dimFlagSingle_min] using f.base.2⟩
  invFun K :=
    { base := ⟨K.1, by simp [K.2]⟩
      chain := fun d' hd' ↦ ⟨⟨K.1.identityComponent, K.1.isConnected_identityComponent⟩, by
        have hEq : d' = d := Finset.mem_singleton.mp hd'; subst hEq; simp [K.2]⟩
      chain_min := rfl, chain_mono := fun _ _ _ ↦ le_rfl }
  left_inv f := by
    refine dimFlagChain_ext rfl fun d' hd' ↦ ?_
    have hEq : d' = d := Finset.mem_singleton.mp hd'; subst hEq
    refine Subtype.ext (Subtype.ext ?_)
    have hc := f.chain_min; change f.base.1.identityComponent = (f.chain d' hd').1.1
    rw [← hc]; congr 1
  right_inv _ := rfl

@[simp] theorem dimFlagSingleChainEquiv_apply (r : ℕ) (d : Fin (r + 1))
    (f : DimFlagChain r (dimFlagSingle d)) :
    (dimFlagSingleChainEquiv r d f).1 = f.base.1 := by rfl

/-- Canonical isomorphism `FlagBorelRing r {d} ≃ₐ[ℚ] DimBorelProduct r d`. -/
noncomputable def flagBorelSingleEquiv (r : ℕ) (d : Fin (r + 1)) :
    FlagBorelRing r (dimFlagSingle d) ≃ₐ[ℚ] DimBorelProduct r d :=
  let e := dimFlagSingleChainEquiv r d
  AlgEquiv.ofAlgHom
    { toFun := fun g ↦ ⟨fun K ↦ g.val (e.symm K),
        let ⟨D, hD⟩ := mem_flagBorelSubalgebra_iff.mp g.mem; ⟨D, fun K ↦ hD (e.symm K)⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    { toFun := fun h ↦ ⟨fun f ↦ h.val (e f),
        let ⟨D, hD⟩ := mem_dimBorelSubalgebra_iff.mp h.mem; ⟨D, fun f ↦ hD (e f)⟩⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    (by ext h K; rfl)
    (by ext g f; exact eq_of_heq (congr_arg_heq
      (fun x : DimFlagChain r (dimFlagSingle d) ↦ g.val x) (e.symm_apply_apply f)))

@[simp] theorem flagBorelSingleEquiv_apply (r : ℕ) (d : Fin (r + 1))
    (g : FlagBorelRing r (dimFlagSingle d)) (K : DimSubgroup r d) :
    (flagBorelSingleEquiv r d g).val K = g.val ((dimFlagSingleChainEquiv r d).symm K) := by rfl

private theorem borelInflation_congr_flag {r : ℕ} {S : NonemptyDimFlag r}
    {K : ClosedTorusSubgroup r} {f₁ f₂ : DimFlagChain r S} (hEq : f₁ = f₂)
    (h₁ : K ≤ f₁.base.1) (h₂ : K ≤ f₂.base.1) (g : FlagBorelRing r S) :
    borelInflation h₁ (g.val f₁) = borelInflation h₂ (g.val f₂) := by subst hEq; rfl

/-- Functorial inflation homomorphism `FlagBorelRing r S₁ →ₐ[ℚ] FlagBorelRing r S₂`. -/
noncomputable def flagBorelInflation {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1) :
    FlagBorelRing r S₁ →ₐ[ℚ] FlagBorelRing r S₂ where
  toFun g := ⟨fun f ↦ borelInflation (projFlag_base_le hsub f) (g.val (projFlag hsub f)),
    let ⟨D, hD⟩ := mem_flagBorelSubalgebra_iff.mp g.mem
    ⟨D, fun f ↦ borelInflation_mem_borelDegreeLe (projFlag_base_le hsub f) (hD (projFlag hsub f))⟩⟩
  map_one' := FlagBorelRing.val_injective (funext fun _ ↦ map_one _)
  map_mul' _ _ := FlagBorelRing.val_injective (funext fun _ ↦ map_mul _ _ _)
  map_zero' := FlagBorelRing.val_injective (funext fun _ ↦ map_zero _)
  map_add' _ _ := FlagBorelRing.val_injective (funext fun _ ↦ map_add _ _ _)
  commutes' q := FlagBorelRing.val_injective (funext fun _ ↦ AlgHom.commutes _ q)

theorem flagBorelInflation_eval {r : ℕ} {S₁ S₂ : NonemptyDimFlag r} (hsub : S₁.1 ⊆ S₂.1)
    (g : FlagBorelRing r S₁) (f : DimFlagChain r S₂) :
    flagBorelEval f (flagBorelInflation hsub g) =
      borelInflation (projFlag_base_le hsub f) (flagBorelEval (projFlag hsub f) g) := by rfl

@[simp] theorem flagBorelInflation_refl {r : ℕ} (S : NonemptyDimFlag r) :
    flagBorelInflation (Finset.Subset.refl S.1) = AlgHom.id ℚ (FlagBorelRing r S) := by
  ext g f; change borelInflation (projFlag_base_le (Finset.Subset.refl S.1) f)
      (g.val (projFlag (Finset.Subset.refl S.1) f)) = g.val f
  rw [borelInflation_congr_flag (projFlag_refl S f) (projFlag_base_le _ f) (le_refl f.base.1) g,
    borelInflation_refl, AlgHom.id_apply]

theorem flagBorelInflation_comp {r : ℕ} {S₁ S₂ S₃ : NonemptyDimFlag r}
    (h₁₂ : S₁.1 ⊆ S₂.1) (h₂₃ : S₂.1 ⊆ S₃.1) :
    (flagBorelInflation h₂₃).comp (flagBorelInflation h₁₂) =
      flagBorelInflation (h₁₂.trans h₂₃) := by
  ext g f
  change borelInflation (projFlag_base_le h₂₃ f)
      (borelInflation (projFlag_base_le h₁₂ (projFlag h₂₃ f))
        (g.val (projFlag h₁₂ (projFlag h₂₃ f)))) =
    borelInflation (projFlag_base_le (h₁₂.trans h₂₃) f) (g.val (projFlag (h₁₂.trans h₂₃) f))
  exact (AlgHom.congr_fun (borelInflation_comp (projFlag_base_le h₂₃ f)
      (projFlag_base_le h₁₂ (projFlag h₂₃ f))) _).trans
    (borelInflation_congr_flag (projFlag_comp h₁₂ h₂₃ f) _ _ g)

/-- The `d`-dimensional subgroup `f.base ⊔ f.chain d` attached to `f : DimFlagChain r S`. -/
def flagProjDimSubgroup {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1)
    (f : DimFlagChain r S) : DimSubgroup r d :=
  ⟨f.base.1 ⊔ (f.chain d hd).1.1, by
    have hle : f.base.1.identityComponent ≤ (f.chain d hd).1.1 := by
      rw [← f.chain_min]; exact f.chain_mono (S.1.min'_mem S.2) hd (S.1.min'_le d hd)
    have hid : (f.base.1 ⊔ (f.chain d hd).1.1).identityComponent = (f.chain d hd).1.1 := by
      rw [ClosedTorusSubgroup.identityComponent_sup,
        (ClosedTorusSubgroup.isConnected_def (f.chain d hd).1.1).mp (f.chain d hd).1.2,
        sup_eq_right.mpr hle]
    rw [← (f.base.1 ⊔ (f.chain d hd).1.1).dim_identityComponent, hid, (f.chain d hd).2]⟩

theorem flagProjDimSubgroup_val {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1)
    (f : DimFlagChain r S) : (flagProjDimSubgroup hd f).1 = f.base.1 ⊔ (f.chain d hd).1.1 := by rfl

theorem flagProjDimSubgroup_le {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1)
    (f : DimFlagChain r S) : f.base.1 ≤ (flagProjDimSubgroup hd f).1 := le_sup_left

private theorem dimFlagSingleChainEquiv_projFlag {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r}
    (hd : d ∈ S.1) (f : DimFlagChain r S) :
    dimFlagSingleChainEquiv r d (projFlag (dimFlagSingle_subset hd) f) =
      flagProjDimSubgroup hd f := by
  refine Subtype.ext ?_
  change f.base.1 ⊔ (f.chain ((dimFlagSingle d).1.min' (dimFlagSingle d).2) _).1.1 =
    f.base.1 ⊔ (f.chain d hd).1.1
  congr 1

/-- Canonical `ℚ`-algebra map `DimBorelProduct r d →ₐ[ℚ] FlagBorelRing r S` for `d ∈ S`. -/
noncomputable def dimToFlagBorel {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    DimBorelProduct r d →ₐ[ℚ] FlagBorelRing r S :=
  (flagBorelInflation (dimFlagSingle_subset hd)).comp (flagBorelSingleEquiv r d).symm.toAlgHom

theorem dimToFlagBorel_def {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    dimToFlagBorel hd =
      (flagBorelInflation (dimFlagSingle_subset hd)).comp (flagBorelSingleEquiv r d).symm.toAlgHom
    := by rfl

@[simp] theorem dimToFlagBorel_single {r : ℕ} {d : Fin (r + 1)} (hd : d ∈ (dimFlagSingle d).1) :
    dimToFlagBorel hd = (flagBorelSingleEquiv r d).symm.toAlgHom := by
  rw [dimToFlagBorel_def]
  have heq : dimFlagSingle_subset hd = Finset.Subset.refl (dimFlagSingle d).1 := rfl
  rw [heq, flagBorelInflation_refl, AlgHom.id_comp]

private theorem borelInflation_congr_dim {r : ℕ} {d : Fin (r + 1)} {K : ClosedTorusSubgroup r}
    {L₁ L₂ : DimSubgroup r d} (hEq : L₁ = L₂) (h₁ : K ≤ L₁.1) (h₂ : K ≤ L₂.1)
    (a : DimBorelProduct r d) :
    borelInflation h₁ (a.val L₁) = borelInflation h₂ (a.val L₂) := by subst hEq; rfl

theorem dimToFlagBorel_eval {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1)
    (a : DimBorelProduct r d) (f : DimFlagChain r S) :
    (dimToFlagBorel hd a).val f =
      borelInflation (flagProjDimSubgroup_le hd f) (a.val (flagProjDimSubgroup hd f)) := by
  have hEq := dimFlagSingleChainEquiv_projFlag hd f
  change borelInflation (projFlag_base_le (dimFlagSingle_subset hd) f)
      (a.val (dimFlagSingleChainEquiv r d (projFlag (dimFlagSingle_subset hd) f))) = _
  exact borelInflation_congr_dim hEq _ (flagProjDimSubgroup_le hd f) a

theorem dimToFlagBorel_comp {r : ℕ} {d : Fin (r + 1)} {S₁ S₂ : NonemptyDimFlag r}
    (hd : d ∈ S₁.1) (hsub : S₁.1 ⊆ S₂.1) :
    (flagBorelInflation hsub).comp (dimToFlagBorel hd) = dimToFlagBorel (hsub hd) := by
  simp only [dimToFlagBorel, ← AlgHom.comp_assoc]; rw [flagBorelInflation_comp]

/-- **Flatness of dimension-to-flag Borel inflation**: `FlagBorelRing r S` is flat over
`DimBorelProduct r d` via `dimToFlagBorel hd` for every `d ∈ S`. -/
theorem dimToFlagBorel_flat {r : ℕ} {d : Fin (r + 1)} {S : NonemptyDimFlag r} (hd : d ∈ S.1) :
    let _ : Algebra (DimBorelProduct r d) (FlagBorelRing r S) := (dimToFlagBorel hd).toAlgebra
    Module.Flat (DimBorelProduct r d) (FlagBorelRing r S) := by
  let _ : Algebra (DimBorelProduct r d) (FlagBorelRing r S) := (dimToFlagBorel hd).toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hrel ↦ ?_
  choose dVec hdVec using fun i : Fin l ↦ mem_flagBorelSubalgebra_iff.mp (x i).mem
  let D := Finset.univ.sup dVec
  have hxD : ∀ (i : Fin l) (c : DimFlagChain r S), (x i).val c ∈ borelDegreeLe c.base.1 D :=
    fun i c ↦ borelDegreeLe_mono c.base.1 (Finset.le_sup (Finset.mem_univ i)) (hdVec i c)
  let m := l * (D + (r - d.1)).choose (r - d.1)
  let syzMap (L : DimSubgroup r d) : (Fin l → borelDegreeLe L.1 D) →ₗ[ℚ] RationalBorelRing L.1 :=
    { toFun := fun g ↦ ∑ i : Fin l, (f i).val L * (g i).1
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, SetLike.val_smul, mul_smul_comm, Finset.smul_sum,
          RingHom.id_apply] }
  let syz L := LinearMap.ker (syzMap L)
  have hspan_ex : ∀ L : DimSubgroup r d,
      ∃ v : Fin m → syz L, ∀ u : syz L, ∃ q : Fin m → ℚ, u = ∑ j : Fin m, q j • v j := fun L ↦ by
    have : Module.Free ℚ (syz L) := Module.Free.of_divisionRing ℚ (syz L)
    have : Module.Free ℚ (borelDegreeLe L.1 D) :=
      Module.Free.of_divisionRing ℚ (borelDegreeLe L.1 D)
    have hcodim : L.1.codim = r - d.1 := by have h := L.1.dim_add_codim; have := L.2; omega
    have hle : Module.finrank ℚ (syz L) ≤ m := by
      have hfin : Module.finrank ℚ (Fin l → borelDegreeLe L.1 D) = m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, finrank_borelDegreeLe, hcodim]
      exact hfin ▸ Submodule.finrank_le (syz L)
    let b := Module.finBasis ℚ (syz L); let dL := Module.finrank ℚ (syz L)
    refine ⟨fun j ↦ if hj : j.1 < dL then b ⟨j.1, hj⟩ else 0,
      fun u ↦ ⟨fun j ↦ if hj : j.1 < dL then b.repr u ⟨j.1, hj⟩ else 0, ?_⟩⟩
    conv_lhs => rw [← b.sum_repr u]
    symm; calc _ = ∑ j ∈ Finset.univ.image (Fin.castLE hle),
          (if hj : j.1 < dL then b.repr u ⟨j.1, hj⟩ else 0) •
            (if hj : j.1 < dL then b ⟨j.1, hj⟩ else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          have : ¬ j.1 < dL := fun hlt ↦
            hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [this]).symm
      _ = ∑ k : Fin dL, b.repr u k • b k := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ Fin.castLE_injective hle hab)]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [dL, k.isLt]
  choose vVec hvSpan using hspan_ex
  let a : Fin l → Fin m → DimBorelProduct r d := fun i j ↦
    ⟨fun L ↦ ((vVec L j).1 i).1, ⟨D, fun L ↦ ((vVec L j).1 i).2⟩⟩
  have hfa : ∀ j : Fin m, ∑ i : Fin l, f i * a i j = 0 := fun j ↦ by
    ext L; rw [← dimBorelEval_apply, map_sum, DimBorelProduct.val_zero, Pi.zero_apply]
    have hv : ∑ i : Fin l, (f i).val L * ((vVec L j).1 i).1 = 0 := LinearMap.mem_ker.mp (vVec L j).2
    simpa [dimBorelEval_apply] using hv
  let projL (c : DimFlagChain r S) : DimSubgroup r d := flagProjDimSubgroup hd c
  have hleC : ∀ c : DimFlagChain r S, c.base.1 ≤ (projL c).1 := fun c ↦ flagProjDimSubgroup_le hd c
  have hdec : ∀ c : DimFlagChain r S, ∃ yC : Fin m → RationalBorelRing c.base.1,
      (∀ j, yC j ∈ borelDegreeLe c.base.1 D) ∧
      (∀ i, (x i).val c = ∑ j : Fin m, borelInflation (hleC c)
        ((a i j).val (projL c)) * yC j) := fun c ↦ by
    obtain ⟨Φ, hΦC, hΦdeg⟩ := borelInflation_mvPolynomial_decomposition (hleC c)
    let k := c.base.1.codim - (projL c).1.codim
    let S_D : Finset (Fin k →₀ ℕ) :=
      Finset.univ.biUnion fun i : Fin l ↦ (Φ ((x i).val c)).support
    have hSD_deg : ∀ α ∈ S_D, α.degree ≤ D := fun α hα ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hα; by_contra hgt; push Not at hgt
      exact MvPolynomial.mem_support_iff.mp hi (((hΦdeg D ((x i).val c)).mp (hxD i c) α).2 hgt)
    have hcoeff_syz : ∀ α (hα : α ∈ S_D), (fun i : Fin l ↦ (⟨(Φ ((x i).val c)).coeff α,
        borelDegreeLe_mono (projL c).1 (Nat.sub_le D α.degree)
          (((hΦdeg D ((x i).val c)).mp (hxD i c) α).1 (hSD_deg α hα))⟩ :
          borelDegreeLe (projL c).1 D)) ∈ syz (projL c) := fun α _ ↦ by
      change ∑ i : Fin l, (f i).val (projL c) * (Φ ((x i).val c)).coeff α = 0
      have hrelC : ∑ i : Fin l, borelInflation (hleC c)
          ((f i).val (projL c)) * (x i).val c = 0 := by
        have hC := congrArg (flagBorelEval c) hrel; rw [map_sum, map_zero] at hC; rw [← hC]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Algebra.smul_def, map_mul]
        exact congrArg (· * (x i).val c) (dimToFlagBorel_eval hd (f i) c).symm
      have hΦ0 := congrArg (fun z ↦ (Φ z).coeff α) hrelC
      rw [map_zero, map_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hΦ0
      rw [← hΦ0]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hΦC, MvPolynomial.coeff_C_mul]
    choose qVec hqVec using fun α : S_D ↦ hvSpan (projL c)
      ⟨fun i ↦ ⟨(Φ ((x i).val c)).coeff α.1, borelDegreeLe_mono (projL c).1
        (Nat.sub_le D α.1.degree) (((hΦdeg D ((x i).val c)).mp (hxD i c) α.1).1
          (hSD_deg α.1 α.2))⟩, hcoeff_syz α.1 α.2⟩
    let yC : Fin m → RationalBorelRing c.base.1 := fun j ↦ Φ.symm (∑ α ∈ S_D.attach,
      MvPolynomial.monomial α.1 (algebraMap ℚ (RationalBorelRing (projL c).1) (qVec α j)))
    have hcoeff_y : ∀ (j : Fin m) (β : Fin k →₀ ℕ), (Φ (yC j)).coeff β = if hβ : β ∈ S_D then
        algebraMap ℚ (RationalBorelRing (projL c).1) (qVec ⟨β, hβ⟩ j) else 0 := fun j β ↦ by
      simp only [yC, AlgEquiv.apply_symm_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨β, hβ⟩ (fun α _ hne ↦ by
          simp [show α.1 ≠ β from fun hEq ↦ hne (Subtype.ext hEq)])
          (fun hm ↦ absurd (Finset.mem_attach _ _) hm)]; simp
      · simp only [hβ, ↓reduceDIte]
        exact Finset.sum_eq_zero fun α _ ↦ by simp [show α.1 ≠ β from fun hEq ↦ hβ (hEq ▸ α.2)]
    refine ⟨yC, fun j ↦ (hΦdeg D (yC j)).mpr fun β ↦ ⟨fun _ ↦ ?_, fun hgt ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [hcoeff_y]; by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]; exact algebraMap_mem_borelDegreeLe (projL c).1 _ _
      · simp only [hβ, ↓reduceDIte]; exact zero_mem _
    · rw [hcoeff_y]; simp [show β ∉ S_D from fun hm ↦ not_le_of_gt hgt (hSD_deg β hm)]
    · apply Φ.injective; rw [map_sum]; ext β; rw [MvPolynomial.coeff_sum]
      simp_rw [map_mul, hΦC, MvPolynomial.coeff_C_mul, hcoeff_y _ β]
      by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]
        simpa [a, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_eq_mul, Finset.sum_apply]
          using congrArg (fun u : syz (projL c) ↦ (u.1 i).1) (hqVec ⟨β, hβ⟩)
      · simp only [hβ, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
        by_contra hne
        exact hβ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr hne⟩)
  choose yVec hyDeg hyEq using hdec
  refine ⟨m, a, fun j ↦ ⟨fun c ↦ yVec c j, ⟨D, fun c ↦ hyDeg c j⟩⟩, fun i ↦ ?_, hfa⟩
  ext c
  have hsum : flagBorelEval c (∑ j : Fin m, a i j •
      (⟨fun c ↦ yVec c j, ⟨D, fun c ↦ hyDeg c j⟩⟩ : FlagBorelRing r S)) = ∑ j : Fin m,
      borelInflation (hleC c) ((a i j).val (projL c)) * yVec c j := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Algebra.smul_def, map_mul]
    exact congrArg (· * yVec c j) (dimToFlagBorel_eval hd (a i j) c)
  rw [← flagBorelEval_apply]
  exact (hyEq c i).trans hsum.symm

/-! ### 3. Concrete Non-Vacuity Witness -/

example :
    let d₀ : Fin 3 := ⟨0, by omega⟩
    let d₁ : Fin 3 := ⟨1, by omega⟩
    let d₂ : Fin 3 := ⟨2, by omega⟩
    let S := dimFlagTriple (show d₀ ≤ d₁ by decide) (show d₁ ≤ d₂ by decide)
    Nontrivial (DimBorelProduct 2 d₁) ∧
    Nonempty (DimBorelProduct 2 (Fin.last 2) ≃ₐ[ℚ] ℚ) ∧
    (let _ : Algebra (DimBorelProduct 2 d₁) (FlagBorelRing 2 S) :=
      (dimToFlagBorel (by simp [S, d₀, d₁, d₂])).toAlgebra
    Module.Flat (DimBorelProduct 2 d₁) (FlagBorelRing 2 S)) := by
  intro d₀ d₁ d₂ S
  let H₁ : DimSubgroup 2 d₁ :=
    ⟨(coordinateSubtorus 2 1).1, by
      have h01 : (coordinateSubtorus 2 0).1 < (coordinateSubtorus 2 1).1 :=
        coordinateSubtorus_strictMono 2 ⟨0, by omega⟩
      have h12 : (coordinateSubtorus 2 1).1 < (coordinateSubtorus 2 2).1 :=
        coordinateSubtorus_strictMono 2 ⟨1, by omega⟩
      have hd01 := ClosedTorusSubgroup.dim_lt_of_lt (coordinateSubtorus 2 1).2 h01
      have hd12 := ClosedTorusSubgroup.dim_lt_of_lt (coordinateSubtorus 2 2).2 h12
      have hle2 := (coordinateSubtorus 2 2).1.dim_le
      have hd1 : (d₁ : ℕ) = 1 := rfl
      omega⟩
  have hnt : Nontrivial (DimBorelProduct 2 d₁) := by
    refine ⟨⟨dimBorelIdempotent H₁, 0, fun h ↦ ?_⟩⟩
    have h1 := congrArg (fun x : DimBorelProduct 2 d₁ ↦ x.val H₁) h
    rw [dimBorelIdempotent_self] at h1
    exact one_ne_zero h1
  exact ⟨hnt, ⟨dimBorelTopEquivRat 2⟩, dimToFlagBorel_flat (by simp [S, d₀, d₁, d₂])⟩

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
