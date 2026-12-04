module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.AlgebraicTopology.RationalHomotopy.CochainCdga
public import PaperLib.LinearAlgebra.SymmetricAlgebra.SignedConcentrated
public import TauCeti.Algebra.Module.GradedModule.DirectSum

import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Algebra.CharP.Invertible

/-!
# Connected Differential Graded Lie Algebras and Chevalley–Eilenberg CDGA Duality

This module formalizes connected homologically graded differential graded Lie algebras
(`RationalHomotopy.DGLieAlgebra`), their homology (`RationalHomotopy.dgLieHomology`), and the
Chevalley–Eilenberg cochain CDGA functor $\mathcal{C}^*(L) = (\Lambda (sL)^\vee, d_1 + d_2)$
(`RationalHomotopy.chevalleyEilenbergCdga`) on finite-type connected DGLAs over fields of
characteristic zero, proving $d^2 = 0$ and the minimality characterization
$\text{minimal} \iff \partial = 0$ (`RationalHomotopy.chevalleyEilenberg_d_sq_eq_zero`), following
Quillen (*Ann. of Math.* 90 (1969), 205–295) and Félix–Halperin–Thomas (*Rational Homotopy Theory*,
GTM 205, 2001, §§21–23, Proposition 23.1).

## Main declarations

* `RationalHomotopy.DGLieAlgebra`, `RationalHomotopy.IsFiniteTypeDGLA`,
  `RationalHomotopy.dgLieHomology`: connected rational DGLAs $L = \bigoplus_{k \ge 1} L_k$ built on
  `TauCeti.IsDGLieAlgebra`.
* `RationalHomotopy.chevalleyEilenbergCdga`, `RationalHomotopy.chevalleyEilenberg_d_sq_eq_zero`,
  `RationalHomotopy.chevalleyEilenbergMinimalAlgebra`: Chevalley–Eilenberg cochain CDGA
  $(\Lambda(sL)^\vee, d_1 + d_2)$, proof of $(d_1 + d_2)^2 = 0$ via graded Leibniz and cyclic
  Jacobi, and equivalence between Sullivan minimality and vanishing linear differential
  $\partial = 0$.
-/

@[expose] public section

noncomputable section

open scoped DirectSum TensorProduct

namespace RationalHomotopy

universe u

private theorem eq_zero_of_mem_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : Submodule R M} (hS : S = ⊥) {x : M} (hx : x ∈ S) : x = 0 :=
  (Submodule.eq_bot_iff S).mp hS x hx

/-! ### 1. Connected Differential Graded Lie Algebras and Homology -/

/-- A connected homologically graded differential graded Lie algebra $L = \bigoplus_{k \ge 1} L_k$
over `K`, encoded in cohomological sign convention ($L^p = L_{-p}$, vanishing for $p \ge 0$) on top
of `TauCeti.IsDGLieAlgebra`. -/
structure DGLieAlgebra (K : Type u) [CommRing K] : Type (u + 1) where
  /-- Underlying `K`-module carrier. -/
  Carrier : Type u
  /-- Additive group structure on `Carrier`. -/
  [instAddCommGroup : AddCommGroup Carrier]
  /-- `K`-module structure on `Carrier`. -/
  [instModule : Module K Carrier]
  /-- Internal `ℤ`-grading with $L_k = \text{piece}(-k)$. -/
  grading : TauCeti.InternalGrading K Carrier ℤ
  /-- Connectivity: $L_k = 0$ for homological degrees $k \le 0$ (`0 ≤ p → grading.piece p = ⊥`). -/
  piece_nonneg : ∀ ⦃p : ℤ⦄, 0 ≤ p → grading.piece p = ⊥
  /-- Degree-`0` graded-antisymmetric Lie bracket $[-, -]$. -/
  bracket : Carrier →ₗ[K] Carrier →ₗ[K] Carrier
  /-- Homological degree-`(-1)` differential $\partial : L_k \to L_{k-1}$ (`+1` cohomologically). -/
  diff : Carrier →ₗ[K] Carrier
  /-- Differential graded Lie algebra axioms (skew-symmetry, graded Jacobi, $\partial^2 = 0$,
  graded Leibniz). -/
  isDGLie : TauCeti.IsDGLieAlgebra grading.piece 0 bracket diff

attribute [instance] DGLieAlgebra.instAddCommGroup DGLieAlgebra.instModule

section DGLieAPI

variable {K : Type u} [CommRing K]

/-- Homological degree-`k` piece $L_k = L^{-k}$ of a connected `DGLieAlgebra`. -/
abbrev DGLieAlgebra.homPiece (L : DGLieAlgebra K) (k : ℕ) : Submodule K L.Carrier :=
  L.grading.piece (-(k : ℤ))

@[simp]
theorem DGLieAlgebra.homPiece_zero (L : DGLieAlgebra K) : L.homPiece 0 = ⊥ := by
  change L.grading.piece (-(0 : ℤ)) = ⊥
  rw [neg_zero]
  exact L.piece_nonneg (le_refl 0)

/-- Projection `L.Carrier →ₗ[K] L.homPiece k` onto the `k`-th homological piece. -/
def DGLieAlgebra.homProj (L : DGLieAlgebra K) (k : ℕ) : L.Carrier →ₗ[K] L.homPiece k :=
  (DirectSum.component K ℤ (fun i ↦ ↥(L.grading.piece i)) (-(k : ℤ))).comp
    (DirectSum.decomposeLinearEquiv L.grading.piece).toLinearMap

theorem DGLieAlgebra.homProj_of_mem_same (L : DGLieAlgebra K) {k : ℕ} {x : L.Carrier}
    (hx : x ∈ L.homPiece k) : L.homProj k x = ⟨x, hx⟩ := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_same L.grading.piece hx

theorem DGLieAlgebra.homProj_of_mem_ne (L : DGLieAlgebra K) {k : ℕ} {p : ℤ} (hp : p ≠ -(k : ℤ))
    {x : L.Carrier} (hx : x ∈ L.grading.piece p) : L.homProj k x = 0 := by
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne L.grading.piece hx hp

/-- A connected DGLA `L` has finite type when every homological piece $L_k$ is a finitely generated
`K`-module. -/
def IsFiniteTypeDGLA (L : DGLieAlgebra K) : Prop :=
  ∀ k : ℕ, Module.Finite K (L.homPiece k)

@[simp, grind =]
theorem isFiniteTypeDGLA_iff (L : DGLieAlgebra K) :
    IsFiniteTypeDGLA L ↔ ∀ k : ℕ, Module.Finite K (L.homPiece k) := Iff.rfl

/-- Submodule of homological degree-`k` cycles $\ker(\partial : L_k \to L_{k-1})$. -/
def dgLieCycles (L : DGLieAlgebra K) (k : ℕ) : Submodule K L.Carrier :=
  L.homPiece k ⊓ LinearMap.ker L.diff

/-- Submodule of homological degree-`k` boundaries $\mathrm{im}(\partial : L_{k+1} \to L_k)$ inside
`dgLieCycles L k`. -/
def dgLieBoundaries (L : DGLieAlgebra K) (k : ℕ) : Submodule K (dgLieCycles L k) :=
  ((L.homPiece (k + 1)).map L.diff).comap (dgLieCycles L k).subtype

/-- The `k`-th homology `K`-module $H_k(L, \partial)$ of a connected `DGLieAlgebra`. -/
abbrev dgLieHomology (L : DGLieAlgebra K) (k : ℕ) : Type u :=
  dgLieCycles L k ⧸ dgLieBoundaries L k

end DGLieAPI

/-! ### 2. Chevalley–Eilenberg Cochain CDGA $\mathcal{C}^*(L) = (\Lambda(sL)^\vee, d_1 + d_2)$ -/

section ChevalleyEilenberg

variable {K : Type u} [Field K]

/-- Index type `{k : ℕ // 1 ≤ k}` of positive homological degrees. -/
abbrev PosHomDeg : Type := {k : ℕ // 1 ≤ k}

/-- Suspended dual generator module $(sL)^\vee = \bigoplus_{k \ge 1} (L_k)^\vee$ of `L`. -/
abbrev ceGen (L : DGLieAlgebra K) : Type u :=
  ⨁ k : PosHomDeg, Module.Dual K (L.homPiece k.1)

/-- Internal grading on `ceGen L` placing $(L_k)^\vee$ in cohomological degree $k + 1 \ge 2$. -/
abbrev ceGrading (L : DGLieAlgebra K) : TauCeti.InternalGrading K (ceGen L) ℤ :=
  TauCeti.InternalGrading.directSum fun k : PosHomDeg ↦
    PaperLib.InternalGrading.concentrated K (Module.Dual K (L.homPiece k.1)) ((k.1 : ℤ) + 1)

theorem ceGrading_piece_le_one (L : DGLieAlgebra K) {p : ℤ} (hp : p ≤ 1) :
    (ceGrading L).piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [ceGrading, TauCeti.InternalGrading.directSum_piece,
    TauCeti.InternalGrading.mem_directSumPiece_iff] at hx
  refine DFinsupp.ext fun k ↦ ?_
  have hk := k.2
  exact eq_zero_of_mem_bot
    (PaperLib.InternalGrading.concentrated_piece_of_ne K _ (by omega)) (hx k)

/-- Inclusion of $(L_k)^\vee$ ($k \ge 1$) into degree-$(k+1)$ generators of
`SignedSym (ceGrading L)`. -/
def ceGenIn (L : DGLieAlgebra K) (k : PosHomDeg) :
    Module.Dual K (L.homPiece k.1) →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  (TauCeti.SignedSym.generator (ceGrading L)).comp
    (DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) k)

theorem ceGenIn_mem (L : DGLieAlgebra K) (k : PosHomDeg) (α : Module.Dual K (L.homPiece k.1)) :
    ceGenIn L k α ∈ TauCeti.signedSymPiece (ceGrading L) ((k.1 : ℤ) + 1) := by
  refine TauCeti.generator_mem_signedSymPiece (ceGrading L) ?_
  rw [ceGrading, TauCeti.InternalGrading.directSum_piece]
  exact TauCeti.InternalGrading.lof_mem_directSumPiece
    (fun j : PosHomDeg ↦
      PaperLib.InternalGrading.concentrated K (Module.Dual K (L.homPiece j.1)) ((j.1 : ℤ) + 1))
    ((k.1 : ℤ) + 1) k ⟨α, by simp⟩

/-- Restricted differential $\partial : L_{m+1} \to L_m$ on homological pieces. -/
def diffRestrict (L : DGLieAlgebra K) (m : ℕ) : L.homPiece (m + 1) →ₗ[K] L.homPiece m where
  toFun x := ⟨L.diff x.1, by
    change L.diff x.1 ∈ L.grading.piece (-(m : ℤ))
    have hdeg : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
    exact hdeg ▸ L.isDGLie.map_mem x.2⟩
  map_add' x y := Subtype.ext (map_add L.diff x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul L.diff r x.1)

@[simp]
theorem diffRestrict_comp_diffRestrict (L : DGLieAlgebra K) (m : ℕ) :
    (diffRestrict L m).comp (diffRestrict L (m + 1)) = 0 := by
  ext x; exact L.isDGLie.sq_zero x.1

theorem diffRestrict_comp_homProj (L : DGLieAlgebra K) (m : ℕ) (z : L.Carrier) :
    diffRestrict L m (L.homProj (m + 1) z) = L.homProj m (L.diff z) := by
  induction z using DirectSum.Decomposition.inductionOn L.grading.piece with
  | zero => simp
  | @homogeneous r u =>
    rcases eq_or_ne r (-((m + 1 : ℕ) : ℤ)) with rfl | hr
    · have hdu : L.diff u.1 ∈ L.homPiece m := by
        change L.diff u.1 ∈ L.grading.piece (-(m : ℤ))
        have hdeg : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
        exact hdeg ▸ L.isDGLie.map_mem u.2
      rw [L.homProj_of_mem_same u.2, L.homProj_of_mem_same hdu]; rfl
    · have hdu : L.diff u.1 ∈ L.grading.piece (r + 1) := L.isDGLie.map_mem u.2
      rw [L.homProj_of_mem_ne hr u.2, map_zero, L.homProj_of_mem_ne (by omega) hdu]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

/-- Linear part $d_1 : (sL)^\vee \to \Lambda^1 (sL)^\vee$ given by
$d_1(\alpha) = -(\alpha \circ \partial)$. -/
def ceLinearDiff (L : DGLieAlgebra K) : ceGen L →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  DirectSum.toModule K PosHomDeg (TauCeti.SignedSym (ceGrading L)) fun k ↦
    -(ceGenIn L ⟨k.1 + 1, by omega⟩).comp
      (LinearMap.lcomp K K (diffRestrict L k.1))

theorem ceLinearDiff_lof (L : DGLieAlgebra K) (k : PosHomDeg)
    (α : Module.Dual K (L.homPiece k.1)) :
    ceLinearDiff L (DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) k α) =
      -ceGenIn L ⟨k.1 + 1, by omega⟩ (α.comp (diffRestrict L k.1)) := by
  dsimp only [ceLinearDiff]; rw [DirectSum.toModule_lof]; rfl

theorem isHomogeneous_ceLinearDiff (L : DGLieAlgebra K) :
    TauCeti.LinearMap.IsHomogeneous (ceLinearDiff L)
      (ceGrading L).piece (TauCeti.signedSymPiece (ceGrading L)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
    rw [ceGrading, TauCeti.InternalGrading.directSum_piece] at hx
    refine TauCeti.InternalGrading.toModule_mem_of_mem_directSumPiece
      (fun k : PosHomDeg ↦
        PaperLib.InternalGrading.concentrated K (Module.Dual K (L.homPiece k.1)) ((k.1 : ℤ) + 1))
      (TauCeti.signedSymPiece (ceGrading L)) _ (fun k α hα ↦ ?_) hx
    rcases PaperLib.InternalGrading.mem_concentrated_piece_iff.mp hα with rfl | rfl
    · have hdeg : (((k.1 + 1 : ℕ) : ℤ) + 1) = (k.1 : ℤ) + 1 + 1 := by omega
      exact neg_mem (hdeg ▸ ceGenIn_mem L ⟨k.1 + 1, by omega⟩ (α.comp (diffRestrict L k.1)))
    · simp

/-- Bilinear multiplication lift $(L_a)^\vee \otimes_K (L_b)^\vee \to \Lambda^2 (sL)^\vee$. -/
def ceMulLift (L : DGLieAlgebra K) (a b : PosHomDeg) :
    Module.Dual K (L.homPiece a.1) ⊗[K] Module.Dual K (L.homPiece b.1) →ₗ[K]
      TauCeti.SignedSym (ceGrading L) :=
  TensorProduct.lift
    { toFun := fun β ↦ (LinearMap.mul K (TauCeti.SignedSym (ceGrading L)) (ceGenIn L a β)).comp
        (ceGenIn L b)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }

@[simp]
theorem ceMulLift_tmul (L : DGLieAlgebra K) (a b : PosHomDeg)
    (β : Module.Dual K (L.homPiece a.1)) (γ : Module.Dual K (L.homPiece b.1)) :
    ceMulLift L a b (β ⊗ₜ[K] γ) = ceGenIn L a β * ceGenIn L b γ := rfl

private theorem ceMulLift_mem_piece (L : DGLieAlgebra K) (a b : PosHomDeg)
    (t : Module.Dual K (L.homPiece a.1) ⊗[K] Module.Dual K (L.homPiece b.1)) :
    ceMulLift L a b t ∈ TauCeti.signedSymPiece (ceGrading L) (((a.1 + b.1 : ℕ) : ℤ) + 2) := by
  refine TensorProduct.inductionOn
    (motive := fun z ↦
      ceMulLift L a b z ∈ TauCeti.signedSymPiece (ceGrading L) (((a.1 + b.1 : ℕ) : ℤ) + 2))
    t (fun β γ ↦ ?_) (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
  rw [ceMulLift_tmul]
  have hdeg : ((a.1 : ℤ) + 1) + ((b.1 : ℤ) + 1) = ((a.1 + b.1 : ℕ) : ℤ) + 2 := by omega
  exact hdeg ▸ SetLike.mul_mem_graded (ceGenIn_mem L a β) (ceGenIn_mem L b γ)

private theorem ceMulLift_mem_decomposable (L : DGLieAlgebra K) (a b : PosHomDeg)
    (t : Module.Dual K (L.homPiece a.1) ⊗[K] Module.Dual K (L.homPiece b.1)) :
    ceMulLift L a b t ∈ TauCeti.SignedSym.decomposableSubmodule (ceGrading L) := by
  refine TensorProduct.inductionOn
    (motive := fun z ↦
      ceMulLift L a b z ∈ TauCeti.SignedSym.decomposableSubmodule (ceGrading L))
    t (fun β γ ↦ ?_) (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
  rw [ceMulLift_tmul]
  exact TauCeti.SignedSym.mul_mem_decomposableSubmodule_of_augmentation_eq_zero (ceGrading L)
    (TauCeti.SignedSym.augmentation_generator (ceGrading L) _)
    (TauCeti.SignedSym.augmentation_generator (ceGrading L) _)

variable (K) in
/-- Scalar sign factor $c(a) = -\frac{1}{2}(-1)^a$ of the Chevalley–Eilenberg quadratic term. -/
def ceQuadSign (a : ℕ) : K :=
  -(2 : K)⁻¹ * (-1 : K) ^ a

/-- Cast-free bracket pairing $(L_k)^\vee \to L_a \to (L_b)^\vee$ sending $\alpha, x, y$ to
$\alpha(\mathrm{homProj}_k([x, y]))$ (which equals $\alpha([x, y])$ for $a + b = k$ and $0$
otherwise). -/
def ceBracketMap (L : DGLieAlgebra K) (k a b : ℕ) :
    Module.Dual K (L.homPiece k) →ₗ[K] L.homPiece a →ₗ[K] Module.Dual K (L.homPiece b) where
  toFun α :=
    { toFun := fun x ↦ (α.comp (L.homProj k)).comp ((L.bracket x.1).comp (L.homPiece b).subtype)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem ceBracketMap_apply_eq_zero_of_ne (L : DGLieAlgebra K) {k a b : ℕ} (hab : a + b ≠ k)
    (α : Module.Dual K (L.homPiece k)) (x : L.homPiece a) (y : L.homPiece b) :
    ceBracketMap L k a b α x y = 0 := by
  change α (L.homProj k (L.bracket x.1 y.1)) = 0
  have hmem : L.bracket x.1 y.1 ∈ L.grading.piece (-(a : ℤ) + -(b : ℤ)) := by
    simpa using L.isDGLie.bracket_mem x.2 y.2
  rw [L.homProj_of_mem_ne (by omega) hmem, map_zero]

theorem ceBracketMap_eq_zero_of_ne (L : DGLieAlgebra K) {k a b : ℕ} (hab : a + b ≠ k)
    (α : Module.Dual K (L.homPiece k)) :
    ceBracketMap L k a b α = 0 :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ceBracketMap_apply_eq_zero_of_ne L hab α x y

/-- Dual-tensor-hom linear equivalence on homological pieces of a finite-type DGLA. -/
def ceDualEquiv (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) (a b : ℕ) :
    Module.Dual K (L.homPiece a) ⊗[K] Module.Dual K (L.homPiece b) ≃ₗ[K]
      (L.homPiece a →ₗ[K] Module.Dual K (L.homPiece b)) := by
  have : Module.Finite K (L.homPiece a) := hfin a
  exact dualTensorHomEquiv K (L.homPiece a) (Module.Dual K (L.homPiece b))

/-- Basis-free quadratic Chevalley–Eilenberg differential $d_2 : (L_k)^\vee \to \Lambda^2 (sL)^\vee$
defined on finite-type connected DGLAs via `dualTensorHomEquiv`. -/
def ceQuadDiffPiece (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) (k : PosHomDeg) :
    Module.Dual K (L.homPiece k.1) →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  ∑ a ∈ Finset.Icc 1 k.1, ∑ b ∈ Finset.Icc 1 k.1,
    if ha : 1 ≤ a then
      if hb : 1 ≤ b then
        ceQuadSign K a •
          ((ceMulLift L ⟨a, ha⟩ ⟨b, hb⟩).comp
            ((ceDualEquiv L hfin a b).symm.toLinearMap.comp
              (ceBracketMap L k.1 a b)))
      else 0
    else 0

/-- Quadratic part $d_2$ on `ceGen L = ⨁_{k ≥ 1} (L_k)^∨`. -/
def ceQuadDiff (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    ceGen L →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  DirectSum.toModule K PosHomDeg (TauCeti.SignedSym (ceGrading L)) (ceQuadDiffPiece L hfin)

theorem isHomogeneous_ceQuadDiff (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    TauCeti.LinearMap.IsHomogeneous (ceQuadDiff L hfin)
      (ceGrading L).piece (TauCeti.signedSymPiece (ceGrading L)) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
    rw [ceGrading, TauCeti.InternalGrading.directSum_piece] at hx
    refine TauCeti.InternalGrading.toModule_mem_of_mem_directSumPiece
      (fun k : PosHomDeg ↦
        PaperLib.InternalGrading.concentrated K (Module.Dual K (L.homPiece k.1)) ((k.1 : ℤ) + 1))
      (TauCeti.signedSymPiece (ceGrading L)) _ (fun k α hα ↦ ?_) hx
    rcases PaperLib.InternalGrading.mem_concentrated_piece_iff.mp hα with rfl | rfl
    · rw [ceQuadDiffPiece, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      split_ifs with ha hb
      · by_cases hab : a + b = k.1
        · have hdeg : (((a + b : ℕ) : ℤ) + 2) = (k.1 : ℤ) + 1 + 1 := by omega
          exact Submodule.smul_mem _ _ (hdeg ▸ ceMulLift_mem_piece L ⟨a, ha⟩ ⟨b, hb⟩ _)
        · dsimp only [LinearMap.smul_apply, LinearMap.comp_apply]
          rw [ceBracketMap_eq_zero_of_ne L hab α, map_zero, map_zero, smul_zero]
          exact zero_mem _
      · rw [LinearMap.zero_apply]; exact zero_mem _
      · rw [LinearMap.zero_apply]; exact zero_mem _
    · simp

theorem ceQuadDiff_mem_decomposable (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (x : ceGen L) :
    ceQuadDiff L hfin x ∈ TauCeti.SignedSym.decomposableSubmodule (ceGrading L) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k α =>
    rw [← DirectSum.lof_eq_of K]
    dsimp only [ceQuadDiff]
    rw [DirectSum.toModule_lof, ceQuadDiffPiece, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    split_ifs with ha hb
    · exact Submodule.smul_mem _ _ (ceMulLift_mem_decomposable L ⟨a, ha⟩ ⟨b, hb⟩ _)
    · rw [LinearMap.zero_apply]; exact zero_mem _
    · rw [LinearMap.zero_apply]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Total Chevalley–Eilenberg generator differential $\delta = d_1 + d_2 : (sL)^\vee \to
\Lambda(sL)^\vee$. -/
def ceGenDiff (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    ceGen L →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  ceLinearDiff L + ceQuadDiff L hfin

theorem isHomogeneous_ceGenDiff (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    TauCeti.LinearMap.IsHomogeneous (ceGenDiff L hfin)
      (ceGrading L).piece (TauCeti.signedSymPiece (ceGrading L)) 1 :=
  (isHomogeneous_ceLinearDiff L).add (isHomogeneous_ceQuadDiff L hfin)

section BasisProof

private abbrev ceFinIdx (L : DGLieAlgebra K) (n : ℕ) : Type :=
  Fin (Module.finrank K (L.homPiece n))

private def ceBasis (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) (n : ℕ) :
    Module.Basis (ceFinIdx L n) K (L.homPiece n) := by
  have : Module.Finite K (L.homPiece n) := hfin n
  exact Module.finBasis K (L.homPiece n)

private abbrev ceIdx (L : DGLieAlgebra K) (N : ℕ) : Type :=
  Σ a : Finset.Icc 1 N, ceFinIdx L a.1

private abbrev ceIdxVec (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {N : ℕ}
    (u : ceIdx L N) : L.Carrier :=
  (ceBasis L hfin u.1.1 u.2).1

private theorem ceIdxVec_mem (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {N : ℕ}
    (u : ceIdx L N) : ceIdxVec L hfin u ∈ L.homPiece u.1.1 :=
  (ceBasis L hfin u.1.1 u.2).2

private theorem ceIdxVec_bracket_mem (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {N : ℕ}
    (u v : ceIdx L N) :
    L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v) ∈ L.homPiece (u.1.1 + v.1.1) := by
  change L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v) ∈
    L.grading.piece (-((u.1.1 + v.1.1 : ℕ) : ℤ))
  have hdeg : -(u.1.1 : ℤ) + -(v.1.1 : ℤ) + 0 = -((u.1.1 + v.1.1 : ℕ) : ℤ) := by omega
  exact hdeg ▸ L.isDGLie.bracket_mem (ceIdxVec_mem L hfin u) (ceIdxVec_mem L hfin v)

private abbrev ceIdxGen (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {N : ℕ}
    (u : ceIdx L N) : TauCeti.SignedSym (ceGrading L) :=
  ceGenIn L ⟨u.1.1, (Finset.mem_Icc.mp u.1.2).1⟩ ((ceBasis L hfin u.1.1).dualBasis u.2)

private theorem ceIdxGen_mem (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {N : ℕ}
    (u : ceIdx L N) :
    ceIdxGen L hfin u ∈ TauCeti.signedSymPiece (ceGrading L) ((u.1.1 : ℤ) + 1) :=
  ceGenIn_mem L ⟨u.1.1, (Finset.mem_Icc.mp u.1.2).1⟩ ((ceBasis L hfin u.1.1).dualBasis u.2)

private theorem ceQuadDiffPiece_basis_Icc (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (k : PosHomDeg) {N : ℕ} (hkN : k.1 ≤ N) (α : Module.Dual K (L.homPiece k.1)) :
    ceQuadDiffPiece L hfin k α =
      ∑ a ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
        if ha : 1 ≤ a then
          if hq : 1 ≤ q then
            ceQuadSign K a •
              ∑ i : ceFinIdx L a, ∑ j : ceFinIdx L q,
                (α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1))) •
                  (ceGenIn L ⟨a, ha⟩ ((ceBasis L hfin a).dualBasis i) *
                    ceGenIn L ⟨q, hq⟩ ((ceBasis L hfin q).dualBasis j))
          else 0
        else 0 := by
  have hsub : Finset.Icc 1 k.1 ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hterm : ∀ (a q : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q),
      ceQuadSign K a • (ceMulLift L ⟨a, ha⟩ ⟨q, hq⟩
        ((ceDualEquiv L hfin a q).symm (ceBracketMap L k.1 a q α))) =
      ceQuadSign K a •
        ∑ i : ceFinIdx L a, ∑ j : ceFinIdx L q,
          (α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1))) •
            (ceGenIn L ⟨a, ha⟩ ((ceBasis L hfin a).dualBasis i) *
              ceGenIn L ⟨q, hq⟩ ((ceBasis L hfin q).dualBasis j)) := by
    intro a q ha hq
    congr 1
    have hequiv : ceDualEquiv L hfin a q = dualTensorHomEquivOfBasis (ceBasis L hfin a) := by
      have : Module.Finite K (L.homPiece a) := hfin a
      exact (dualTensorHomEquivOfBasis_eq_dualTensorHomEquiv (ceBasis L hfin a)).symm
    rw [hequiv]
    have hsymm : (dualTensorHomEquivOfBasis (ceBasis L hfin a)).symm (ceBracketMap L k.1 a q α) =
        ∑ i : ceFinIdx L a,
          (ceBasis L hfin a).dualBasis i ⊗ₜ[K] (ceBracketMap L k.1 a q α (ceBasis L hfin a i)) := by
      apply (dualTensorHomEquivOfBasis (ceBasis L hfin a)).injective
      rw [LinearEquiv.apply_symm_apply]
      change _ = (dualTensorHomEquivOfBasis (ceBasis L hfin a)).toLinearMap _
      rw [map_sum]
      ext x y
      simp only [LinearEquiv.coe_toLinearMap, dualTensorHomEquivOfBasis_apply,
        dualTensorHom_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.dualBasis_apply]
      have hrepr : ∑ i : ceFinIdx L a, ((ceBasis L hfin a).repr x i) •
          ceBracketMap L k.1 a q α (ceBasis L hfin a i) = ceBracketMap L k.1 a q α x := by
        simp_rw [← map_smul (ceBracketMap L k.1 a q α)]
        rw [← map_sum, (ceBasis L hfin a).sum_repr]
      exact (LinearMap.congr_fun hrepr y).symm.trans
        (by simp only [LinearMap.sum_apply, LinearMap.smul_apply])
    rw [hsymm, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdual_q : ceBracketMap L k.1 a q α (ceBasis L hfin a i) =
        ∑ j : ceFinIdx L q,
          (α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1))) •
            (ceBasis L hfin q).dualBasis j := by
      ext y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.dualBasis_apply,
        smul_eq_mul, mul_comm (α _)]
      change α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 y.1)) = _
      conv_lhs => rw [← (ceBasis L hfin q).sum_repr y]
      rw [Submodule.coe_sum]
      simp_rw [Submodule.coe_smul_of_tower, map_sum, map_smul]
      rfl
    rw [hdual_q, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_smul, map_smul, ceMulLift_tmul]
  rw [ceQuadDiffPiece, LinearMap.sum_apply]
  simp_rw [LinearMap.sum_apply]
  trans (∑ a ∈ Finset.Icc 1 k.1, ∑ q ∈ Finset.Icc 1 k.1,
    if ha : 1 ≤ a then
      if hq : 1 ≤ q then
        ceQuadSign K a •
          ∑ i : ceFinIdx L a, ∑ j : ceFinIdx L q,
            (α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1))) •
              (ceGenIn L ⟨a, ha⟩ ((ceBasis L hfin a).dualBasis i) *
                ceGenIn L ⟨q, hq⟩ ((ceBasis L hfin q).dualBasis j))
      else 0
    else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with ha hq
    · exact hterm a q ha hq
    · rfl
    · rfl
  · refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_subset hsub fun q hqN hq_not ↦ ?_).trans
      (Finset.sum_subset hsub fun a haN ha_not ↦ ?_)
    · have hq_gt : k.1 < q := by rw [Finset.mem_Icc] at hqN hq_not; omega
      split_ifs with ha hq
      · refine smul_eq_zero_of_right _
          (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
        have hmem : L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1 ∈
            L.grading.piece (-(a : ℤ) + -(q : ℤ)) := by
          simpa using L.isDGLie.bracket_mem (ceBasis L hfin a i).2 (ceBasis L hfin q j).2
        rw [L.homProj_of_mem_ne (by omega) hmem, map_zero, zero_smul]
      · rfl
      · rfl
    · have ha_gt : k.1 < a := by rw [Finset.mem_Icc] at haN ha_not; omega
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      split_ifs with ha hq
      · refine smul_eq_zero_of_right _
          (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
        have hmem : L.bracket (ceBasis L hfin a i).1 (ceBasis L hfin q j).1 ∈
            L.grading.piece (-(a : ℤ) + -(q : ℤ)) := by
          simpa using L.isDGLie.bracket_mem (ceBasis L hfin a i).2 (ceBasis L hfin q j).2
        rw [L.homProj_of_mem_ne (by omega) hmem, map_zero, zero_smul]
      · rfl
      · rfl

private theorem ceQuadDiffPiece_sigma (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (k : PosHomDeg) {N : ℕ} (hkN : k.1 ≤ N) (α : Module.Dual K (L.homPiece k.1)) :
    ceQuadDiffPiece L hfin k α =
      ∑ u : ceIdx L N, ∑ v : ceIdx L N,
        (ceQuadSign K u.1.1 *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
          (ceIdxGen L hfin u * ceIdxGen L hfin v) := by
  rw [ceQuadDiffPiece_basis_Icc L hfin k hkN α, ← Finset.sum_coe_sort (Finset.Icc 1 N)]
  have hstep1 :
      (∑ a : Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
        if ha : 1 ≤ a.1 then
          if hq : 1 ≤ q then
            ceQuadSign K a.1 • ∑ i : ceFinIdx L a.1, ∑ j : ceFinIdx L q,
              (α (L.homProj k.1 (L.bracket (ceBasis L hfin a.1 i).1 (ceBasis L hfin q j).1))) •
                (ceGenIn L ⟨a.1, ha⟩ ((ceBasis L hfin a.1).dualBasis i) *
                  ceGenIn L ⟨q, hq⟩ ((ceBasis L hfin q).dualBasis j))
          else 0
        else 0) =
      ∑ a : Finset.Icc 1 N, ∑ i : ceFinIdx L a.1, ∑ v : ceIdx L N,
        (ceQuadSign K a.1 *
          α (L.homProj k.1 (L.bracket (ceBasis L hfin a.1 i).1 (ceIdxVec L hfin v)))) •
          (ceGenIn L ⟨a.1, (Finset.mem_Icc.mp a.2).1⟩ ((ceBasis L hfin a.1).dualBasis i) *
            ceIdxGen L hfin v) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.Icc 1 N)]
    have hinner :
        (∑ q : Finset.Icc 1 N,
          if ha : 1 ≤ a.1 then
            if hq : 1 ≤ q.1 then
              ceQuadSign K a.1 • ∑ i : ceFinIdx L a.1, ∑ j : ceFinIdx L q.1,
                (α (L.homProj k.1 (L.bracket (ceBasis L hfin a.1 i).1 (ceBasis L hfin q.1 j).1))) •
                  (ceGenIn L ⟨a.1, ha⟩ ((ceBasis L hfin a.1).dualBasis i) *
                    ceGenIn L ⟨q.1, hq⟩ ((ceBasis L hfin q.1).dualBasis j))
            else 0
          else 0) =
        ∑ q : Finset.Icc 1 N, ∑ i : ceFinIdx L a.1, ∑ j : ceFinIdx L q.1,
          (ceQuadSign K a.1 *
            α (L.homProj k.1 (L.bracket (ceBasis L hfin a.1 i).1 (ceBasis L hfin q.1 j).1))) •
            (ceGenIn L ⟨a.1, (Finset.mem_Icc.mp a.2).1⟩ ((ceBasis L hfin a.1).dualBasis i) *
              ceGenIn L ⟨q.1, (Finset.mem_Icc.mp q.2).1⟩ ((ceBasis L hfin q.1).dualBasis j)) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp a.2).1
      have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.mp q.2).1
      split_ifs
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Fintype.sum_sigma (f := fun v : ceIdx L N ↦
      (ceQuadSign K a.1 *
        α (L.homProj k.1 (L.bracket (ceBasis L hfin a.1 i).1 (ceIdxVec L hfin v)))) •
        (ceGenIn L ⟨a.1, (Finset.mem_Icc.mp a.2).1⟩ ((ceBasis L hfin a.1).dualBasis i) *
          ceIdxGen L hfin v))).symm
  rw [hstep1]
  exact (Fintype.sum_sigma (f := fun u : ceIdx L N ↦ ∑ v : ceIdx L N,
    (ceQuadSign K u.1.1 *
      α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
      (ceIdxGen L hfin u * ceIdxGen L hfin v))).symm

private theorem sum_ceIdx_homProj (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (M m : ℕ) {z : L.Carrier} (hz : z ∈ L.homPiece m)
    (f : ℕ → K) (φ : L.Carrier →ₗ[K] K) (hvanish : M < m → φ z = 0) :
    (∑ p : ceIdx L M,
      (f p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2) (L.homProj p.1.1 z))) *
        φ (ceIdxVec L hfin p)) =
      f m * φ z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hz0 : z = 0 := eq_zero_of_mem_bot L.homPiece_zero hz
    simp [hz0]
  · by_cases hmM : m ≤ M
    · rw [Fintype.sum_sigma]
      let a₀ : Finset.Icc 1 M := ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hmM⟩⟩
      rw [Finset.sum_eq_single a₀]
      · change (∑ r : ceFinIdx L m,
            (f m * ((ceBasis L hfin m).dualBasis r) (L.homProj m z)) *
              φ (ceBasis L hfin m r).1) = f m * φ z
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        have hsum_repr : ∑ r : ceFinIdx L m,
            (((ceBasis L hfin m).dualBasis r) (L.homProj m z)) • (ceBasis L hfin m r).1 = z := by
          rw [L.homProj_of_mem_same hz]
          have hrepr := (ceBasis L hfin m).sum_repr ⟨z, hz⟩
          have hcoe := congrArg (L.homPiece m).subtype hrepr
          simpa only [map_sum, map_smul, Submodule.coe_subtype, Module.Basis.dualBasis_apply]
            using hcoe
        conv_rhs => rw [← hsum_repr, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (map_smul φ _ _).symm
      · intro a _ hane
        have hval_ne : a.1 ≠ m := fun h ↦ hane (Subtype.ext h)
        have hne_deg : -(m : ℤ) ≠ -(a.1 : ℤ) := by omega
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [L.homProj_of_mem_ne hne_deg hz, map_zero, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · rw [hvanish (by omega), mul_zero]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpM : p.1.1 ≤ M := (Finset.mem_Icc.mp p.1.2).2
      rw [L.homProj_of_mem_ne (by omega) hz, map_zero, mul_zero, zero_mul]

private theorem sum_ceIdx_extend_right (L : DGLieAlgebra K)
    {M : Type*} [AddCommMonoid M] {k : ℕ}
    (g : ∀ a : ℕ, 1 ≤ a → a ≤ k + 1 → ceFinIdx L a → M)
    (hlast : ∀ i : ceFinIdx L (k + 1), g (k + 1) (by omega) le_rfl i = 0) :
    (∑ v : ceIdx L k, g v.1.1 (Finset.mem_Icc.mp v.1.2).1
      (by have := (Finset.mem_Icc.mp v.1.2).2; omega) v.2) =
    (∑ w : ceIdx L (k + 1), g w.1.1 (Finset.mem_Icc.mp w.1.2).1
      (Finset.mem_Icc.mp w.1.2).2 w.2) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  have hlhs : (∑ x : Finset.Icc 1 k, ∑ y : ceFinIdx L x.1,
      g x.1 (Finset.mem_Icc.mp x.2).1 (by have := (Finset.mem_Icc.mp x.2).2; omega) y) =
      ∑ a ∈ Finset.Icc 1 k,
        if ha : a ∈ Finset.Icc 1 (k + 1) then
          ∑ y : ceFinIdx L a, g a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 y
        else 0 := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 k)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx' : x.1 ∈ Finset.Icc 1 (k + 1) := by
      have hx0 := Finset.mem_Icc.mp x.2
      exact Finset.mem_Icc.mpr ⟨hx0.1, by omega⟩
    split_ifs
    rfl
  have hrhs : (∑ x : Finset.Icc 1 (k + 1), ∑ y : ceFinIdx L x.1,
      g x.1 (Finset.mem_Icc.mp x.2).1 (Finset.mem_Icc.mp x.2).2 y) =
      ∑ a ∈ Finset.Icc 1 (k + 1),
        if ha : a ∈ Finset.Icc 1 (k + 1) then
          ∑ y : ceFinIdx L a, g a (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2 y
        else 0 := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 (k + 1))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx' : x.1 ∈ Finset.Icc 1 (k + 1) := x.2
    split_ifs
    rfl
  rw [hlhs, hrhs]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ k)) fun a ha1 han ↦ ?_
  have ha_eq : a = k + 1 := by rw [Finset.mem_Icc] at ha1 han; omega
  subst ha_eq
  split_ifs
  exact Finset.sum_eq_zero fun i _ ↦ hlast i

private theorem negOnePow_natCast_eq_pow :
    ∀ n : ℕ, (((n : ℤ).negOnePow : ℤ) : K) = (-1 : K) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, Int.cast_mul,
      negOnePow_natCast_eq_pow n, pow_succ]
    simp

private theorem negOnePow_neg_natCast_eq_pow (n : ℕ) :
    (((-(n : ℤ)).negOnePow : ℤ) : K) = (-1 : K) ^ n := by
  have heq : (-(n : ℤ)).negOnePow = (n : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨-(n : ℤ), by ring⟩
  rw [heq, negOnePow_natCast_eq_pow]

private abbrev ceD1 (L : DGLieAlgebra K) :
    TauCeti.SignedSym (ceGrading L) →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  TauCeti.SignedSym.liftDerivation (ceLinearDiff L) (isHomogeneous_ceLinearDiff L)
    (uzpow_one (-1))

private abbrev ceD2 (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    TauCeti.SignedSym (ceGrading L) →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  TauCeti.SignedSym.liftDerivation (ceQuadDiff L hfin) (isHomogeneous_ceQuadDiff L hfin)
    (uzpow_one (-1))

private abbrev ceD (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    TauCeti.SignedSym (ceGrading L) →ₗ[K] TauCeti.SignedSym (ceGrading L) :=
  TauCeti.SignedSym.liftDerivation (ceGenDiff L hfin) (isHomogeneous_ceGenDiff L hfin)
    (uzpow_one (-1))

private theorem ceD_eq_add (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (z : TauCeti.SignedSym (ceGrading L)) :
    ceD L hfin z = ceD1 L z + ceD2 L hfin z := by
  induction z using DirectSum.Decomposition.inductionOn (TauCeti.signedSymPiece (ceGrading L)) with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | @homogeneous _ u =>
    refine (TauCeti.SignedSym.homogeneous_induction (ceGrading L)
      (P := fun q c ↦
        c ∈ TauCeti.signedSymPiece (ceGrading L) q ∧ ceD L hfin c = ceD1 L c + ceD2 L hfin c)
      ⟨SetLike.GradedOne.one_mem, by
        simp only [ceD, ceD1, ceD2, TauCeti.SignedSym.liftDerivation_one, add_zero]⟩
      (fun _ x hx ↦ ⟨TauCeti.generator_mem_signedSymPiece _ hx, by
        simp only [ceD, ceD1, ceD2, TauCeti.SignedSym.liftDerivation_generator, ceGenDiff,
          LinearMap.add_apply]⟩)
      (fun q _ u₁ u₂ hu₁ hu₂ ↦ ⟨SetLike.mul_mem_graded hu₁.1 hu₂.1, by
        simp only [ceD, ceD1, ceD2, TauCeti.SignedSym.liftDerivation_mul _ _ hu₁.1]
        rw [hu₁.2, hu₂.2, add_mul, mul_add, smul_add]; abel⟩)
      (fun _ ↦ ⟨zero_mem _, by simp⟩)
      (fun _ _ _ hu₁ hu₂ ↦ ⟨add_mem hu₁.1 hu₂.1, by
        rw [map_add, map_add, map_add, hu₁.2, hu₂.2]; abel⟩)
      (fun _ r _ hu₁ ↦ ⟨Submodule.smul_mem _ r hu₁.1, by
        rw [map_smul, map_smul, map_smul, hu₁.2, smul_add]⟩)
      u.2).2
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

private theorem ceD1_gen (L : DGLieAlgebra K) (k : PosHomDeg)
    (α : Module.Dual K (L.homPiece k.1)) :
    ceD1 L (ceGenIn L k α) = -ceGenIn L ⟨k.1 + 1, by omega⟩ (α.comp (diffRestrict L k.1)) := by
  change TauCeti.SignedSym.liftDerivation (ceLinearDiff L) (isHomogeneous_ceLinearDiff L)
    (uzpow_one (-1))
    (TauCeti.SignedSym.generator (ceGrading L)
      (DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) k α)) = _
  rw [TauCeti.SignedSym.liftDerivation_generator, ceLinearDiff_lof]

private theorem ceD2_gen (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) (k : PosHomDeg)
    (α : Module.Dual K (L.homPiece k.1)) :
    ceD2 L hfin (ceGenIn L k α) = ceQuadDiffPiece L hfin k α := by
  change TauCeti.SignedSym.liftDerivation (ceQuadDiff L hfin) (isHomogeneous_ceQuadDiff L hfin)
    (uzpow_one (-1))
    (TauCeti.SignedSym.generator (ceGrading L)
      (DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) k α)) = _
  rw [TauCeti.SignedSym.liftDerivation_generator]
  dsimp only [ceQuadDiff]
  rw [DirectSum.toModule_lof]

private theorem ceD1_sq_gen (L : DGLieAlgebra K) (k : PosHomDeg)
    (α : Module.Dual K (L.homPiece k.1)) :
    ceD1 L (ceD1 L (ceGenIn L k α)) = 0 := by
  rw [ceD1_gen, map_neg, ceD1_gen, neg_neg, LinearMap.comp_assoc,
    diffRestrict_comp_diffRestrict, LinearMap.comp_zero, map_zero]

private theorem ceGenIn_dual_expand (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (m : ℕ) (hm : 1 ≤ m) (f : Module.Dual K (L.homPiece m)) :
    ceGenIn L ⟨m, hm⟩ f =
      ∑ i : ceFinIdx L m, f (ceBasis L hfin m i) •
        ceGenIn L ⟨m, hm⟩ ((ceBasis L hfin m).dualBasis i) := by
  have hf : f = ∑ i : ceFinIdx L m,
      f (ceBasis L hfin m i) • (ceBasis L hfin m).dualBasis i := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.dualBasis_apply,
      smul_eq_mul, mul_comm (f _)]
    conv_lhs => rw [← (ceBasis L hfin m).sum_repr x]
    rw [map_sum]; simp only [map_smul, smul_eq_mul]
  conv_lhs => rw [hf]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

private theorem ceD1_ceIdxGen (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) {k : ℕ}
    (u : ceIdx L k) :
    ceD1 L (ceIdxGen L hfin u) =
      -∑ w : ceIdx L (k + 1),
        (((ceBasis L hfin u.1.1).dualBasis u.2)
          (L.homProj u.1.1 (L.diff (ceIdxVec L hfin w)))) •
          ceIdxGen L hfin w := by
  have hu1 : 1 ≤ u.1.1 := (Finset.mem_Icc.mp u.1.2).1
  have huk : u.1.1 ≤ k := (Finset.mem_Icc.mp u.1.2).2
  rw [ceIdxGen, ceD1_gen, ceGenIn_dual_expand L hfin (u.1.1 + 1) (by omega)]
  congr 1
  rw [Fintype.sum_sigma]
  let a₀ : Finset.Icc 1 (k + 1) := ⟨u.1.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [Finset.sum_eq_single a₀]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    change (((ceBasis L hfin u.1.1).dualBasis u.2)
      (diffRestrict L u.1.1 (ceBasis L hfin (u.1.1 + 1) i))) = _
    have hmem : L.diff (ceBasis L hfin (u.1.1 + 1) i).1 ∈ L.homPiece u.1.1 :=
      (diffRestrict L u.1.1 (ceBasis L hfin (u.1.1 + 1) i)).2
    rw [L.homProj_of_mem_same hmem]; rfl
  · intro a _ hane
    have hval_ne : a.1 ≠ u.1.1 + 1 := fun h ↦ hane (Subtype.ext h)
    have hne_deg : -((a.1 : ℤ)) + 1 ≠ -(u.1.1 : ℤ) := by omega
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdu : L.diff (ceBasis L hfin a.1 i).1 ∈ L.grading.piece (-(a.1 : ℤ) + 1) :=
      L.isDGLie.map_mem (ceBasis L hfin a.1 i).2
    change (((ceBasis L hfin u.1.1).dualBasis u.2)
      (L.homProj u.1.1 (L.diff (ceBasis L hfin a.1 i).1))) • _ = 0
    rw [L.homProj_of_mem_ne hne_deg hdu, map_zero, zero_smul]
  · intro hnot; exact absurd (Finset.mem_univ a₀) hnot

private theorem ce_d1_d2_add_d2_d1_gen (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (k : PosHomDeg) (α : Module.Dual K (L.homPiece k.1)) :
    ceD1 L (ceD2 L hfin (ceGenIn L k α)) + ceD2 L hfin (ceD1 L (ceGenIn L k α)) = 0 := by
  let N := k.1 + 1
  rw [ceD2_gen, ceQuadDiffPiece_sigma L hfin k (le_refl k.1) α,
    ceD1_gen, map_neg, ceD2_gen,
    ceQuadDiffPiece_sigma L hfin ⟨N, by omega⟩ (le_refl N) _]
  have hd₁_uv : ∀ (u v : ceIdx L k.1),
      ceD1 L ((ceQuadSign K u.1.1 *
        α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
        (ceIdxGen L hfin u * ceIdxGen L hfin v)) =
      (∑ w : ceIdx L N,
        (-(ceQuadSign K u.1.1) *
          (((ceBasis L hfin u.1.1).dualBasis u.2)
            (L.homProj u.1.1 (L.diff (ceIdxVec L hfin w)))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
          (ceIdxGen L hfin w * ceIdxGen L hfin v)) +
      (∑ w' : ceIdx L N,
        ((ceQuadSign K u.1.1 * (-1 : K) ^ u.1.1) *
          (((ceBasis L hfin v.1.1).dualBasis v.2)
            (L.homProj v.1.1 (L.diff (ceIdxVec L hfin w')))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
          (ceIdxGen L hfin u * ceIdxGen L hfin w')) := by
    intro u v
    rw [map_smul, TauCeti.SignedSym.liftDerivation_mul _ _ (ceIdxGen_mem L hfin u)]
    change (ceQuadSign K u.1.1 * α _) •
      (ceD1 L (ceIdxGen L hfin u) * ceIdxGen L hfin v +
        (((u.1.1 : ℤ) + 1).negOnePow : Units ℤ) •
          (ceIdxGen L hfin u * ceD1 L (ceIdxGen L hfin v))) = _
    have hpow_u : ((((u.1.1 : ℤ) + 1).negOnePow : ℤ) : K) = -((-1 : K) ^ u.1.1) := by
      simpa [pow_succ] using negOnePow_natCast_eq_pow (K := K) (u.1.1 + 1)
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, hpow_u,
      ceD1_ceIdxGen L hfin u, ceD1_ceIdxGen L hfin v,
      neg_mul, Finset.sum_mul, mul_neg, smul_neg, neg_smul, neg_neg, Finset.mul_sum,
      Finset.smul_sum, smul_add, smul_neg, ← neg_smul, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [smul_mul_assoc, smul_smul]; ring_nf
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [mul_smul_comm, smul_smul, smul_smul]; ring_nf
  rw [map_sum]
  simp_rw [map_sum, hd₁_uv, Finset.sum_add_distrib]
  have hleft :
      (∑ u : ceIdx L k.1, ∑ v : ceIdx L k.1, ∑ w : ceIdx L N,
        (-(ceQuadSign K u.1.1) *
          (((ceBasis L hfin u.1.1).dualBasis u.2)
            (L.homProj u.1.1 (L.diff (ceIdxVec L hfin w)))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
          (ceIdxGen L hfin w * ceIdxGen L hfin v)) =
      ∑ w : ceIdx L N, ∑ w' : ceIdx L N,
        (ceQuadSign K w.1.1 *
          α (L.homProj k.1 (L.bracket (L.diff (ceIdxVec L hfin w)) (ceIdxVec L hfin w')))) •
          (ceIdxGen L hfin w * ceIdxGen L hfin w') := by
    rw [Finset.sum_comm]
    trans (∑ v : ceIdx L k.1, ∑ w : ceIdx L N,
      (ceQuadSign K w.1.1 *
        α (L.homProj k.1 (L.bracket (L.diff (ceIdxVec L hfin w)) (ceIdxVec L hfin v)))) •
        (ceIdxGen L hfin w * ceIdxGen L hfin v))
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1
      have hw1 : 1 ≤ w.1.1 := (Finset.mem_Icc.mp w.1.2).1
      have hwN : w.1.1 ≤ k.1 + 1 := (Finset.mem_Icc.mp w.1.2).2
      have hdw_mem : L.diff (ceIdxVec L hfin w) ∈ L.homPiece (w.1.1 - 1) := by
        change L.diff (ceIdxVec L hfin w) ∈ L.grading.piece (-((w.1.1 - 1 : ℕ) : ℤ))
        have hdeg : -(w.1.1 : ℤ) + 1 = -((w.1.1 - 1 : ℕ) : ℤ) := by omega
        exact hdeg ▸ L.isDGLie.map_mem (ceIdxVec_mem L hfin w)
      let φ₁ : L.Carrier →ₗ[K] K :=
        (α.comp (L.homProj k.1)).comp (L.bracket.flip (ceIdxVec L hfin v))
      have hsum1 := sum_ceIdx_homProj L hfin k.1 (w.1.1 - 1) hdw_mem
        (fun p ↦ -(ceQuadSign K p)) φ₁ (fun h ↦ absurd h (by omega))
      refine hsum1.trans ?_
      rcases eq_or_lt_of_le hw1 with hw_eq1 | hw_gt1
      · have hdw0 : L.diff (ceIdxVec L hfin w) = 0 := by
          have h0 : w.1.1 - 1 = 0 := by omega
          rw [h0] at hdw_mem
          exact eq_zero_of_mem_bot L.homPiece_zero hdw_mem
        change -(ceQuadSign K (w.1.1 - 1)) *
            α (L.homProj k.1 (L.bracket (L.diff (ceIdxVec L hfin w)) (ceIdxVec L hfin v))) = _
        simp [hdw0]
      · have hsign : -(ceQuadSign K (w.1.1 - 1)) = ceQuadSign K w.1.1 := by
          have hsucc : w.1.1 = (w.1.1 - 1) + 1 := by omega
          conv_rhs => rw [hsucc]
          simp [ceQuadSign, pow_succ]
        rw [hsign]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact sum_ceIdx_extend_right L
        (fun a ha1 _ j ↦
          (ceQuadSign K w.1.1 *
            α (L.homProj k.1 (L.bracket (L.diff (ceIdxVec L hfin w)) (ceBasis L hfin a j).1))) •
            (ceIdxGen L hfin w * ceGenIn L ⟨a, ha1⟩ ((ceBasis L hfin a).dualBasis j)))
        (fun j ↦ by
          have hw1 : 1 ≤ w.1.1 := (Finset.mem_Icc.mp w.1.2).1
          rcases eq_or_lt_of_le hw1 with hw_eq1 | hw_gt1
          · have hdw_mem : L.diff (ceIdxVec L hfin w) ∈ L.homPiece 0 := by
              change L.diff (ceIdxVec L hfin w) ∈ L.grading.piece (-(0 : ℤ))
              have hdeg : -(w.1.1 : ℤ) + 1 = -(0 : ℤ) := by omega
              exact hdeg ▸ L.isDGLie.map_mem (ceIdxVec_mem L hfin w)
            rw [eq_zero_of_mem_bot L.homPiece_zero hdw_mem, map_zero, LinearMap.zero_apply,
              map_zero, map_zero, mul_zero, zero_smul]
          · have hdw_mem : L.diff (ceIdxVec L hfin w) ∈ L.grading.piece (-(w.1.1 : ℤ) + 1) :=
              L.isDGLie.map_mem (ceIdxVec_mem L hfin w)
            have hbr_mem : L.bracket (L.diff (ceIdxVec L hfin w))
                (ceBasis L hfin (k.1 + 1) j).1 ∈
                L.grading.piece ((-(w.1.1 : ℤ) + 1) + -((k.1 + 1 : ℕ) : ℤ) + 0) :=
              L.isDGLie.bracket_mem hdw_mem (ceBasis L hfin (k.1 + 1) j).2
            rw [L.homProj_of_mem_ne (by omega) hbr_mem, map_zero, mul_zero, zero_smul])
  have hright :
      (∑ u : ceIdx L k.1, ∑ v : ceIdx L k.1, ∑ w' : ceIdx L N,
        ((ceQuadSign K u.1.1 * (-1 : K) ^ u.1.1) *
          (((ceBasis L hfin v.1.1).dualBasis v.2)
            (L.homProj v.1.1 (L.diff (ceIdxVec L hfin w')))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) •
          (ceIdxGen L hfin u * ceIdxGen L hfin w')) =
      ∑ w : ceIdx L N, ∑ w' : ceIdx L N,
        ((ceQuadSign K w.1.1 * (-1 : K) ^ w.1.1) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w) (L.diff (ceIdxVec L hfin w'))))) •
          (ceIdxGen L hfin w * ceIdxGen L hfin w') := by
    refine (Eq.trans (b := ∑ u : ceIdx L k.1, ∑ w' : ceIdx L N,
        ((ceQuadSign K u.1.1 * (-1 : K) ^ u.1.1) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u) (L.diff (ceIdxVec L hfin w'))))) •
          (ceIdxGen L hfin u * ceIdxGen L hfin w'))
      (Finset.sum_congr rfl fun u _ ↦ ?_) ?_)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1
      have hwN : w'.1.1 ≤ k.1 + 1 := (Finset.mem_Icc.mp w'.1.2).2
      have hw1 : 1 ≤ w'.1.1 := (Finset.mem_Icc.mp w'.1.2).1
      have hdw_mem : L.diff (ceIdxVec L hfin w') ∈ L.homPiece (w'.1.1 - 1) := by
        change L.diff (ceIdxVec L hfin w') ∈ L.grading.piece (-((w'.1.1 - 1 : ℕ) : ℤ))
        have hdeg : -(w'.1.1 : ℤ) + 1 = -((w'.1.1 - 1 : ℕ) : ℤ) := by omega
        exact hdeg ▸ L.isDGLie.map_mem (ceIdxVec_mem L hfin w')
      let φ₂ : L.Carrier →ₗ[K] K :=
        (α.comp (L.homProj k.1)).comp (L.bracket (ceIdxVec L hfin u))
      exact sum_ceIdx_homProj L hfin k.1 (w'.1.1 - 1) hdw_mem
        (fun _ ↦ ceQuadSign K u.1.1 * (-1 : K) ^ u.1.1) φ₂ (fun h ↦ absurd h (by omega))
    · exact sum_ceIdx_extend_right L
        (fun a ha1 _ i ↦ ∑ w' : ceIdx L N,
          ((ceQuadSign K a * (-1 : K) ^ a) *
            α (L.homProj k.1 (L.bracket (ceBasis L hfin a i).1 (L.diff (ceIdxVec L hfin w'))))) •
            (ceGenIn L ⟨a, ha1⟩ ((ceBasis L hfin a).dualBasis i) * ceIdxGen L hfin w'))
        (fun i ↦ Finset.sum_eq_zero fun w' _ ↦ by
          have hw1 : 1 ≤ w'.1.1 := (Finset.mem_Icc.mp w'.1.2).1
          rcases eq_or_lt_of_le hw1 with hw_eq1 | hw_gt1
          · have hdw_mem : L.diff (ceIdxVec L hfin w') ∈ L.homPiece 0 := by
              change L.diff (ceIdxVec L hfin w') ∈ L.grading.piece (-(0 : ℤ))
              have hdeg : -(w'.1.1 : ℤ) + 1 = -(0 : ℤ) := by omega
              exact hdeg ▸ L.isDGLie.map_mem (ceIdxVec_mem L hfin w')
            rw [eq_zero_of_mem_bot L.homPiece_zero hdw_mem, map_zero, map_zero, map_zero,
              mul_zero, zero_smul]
          · have hdw_mem : L.diff (ceIdxVec L hfin w') ∈ L.grading.piece (-(w'.1.1 : ℤ) + 1) :=
              L.isDGLie.map_mem (ceIdxVec_mem L hfin w')
            have hbr_mem : L.bracket (ceBasis L hfin (k.1 + 1) i).1
                (L.diff (ceIdxVec L hfin w')) ∈
                L.grading.piece (-((k.1 + 1 : ℕ) : ℤ) + (-(w'.1.1 : ℤ) + 1) + 0) :=
              L.isDGLie.bracket_mem (ceBasis L hfin (k.1 + 1) i).2 hdw_mem
            rw [L.homProj_of_mem_ne (by omega) hbr_mem, map_zero, mul_zero, zero_smul])
  rw [hleft, hright, ← Finset.sum_add_distrib, add_neg_eq_zero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [← add_smul]
  congr 1
  change _ = ceQuadSign K w.1.1 *
    α (diffRestrict L k.1 (L.homProj (k.1 + 1)
      (L.bracket (ceIdxVec L hfin w) (ceIdxVec L hfin w'))))
  rw [diffRestrict_comp_homProj,
    L.isDGLie.leibniz (ceIdxVec_mem L hfin w) (ceIdxVec L hfin w')]
  have hpow_w : (((-(w.1.1 : ℤ) + 0).negOnePow : ℤ) : K) = (-1 : K) ^ w.1.1 := by
    rw [add_zero]; exact negOnePow_neg_natCast_eq_pow w.1.1
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, hpow_w, map_add, map_smul, map_add, map_smul,
    smul_eq_mul]
  ring

private theorem ce_cubic_jacobi_sum_zero [CharZero K] (L : DGLieAlgebra K)
    (hfin : IsFiniteTypeDGLA L) (k : PosHomDeg) (α : Module.Dual K (L.homPiece k.1)) :
    (∑ u : ceIdx L k.1, ∑ v : ceIdx L k.1, ∑ w : ceIdx L k.1,
      ((-1 : K) ^ v.1.1 *
        α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
          (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) •
        (ceIdxGen L hfin u * (ceIdxGen L hfin v * ceIdxGen L hfin w))) = 0 := by
  let J := ceIdx L k.1
  let term : J → J → J → TauCeti.SignedSym (ceGrading L) := fun u v w ↦
    ((-1 : K) ^ v.1.1 *
      α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
        (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) •
      (ceIdxGen L hfin u * (ceIdxGen L hfin v * ceIdxGen L hfin w))
  let S := ∑ u : J, ∑ v : J, ∑ w : J, term u v w
  have hcyc : ∀ f : J → J → J → TauCeti.SignedSym (ceGrading L),
      (∑ u : J, ∑ v : J, ∑ w : J, f u v w) =
        ∑ u : J, ∑ v : J, ∑ w : J, f v w u := fun f ↦ by
    have hinner : ∀ u : J,
        (∑ v : J, ∑ w : J, f u v w) = ∑ w : J, ∑ v : J, f u v w :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  have h3S : (3 : K) • S =
      ∑ u : J, ∑ v : J, ∑ w : J, (term u v w + term v w u + term w u v) := by
    have hthree_eq : (3 : K) = 1 + 1 + 1 := by norm_num
    rw [hthree_eq, add_smul, add_smul, one_smul]
    dsimp only [S]
    conv_lhs =>
      arg 1
      arg 2
      rw [hcyc term]
    conv_lhs =>
      arg 2
      rw [hcyc term, hcyc (fun u v w ↦ term v w u)]
    simp_rw [← Finset.sum_add_distrib]
  have h3S_zero : (3 : K) • S = 0 := by
    rw [h3S]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
      Finset.sum_eq_zero fun w _ ↦ ?_
    have hjac := L.isDGLie.jacobi_cyclic
      (ceIdxVec_mem L hfin u) (ceIdxVec_mem L hfin v) (ceIdxVec_mem L hfin w)
    have hp1 : (((-(u.1.1 : ℤ) + 0) * (-(w.1.1 : ℤ) + 0)).negOnePow : ℤ) =
        (((u.1.1 * w.1.1 : ℕ) : ℤ).negOnePow : ℤ) := by
      congr 2; push_cast; ring
    have hp2 : (((-(v.1.1 : ℤ) + 0) * (-(u.1.1 : ℤ) + 0)).negOnePow : ℤ) =
        (((u.1.1 * v.1.1 : ℕ) : ℤ).negOnePow : ℤ) := by
      congr 2; push_cast; ring
    have hp3 : (((-(w.1.1 : ℤ) + 0) * (-(v.1.1 : ℤ) + 0)).negOnePow : ℤ) =
        (((v.1.1 * w.1.1 : ℕ) : ℤ).negOnePow : ℤ) := by
      congr 2; push_cast; ring
    have hjac_K :
        (-1 : K) ^ (u.1.1 * w.1.1) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
            (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w)))) +
        (-1 : K) ^ (u.1.1 * v.1.1) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin v)
            (L.bracket (ceIdxVec L hfin w) (ceIdxVec L hfin u)))) +
        (-1 : K) ^ (v.1.1 * w.1.1) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
            (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) = 0 := by
      have happly := congrArg (α.comp (L.homProj k.1)) hjac
      rw [map_zero, map_add, map_add] at happly
      simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul K, hp1, hp2, hp3,
        negOnePow_natCast_eq_pow, map_smul, LinearMap.comp_apply, smul_eq_mul] at happly
      exact happly
    have hvw_mem : ceIdxGen L hfin v * ceIdxGen L hfin w ∈
        TauCeti.signedSymPiece (ceGrading L) (((v.1.1 : ℤ) + 1) + ((w.1.1 : ℤ) + 1)) :=
      SetLike.mul_mem_graded (ceIdxGen_mem L hfin v) (ceIdxGen_mem L hfin w)
    have huv_mem : ceIdxGen L hfin u * ceIdxGen L hfin v ∈
        TauCeti.signedSymPiece (ceGrading L) (((u.1.1 : ℤ) + 1) + ((v.1.1 : ℤ) + 1)) :=
      SetLike.mul_mem_graded (ceIdxGen_mem L hfin u) (ceIdxGen_mem L hfin v)
    have hswap1 : ceIdxGen L hfin v * (ceIdxGen L hfin w * ceIdxGen L hfin u) =
        ((-1 : K) ^ ((v.1.1 + w.1.1 + 2) * (u.1.1 + 1))) •
          (ceIdxGen L hfin u * (ceIdxGen L hfin v * ceIdxGen L hfin w)) := by
      rw [← mul_assoc (ceIdxGen L hfin v),
        TauCeti.SignedSym.mul_eq_uzpow_smul_mul (ceGrading L) hvw_mem
          (ceIdxGen_mem L hfin u),
        ← Int.negOnePow_def, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
      have heq_int : (((v.1.1 : ℤ) + 1) + ((w.1.1 : ℤ) + 1)) * ((u.1.1 : ℤ) + 1) =
          (((v.1.1 + w.1.1 + 2) * (u.1.1 + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [heq_int, negOnePow_natCast_eq_pow]
    have hswap2 : ceIdxGen L hfin w * (ceIdxGen L hfin u * ceIdxGen L hfin v) =
        ((-1 : K) ^ ((w.1.1 + 1) * (u.1.1 + v.1.1 + 2))) •
          (ceIdxGen L hfin u * (ceIdxGen L hfin v * ceIdxGen L hfin w)) := by
      rw [TauCeti.SignedSym.mul_eq_uzpow_smul_mul (ceGrading L)
          (ceIdxGen_mem L hfin w) huv_mem, mul_assoc,
        ← Int.negOnePow_def, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
      have heq_int : ((w.1.1 : ℤ) + 1) * (((u.1.1 : ℤ) + 1) + ((v.1.1 : ℤ) + 1)) =
          (((w.1.1 + 1) * (u.1.1 + v.1.1 + 2) : ℕ) : ℤ) := by push_cast; ring
      rw [heq_int, negOnePow_natCast_eq_pow]
    dsimp only [term]
    rw [hswap1, hswap2, smul_smul, smul_smul, ← add_smul, ← add_smul]
    have hs1 : (-1 : K) ^ (u.1.1 * w.1.1 + v.1.1) * (-1 : K) ^ (u.1.1 * w.1.1) =
        (-1 : K) ^ v.1.1 := by
      have he : (u.1.1 * w.1.1 + v.1.1) + u.1.1 * w.1.1 =
          v.1.1 + 2 * (u.1.1 * w.1.1) := by ring
      rw [← pow_add, he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hs2 : (-1 : K) ^ w.1.1 * (-1 : K) ^ ((v.1.1 + w.1.1 + 2) * (u.1.1 + 1)) =
        (-1 : K) ^ (u.1.1 * w.1.1 + v.1.1) * (-1 : K) ^ (u.1.1 * v.1.1) := by
      have he : w.1.1 + (v.1.1 + w.1.1 + 2) * (u.1.1 + 1) =
          (u.1.1 * w.1.1 + v.1.1) + u.1.1 * v.1.1 + 2 * (w.1.1 + u.1.1 + 1) := by ring
      rw [← pow_add, ← pow_add, he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have hs3 : (-1 : K) ^ u.1.1 * (-1 : K) ^ ((w.1.1 + 1) * (u.1.1 + v.1.1 + 2)) =
        (-1 : K) ^ (u.1.1 * w.1.1 + v.1.1) * (-1 : K) ^ (v.1.1 * w.1.1) := by
      have he : u.1.1 + (w.1.1 + 1) * (u.1.1 + v.1.1 + 2) =
          (u.1.1 * w.1.1 + v.1.1) + v.1.1 * w.1.1 + 2 * (w.1.1 + u.1.1 + 1) := by ring
      rw [← pow_add, ← pow_add, he, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    let A₁ : K := α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
      (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))
    let A₂ : K := α (L.homProj k.1 (L.bracket (ceIdxVec L hfin v)
      (L.bracket (ceIdxVec L hfin w) (ceIdxVec L hfin u))))
    let A₃ : K := α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
      (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))
    have hjac_A : (-1 : K) ^ (u.1.1 * w.1.1) * A₁ + (-1 : K) ^ (u.1.1 * v.1.1) * A₂ +
        (-1 : K) ^ (v.1.1 * w.1.1) * A₃ = 0 := hjac_K
    have hscalar0 :
        (-1 : K) ^ v.1.1 * A₁ +
        (-1 : K) ^ w.1.1 * A₂ * (-1 : K) ^ ((v.1.1 + w.1.1 + 2) * (u.1.1 + 1)) +
        (-1 : K) ^ u.1.1 * A₃ * (-1 : K) ^ ((w.1.1 + 1) * (u.1.1 + v.1.1 + 2)) = 0 := by
      calc (-1 : K) ^ v.1.1 * A₁ +
            (-1 : K) ^ w.1.1 * A₂ * (-1 : K) ^ ((v.1.1 + w.1.1 + 2) * (u.1.1 + 1)) +
            (-1 : K) ^ u.1.1 * A₃ * (-1 : K) ^ ((w.1.1 + 1) * (u.1.1 + v.1.1 + 2))
          = ((-1 : K) ^ v.1.1) * A₁ +
              ((-1 : K) ^ w.1.1 * (-1 : K) ^ ((v.1.1 + w.1.1 + 2) * (u.1.1 + 1))) * A₂ +
              ((-1 : K) ^ u.1.1 * (-1 : K) ^ ((w.1.1 + 1) * (u.1.1 + v.1.1 + 2))) * A₃ := by ring
        _ = (-1 : K) ^ (u.1.1 * w.1.1 + v.1.1) *
              ((-1 : K) ^ (u.1.1 * w.1.1) * A₁ + (-1 : K) ^ (u.1.1 * v.1.1) * A₂ +
                (-1 : K) ^ (v.1.1 * w.1.1) * A₃) := by
            rw [← hs1, hs2, hs3]; ring
        _ = 0 := by rw [hjac_A, mul_zero]
    rw [hscalar0, zero_smul]
  exact (smul_eq_zero.mp h3S_zero).resolve_left (OfNat.ofNat_ne_zero 3)

private theorem ce_d2_sq_gen [CharZero K] (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (k : PosHomDeg) (α : Module.Dual K (L.homPiece k.1)) :
    ceD2 L hfin (ceD2 L hfin (ceGenIn L k α)) = 0 := by
  let J := ceIdx L k.1
  have hd₂_J : ∀ p : J,
      ceD2 L hfin (ceIdxGen L hfin p) =
        ∑ u : J, ∑ v : J,
          (ceQuadSign K u.1.1 *
            (((ceBasis L hfin p.1.1).dualBasis p.2)
              (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) •
            (ceIdxGen L hfin u * ceIdxGen L hfin v) := fun p ↦ by
    rw [ceIdxGen, ceD2_gen,
      ceQuadDiffPiece_sigma L hfin ⟨p.1.1, (Finset.mem_Icc.mp p.1.2).1⟩
        (Finset.mem_Icc.mp p.1.2).2 ((ceBasis L hfin p.1.1).dualBasis p.2)]
  rw [ceD2_gen, ceQuadDiffPiece_sigma L hfin k (le_refl k.1) α, map_sum]
  have hd₂_pq : ∀ p q : J,
      ceD2 L hfin ((ceQuadSign K p.1.1 *
        α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q)))) •
        (ceIdxGen L hfin p * ceIdxGen L hfin q)) =
      (∑ u : J, ∑ v : J,
        ((ceQuadSign K p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2)
            (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q))) *
          ceQuadSign K u.1.1) •
          ((ceIdxGen L hfin u * ceIdxGen L hfin v) * ceIdxGen L hfin q)) +
      (∑ v : J, ∑ w : J,
        ((1 * (((ceBasis L hfin q.1.1).dualBasis q.2)
            (L.homProj q.1.1 (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q))) *
          (ceQuadSign K p.1.1 * (-((-1 : K) ^ p.1.1)) * ceQuadSign K v.1.1)) •
          (ceIdxGen L hfin p * (ceIdxGen L hfin v * ceIdxGen L hfin w))) := by
    intro p q
    rw [map_smul, TauCeti.SignedSym.liftDerivation_mul _ _ (ceIdxGen_mem L hfin p)]
    change (ceQuadSign K p.1.1 * α _) •
      (ceD2 L hfin (ceIdxGen L hfin p) * ceIdxGen L hfin q +
        (((p.1.1 : ℤ) + 1).negOnePow : Units ℤ) •
          (ceIdxGen L hfin p * ceD2 L hfin (ceIdxGen L hfin q))) = _
    have hpow_p : ((((p.1.1 : ℤ) + 1).negOnePow : ℤ) : K) = -((-1 : K) ^ p.1.1) := by
      simpa [pow_succ] using negOnePow_natCast_eq_pow (K := K) (p.1.1 + 1)
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K, hpow_p, hd₂_J p, hd₂_J q,
      Finset.sum_mul, Finset.mul_sum, smul_add, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [smul_mul_assoc, smul_smul]; ring_nf
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [mul_smul_comm, smul_smul, smul_smul]; ring_nf
  simp_rw [map_sum, hd₂_pq, Finset.sum_add_distrib]
  let S : TauCeti.SignedSym (ceGrading L) :=
    ∑ u : J, ∑ v : J, ∑ w : J,
      ((-1 : K) ^ v.1.1 *
        α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
          (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) •
        (ceIdxGen L hfin u * (ceIdxGen L hfin v * ceIdxGen L hfin w))
  have hfour : (2 : K)⁻¹ * (2 : K)⁻¹ = (4 : K)⁻¹ := by rw [← mul_inv]; norm_num
  have hS1 :
      (∑ p : J, ∑ q : J, ∑ u : J, ∑ v : J,
        ((ceQuadSign K p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2)
            (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q))) *
          ceQuadSign K u.1.1) •
          ((ceIdxGen L hfin u * ceIdxGen L hfin v) * ceIdxGen L hfin q)) =
      (-(4 : K)⁻¹) • S := by
    rw [Finset.sum_comm]
    have h1 :
        (∑ q : J, ∑ p : J, ∑ u : J, ∑ v : J,
          ((ceQuadSign K p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2)
              (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) *
            α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q))) *
            ceQuadSign K u.1.1) •
            ((ceIdxGen L hfin u * ceIdxGen L hfin v) * ceIdxGen L hfin q)) =
        ∑ w : J, ∑ u : J, ∑ v : J,
          ((-(4 : K)⁻¹) *
            ((-1 : K) ^ u.1.1 *
              α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
                (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))))) •
            (ceIdxGen L hfin w * (ceIdxGen L hfin u * ceIdxGen L hfin v)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_smul]
      have hz_mem := ceIdxVec_bracket_mem L hfin u v
      let φL : L.Carrier →ₗ[K] K :=
        (α.comp (L.homProj k.1)).comp (L.bracket.flip (ceIdxVec L hfin w))
      have hsum_p :
          (∑ p : J,
            (ceQuadSign K p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2)
                (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) *
              φL (ceIdxVec L hfin p) * ceQuadSign K u.1.1) =
          ceQuadSign K (u.1.1 + v.1.1) *
            φL (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)) * ceQuadSign K u.1.1 := by
        rw [← Finset.sum_mul]
        congr 1
        exact sum_ceIdx_homProj L hfin k.1 (u.1.1 + v.1.1) hz_mem (ceQuadSign K) φL fun hgt ↦ by
          have hw1 : 1 ≤ w.1.1 := (Finset.mem_Icc.mp w.1.2).1
          have hbr3 : L.bracket (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))
              (ceIdxVec L hfin w) ∈
              L.grading.piece (-((u.1.1 + v.1.1 : ℕ) : ℤ) + -(w.1.1 : ℤ) + 0) :=
            L.isDGLie.bracket_mem hz_mem (ceIdxVec_mem L hfin w)
          change α (L.homProj k.1
            (L.bracket (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))
              (ceIdxVec L hfin w))) = 0
          rw [L.homProj_of_mem_ne (by omega) hbr3, map_zero]
      change (∑ p : J,
          (ceQuadSign K p.1.1 * (((ceBasis L hfin p.1.1).dualBasis p.2)
              (L.homProj p.1.1 (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) *
            φL (ceIdxVec L hfin p) * ceQuadSign K u.1.1) •
          ((ceIdxGen L hfin u * ceIdxGen L hfin v) * ceIdxGen L hfin w) = _
      rw [hsum_p]
      have hskew : L.bracket (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))
          (ceIdxVec L hfin w) =
          -(((-((w.1.1 : ℤ)) + 0) * (-((u.1.1 + v.1.1 : ℕ) : ℤ) + 0)).negOnePow •
            L.bracket (ceIdxVec L hfin w)
              (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))) :=
        L.isDGLie.skew (ceIdxVec_mem L hfin w) hz_mem
      have hpow_skew :
          ((((-((w.1.1 : ℤ)) + 0) * (-((u.1.1 + v.1.1 : ℕ) : ℤ) + 0)).negOnePow : ℤ) : K) =
            (-1 : K) ^ (w.1.1 * (u.1.1 + v.1.1)) := by
        have heq_int : (-((w.1.1 : ℤ)) + 0) * (-((u.1.1 + v.1.1 : ℕ) : ℤ) + 0) =
            ((w.1.1 * (u.1.1 + v.1.1) : ℕ) : ℤ) := by push_cast; ring
        rw [heq_int, negOnePow_natCast_eq_pow]
      have hbr_eval :
          φL (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)) =
          -((-1 : K) ^ (w.1.1 * (u.1.1 + v.1.1)) *
            α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
              (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) := by
        change α (L.homProj k.1
          (L.bracket (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))
            (ceIdxVec L hfin w))) = _
        rw [hskew, map_neg, map_neg, Units.smul_def, ← Int.cast_smul_eq_zsmul K, hpow_skew,
          map_smul, map_smul, smul_eq_mul]
      have huv_mem : ceIdxGen L hfin u * ceIdxGen L hfin v ∈
          TauCeti.signedSymPiece (ceGrading L) (((u.1.1 : ℤ) + 1) + ((v.1.1 : ℤ) + 1)) :=
        SetLike.mul_mem_graded (ceIdxGen_mem L hfin u) (ceIdxGen_mem L hfin v)
      have hkoszul := TauCeti.SignedSym.mul_eq_uzpow_smul_mul (ceGrading L)
        huv_mem (ceIdxGen_mem L hfin w)
      have hpow_koszul :
          ((((((u.1.1 : ℤ) + 1) + ((v.1.1 : ℤ) + 1)) * ((w.1.1 : ℤ) + 1)).negOnePow : ℤ) : K) =
            (-1 : K) ^ ((u.1.1 + v.1.1 + 2) * (w.1.1 + 1)) := by
        have heq_int : (((u.1.1 : ℤ) + 1) + ((v.1.1 : ℤ) + 1)) * ((w.1.1 : ℤ) + 1) =
            (((u.1.1 + v.1.1 + 2) * (w.1.1 + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [heq_int, negOnePow_natCast_eq_pow]
      rw [hbr_eval, hkoszul, ← Int.negOnePow_def, Units.smul_def, ← Int.cast_smul_eq_zsmul K,
        hpow_koszul, smul_smul]
      congr 1
      have hpar : (-1 : K) ^ (u.1.1 + v.1.1) * (-1 : K) ^ (w.1.1 * (u.1.1 + v.1.1)) *
          (-1 : K) ^ u.1.1 * (-1 : K) ^ ((u.1.1 + v.1.1 + 2) * (w.1.1 + 1)) =
          (-1 : K) ^ u.1.1 := by
        have hexp : (u.1.1 + v.1.1) + w.1.1 * (u.1.1 + v.1.1) + u.1.1 +
            (u.1.1 + v.1.1 + 2) * (w.1.1 + 1) =
            u.1.1 + 2 * (u.1.1 + v.1.1 + w.1.1 * (u.1.1 + v.1.1) + w.1.1 + 1) := by ring
        rw [← pow_add, ← pow_add, ← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc ceQuadSign K (u.1.1 + v.1.1) *
            (-((-1 : K) ^ (w.1.1 * (u.1.1 + v.1.1)) *
              α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
                (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))))) *
            ceQuadSign K u.1.1 *
            (-1 : K) ^ ((u.1.1 + v.1.1 + 2) * (w.1.1 + 1))
          = -((2 : K)⁻¹ * (2 : K)⁻¹) *
              ((-1 : K) ^ (u.1.1 + v.1.1) * (-1 : K) ^ (w.1.1 * (u.1.1 + v.1.1)) *
                (-1 : K) ^ u.1.1 * (-1 : K) ^ ((u.1.1 + v.1.1 + 2) * (w.1.1 + 1))) *
              α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
                (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v)))) := by
            dsimp only [ceQuadSign]; ring
        _ = (-(4 : K)⁻¹) *
              ((-1 : K) ^ u.1.1 *
                α (L.homProj k.1 (L.bracket (ceIdxVec L hfin w)
                  (L.bracket (ceIdxVec L hfin u) (ceIdxVec L hfin v))))) := by
            rw [hfour, hpar]; ring
    rw [h1]
    dsimp only [S]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ (smul_smul _ _ _).symm
  have hS2 :
      (∑ p : J, ∑ q : J, ∑ v : J, ∑ w : J,
        ((1 * (((ceBasis L hfin q.1.1).dualBasis q.2)
            (L.homProj q.1.1 (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) *
          α (L.homProj k.1 (L.bracket (ceIdxVec L hfin p) (ceIdxVec L hfin q))) *
          (ceQuadSign K p.1.1 * (-((-1 : K) ^ p.1.1)) * ceQuadSign K v.1.1)) •
          (ceIdxGen L hfin p * (ceIdxGen L hfin v * ceIdxGen L hfin w))) =
      (-(4 : K)⁻¹) • S := by
    dsimp only [S]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    have hz_mem := ceIdxVec_bracket_mem L hfin v w
    let φR : L.Carrier →ₗ[K] K :=
      (α.comp (L.homProj k.1)).comp (L.bracket (ceIdxVec L hfin u))
    have hsum_q :
        (∑ q : J,
          (1 * (((ceBasis L hfin q.1.1).dualBasis q.2)
              (L.homProj q.1.1 (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) *
            φR (ceIdxVec L hfin q) *
            (ceQuadSign K u.1.1 * (-((-1 : K) ^ u.1.1)) * ceQuadSign K v.1.1)) =
        1 * φR (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w)) *
          (ceQuadSign K u.1.1 * (-((-1 : K) ^ u.1.1)) * ceQuadSign K v.1.1) := by
      rw [← Finset.sum_mul]
      congr 1
      exact sum_ceIdx_homProj L hfin k.1 (v.1.1 + w.1.1) hz_mem (fun _ ↦ 1) φR fun hgt ↦ by
        have hu1 : 1 ≤ u.1.1 := (Finset.mem_Icc.mp u.1.2).1
        have hbr3 : L.bracket (ceIdxVec L hfin u)
            (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w)) ∈
            L.grading.piece (-(u.1.1 : ℤ) + -((v.1.1 + w.1.1 : ℕ) : ℤ) + 0) :=
          L.isDGLie.bracket_mem (ceIdxVec_mem L hfin u) hz_mem
        change α (L.homProj k.1
          (L.bracket (ceIdxVec L hfin u)
            (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w)))) = 0
        rw [L.homProj_of_mem_ne (by omega) hbr3, map_zero]
    change (∑ q : J,
        (1 * (((ceBasis L hfin q.1.1).dualBasis q.2)
            (L.homProj q.1.1 (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) *
          φR (ceIdxVec L hfin q) *
          (ceQuadSign K u.1.1 * (-((-1 : K) ^ u.1.1)) * ceQuadSign K v.1.1)) = _
    rw [hsum_q]
    have hpar_u : (-1 : K) ^ u.1.1 * (-1 : K) ^ u.1.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc 1 * φR (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w)) *
          (ceQuadSign K u.1.1 * (-((-1 : K) ^ u.1.1)) * ceQuadSign K v.1.1)
        = -((2 : K)⁻¹ * (2 : K)⁻¹) * ((-1 : K) ^ u.1.1 * (-1 : K) ^ u.1.1) *
            ((-1 : K) ^ v.1.1 * φR (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))) := by
          dsimp only [ceQuadSign]; ring
      _ = -(4 : K)⁻¹ *
            ((-1 : K) ^ v.1.1 *
              α (L.homProj k.1 (L.bracket (ceIdxVec L hfin u)
                (L.bracket (ceIdxVec L hfin v) (ceIdxVec L hfin w))))) := by
          rw [hfour, hpar_u]; dsimp only [φR, LinearMap.comp_apply]; ring
  rw [hS1, hS2]
  have hS0 : S = 0 := ce_cubic_jacobi_sum_zero L hfin k α
  rw [hS0, smul_zero, add_zero]

private theorem ce_isMinimal_iff (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    TauCeti.SignedSym.IsMinimalDifferential (ceGrading L) (ceGenDiff L hfin) ↔ L.diff = 0 := by
  rw [TauCeti.SignedSym.isMinimalDifferential_iff_decomposableSubmodule]
  refine ⟨fun hmin ↦ ?_, fun hdiff x ↦ ?_⟩
  · have hlin_zero : ∀ (m : ℕ) (hm : 1 ≤ m), diffRestrict L m = 0 := fun m hm ↦ by
      have hdual0 : ∀ α : Module.Dual K (L.homPiece m), α.comp (diffRestrict L m) = 0 :=
        fun α ↦ by
          let x₀ := DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) ⟨m, hm⟩ α
          have hmem_sum := hmin x₀
          rw [ceGenDiff, LinearMap.add_apply] at hmem_sum
          have hmem_lin : ceLinearDiff L x₀ ∈
              TauCeti.SignedSym.decomposableSubmodule (ceGrading L) :=
            (Submodule.add_mem_iff_left _ (ceQuadDiff_mem_decomposable L hfin x₀)).mp hmem_sum
          have hlr := ((TauCeti.SignedSym.mem_decomposableSubmodule_iff _).mp hmem_lin).2
          rw [ceLinearDiff_lof, map_neg, neg_eq_zero] at hlr
          dsimp only [ceGenIn, LinearMap.comp_apply] at hlr
          rw [TauCeti.SignedSym.linearRetract_generator] at hlr
          have hcomp := congrArg
            (DirectSum.component K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1))
              ⟨m + 1, by omega⟩) hlr
          simpa using hcomp
      ext y
      have hrepr : (ceBasis L hfin m).repr (diffRestrict L m y) = 0 := by
        ext i
        change (ceBasis L hfin m).coord i (diffRestrict L m y) = 0
        exact LinearMap.congr_fun (hdual0 ((ceBasis L hfin m).coord i)) y
      exact congrArg Subtype.val ((ceBasis L hfin m).repr.map_eq_zero_iff.mp hrepr)
    ext z
    rw [LinearMap.zero_apply]
    induction z using DirectSum.Decomposition.inductionOn L.grading.piece with
    | zero => rw [map_zero]
    | @homogeneous r u =>
      by_cases hr0 : 0 ≤ r
      · rw [eq_zero_of_mem_bot (L.piece_nonneg hr0) u.2, map_zero]
      · by_cases hr1 : r = -1
        · subst hr1
          have hdu : L.diff u.1 ∈ L.grading.piece 0 := by
            simpa using L.isDGLie.map_mem u.2
          exact eq_zero_of_mem_bot (L.piece_nonneg (le_refl 0)) hdu
        · let m : ℕ := (-r - 1).toNat
          have hm1 : 1 ≤ m := by omega
          have hr_eq : r = -((m + 1 : ℕ) : ℤ) := by omega
          have hu_mem : u.1 ∈ L.homPiece (m + 1) := by
            change u.1 ∈ L.grading.piece (-((m + 1 : ℕ) : ℤ))
            exact hr_eq ▸ u.2
          have hval : diffRestrict L m ⟨u.1, hu_mem⟩ = 0 := by rw [hlin_zero m hm1]; rfl
          exact congrArg Subtype.val hval
    | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  · rw [ceGenDiff, LinearMap.add_apply]
    refine add_mem ?_ (ceQuadDiff_mem_decomposable L hfin x)
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k α =>
      rw [← DirectSum.lof_eq_of K, ceLinearDiff_lof]
      have hrest0 : diffRestrict L k.1 = 0 := by ext y; simp [diffRestrict, hdiff]
      rw [hrest0, LinearMap.comp_zero, map_zero, neg_zero]
      exact zero_mem _
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- **Chevalley–Eilenberg Square-Zero and Minimality Theorem** (Quillen, 1969;
Félix–Halperin–Thomas, *Rational Homotopy Theory*, GTM 205, Proposition 23.1): for every
finite-type connected DGLA `L` over a characteristic-zero field `K`:
1. the Chevalley–Eilenberg derivation $d = d_1 + d_2$ on $\Lambda(sL)^\vee$ satisfies $d^2 = 0$;
2. `(ceGrading L, ceGenDiff L hfin)` is minimal ($d((sL)^\vee) \subseteq \Lambda^{\ge 2}(sL)^\vee$)
   if and only if the linear differential of `L` vanishes (`L.diff = 0`). -/
theorem chevalleyEilenberg_d_sq_eq_zero [CharZero K] (L : DGLieAlgebra K)
    (hfin : IsFiniteTypeDGLA L) :
    TauCeti.IsDGAlgebra (TauCeti.signedSymPiece (ceGrading L))
      (TauCeti.SignedSym.liftDerivation (ceGenDiff L hfin) (isHomogeneous_ceGenDiff L hfin)
        (uzpow_one (-1))) ∧
      (TauCeti.SignedSym.IsMinimalDifferential (ceGrading L) (ceGenDiff L hfin) ↔ L.diff = 0) := by
  refine ⟨(TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff
      (isHomogeneous_ceGenDiff L hfin)).mpr fun x ↦ ?_, ce_isMinimal_iff L hfin⟩
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of k α =>
    rw [← DirectSum.lof_eq_of K]
    have hd_gen : ceGenDiff L hfin
        (DirectSum.lof K PosHomDeg (fun j ↦ Module.Dual K (L.homPiece j.1)) k α) =
        ceD L hfin (ceGenIn L k α) := by
      change _ = TauCeti.SignedSym.liftDerivation (ceGenDiff L hfin)
        (isHomogeneous_ceGenDiff L hfin) (uzpow_one (-1))
        (TauCeti.SignedSym.generator (ceGrading L) _)
      rw [TauCeti.SignedSym.liftDerivation_generator]
    change ceD L hfin (ceGenDiff L hfin _) = 0
    rw [hd_gen, ceD_eq_add, ceD_eq_add, map_add, map_add, ceD1_sq_gen,
      ce_d2_sq_gen L hfin k α, zero_add, add_zero, ce_d1_d2_add_d2_d1_gen L hfin k α]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

end BasisProof

/-- The Chevalley–Eilenberg cochain CDGA $\mathcal{C}^*(L) = (\Lambda(sL)^\vee, d_1 + d_2)$ of a
finite-type connected DGLA `L` over a characteristic-zero field `K`. -/
def chevalleyEilenbergCdga [CharZero K] (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L) :
    CochainCDGA K where
  Carrier := TauCeti.SignedSym (ceGrading L)
  piece := TauCeti.signedSymPiece (ceGrading L)
  d := TauCeti.SignedSym.liftDerivation (ceGenDiff L hfin) (isHomogeneous_ceGenDiff L hfin)
    (uzpow_one (-1))
  isCommDG := ⟨(chevalleyEilenberg_d_sq_eq_zero L hfin).1,
    instIsGradedCommutativeSignedSymPiece (ceGrading L)⟩
  piece_neg _ hp :=
    TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg
      (fun _ hq ↦ ceGrading_piece_le_one L (by omega)) hp

/-- When the linear differential of `L` vanishes (`L.diff = 0`), the Chevalley–Eilenberg cochain
algebra $\mathcal{C}^*(L) = (\Lambda(sL)^\vee, d_2)$ is a minimal Sullivan algebra. -/
def chevalleyEilenbergMinimalAlgebra [CharZero K] (L : DGLieAlgebra K) (hfin : IsFiniteTypeDGLA L)
    (hdiff : L.diff = 0) : MinimalSullivanAlgebra K where
  Gen := ceGen L
  grading := ceGrading L
  piece_nonpos _ hp := ceGrading_piece_le_one L (by omega)
  δ := ceGenDiff L hfin
  isHomogeneous_δ := isHomogeneous_ceGenDiff L hfin
  isDG := (chevalleyEilenberg_d_sq_eq_zero L hfin).1
  isMinimal := (chevalleyEilenberg_d_sq_eq_zero L hfin).2.mpr hdiff
  isNilpotent := isSullivanNilpotent_of_piece_le_one_eq_bot (ceGrading L)
    (fun _ hp ↦ ceGrading_piece_le_one L hp) (isHomogeneous_ceGenDiff L hfin)
    ((chevalleyEilenberg_d_sq_eq_zero L hfin).2.mpr hdiff)

@[simp]
theorem chevalleyEilenbergMinimalAlgebra_toCDGA [CharZero K] (L : DGLieAlgebra K)
    (hfin : IsFiniteTypeDGLA L) (hdiff : L.diff = 0) :
    (chevalleyEilenbergMinimalAlgebra L hfin hdiff).toCDGA = chevalleyEilenbergCdga L hfin := rfl

end ChevalleyEilenberg

end RationalHomotopy
