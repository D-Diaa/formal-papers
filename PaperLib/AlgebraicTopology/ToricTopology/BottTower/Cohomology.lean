module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Borel–Hirzebruch Structure, Monomial Basis, and Functoriality of Bott Tower Cohomology

This module develops the structural algebra of the Borel–Hirzebruch cohomology ring $H^*(B_h; R)$
of an $h$-stage generalized Bott tower $B_h$ over any commutative ring $R$:
1. Stage truncation pullbacks $\iota_m : H^*(B_m; R) \to_{\mathrm{Alg}} H^*(B_h; R)$, base-stage
   Chern classes, the monic single-stage Borel–Hirzebruch polynomial $P_m(y) \in H^*(B_m; R)[y]$,
   the single-stage algebra equivalence $H^*(B_{m+1}; R) \simeq_R \mathrm{AdjoinRoot}(P_m)$,
   injectivity of all truncation pullbacks, and relative power-basis linear independence.
2. The canonical $R$-module monomial basis $\{ \prod_i x_i^{e_i} \mid 0 \le e_i \le n_i \}$ of
   $H^*(B_h; R)$, freeness and finiteness over $R$, grading characterization via vanishing of
   off-degree coordinates, the degree-$2$ coordinate functionals `h2Coord` and basis `h2Basis`,
   and the degree-$4$ quadratic coordinate functional `quadCoord`.
3. Single-fiber evaluation maps $H^*(B_h; R) \to_R R[t] / (t^{n_i + 1})$, power non-vanishing
   $z^{n_i} \neq 0$ over reduced rings, base change along ring homomorphisms $R \to+* S$
   (including $\mathbb{Z} \hookrightarrow \mathbb{Q}$ and $\mathbb{Z}$-triviality implying
   $R$-triviality), and graded cohomology isomorphisms induced by admissible stage permutations.

## Main declarations

- `PaperLib.AlgebraicTopology.GeneralizedBottTower.truncateCohomologyAlgHom`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.borelHirzebruchPoly`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.borelHirzebruchAlgEquiv`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.truncateCohomologyAlgHom_injective`:
  truncation pullbacks and single-stage Borel–Hirzebruch presentation.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.BottMonomialIndex`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottMonomial`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottMonomialBasis`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.mem_bottHomogeneousSubmodule_iff_coord_eq_zero`:
  canonical monomial basis and homogeneous degree characterization.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.h2Coord`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.h2Basis`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.quadCoord`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.bottCohomologyGen_sq_ne_zero`: degree-$2$ and
  degree-$4$ coordinate functionals.
- `PaperLib.AlgebraicTopology.GeneralizedBottTower.singleFiberEval`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.pow_fiberDim_ne_zero_of_h2Coord_ne_zero`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.mapScalarRingHom`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.IsZTrivial.isRingTrivial`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.permuteCohomologyAlgEquiv`,
  `PaperLib.AlgebraicTopology.GeneralizedBottTower.isRingTrivial_permute`: single-fiber
  evaluation, base change, and stage permutation functoriality.
-/

public section

namespace PaperLib.AlgebraicTopology

namespace GeneralizedBottTower

section TruncationAndBorelHirzebruch

variable {h : ℕ} (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- The augmentation $R$-algebra homomorphism $H^*(B_h; R) \to_{\mathrm{Alg}} R$ sending every
cohomology generator $x_i$ to $0$. -/
noncomputable def bottAugmentation : B.BottCohomologyRing R →ₐ[R] R :=
  B.bottCohomologyLift R (MvPolynomial.aeval (fun _ : Fin h ↦ (0 : R))) fun i ↦ by
    rw [stageRelationPoly_def, map_mul, MvPolynomial.aeval_X, zero_mul]

@[simp, grind =]
lemma bottAugmentation_mk (p : MvPolynomial (Fin h) R) :
    B.bottAugmentation R (B.bottCohomologyMk R p) = MvPolynomial.aeval (fun _ ↦ (0 : R)) p := by
  rfl

@[simp, grind =]
lemma bottAugmentation_gen (i : Fin h) : B.bottAugmentation R (B.bottCohomologyGen R i) = 0 := by
  rw [bottCohomologyGen_def, bottAugmentation_mk, MvPolynomial.aeval_X]

/-- Over a nontrivial coefficient ring $R$, the cohomology ring $H^*(B_h; R)$ is nontrivial. -/
instance instNontrivialBottCohomologyRing [Nontrivial R] : Nontrivial (B.BottCohomologyRing R) :=
  ⟨0, 1, fun h01 ↦ zero_ne_one (α := R) <| by
    simpa only [map_zero, map_one] using congr_arg (B.bottAugmentation R) h01⟩

private lemma rename_castLE_lineBundleRootPoly {m : ℕ} (hm : m ≤ h) (i : Fin m)
    (r : Fin (B.fiberDim (Fin.castLE hm i))) :
    MvPolynomial.rename (Fin.castLE hm) ((B.truncate m hm).lineBundleRootPoly R i r) =
      B.lineBundleRootPoly R (Fin.castLE hm i) r := by
  rw [lineBundleRootPoly_eq_sum_lt (B.truncate m hm) R i r,
    lineBundleRootPoly_eq_sum_lt B R (Fin.castLE hm i) r, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, MvPolynomial.rename_X, truncate_exponent]; rfl

private lemma rename_castLE_stageRelationPoly {m : ℕ} (hm : m ≤ h) (i : Fin m) :
    MvPolynomial.rename (Fin.castLE hm) ((B.truncate m hm).stageRelationPoly R i) =
      B.stageRelationPoly R (Fin.castLE hm i) := by
  rw [stageRelationPoly_def, stageRelationPoly_def, map_mul, MvPolynomial.rename_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [map_add, MvPolynomial.rename_X, rename_castLE_lineBundleRootPoly B R hm i r]

/-- The stage truncation pullback $R$-algebra homomorphism
$H^*(B_m; R) \to_{\mathrm{Alg}} H^*(B_h; R)$ ($m \le h$) sending $x_k \mapsto x_k$. -/
noncomputable def truncateCohomologyAlgHom {m : ℕ} (hm : m ≤ h) :
    (B.truncate m hm).BottCohomologyRing R →ₐ[R] B.BottCohomologyRing R :=
  (B.truncate m hm).bottCohomologyLift R
    ((B.bottCohomologyMk R).comp (MvPolynomial.rename (Fin.castLE hm))) fun i ↦ by
      rw [AlgHom.comp_apply, rename_castLE_stageRelationPoly, bottCohomologyMk_stageRelationPoly]

@[simp, grind =]
lemma truncateCohomologyAlgHom_mk {m : ℕ} (hm : m ≤ h) (p : MvPolynomial (Fin m) R) :
    B.truncateCohomologyAlgHom R hm ((B.truncate m hm).bottCohomologyMk R p) =
      B.bottCohomologyMk R (MvPolynomial.rename (Fin.castLE hm) p) := by
  rfl

@[simp, grind =]
lemma truncateCohomologyAlgHom_gen {m : ℕ} (hm : m ≤ h) (k : Fin m) :
    B.truncateCohomologyAlgHom R hm ((B.truncate m hm).bottCohomologyGen R k) =
      B.bottCohomologyGen R (Fin.castLE hm k) := by
  rw [bottCohomologyGen_def, truncateCohomologyAlgHom_mk, MvPolynomial.rename_X,
    bottCohomologyGen_def]

/-- Truncation pullback at full height $h$ is the identity algebra homomorphism. -/
theorem truncateCohomologyAlgHom_self :
    B.truncateCohomologyAlgHom R le_rfl = AlgHom.id R (B.BottCohomologyRing R) :=
  bottCohomologyAlgHom_ext fun i ↦ by
    change B.truncateCohomologyAlgHom R le_rfl ((B.truncate h le_rfl).bottCohomologyGen R i) =
      B.bottCohomologyGen R i
    rw [truncateCohomologyAlgHom_gen]; rfl

/-- Composition of stage truncation pullbacks matches the composite truncation pullback. -/
theorem truncateCohomologyAlgHom_comp {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ h) :
    (B.truncateCohomologyAlgHom R h₂).comp
        ((B.truncate m₂ h₂).truncateCohomologyAlgHom R h₁₂) =
      B.truncateCohomologyAlgHom R (h₁₂.trans h₂) :=
  bottCohomologyAlgHom_ext fun k ↦ by
    change B.truncateCohomologyAlgHom R h₂
        ((B.truncate m₂ h₂).truncateCohomologyAlgHom R h₁₂
          (((B.truncate m₂ h₂).truncate m₁ h₁₂).bottCohomologyGen R k)) =
      B.truncateCohomologyAlgHom R (h₁₂.trans h₂)
        ((B.truncate m₁ (h₁₂.trans h₂)).bottCohomologyGen R k)
    rw [truncateCohomologyAlgHom_gen, truncateCohomologyAlgHom_gen, truncateCohomologyAlgHom_gen]
    rfl

/-- Truncation pullback preserves homogeneous degree-$2d$ submodules. -/
theorem truncateCohomologyAlgHom_mem_bottHomogeneousSubmodule {m : ℕ} (hm : m ≤ h) {d : ℕ}
    {x : (B.truncate m hm).BottCohomologyRing R}
    (hx : x ∈ (B.truncate m hm).bottHomogeneousSubmodule R d) :
    B.truncateCohomologyAlgHom R hm x ∈ B.bottHomogeneousSubmodule R d := by
  obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
  exact mem_bottHomogeneousSubmodule_iff.mpr
    ⟨MvPolynomial.rename (Fin.castLE hm) p, hp.rename_isHomogeneous, by rfl⟩

/-- The $r$-th line bundle Chern root polynomial of $\xi_i$ in $R[X_0, \dots, X_{i - 1}]$. -/
noncomputable def baseLineBundleRootPoly (i : Fin h) (r : Fin (B.fiberDim i)) :
    MvPolynomial (Fin i.val) R :=
  ∑ k : Fin i.val, (B.exponent i r (Fin.castLE i.isLt.le k) : R) • MvPolynomial.X k

theorem baseLineBundleRootPoly_def (i : Fin h) (r : Fin (B.fiberDim i)) :
    B.baseLineBundleRootPoly R i r =
      ∑ k : Fin i.val, (B.exponent i r (Fin.castLE i.isLt.le k) : R) • MvPolynomial.X k := by
  rfl

/-- Renaming `baseLineBundleRootPoly` along `Fin.castLE` recovers `lineBundleRootPoly`. -/
theorem rename_castLE_baseLineBundleRootPoly (i : Fin h) (r : Fin (B.fiberDim i)) :
    MvPolynomial.rename (Fin.castLE i.isLt.le) (B.baseLineBundleRootPoly R i r) =
      B.lineBundleRootPoly R i r := by
  rw [baseLineBundleRootPoly_def, lineBundleRootPoly_eq_sum_lt, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, MvPolynomial.rename_X]

/-- The $k$-th Chern polynomial of $\xi_i$ in $R[X_0, \dots, X_{i - 1}]$. -/
noncomputable def baseStageChernPoly (i : Fin h) (k : ℕ) : MvPolynomial (Fin i.val) R :=
  ∑ s ∈ (Finset.univ : Finset (Fin (B.fiberDim i))).powersetCard k,
    ∏ r ∈ s, B.baseLineBundleRootPoly R i r

theorem baseStageChernPoly_def (i : Fin h) (k : ℕ) :
    B.baseStageChernPoly R i k =
      ∑ s ∈ (Finset.univ : Finset (Fin (B.fiberDim i))).powersetCard k,
        ∏ r ∈ s, B.baseLineBundleRootPoly R i r := by
  rfl

/-- Renaming `baseStageChernPoly` along `Fin.castLE` recovers `stageChernPoly`. -/
theorem rename_castLE_baseStageChernPoly (i : Fin h) (k : ℕ) :
    MvPolynomial.rename (Fin.castLE i.isLt.le) (B.baseStageChernPoly R i k) =
      B.stageChernPoly R i k := by
  rw [baseStageChernPoly_def, stageChernPoly_def, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ B.rename_castLE_baseLineBundleRootPoly R i r

/-- The $k$-th Chern class $c_k(\xi_i)$ viewed in $H^*(B_i; R)$. -/
noncomputable def baseStageChernClass (i : Fin h) (k : ℕ) :
    (B.truncate i.val i.isLt.le).BottCohomologyRing R :=
  (B.truncate i.val i.isLt.le).bottCohomologyMk R (B.baseStageChernPoly R i k)

theorem baseStageChernClass_def (i : Fin h) (k : ℕ) :
    B.baseStageChernClass R i k =
      (B.truncate i.val i.isLt.le).bottCohomologyMk R (B.baseStageChernPoly R i k) := by
  rfl

@[simp, grind =]
lemma baseStageChernClass_zero (i : Fin h) : B.baseStageChernClass R i 0 = 1 := by
  simp [baseStageChernClass_def, baseStageChernPoly_def]

@[simp, grind =]
lemma baseStageChernClass_eq_zero_of_gt (i : Fin h) {k : ℕ} (hk : B.fiberDim i < k) :
    B.baseStageChernClass R i k = 0 := by
  rw [baseStageChernClass_def, baseStageChernPoly_def,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty, map_zero]

@[simp, grind =]
lemma truncateCohomologyAlgHom_baseStageChernClass (i : Fin h) (k : ℕ) :
    B.truncateCohomologyAlgHom R i.isLt.le (B.baseStageChernClass R i k) =
      B.stageChernClass R i k := by
  rw [baseStageChernClass_def, truncateCohomologyAlgHom_mk, rename_castLE_baseStageChernPoly,
    stageChernClass_def]

/-- The total Chern class $c(\xi_i)$ viewed in $H^*(B_i; R)$. -/
noncomputable def baseTotalStageChernClass (i : Fin h) :
    (B.truncate i.val i.isLt.le).BottCohomologyRing R :=
  ∏ r : Fin (B.fiberDim i),
    (1 + (B.truncate i.val i.isLt.le).bottCohomologyMk R (B.baseLineBundleRootPoly R i r))

theorem baseTotalStageChernClass_def (i : Fin h) :
    B.baseTotalStageChernClass R i =
      ∏ r : Fin (B.fiberDim i),
        (1 + (B.truncate i.val i.isLt.le).bottCohomologyMk R (B.baseLineBundleRootPoly R i r)) := by
  rfl

@[simp, grind =]
lemma truncateCohomologyAlgHom_baseTotalStageChernClass (i : Fin h) :
    B.truncateCohomologyAlgHom R i.isLt.le (B.baseTotalStageChernClass R i) =
      B.totalStageChernClass R i := by
  rw [baseTotalStageChernClass_def, totalStageChernClass_def, map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [map_add, map_one, truncateCohomologyAlgHom_mk, rename_castLE_baseLineBundleRootPoly]

/-- The single-stage Borel–Hirzebruch polynomial
$y \prod_{r=0}^{n_m - 1} (y + [\ell_{m, r}]) \in H^*(B_m; R)[y]$ for stage $m$ ($m + 1 \le h$). -/
noncomputable def borelHirzebruchPoly {m : ℕ} (hm : m + 1 ≤ h) :
    Polynomial ((B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R) :=
  Polynomial.X * ∏ r : Fin (B.fiberDim ⟨m, hm⟩),
    (Polynomial.X +
      Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R
        (B.baseLineBundleRootPoly R ⟨m, hm⟩ r)))

theorem borelHirzebruchPoly_def {m : ℕ} (hm : m + 1 ≤ h) :
    B.borelHirzebruchPoly R hm =
      Polynomial.X * ∏ r : Fin (B.fiberDim ⟨m, hm⟩),
        (Polynomial.X +
          Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R
            (B.baseLineBundleRootPoly R ⟨m, hm⟩ r))) := by
  rfl

private noncomputable def stageToBasePoly {m : ℕ} (hm : m + 1 ≤ h) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R]
      Polynomial ((B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R) :=
  MvPolynomial.aeval (Fin.lastCases Polynomial.X
    (fun k ↦ Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyGen R k)))

private lemma stageToBasePoly_rename_castSucc {m : ℕ} (hm : m + 1 ≤ h)
    (p : MvPolynomial (Fin m) R) :
    B.stageToBasePoly R hm (MvPolynomial.rename Fin.castSucc p) =
      Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R p) := by
  let A := (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R
  have hcomp : (B.stageToBasePoly R hm).comp (MvPolynomial.rename Fin.castSucc) =
      ((Algebra.ofId A (Polynomial A)).restrictScalars R).comp
        ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R) :=
    MvPolynomial.algHom_ext fun k ↦ by simp [stageToBasePoly, bottCohomologyGen_def]
  exact DFunLike.congr_fun hcomp p

private lemma stageToBasePoly_last_lineBundleRootPoly {m : ℕ} (hm : m + 1 ≤ h)
    (r : Fin (B.fiberDim ⟨m, hm⟩)) :
    B.stageToBasePoly R hm ((B.truncate (m + 1) hm).lineBundleRootPoly R (Fin.last m) r) =
      Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R
        (B.baseLineBundleRootPoly R ⟨m, hm⟩ r)) := by
  have hren : MvPolynomial.rename Fin.castSucc (B.baseLineBundleRootPoly R ⟨m, hm⟩ r) =
      (B.truncate (m + 1) hm).lineBundleRootPoly R (Fin.last m) r := by
    rw [baseLineBundleRootPoly_def,
      lineBundleRootPoly_eq_sum_lt (B.truncate (m + 1) hm) R (Fin.last m) r, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, MvPolynomial.rename_X, truncate_exponent]; rfl
  rw [← hren, stageToBasePoly_rename_castSucc]

private lemma stageToBasePoly_last_stageChernPoly {m : ℕ} (hm : m + 1 ≤ h) (k : ℕ) :
    B.stageToBasePoly R hm ((B.truncate (m + 1) hm).stageChernPoly R (Fin.last m) k) =
      Polynomial.C (B.baseStageChernClass R ⟨m, hm⟩ k) := by
  rw [stageChernPoly_def, baseStageChernClass_def, baseStageChernPoly_def, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun (s : Finset (Fin ((B.truncate (m + 1) hm).fiberDim (Fin.last m))))
      _ ↦ ?_
  rw [map_prod]
  let s' : Finset (Fin (B.fiberDim ⟨m, hm⟩)) := s
  change ∏ r ∈ s',
      B.stageToBasePoly R hm ((B.truncate (m + 1) hm).lineBundleRootPoly R (Fin.last m) r) =
    Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R
      (∏ r ∈ s', B.baseLineBundleRootPoly R ⟨m, hm⟩ r))
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ B.stageToBasePoly_last_lineBundleRootPoly R hm r

private lemma stageToBasePoly_last_stageRelationPoly {m : ℕ} (hm : m + 1 ≤ h) :
    B.stageToBasePoly R hm ((B.truncate (m + 1) hm).stageRelationPoly R (Fin.last m)) =
      B.borelHirzebruchPoly R hm := by
  rw [stageRelationPoly_def, borelHirzebruchPoly_def, map_mul, map_prod]
  have hX : B.stageToBasePoly R hm (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
    simp [stageToBasePoly]
  rw [hX]
  congr 1
  exact Finset.prod_congr rfl fun (r : Fin (B.fiberDim ⟨m, hm⟩)) _ ↦ by
    rw [map_add, hX, B.stageToBasePoly_last_lineBundleRootPoly R hm r]

/-- Chern-class expansion of the single-stage Borel–Hirzebruch polynomial:
$P_m(y) = \sum_{k=0}^{n_m} c_k(\xi_m) y^{n_m + 1 - k}$. -/
theorem borelHirzebruchPoly_eq_sum_baseStageChernClass {m : ℕ} (hm : m + 1 ≤ h) :
    B.borelHirzebruchPoly R hm =
      ∑ k ∈ Finset.range (B.fiberDim ⟨m, hm⟩ + 1),
        Polynomial.C (B.baseStageChernClass R ⟨m, hm⟩ k) *
          Polynomial.X ^ (B.fiberDim ⟨m, hm⟩ + 1 - k) := by
  rw [← stageToBasePoly_last_stageRelationPoly, stageRelationPoly_eq_sum_stageChernPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, stageToBasePoly_last_stageChernPoly]
  have hX : B.stageToBasePoly R hm (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
    simp [stageToBasePoly]
  rw [hX]; rfl

/-- The single-stage Borel–Hirzebruch polynomial is monic over every commutative ring $R$. -/
theorem borelHirzebruchPoly_monic {m : ℕ} (hm : m + 1 ≤ h) :
    (B.borelHirzebruchPoly R hm).Monic := by
  rw [borelHirzebruchPoly_def]
  exact Polynomial.monic_X.mul
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _)

/-- Over a nontrivial ring $R$, the single-stage Borel–Hirzebruch polynomial has degree
$n_m + 1$. -/
theorem borelHirzebruchPoly_natDegree [Nontrivial R] {m : ℕ} (hm : m + 1 ≤ h) :
    (B.borelHirzebruchPoly R hm).natDegree = B.fiberDim ⟨m, hm⟩ + 1 := by
  rw [borelHirzebruchPoly_def]
  have hprod : (∏ r : Fin (B.fiberDim ⟨m, hm⟩),
      (Polynomial.X +
        Polynomial.C ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyMk R
          (B.baseLineBundleRootPoly R ⟨m, hm⟩ r)))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  rw [Polynomial.monic_X.natDegree_mul hprod, Polynomial.natDegree_X,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
  simp [Nat.add_comm]

private noncomputable def borelHirzebruchToAdjoin {m : ℕ} (hm : m + 1 ≤ h) :
    (B.truncate (m + 1) hm).BottCohomologyRing R →ₐ[R]
      AdjoinRoot (B.borelHirzebruchPoly R hm) :=
  let B₀ := B.truncate m (Nat.le_of_succ_le hm)
  let B₁ := B.truncate (m + 1) hm
  let P := B.borelHirzebruchPoly R hm
  let mkR : Polynomial (B₀.BottCohomologyRing R) →ₐ[R] AdjoinRoot P :=
    (Ideal.Quotient.mkₐ (B₀.BottCohomologyRing R) (Ideal.span {P})).restrictScalars R
  B₁.bottCohomologyLift R (mkR.comp (B.stageToBasePoly R hm)) <|
    Fin.lastCases
      (by rw [AlgHom.comp_apply, stageToBasePoly_last_stageRelationPoly]; exact AdjoinRoot.mk_self)
      fun k ↦ by
        have hren : MvPolynomial.rename Fin.castSucc (B₀.stageRelationPoly R k) =
            B₁.stageRelationPoly R k.castSucc :=
          B₁.rename_castLE_stageRelationPoly R (Nat.le_succ m) k
        rw [AlgHom.comp_apply, ← hren, stageToBasePoly_rename_castSucc,
          bottCohomologyMk_stageRelationPoly, map_zero, map_zero]

private noncomputable def borelHirzebruchFromAdjoin {m : ℕ} (hm : m + 1 ≤ h) :
    AdjoinRoot (B.borelHirzebruchPoly R hm) →ₐ[R]
      (B.truncate (m + 1) hm).BottCohomologyRing R :=
  let B₀ := B.truncate m (Nat.le_of_succ_le hm)
  let B₁ := B.truncate (m + 1) hm
  let ι : B₀.BottCohomologyRing R →ₐ[R] B₁.BottCohomologyRing R :=
    B₁.truncateCohomologyAlgHom R (Nat.le_succ m)
  AdjoinRoot.liftAlgHom (B.borelHirzebruchPoly R hm) ι (B₁.bottCohomologyGen R (Fin.last m)) <| by
    rw [borelHirzebruchPoly_def, ← Polynomial.coe_eval₂RingHom, map_mul, map_prod,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [← B₁.bottCohomologyMk_stageRelationPoly R (Fin.last m), stageRelationPoly_def, map_mul,
      ← bottCohomologyGen_def, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_add, ← bottCohomologyGen_def]
    congr 1
    change B₁.truncateCohomologyAlgHom R (Nat.le_succ m)
        ((B₁.truncate m (Nat.le_succ m)).bottCohomologyMk R
          (B.baseLineBundleRootPoly R ⟨m, hm⟩ r)) =
      B₁.bottCohomologyMk R (B₁.lineBundleRootPoly R (Fin.last m) r)
    rw [truncateCohomologyAlgHom_mk]
    congr 1
    rw [baseLineBundleRootPoly_def,
      lineBundleRootPoly_eq_sum_lt B₁ R (Fin.last m) r, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, MvPolynomial.rename_X, truncate_exponent]; rfl

/-- Single-stage Borel–Hirzebruch $R$-algebra isomorphism
$H^*(B_{m+1}; R) \simeq_R H^*(B_m; R)[y] / \langle P_m(y) \rangle$. -/
noncomputable def borelHirzebruchAlgEquiv {m : ℕ} (hm : m + 1 ≤ h) :
    (B.truncate (m + 1) hm).BottCohomologyRing R ≃ₐ[R]
      AdjoinRoot (B.borelHirzebruchPoly R hm) := by
  let B₀ := B.truncate m (Nat.le_of_succ_le hm)
  let B₁ := B.truncate (m + 1) hm
  let P := B.borelHirzebruchPoly R hm
  have hto_last : B.borelHirzebruchToAdjoin R hm (B₁.bottCohomologyGen R (Fin.last m)) =
      AdjoinRoot.root P := by
    change AdjoinRoot.mk P (B.stageToBasePoly R hm (MvPolynomial.X (Fin.last m))) = _
    simp only [stageToBasePoly, MvPolynomial.aeval_X, Fin.lastCases_last]; rfl
  have hto_cast : ∀ k : Fin m, B.borelHirzebruchToAdjoin R hm (B₁.bottCohomologyGen R k.castSucc) =
      AdjoinRoot.of P (B₀.bottCohomologyGen R k) := fun k ↦ by
    change AdjoinRoot.mk P (B.stageToBasePoly R hm (MvPolynomial.X k.castSucc)) = _
    simp only [stageToBasePoly, MvPolynomial.aeval_X, Fin.lastCases_castSucc]; rfl
  have hfrom_root : B.borelHirzebruchFromAdjoin R hm (AdjoinRoot.root P) =
      B₁.bottCohomologyGen R (Fin.last m) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfrom_of : ∀ a : B₀.BottCohomologyRing R,
      B.borelHirzebruchFromAdjoin R hm (AdjoinRoot.of P a) =
        B₁.truncateCohomologyAlgHom R (Nat.le_succ m) a := fun a ↦
    AdjoinRoot.liftAlgHom_of _ _ _ _ a
  have hleft : (B.borelHirzebruchFromAdjoin R hm).comp (B.borelHirzebruchToAdjoin R hm) =
      AlgHom.id R (B₁.BottCohomologyRing R) :=
    bottCohomologyAlgHom_ext <| Fin.lastCases
      (by
        change B.borelHirzebruchFromAdjoin R hm
          (B.borelHirzebruchToAdjoin R hm (B₁.bottCohomologyGen R (Fin.last m))) =
          B₁.bottCohomologyGen R (Fin.last m)
        rw [hto_last, hfrom_root])
      fun k ↦ by
        change B.borelHirzebruchFromAdjoin R hm
          (B.borelHirzebruchToAdjoin R hm (B₁.bottCohomologyGen R k.castSucc)) =
          B₁.bottCohomologyGen R k.castSucc
        rw [hto_cast k, hfrom_of]
        exact B₁.truncateCohomologyAlgHom_gen R (Nat.le_succ m) k
  have hright : (B.borelHirzebruchToAdjoin R hm).comp (B.borelHirzebruchFromAdjoin R hm) =
      AlgHom.id R (AdjoinRoot P) := by
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, AlgHom.comp_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
    | monomial n a =>
        have hmk : AdjoinRoot.mk P (Polynomial.monomial n a) =
            AdjoinRoot.of P a * AdjoinRoot.root P ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        rw [AlgHom.comp_apply, AlgHom.id_apply, hmk, map_mul, map_mul, map_pow, map_pow]
        have hof : B.borelHirzebruchToAdjoin R hm
            (B.borelHirzebruchFromAdjoin R hm (AdjoinRoot.of P a)) = AdjoinRoot.of P a := by
          obtain ⟨p, rfl⟩ := B₀.bottCohomologyMk_surjective R a
          rw [hfrom_of]
          change B.borelHirzebruchToAdjoin R hm
            (B₁.truncateCohomologyAlgHom R (Nat.le_succ m)
              ((B₁.truncate m (Nat.le_succ m)).bottCohomologyMk R p)) = _
          rw [truncateCohomologyAlgHom_mk]
          change AdjoinRoot.mk P (B.stageToBasePoly R hm (MvPolynomial.rename Fin.castSucc p)) = _
          rw [stageToBasePoly_rename_castSucc]; rfl
        rw [hof, hfrom_root, hto_last]
  exact AlgEquiv.ofAlgHom (B.borelHirzebruchToAdjoin R hm)
    (B.borelHirzebruchFromAdjoin R hm) hright hleft

@[simp, grind =]
lemma borelHirzebruchAlgEquiv_gen_castSucc {m : ℕ} (hm : m + 1 ≤ h) (k : Fin m) :
    B.borelHirzebruchAlgEquiv R hm ((B.truncate (m + 1) hm).bottCohomologyGen R k.castSucc) =
      AdjoinRoot.of (B.borelHirzebruchPoly R hm)
        ((B.truncate m (Nat.le_of_succ_le hm)).bottCohomologyGen R k) := by
  change AdjoinRoot.mk (B.borelHirzebruchPoly R hm)
    (B.stageToBasePoly R hm (MvPolynomial.X k.castSucc)) = _
  simp only [stageToBasePoly, MvPolynomial.aeval_X, Fin.lastCases_castSucc]; rfl

@[simp, grind =]
lemma borelHirzebruchAlgEquiv_gen_last {m : ℕ} (hm : m + 1 ≤ h) :
    B.borelHirzebruchAlgEquiv R hm ((B.truncate (m + 1) hm).bottCohomologyGen R (Fin.last m)) =
      AdjoinRoot.root (B.borelHirzebruchPoly R hm) := by
  change AdjoinRoot.mk (B.borelHirzebruchPoly R hm)
    (B.stageToBasePoly R hm (MvPolynomial.X (Fin.last m))) = _
  simp only [stageToBasePoly, MvPolynomial.aeval_X, Fin.lastCases_last]; rfl

@[simp, grind =]
lemma borelHirzebruchAlgEquiv_symm_of {m : ℕ} (hm : m + 1 ≤ h)
    (a : (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R) :
    (B.borelHirzebruchAlgEquiv R hm).symm (AdjoinRoot.of (B.borelHirzebruchPoly R hm) a) =
      (B.truncate (m + 1) hm).truncateCohomologyAlgHom R (Nat.le_succ m) a := by
  change B.borelHirzebruchFromAdjoin R hm (AdjoinRoot.of (B.borelHirzebruchPoly R hm) a) = _
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ a

@[simp, grind =]
lemma borelHirzebruchAlgEquiv_symm_root {m : ℕ} (hm : m + 1 ≤ h) :
    (B.borelHirzebruchAlgEquiv R hm).symm (AdjoinRoot.root (B.borelHirzebruchPoly R hm)) =
      (B.truncate (m + 1) hm).bottCohomologyGen R (Fin.last m) := by
  change B.borelHirzebruchFromAdjoin R hm (AdjoinRoot.root (B.borelHirzebruchPoly R hm)) = _
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma truncateCohomologyAlgHom_succ_injective {m : ℕ} (hm : m + 1 ≤ h) :
    Function.Injective ((B.truncate (m + 1) hm).truncateCohomologyAlgHom R (Nat.le_succ m)) := by
  by_cases hR : Nontrivial R
  · let pb := AdjoinRoot.powerBasis' (B.borelHirzebruchPoly_monic R hm)
    have hdeg : pb.dim = B.fiberDim ⟨m, hm⟩ + 1 := B.borelHirzebruchPoly_natDegree R hm
    intro (a : (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R)
      (b : (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R) hab
    have hof : ∀ x : (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R,
        B.borelHirzebruchAlgEquiv R hm
          ((B.truncate (m + 1) hm).truncateCohomologyAlgHom R (Nat.le_succ m) x) =
          AdjoinRoot.of (B.borelHirzebruchPoly R hm) x := fun x ↦ by
      rw [← B.borelHirzebruchAlgEquiv_symm_of R hm x, AlgEquiv.apply_symm_apply]
    have hab' := congr_arg (B.borelHirzebruchAlgEquiv R hm) hab
    rw [hof a, hof b] at hab'
    have hrepr : ∀ x : (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R,
        pb.basis.repr (AdjoinRoot.of (B.borelHirzebruchPoly R hm) x) ⟨0, by omega⟩ = x :=
      fun x ↦ by
        have h1 : AdjoinRoot.of (B.borelHirzebruchPoly R hm) x = x • pb.basis ⟨0, by omega⟩ := by
          rw [pb.basis_eq_pow, pow_zero, Algebra.smul_def, mul_one, AdjoinRoot.algebraMap_eq]
        rw [h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
    simpa [hrepr] using congr_arg (fun z ↦ pb.basis.repr z ⟨0, by omega⟩) hab'
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have : Subsingleton (((B.truncate (m + 1) hm).truncate m (Nat.le_succ m)).BottCohomologyRing R)
      := Module.subsingleton R _
    exact Function.injective_of_subsingleton _

/-- Every stage truncation pullback $H^*(B_m; R) \to_{\mathrm{Alg}} H^*(B_h; R)$ ($m \le h$) is
injective. -/
theorem truncateCohomologyAlgHom_injective {m : ℕ} (hm : m ≤ h) :
    Function.Injective (B.truncateCohomologyAlgHom R hm) := by
  suffices ∀ (k : ℕ) (hk : k ≤ h) (hmk : m ≤ k),
      Function.Injective ((B.truncate k hk).truncateCohomologyAlgHom R hmk) from
    this h le_rfl hm
  intro k hk hmk
  induction k with
  | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hmk
      rw [truncateCohomologyAlgHom_self]; exact Function.injective_id
  | succ k ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [truncateCohomologyAlgHom_self]; exact Function.injective_id
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        rw [← (B.truncate (k + 1) hk).truncateCohomologyAlgHom_comp R hmk' (Nat.le_succ k)]
        exact (B.truncateCohomologyAlgHom_succ_injective R hk).comp
          (ih (Nat.le_of_succ_le hk) hmk')

/-- Relative power-basis linear independence at stage $m$: if
$\sum_{j=0}^{n_m} \iota_m(a_j) x_m^j = 0$ in $H^*(B_h; R)$, then $a_j = 0$ for every $j$. -/
theorem eq_zero_of_sum_truncateCohomologyAlgHom_mul_pow_eq_zero {m : ℕ} (hm : m + 1 ≤ h)
    {a : Fin (B.fiberDim ⟨m, hm⟩ + 1) → (B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R}
    (hsum : ∑ j : Fin (B.fiberDim ⟨m, hm⟩ + 1),
      B.truncateCohomologyAlgHom R (Nat.le_of_succ_le hm) (a j) *
        B.bottCohomologyGen R ⟨m, hm⟩ ^ j.val = 0) :
    ∀ j : Fin (B.fiberDim ⟨m, hm⟩ + 1), a j = 0 := by
  by_cases hR : Nontrivial R
  · let B₁ := B.truncate (m + 1) hm
    have hsum₁ : ∑ j : Fin (B.fiberDim ⟨m, hm⟩ + 1),
        B₁.truncateCohomologyAlgHom R (Nat.le_succ m) (a j) *
          B₁.bottCohomologyGen R (Fin.last m) ^ j.val = 0 := by
      refine B.truncateCohomologyAlgHom_injective R hm ?_
      rw [map_sum, map_zero, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, truncateCohomologyAlgHom_gen]
      have hcomp := DFunLike.congr_fun
        (B.truncateCohomologyAlgHom_comp R (Nat.le_succ m) hm) (a j)
      exact congr_arg (· * B.bottCohomologyGen R ⟨m, hm⟩ ^ j.val) hcomp
    let pb := AdjoinRoot.powerBasis' (B.borelHirzebruchPoly_monic R hm)
    have hdeg : pb.dim = B.fiberDim ⟨m, hm⟩ + 1 := B.borelHirzebruchPoly_natDegree R hm
    have hmap := congr_arg (B.borelHirzebruchAlgEquiv R hm) hsum₁
    rw [map_sum, map_zero] at hmap
    have hmap' : ∑ j : Fin pb.dim, a (Fin.cast hdeg j) • pb.basis j = 0 := by
      rw [← hmap]
      refine Finset.sum_bij (fun j _ ↦ Fin.cast hdeg j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Fin.cast_injective hdeg heq)
        (fun j _ ↦ ⟨Fin.cast hdeg.symm j, Finset.mem_univ _, by simp⟩) fun j _ ↦ ?_
      rw [map_mul, map_pow, borelHirzebruchAlgEquiv_gen_last,
        ← borelHirzebruchAlgEquiv_symm_of, AlgEquiv.apply_symm_apply,
        pb.basis_eq_pow, Algebra.smul_def, AdjoinRoot.algebraMap_eq]; rfl
    intro j
    simpa using Fintype.linearIndependent_iff.mp pb.basis.linearIndependent
      (fun i ↦ a (Fin.cast hdeg i)) hmap' (Fin.cast hdeg.symm j)
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have : Subsingleton ((B.truncate m (Nat.le_of_succ_le hm)).BottCohomologyRing R) :=
      Module.subsingleton R _
    intro j; exact Subsingleton.elim _ _

/-- Base-stage total Chern class equals the sum of base-stage homogeneous Chern classes. -/
theorem baseTotalStageChernClass_eq_sum_baseStageChernClass (i : Fin h) :
    B.baseTotalStageChernClass R i =
      ∑ k ∈ Finset.range (B.fiberDim i + 1), B.baseStageChernClass R i k := by
  refine B.truncateCohomologyAlgHom_injective R i.isLt.le ?_
  rw [truncateCohomologyAlgHom_baseTotalStageChernClass, map_sum,
    totalStageChernClass_eq_sum_stageChernClass]
  exact Finset.sum_congr rfl fun k _ ↦ (B.truncateCohomologyAlgHom_baseStageChernClass R i k).symm

end TruncationAndBorelHirzebruch

section MonomialBasisAndCoords

variable {h : ℕ}

/-- Multi-index type $\prod_{i=0}^{h-1} \{0, \dots, n_i\}$ indexing the canonical monomial basis of
$H^*(B_h; R)$. -/
abbrev BottMonomialIndex (B : GeneralizedBottTower h) : Type :=
  ∀ i : Fin h, Fin (B.fiberDim i + 1)

section MonomialBasis

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- The canonical monomial $\prod_{i=0}^{h-1} x_i^{e_i} \in H^*(B_h; R)$ associated to a
multi-index $e \in \mathrm{BottMonomialIndex}(B)$. -/
noncomputable def bottMonomial (e : BottMonomialIndex B) : B.BottCohomologyRing R :=
  ∏ i : Fin h, B.bottCohomologyGen R i ^ (e i).val

theorem bottMonomial_def (e : BottMonomialIndex B) :
    B.bottMonomial R e = ∏ i : Fin h, B.bottCohomologyGen R i ^ (e i).val := by
  rfl

/-- Every canonical monomial `bottMonomial R e` is homogeneous of degree $\sum_i e_i$. -/
theorem bottMonomial_mem_bottHomogeneousSubmodule (e : BottMonomialIndex B) :
    B.bottMonomial R e ∈ B.bottHomogeneousSubmodule R (∑ i : Fin h, (e i).val) := by
  refine mem_bottHomogeneousSubmodule_iff.mpr
    ⟨∏ i : Fin h, (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (e i).val, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i ↦ (e i).val) fun i _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_X R i).pow (e i).val
  · rw [map_prod, bottMonomial_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, bottCohomologyGen_def]

end MonomialBasis

private noncomputable def zeroStageAlgEquiv (B : GeneralizedBottTower 0) (R : Type*)
    [CommRing R] : B.BottCohomologyRing R ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (B.bottAugmentation R) (Algebra.ofId R (B.BottCohomologyRing R))
    (AlgHom.ext fun _ ↦ by simp) (bottCohomologyAlgHom_ext fun i ↦ i.elim0)

private def bottMonomialIndexSplitEquiv {m : ℕ} (B : GeneralizedBottTower (m + 1)) :
    BottMonomialIndex (B.truncate m (Nat.le_succ m)) × Fin (B.fiberDim (Fin.last m) + 1) ≃
      BottMonomialIndex B where
  toFun p := Fin.lastCases p.2 p.1
  invFun e := (fun k ↦ e k.castSucc, e (Fin.last m))
  left_inv := fun ⟨_, _⟩ ↦
    Prod.ext (funext fun k ↦ by dsimp; exact Fin.lastCases_castSucc k)
      (by dsimp; exact Fin.lastCases_last)
  right_inv _ := funext (Fin.lastCases (by dsimp; exact Fin.lastCases_last) fun k ↦ by
    dsimp; exact Fin.lastCases_castSucc k)

private noncomputable def bottMonomialBasisPair :
    ∀ {n : ℕ} (B : GeneralizedBottTower n) (R : Type*) [CommRing R],
      { b : Module.Basis (BottMonomialIndex B) R (B.BottCohomologyRing R) //
        ∀ e : BottMonomialIndex B, b e = B.bottMonomial R e }
  | 0, B, R, _ =>
      let _ : Unique (BottMonomialIndex B) := ⟨⟨fun i ↦ i.elim0⟩, fun _ ↦ funext fun i ↦ i.elim0⟩
      let b := (Module.Basis.singleton (BottMonomialIndex B) R).map
        (zeroStageAlgEquiv B R).symm.toLinearEquiv
      ⟨b, fun _ ↦ by simp [b, bottMonomial_def]⟩
  | m + 1, B, R, _ => by
      classical
      by_cases hR : Nontrivial R
      · let Bₘ := B.truncate m (Nat.le_succ m)
        let ih := bottMonomialBasisPair Bₘ R
        let pb := AdjoinRoot.powerBasis' (B.borelHirzebruchPoly_monic R (le_refl (m + 1)))
        let hdeg : pb.dim = B.fiberDim (Fin.last m) + 1 :=
          B.borelHirzebruchPoly_natDegree R (le_refl (m + 1))
        let bTop : Module.Basis (Fin (B.fiberDim (Fin.last m) + 1)) (Bₘ.BottCohomologyRing R)
            (AdjoinRoot (B.borelHirzebruchPoly R (le_refl (m + 1)))) :=
          pb.basis.reindex (finCongr hdeg)
        let bAdj := ih.1.smulTower bTop
        let eAlg := (B.borelHirzebruchAlgEquiv R (le_refl (m + 1))).symm
        let b := (bAdj.map eAlg.toLinearEquiv).reindex (bottMonomialIndexSplitEquiv B)
        have hb : ∀ e : BottMonomialIndex B,
            b e = (B.truncate (m + 1) (le_refl (m + 1))).bottMonomial R e := fun e ↦ by
          dsimp only [b]
          rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.smulTower_apply]
          dsimp only [bottMonomialIndexSplitEquiv, Equiv.coe_fn_symm_mk]
          rw [Module.Basis.reindex_apply, finCongr_symm, pb.basis_eq_pow,
            Algebra.smul_def, AdjoinRoot.algebraMap_eq, AlgEquiv.toLinearEquiv_apply,
            map_mul, map_pow]
          dsimp only [pb, eAlg]
          rw [AdjoinRoot.powerBasis'_gen, borelHirzebruchAlgEquiv_symm_of,
            borelHirzebruchAlgEquiv_symm_root]
          let eₘ : Bₘ.BottMonomialIndex := fun k ↦ e k.castSucc
          have hih : ih.1 eₘ = Bₘ.bottMonomial R eₘ := ih.2 eₘ
          change ((B.truncate (m + 1) (le_refl (m + 1))).truncateCohomologyAlgHom R (Nat.le_succ m))
              (ih.1 eₘ) * _ = _
          rw [hih, bottMonomial_def]
          change ((B.truncate (m + 1) (le_refl (m + 1))).truncateCohomologyAlgHom R (Nat.le_succ m))
              (∏ i : Fin m, ((B.truncate (m + 1) (le_refl (m + 1))).truncate m
                (Nat.le_succ m)).bottCohomologyGen R i ^ (eₘ i).val) * _ = _
          rw [map_prod]
          change _ = ∏ i : Fin (m + 1),
            (B.truncate (m + 1) (le_refl (m + 1))).bottCohomologyGen R i ^ (e i).val
          rw [Fin.prod_univ_castSucc]
          congr 1
          exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, truncateCohomologyAlgHom_gen]; rfl
        exact ⟨b, hb⟩
      · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
        have : Subsingleton (B.BottCohomologyRing R) := Module.subsingleton R _
        exact ⟨Module.Basis.ofRepr
          { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
            map_add' := fun _ _ ↦ Subsingleton.elim _ _,
            map_smul' := fun _ _ ↦ Subsingleton.elim _ _,
            left_inv := fun _ ↦ Subsingleton.elim _ _,
            right_inv := fun _ ↦ Subsingleton.elim _ _ },
          fun _ ↦ Subsingleton.elim _ _⟩

section Coords

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- The canonical $R$-module monomial basis
$\{ \prod_{i=0}^{h-1} x_i^{e_i} \mid 0 \le e_i \le n_i \}$ of $H^*(B_h; R)$. -/
noncomputable def bottMonomialBasis :
    Module.Basis (BottMonomialIndex B) R (B.BottCohomologyRing R) :=
  (bottMonomialBasisPair B R).1

@[simp, grind =]
lemma bottMonomialBasis_apply (e : BottMonomialIndex B) :
    B.bottMonomialBasis R e = B.bottMonomial R e :=
  (bottMonomialBasisPair B R).2 e

/-- The cohomology ring $H^*(B_h; R)$ is a free $R$-module. -/
instance instModuleFreeBottCohomologyRing : Module.Free R (B.BottCohomologyRing R) :=
  Module.Free.of_basis (B.bottMonomialBasis R)

/-- The cohomology ring $H^*(B_h; R)$ is a finitely generated $R$-module. -/
instance instModuleFiniteBottCohomologyRing : Module.Finite R (B.BottCohomologyRing R) :=
  Module.Finite.of_basis (B.bottMonomialBasis R)

private def h2UnitIndex (k : Fin h) : BottMonomialIndex B :=
  fun i ↦ if i = k then ⟨1, Nat.succ_lt_succ (B.fiberDim_pos i)⟩ else ⟨0, Nat.succ_pos _⟩

private lemma bottMonomial_h2UnitIndex (k : Fin h) :
    B.bottMonomial R (B.h2UnitIndex k) = B.bottCohomologyGen R k := by
  rw [bottMonomial_def, Finset.prod_eq_single k]
  · simp [h2UnitIndex]
  · intro i _ hik; simp [h2UnitIndex, hik]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- The $k$-th degree-$2$ coordinate functional $H^*(B_h; R) \to_R R$, extracting the coefficient
of $x_k$ in the canonical monomial basis. -/
noncomputable def h2Coord (k : Fin h) : B.BottCohomologyRing R →ₗ[R] R :=
  (B.bottMonomialBasis R).coord (B.h2UnitIndex k)

@[simp, grind =]
lemma h2Coord_gen (k j : Fin h) :
    B.h2Coord R k (B.bottCohomologyGen R j) = if j = k then 1 else 0 := by
  rw [h2Coord, ← bottMonomial_h2UnitIndex, ← bottMonomialBasis_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : B.h2UnitIndex j ≠ B.h2UnitIndex k := fun heq ↦ by
      have hval := congr_arg (fun f : BottMonomialIndex B ↦ (f j).val) heq
      simp [h2UnitIndex, hjk] at hval
    simp [hjk, hne]

/-- Value of `h2Coord` on an $R$-linear combination of generators $x_j$. -/
theorem h2Coord_sum_smul_gen (c : Fin h → R) (k : Fin h) :
    B.h2Coord R k (∑ j : Fin h, c j • B.bottCohomologyGen R j) = c k := by
  rw [map_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

end Coords

/-- An element of $H^*(B_h; R)$ belongs to the degree-$2d$ homogeneous submodule $H^{2d}(B_h; R)$
if and only if every monomial basis coordinate of total degree $\neq d$ vanishes. -/
theorem mem_bottHomogeneousSubmodule_iff_coord_eq_zero {B : GeneralizedBottTower h}
    {R : Type*} [CommRing R] {d : ℕ} {x : B.BottCohomologyRing R} :
    x ∈ B.bottHomogeneousSubmodule R d ↔
      ∀ e : BottMonomialIndex B, ∑ i : Fin h, (e i).val ≠ d →
        (B.bottMonomialBasis R).repr x e = 0 := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin h) (R := R)
  constructor
  · intro hx e₀ he₀
    obtain ⟨p, hp, hpx⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
    let c : BottMonomialIndex B → R := fun e ↦ (B.bottMonomialBasis R).repr x e
    let q : MvPolynomial (Fin h) R :=
      ∑ e : BottMonomialIndex B,
        c e • ∏ i : Fin h, (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (e i).val
    have hqx : B.bottCohomologyMk R q = x := by
      dsimp only [q]; rw [map_sum]
      conv_rhs => rw [← (B.bottMonomialBasis R).sum_repr x]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, map_prod, bottMonomialBasis_apply, bottMonomial_def]
      exact congr_arg (c e • ·) (Finset.prod_congr rfl fun i _ ↦ by
        rw [map_pow, bottCohomologyGen_def])
    have hhomI : (B.bottCohomologyIdeal R).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Fin h) R) := by
      rw [bottCohomologyIdeal_def]
      refine Ideal.homogeneous_span _ _ fun _ ⟨i, hi⟩ ↦ hi ▸
        ⟨B.fiberDim i + 1, B.isHomogeneous_stageRelationPoly R i⟩
    let k₀ : ℕ := ∑ i : Fin h, (e₀ i).val
    have hcomp_mem : MvPolynomial.homogeneousComponent k₀ (q - p) ∈ B.bottCohomologyIdeal R :=
      MvPolynomial.homogeneousComponent_mem_of_mem hhomI
        ((B.bottCohomologyMk_eq_zero_iff R _).mp (by rw [map_sub, hqx, hpx, sub_self])) k₀
    have hp_zero : MvPolynomial.homogeneousComponent k₀ p = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem hp]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h he₀
    rw [map_sub, hp_zero, sub_zero] at hcomp_mem
    have hq_comp : B.bottCohomologyMk R (MvPolynomial.homogeneousComponent k₀ q) = 0 :=
      (B.bottCohomologyMk_eq_zero_iff R _).mpr hcomp_mem
    have hq_expand : B.bottCohomologyMk R (MvPolynomial.homogeneousComponent k₀ q) =
        ∑ e : BottMonomialIndex B,
          (if k₀ = ∑ i : Fin h, (e i).val then c e else 0) • B.bottMonomialBasis R e := by
      dsimp only [q]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hterm : (∏ i : Fin h, (MvPolynomial.X i : MvPolynomial (Fin h) R) ^ (e i).val
          ).IsHomogeneous (∑ i : Fin h, (e i).val) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun i ↦ (e i).val) fun i _ ↦ by
          simpa using (MvPolynomial.isHomogeneous_X R i).pow (e i).val
      rw [map_smul, MvPolynomial.homogeneousComponent_of_mem hterm]
      split_ifs
      · rw [map_smul, map_prod, bottMonomialBasis_apply, bottMonomial_def]
        exact congr_arg (c e • ·) (Finset.prod_congr rfl fun i _ ↦ by
          rw [map_pow, bottCohomologyGen_def])
      · simp
    rw [hq_expand] at hq_comp
    have hcoord := congr_arg ((B.bottMonomialBasis R).coord e₀) hq_comp
    rw [map_sum, map_zero, Finset.sum_eq_single e₀] at hcoord
    · simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, k₀, ↓reduceIte] at hcoord
      exact hcoord
    · intro e _ hne
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · intro hzero
    rw [← (B.bottMonomialBasis R).sum_repr x]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases hdeg : ∑ i : Fin h, (e i).val = d
    · rw [bottMonomialBasis_apply]
      exact Submodule.smul_mem _ _ (hdeg ▸ B.bottMonomial_mem_bottHomogeneousSubmodule R e)
    · rw [hzero e hdeg, zero_smul]; exact Submodule.zero_mem _

/-- Every degree-$2$ cohomology class $z \in H^2(B_h; R)$ decomposes uniquely in the generators
$x_k$ with coefficients `h2Coord R k z`. -/
theorem eq_sum_h2Coord_smul_of_mem_bottHomogeneousSubmodule_one {B : GeneralizedBottTower h}
    {R : Type*} [CommRing R] {z : B.BottCohomologyRing R}
    (hz : z ∈ B.bottHomogeneousSubmodule R 1) :
    z = ∑ k : Fin h, B.h2Coord R k z • B.bottCohomologyGen R k := by
  let w : B.BottCohomologyRing R := ∑ k : Fin h, B.h2Coord R k z • B.bottCohomologyGen R k
  have hw : w ∈ B.bottHomogeneousSubmodule R 1 :=
    Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (B.bottCohomologyGen_mem_bottHomogeneousSubmodule_one R k)
  refine (B.bottMonomialBasis R).repr.injective (Finsupp.ext fun e ↦ ?_)
  by_cases hdeg : ∑ i : Fin h, (e i).val = 1
  · obtain ⟨k, hk1, hk0⟩ : ∃ k : Fin h, (e k).val = 1 ∧ ∀ i : Fin h, i ≠ k → (e i).val = 0 := by
      have hne : ∃ k : Fin h, (e k).val ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin h, (e i).val = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨k, hk⟩ := hne
      have hsplit : (e k).val + ∑ i ∈ Finset.univ.erase k, (e i).val = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun i : Fin h ↦ (e i).val) (Finset.mem_univ k), hdeg]
      have hk1 : (e k).val = 1 := by omega
      have hrest : ∑ i ∈ Finset.univ.erase k, (e i).val = 0 := by omega
      exact ⟨k, hk1, fun i hik ↦
        Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)⟩
    have he : e = B.h2UnitIndex k := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [h2UnitIndex, hk1]
      · simp [h2UnitIndex, hik, hk0 i hik]
    subst he
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, ← h2Coord]
    exact (B.h2Coord_sum_smul_gen R (fun j ↦ B.h2Coord R j z) k).symm
  · rw [mem_bottHomogeneousSubmodule_iff_coord_eq_zero.mp hz e hdeg,
      mem_bottHomogeneousSubmodule_iff_coord_eq_zero.mp hw e hdeg]

section H2AndQuad

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

/-- The canonical $R$-module basis $\{x_0, \dots, x_{h-1}\}$ of $H^2(B_h; R)$. -/
noncomputable def h2Basis : Module.Basis (Fin h) R (B.bottHomogeneousSubmodule R 1) :=
  Module.Basis.ofEquivFun
    { toFun := fun z k ↦ B.h2Coord R k z.1
      invFun := fun c ↦
        ⟨∑ k : Fin h, c k • B.bottCohomologyGen R k,
          Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (B.bottCohomologyGen_mem_bottHomogeneousSubmodule_one R k)⟩
      map_add' := fun x y ↦ funext fun k ↦ map_add (B.h2Coord R k) x.1 y.1
      map_smul' := fun r x ↦ funext fun k ↦ map_smul (B.h2Coord R k) r x.1
      left_inv := fun z ↦
        Subtype.ext (eq_sum_h2Coord_smul_of_mem_bottHomogeneousSubmodule_one z.2).symm
      right_inv := fun c ↦ funext fun k ↦ B.h2Coord_sum_smul_gen R c k }

@[simp, grind =]
lemma h2Basis_repr (z : B.bottHomogeneousSubmodule R 1) (k : Fin h) :
    (B.h2Basis R).repr z k = B.h2Coord R k z.1 := by
  rfl

@[simp, grind =]
lemma h2Basis_apply (k : Fin h) :
    (B.h2Basis R k : B.BottCohomologyRing R) = B.bottCohomologyGen R k := by
  have heq : B.h2Basis R k = ⟨B.bottCohomologyGen R k,
      B.bottCohomologyGen_mem_bottHomogeneousSubmodule_one R k⟩ :=
    (B.h2Basis R).repr.injective (Finsupp.ext fun j ↦ by
      rw [Module.Basis.repr_self, Finsupp.single_apply, h2Basis_repr, h2Coord_gen])
  exact congr_arg Subtype.val heq

private def quadIndex {k : Fin h} (hk : 1 < B.fiberDim k) : BottMonomialIndex B :=
  fun i ↦ if hi : i = k then ⟨2, hi ▸ Nat.succ_lt_succ hk⟩ else ⟨0, Nat.succ_pos _⟩

private lemma bottMonomial_quadIndex {k : Fin h} (hk : 1 < B.fiberDim k) :
    B.bottMonomial R (B.quadIndex hk) = B.bottCohomologyGen R k ^ 2 := by
  rw [bottMonomial_def, Finset.prod_eq_single k]
  · simp [quadIndex]
  · intro i _ hik; simp [quadIndex, hik]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

private def pairIndex {i j : Fin h} (_hij : i ≠ j) : BottMonomialIndex B :=
  fun m ↦ if m = i ∨ m = j then ⟨1, Nat.succ_lt_succ (B.fiberDim_pos m)⟩ else ⟨0, Nat.succ_pos _⟩

private lemma bottMonomial_pairIndex {i j : Fin h} (hij : i ≠ j) :
    B.bottMonomial R (B.pairIndex hij) = B.bottCohomologyGen R i * B.bottCohomologyGen R j := by
  rw [bottMonomial_def, ← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin h)))]
  · rw [Finset.prod_pair hij]; simp [pairIndex]
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [pairIndex, hm.1, hm.2]

/-- The degree-$4$ quadratic coordinate functional extracting the coefficient of $x_k^2$ in the
canonical monomial basis whenever $1 < n_k$. -/
noncomputable def quadCoord {k : Fin h} (hk : 1 < B.fiberDim k) :
    B.BottCohomologyRing R →ₗ[R] R :=
  (B.bottMonomialBasis R).coord (B.quadIndex hk)

private lemma quadCoord_gen_mul_gen_of_ne {k : Fin h} (hk : 1 < B.fiberDim k)
    {i j : Fin h} (hij : i ≠ j) :
    B.quadCoord R hk (B.bottCohomologyGen R i * B.bottCohomologyGen R j) = 0 := by
  rw [quadCoord, ← bottMonomial_pairIndex B R hij, ← bottMonomialBasis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hne : B.pairIndex hij ≠ B.quadIndex hk := fun heq ↦ by
    have hval := congr_arg (fun f : BottMonomialIndex B ↦ (f k).val) heq
    dsimp only [pairIndex, quadIndex] at hval
    split_ifs at hval <;> simp_all
  simp [hne]

/-- Value of `quadCoord` on any product $x_i x_j$ of degree-$2$ generators: equal to $1$ if
$i = j = k$ and $0$ otherwise. -/
@[simp, grind =]
theorem quadCoord_gen_mul_gen {k : Fin h} (hk : 1 < B.fiberDim k) (i j : Fin h) :
    B.quadCoord R hk (B.bottCohomologyGen R i * B.bottCohomologyGen R j) =
      if i = k ∧ j = k then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      simp only [and_self, ↓reduceIte]
      rw [← sq, ← bottMonomial_quadIndex B R hk, ← bottMonomialBasis_apply,
        quadCoord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    · simp only [hik, false_and, ↓reduceIte]
      by_cases hi : 1 < B.fiberDim i
      · rw [← sq, ← bottMonomial_quadIndex B R hi, ← bottMonomialBasis_apply, quadCoord,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        have hne : B.quadIndex hi ≠ B.quadIndex hk := fun heq ↦ by
          have hval := congr_arg (fun f : BottMonomialIndex B ↦ (f k).val) heq
          simp [quadIndex, Ne.symm hik] at hval
        simp [hne]
      · have hdim : B.fiberDim i = 1 := le_antisymm (not_lt.mp hi) (B.fiberDim_pos i)
        have hrel := B.bottCohomologyGen_pow_add_sum_stageChernClass_eq_zero R i
        rw [hdim, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton] at hrel
        have hsq : B.bottCohomologyGen R i * B.bottCohomologyGen R i =
            -(B.stageChernClass R i 1 * B.bottCohomologyGen R i) := by
          rw [← sq]; exact eq_neg_of_add_eq_zero_left (by simpa using hrel)
        rw [hsq, map_neg, stageChernClass_one_eq_sum, Finset.sum_mul, map_sum, neg_eq_zero]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [smul_mul_assoc, map_smul]
        by_cases hmi : m = i
        · subst hmi
          have hexp : ∑ r : Fin (B.fiberDim m), (B.exponent m r m : R) = 0 :=
            Finset.sum_eq_zero fun r _ ↦ by
              rw [B.exponent_eq_zero_of_ge m r m le_rfl, Int.cast_zero]
          rw [hexp, zero_smul]
        · rw [quadCoord_gen_mul_gen_of_ne B R hk hmi, smul_zero]
  · simp only [show ¬ (i = k ∧ j = k) from fun h ↦ hij (h.1.trans h.2.symm), ↓reduceIte]
    exact quadCoord_gen_mul_gen_of_ne B R hk hij

/-- Over any nontrivial commutative ring $R$, if $1 < n_k$ then $x_k^2 \neq 0$ in
$H^*(B_h; R)$. -/
theorem bottCohomologyGen_sq_ne_zero [Nontrivial R] {k : Fin h} (hk : 1 < B.fiberDim k) :
    B.bottCohomologyGen R k ^ 2 ≠ 0 := by
  intro h0
  have h1 := congr_arg (B.quadCoord R hk) h0
  rw [sq, quadCoord_gen_mul_gen, map_zero] at h1
  simp at h1

end H2AndQuad

end MonomialBasisAndCoords

section SingleFiberScalarChangeAndPerm

variable {h : ℕ}

/-- Single-fiber evaluation homomorphism $H^*(B_h; R) \to_{\mathrm{Alg}} R[t] / (t^{n_i + 1})$
sending $x_i \mapsto [t]$ and $x_j \mapsto 0$ for all $j \neq i$. -/
noncomputable def singleFiberEval (B : GeneralizedBottTower h) (R : Type*) [CommRing R]
    (i : Fin h) :
    B.BottCohomologyRing R →ₐ[R] AdjoinRoot ((Polynomial.X : Polynomial R) ^ (B.fiberDim i + 1)) :=
  let p : Polynomial R := (Polynomial.X : Polynomial R) ^ (B.fiberDim i + 1)
  let ev : MvPolynomial (Fin h) R →ₐ[R] AdjoinRoot p :=
    MvPolynomial.aeval fun j ↦ if j = i then AdjoinRoot.root p else 0
  B.bottCohomologyLift R ev fun k ↦ by
    rw [stageRelationPoly_def, map_mul]
    by_cases hki : k = i
    · subst hki
      have hevX : ev (MvPolynomial.X k) = AdjoinRoot.root p := by simp [ev]
      rw [hevX, map_prod]
      have hroot0 : ∀ r : Fin (B.fiberDim k), ev (B.lineBundleRootPoly R k r) = 0 := fun r ↦ by
        rw [lineBundleRootPoly_def, map_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [map_smul]
        by_cases hmk : m = k
        · subst hmk; rw [B.exponent_eq_zero_of_ge m r m le_rfl, Int.cast_zero, zero_smul]
        · simp [ev, hmk]
      have hprod : ∏ r : Fin (B.fiberDim k), ev (MvPolynomial.X k + B.lineBundleRootPoly R k r) =
          AdjoinRoot.root p ^ B.fiberDim k := by
        have hterm : ∀ r : Fin (B.fiberDim k),
            ev (MvPolynomial.X k + B.lineBundleRootPoly R k r) = AdjoinRoot.root p := fun r ↦ by
          rw [map_add, hevX, hroot0 r, add_zero]
        simp [hterm]
      rw [hprod, ← pow_succ']
      have hmk := AdjoinRoot.mk_self (f := p)
      rwa [map_pow] at hmk
    · have : ev (MvPolynomial.X k) = 0 := by simp [ev, hki]
      rw [this, zero_mul]

@[simp, grind =]
lemma singleFiberEval_gen (B : GeneralizedBottTower h) (R : Type*) [CommRing R] (i j : Fin h) :
    B.singleFiberEval R i (B.bottCohomologyGen R j) =
      if j = i then AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ (B.fiberDim i + 1))
      else 0 := by
  rw [bottCohomologyGen_def, singleFiberEval, bottCohomologyLift_mk, MvPolynomial.aeval_X]

/-- Over a reduced commutative ring $R$, if a degree-$2$ class $z \in H^2(B_h; R)$ has non-zero
$i$-th coordinate `h2Coord R i z ≠ 0`, then $z^{n_i} \neq 0$ in $H^*(B_h; R)$. -/
theorem pow_fiberDim_ne_zero_of_h2Coord_ne_zero {B : GeneralizedBottTower h}
    {R : Type*} [CommRing R] [IsReduced R] {i : Fin h} {z : B.BottCohomologyRing R}
    (hz : z ∈ B.bottHomogeneousSubmodule R 1) (hcoord : B.h2Coord R i z ≠ 0) :
    z ^ B.fiberDim i ≠ 0 := by
  have : Nontrivial R := ⟨B.h2Coord R i z, 0, hcoord⟩
  intro hpow
  have hev := congr_arg (B.singleFiberEval R i) hpow
  rw [map_pow, map_zero, eq_sum_h2Coord_smul_of_mem_bottHomogeneousSubmodule_one hz, map_sum,
    Finset.sum_eq_single i] at hev
  · rw [map_smul, singleFiberEval_gen] at hev
    simp only [↓reduceIte, smul_pow] at hev
    let p : Polynomial R := (Polynomial.X : Polynomial R) ^ (B.fiberDim i + 1)
    let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := R) (B.fiberDim i + 1))
    have hdeg : pb.dim = B.fiberDim i + 1 := Polynomial.natDegree_X_pow (B.fiberDim i + 1)
    have hidx : B.fiberDim i < pb.dim := by omega
    have hbasis : AdjoinRoot.root p ^ B.fiberDim i = pb.basis ⟨B.fiberDim i, hidx⟩ := by
      rw [pb.basis_eq_pow]; rfl
    rw [hbasis] at hev
    have hcoeff := congr_arg (fun x ↦ pb.basis.repr x ⟨B.fiberDim i, hidx⟩) hev
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact hcoord (IsReduced.eq_zero _ ⟨B.fiberDim i, hcoeff⟩)
  · intro j _ hji; rw [map_smul, singleFiberEval_gen]; simp [hji]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

section ScalarChange

variable (B : GeneralizedBottTower h) {R S : Type*} [CommRing R] [CommRing S]

private lemma map_lineBundleRootPoly (f : R →+* S) (i : Fin h) (r : Fin (B.fiberDim i)) :
    MvPolynomial.map f (B.lineBundleRootPoly R i r) = B.lineBundleRootPoly S i r := by
  rw [lineBundleRootPoly_def, lineBundleRootPoly_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, map_intCast]

private lemma map_stageRelationPoly (f : R →+* S) (i : Fin h) :
    MvPolynomial.map f (B.stageRelationPoly R i) = B.stageRelationPoly S i := by
  rw [stageRelationPoly_def, stageRelationPoly_def, map_mul, MvPolynomial.map_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ by
    rw [map_add, MvPolynomial.map_X, map_lineBundleRootPoly]

/-- Change of coefficient rings $H^*(B_h; R) \to+* H^*(B_h; S)$ induced by $f : R \to+* S$. -/
noncomputable def mapScalarRingHom (f : R →+* S) :
    B.BottCohomologyRing R →+* B.BottCohomologyRing S :=
  B.bottCohomologyRingLift ((B.bottCohomologyMk S).toRingHom.comp (MvPolynomial.map f)) fun i ↦ by
    rw [RingHom.comp_apply, map_stageRelationPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      bottCohomologyMk_stageRelationPoly]

@[simp, grind =]
lemma mapScalarRingHom_mk (f : R →+* S) (p : MvPolynomial (Fin h) R) :
    B.mapScalarRingHom f (B.bottCohomologyMk R p) =
      B.bottCohomologyMk S (MvPolynomial.map f p) := by
  rfl

@[simp, grind =]
lemma mapScalarRingHom_gen (f : R →+* S) (i : Fin h) :
    B.mapScalarRingHom f (B.bottCohomologyGen R i) = B.bottCohomologyGen S i := by
  rw [bottCohomologyGen_def, mapScalarRingHom_mk, MvPolynomial.map_X, bottCohomologyGen_def]

@[simp, grind =]
lemma mapScalarRingHom_bottMonomial (f : R →+* S) (e : BottMonomialIndex B) :
    B.mapScalarRingHom f (B.bottMonomial R e) = B.bottMonomial S e := by
  rw [bottMonomial_def, bottMonomial_def, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, mapScalarRingHom_gen]

lemma mapScalarRingHom_smul (f : R →+* S) (r : R) (x : B.BottCohomologyRing R) :
    B.mapScalarRingHom f (r • x) = f r • B.mapScalarRingHom f x := by
  obtain ⟨p, rfl⟩ := B.bottCohomologyMk_surjective R x
  rw [← map_smul, mapScalarRingHom_mk, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
    ← MvPolynomial.smul_eq_C_mul, map_smul, mapScalarRingHom_mk]

/-- Base change along $f : R \to+* S$ acts coordinatewise on the canonical monomial basis. -/
theorem bottMonomialBasis_repr_mapScalarRingHom (f : R →+* S) (x : B.BottCohomologyRing R)
    (e : BottMonomialIndex B) :
    (B.bottMonomialBasis S).repr (B.mapScalarRingHom f x) e =
      f ((B.bottMonomialBasis R).repr x e) := by
  rw [← Module.Basis.coord_apply]
  conv_lhs => rw [← (B.bottMonomialBasis R).sum_repr x]
  rw [map_sum, map_sum, Finset.sum_eq_single e]
  · rw [mapScalarRingHom_smul, bottMonomialBasis_apply, mapScalarRingHom_bottMonomial,
      ← bottMonomialBasis_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro e' _ hne
    rw [mapScalarRingHom_smul, bottMonomialBasis_apply, mapScalarRingHom_bottMonomial,
      ← bottMonomialBasis_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm, smul_zero]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Degree-$2$ coordinates commute with scalar base change. -/
theorem h2Coord_mapScalarRingHom (f : R →+* S) (k : Fin h) (x : B.BottCohomologyRing R) :
    B.h2Coord S k (B.mapScalarRingHom f x) = f (B.h2Coord R k x) :=
  B.bottMonomialBasis_repr_mapScalarRingHom f x (B.h2UnitIndex k)

/-- Degree-$4$ quadratic coordinates commute with scalar base change. -/
theorem quadCoord_mapScalarRingHom (f : R →+* S) {k : Fin h} (hk : 1 < B.fiberDim k)
    (x : B.BottCohomologyRing R) :
    B.quadCoord S hk (B.mapScalarRingHom f x) = f (B.quadCoord R hk x) :=
  B.bottMonomialBasis_repr_mapScalarRingHom f x (B.quadIndex hk)

/-- Base change along an injective ring homomorphism $f : R \hookrightarrow S$ is injective on
cohomology rings. -/
theorem mapScalarRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (B.mapScalarRingHom f) := by
  intro x y hxy
  refine (B.bottMonomialBasis R).repr.injective (Finsupp.ext fun e ↦ hf ?_)
  rw [← bottMonomialBasis_repr_mapScalarRingHom, ← bottMonomialBasis_repr_mapScalarRingHom, hxy]

end ScalarChange

/-- Canonical rationalization ring homomorphism
$H^*(B_h; \mathbb{Z}) \to+* H^*(B_h; \mathbb{Q})$. -/
noncomputable def intToRatHom (B : GeneralizedBottTower h) :
    B.BottCohomologyRing ℤ →+* B.BottCohomologyRing ℚ :=
  B.mapScalarRingHom (Int.castRingHom ℚ)

theorem intToRatHom_def (B : GeneralizedBottTower h) :
    B.intToRatHom = B.mapScalarRingHom (Int.castRingHom ℚ) := by
  rfl

/-- The rationalization homomorphism $H^*(B_h; \mathbb{Z}) \to+* H^*(B_h; \mathbb{Q})$ is
injective. -/
theorem intToRatHom_injective (B : GeneralizedBottTower h) :
    Function.Injective B.intToRatHom :=
  B.mapScalarRingHom_injective Int.cast_injective

private lemma isHomogeneous_aeval_of_isHomogeneous_one {R : Type*} [CommRing R]
    {f : Fin h → MvPolynomial (Fin h) R} (hf : ∀ i : Fin h, (f i).IsHomogeneous 1)
    {d : ℕ} {p : MvPolynomial (Fin h) R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hsum : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ i ∈ m.support, f i ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) :=
    MvPolynomial.IsHomogeneous.prod m.support (fun i ↦ f i ^ m i) (fun i ↦ m i) fun i _ ↦ by
      simpa using (hf i).pow (m i)
  rw [hsum] at hprod
  exact hprod

private lemma lift_graded_int_ringEquiv {B₁ B₂ : GeneralizedBottTower h}
    (Φ : B₁.BottCohomologyRing ℤ ≃+* B₂.BottCohomologyRing ℤ)
    (hΦ : IsGradedRingEquiv
      (fun d ↦ (B₁.bottHomogeneousSubmodule ℤ d : Set _))
      (fun d ↦ (B₂.bottHomogeneousSubmodule ℤ d : Set _)) Φ) :
    let fZ : Fin h → MvPolynomial (Fin h) ℤ :=
      fun i ↦ ∑ k : Fin h, B₂.h2Coord ℤ k (Φ (B₁.bottCohomologyGen ℤ i)) • MvPolynomial.X k
    (∀ i, (fZ i).IsHomogeneous 1) ∧
    ∀ p : MvPolynomial (Fin h) ℤ,
      B₂.bottCohomologyMk ℤ (MvPolynomial.aeval fZ p) = Φ (B₁.bottCohomologyMk ℤ p) := by
  intro fZ
  have hcomp : (B₂.bottCohomologyMk ℤ).toRingHom.comp (MvPolynomial.aeval fZ).toRingHom =
      Φ.toRingHom.comp (B₁.bottCohomologyMk ℤ).toRingHom := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X]
    have hmem : Φ (B₁.bottCohomologyGen ℤ i) ∈ B₂.bottHomogeneousSubmodule ℤ 1 :=
      (hΦ 1 (B₁.bottCohomologyGen ℤ i)).mpr
        (B₁.bottCohomologyGen_mem_bottHomogeneousSubmodule_one ℤ i)
    rw [← bottCohomologyGen_def, eq_sum_h2Coord_smul_of_mem_bottHomogeneousSubmodule_one hmem]
    simp only [fZ, map_sum, map_zsmul, bottCohomologyGen_def]; rfl
  exact ⟨fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]; exact (MvPolynomial.isHomogeneous_X ℤ k).C_mul _,
    fun p ↦ DFunLike.congr_fun hcomp p⟩

private lemma aeval_linear_comp_eq_X {B : GeneralizedBottTower h} (A C : Fin h → Fin h → ℤ)
    (hmk : ∀ i : Fin h,
      B.bottCohomologyMk ℤ
        (MvPolynomial.aeval (fun j ↦ ∑ k : Fin h, A j k • (MvPolynomial.X k : MvPolynomial _ ℤ))
          (∑ j : Fin h, C i j • (MvPolynomial.X j : MvPolynomial _ ℤ))) =
        B.bottCohomologyGen ℤ i)
    (i : Fin h) :
    MvPolynomial.aeval (fun j ↦ ∑ k : Fin h, A j k • (MvPolynomial.X k : MvPolynomial _ ℤ))
      (∑ j : Fin h, C i j • (MvPolynomial.X j : MvPolynomial _ ℤ)) = MvPolynomial.X i := by
  have hexp : MvPolynomial.aeval
      (fun j ↦ ∑ k : Fin h, A j k • (MvPolynomial.X k : MvPolynomial _ ℤ))
      (∑ j : Fin h, C i j • (MvPolynomial.X j : MvPolynomial _ ℤ)) =
      ∑ k : Fin h, (∑ j : Fin h, C i j * A j k) • MvPolynomial.X k := by
    simp only [map_sum, map_zsmul, MvPolynomial.aeval_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_smul ..).symm
  rw [hexp]
  have hmk' := hmk i
  rw [hexp, map_sum] at hmk'
  have hcoef : ∀ k : Fin h, ∑ j : Fin h, C i j * A j k = if i = k then 1 else 0 := fun k ↦ by
    have hc := congr_arg (B.h2Coord ℤ k) hmk'
    rw [map_sum, Finset.sum_eq_single k, h2Coord_gen] at hc
    · rw [map_zsmul, ← bottCohomologyGen_def, map_zsmul, h2Coord_gen] at hc
      simpa using hc
    · intro x _ hxk
      rw [map_zsmul, ← bottCohomologyGen_def, map_zsmul, h2Coord_gen]
      simp [hxk]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  simp_rw [hcoef]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- A $\mathbb{Z}$-trivial generalized Bott tower is $R$-trivial over every commutative ring $R$. -/
theorem IsZTrivial.isRingTrivial {B : GeneralizedBottTower h} (hB : B.IsZTrivial)
    (R : Type*) [CommRing R] : B.IsRingTrivial R := by
  let B₀ := trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos
  obtain ⟨Φ, hΦ⟩ := hB
  let A : Fin h → Fin h → ℤ := fun i k ↦ B₀.h2Coord ℤ k (Φ (B.bottCohomologyGen ℤ i))
  let C : Fin h → Fin h → ℤ := fun i k ↦ B.h2Coord ℤ k (Φ.symm (B₀.bottCohomologyGen ℤ i))
  let fZ : Fin h → MvPolynomial (Fin h) ℤ := fun i ↦ ∑ k : Fin h, A i k • MvPolynomial.X k
  let gZ : Fin h → MvPolynomial (Fin h) ℤ := fun i ↦ ∑ k : Fin h, C i k • MvPolynomial.X k
  obtain ⟨hfZ_hom, hfZ_mk⟩ := lift_graded_int_ringEquiv Φ hΦ
  obtain ⟨hgZ_hom, hgZ_mk⟩ := lift_graded_int_ringEquiv Φ.symm hΦ.symm
  have hfgZ : ∀ i : Fin h, MvPolynomial.aeval fZ (gZ i) = MvPolynomial.X i :=
    aeval_linear_comp_eq_X A C fun i ↦ by
      change B₀.bottCohomologyMk ℤ (MvPolynomial.aeval fZ (gZ i)) = B₀.bottCohomologyGen ℤ i
      rw [hfZ_mk, ← MvPolynomial.aeval_X (R := ℤ) gZ i, hgZ_mk, ← bottCohomologyGen_def,
        RingEquiv.apply_symm_apply]
  have hgfZ : ∀ i : Fin h, MvPolynomial.aeval gZ (fZ i) = MvPolynomial.X i :=
    aeval_linear_comp_eq_X C A fun i ↦ by
      change B.bottCohomologyMk ℤ (MvPolynomial.aeval gZ (fZ i)) = B.bottCohomologyGen ℤ i
      rw [hgZ_mk, ← MvPolynomial.aeval_X (R := ℤ) fZ i, hfZ_mk, ← bottCohomologyGen_def,
        RingEquiv.symm_apply_apply]
  let ιR : ℤ →+* R := Int.castRingHom R
  let fR : Fin h → MvPolynomial (Fin h) R := fun i ↦ MvPolynomial.map ιR (fZ i)
  let gR : Fin h → MvPolynomial (Fin h) R := fun i ↦ MvPolynomial.map ιR (gZ i)
  have haeval_map : ∀ (u : Fin h → MvPolynomial (Fin h) ℤ) (p : MvPolynomial (Fin h) ℤ),
      MvPolynomial.aeval (fun i ↦ MvPolynomial.map ιR (u i)) (MvPolynomial.map ιR p) =
        MvPolynomial.map ιR (MvPolynomial.aeval u p) := fun u p ↦ by
    have hcomp : (MvPolynomial.aeval (fun i ↦ MvPolynomial.map ιR (u i))).toRingHom.comp
        (MvPolynomial.map ιR) = (MvPolynomial.map ιR).comp (MvPolynomial.aeval u).toRingHom :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i ↦ by simp
    exact DFunLike.congr_fun hcomp p
  let toTriv : B.BottCohomologyRing R →ₐ[R] B₀.BottCohomologyRing R :=
    B.bottCohomologyLift R ((B₀.bottCohomologyMk R).comp (MvPolynomial.aeval fR)) fun i ↦ by
      rw [AlgHom.comp_apply, ← B.map_stageRelationPoly ιR i, haeval_map,
        ← B₀.mapScalarRingHom_mk ιR, hfZ_mk, bottCohomologyMk_stageRelationPoly, map_zero, map_zero]
  let fromTriv : B₀.BottCohomologyRing R →ₐ[R] B.BottCohomologyRing R :=
    B₀.bottCohomologyLift R ((B.bottCohomologyMk R).comp (MvPolynomial.aeval gR)) fun i ↦ by
      rw [AlgHom.comp_apply, ← B₀.map_stageRelationPoly ιR i, haeval_map,
        ← B.mapScalarRingHom_mk ιR, hgZ_mk, bottCohomologyMk_stageRelationPoly, map_zero, map_zero]
  have hcomp₁ : toTriv.comp fromTriv = AlgHom.id R (B₀.BottCohomologyRing R) :=
    bottCohomologyAlgHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toTriv, fromTriv, bottCohomologyLift_mk,
        MvPolynomial.aeval_X]
      rw [haeval_map, hfgZ i, MvPolynomial.map_X]
  have hcomp₂ : fromTriv.comp toTriv = AlgHom.id R (B.BottCohomologyRing R) :=
    bottCohomologyAlgHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toTriv, fromTriv, bottCohomologyLift_mk,
        MvPolynomial.aeval_X]
      rw [haeval_map, hgfZ i, MvPolynomial.map_X]
  refine ⟨(AlgEquiv.ofAlgHom toTriv fromTriv hcomp₁ hcomp₂).toRingEquiv,
    isGradedRingEquiv_iff.mpr ⟨fun d x hx ↦ ?_, fun d y hy ↦ ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
    exact mem_bottHomogeneousSubmodule_iff.mpr
      ⟨MvPolynomial.aeval fR p,
        isHomogeneous_aeval_of_isHomogeneous_one (fun i ↦ (hfZ_hom i).map ιR) hp, by rfl⟩
  · obtain ⟨q, hq, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hy
    exact mem_bottHomogeneousSubmodule_iff.mpr
      ⟨MvPolynomial.aeval gR q,
        isHomogeneous_aeval_of_isHomogeneous_one (fun i ↦ (hgZ_hom i).map ιR) hq, by rfl⟩

/-- Every $\mathbb{Z}$-trivial generalized Bott tower is $\mathbb{Q}$-trivial. -/
theorem IsZTrivial.isQTrivial {B : GeneralizedBottTower h} (hB : B.IsZTrivial) : B.IsQTrivial :=
  hB.isRingTrivial ℚ

section StagePerm

variable (B : GeneralizedBottTower h) (R : Type*) [CommRing R]

private lemma rename_permute_lineBundleRootPoly (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) (i : Fin h) (r : Fin (B.fiberDim (σ i))) :
    MvPolynomial.rename σ ((B.permute σ hσ).lineBundleRootPoly R i r) =
      B.lineBundleRootPoly R (σ i) r := by
  rw [lineBundleRootPoly_def (B.permute σ hσ) R i r, lineBundleRootPoly_def B R (σ i) r, map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, MvPolynomial.rename_X, permute_exponent]).trans ?_
  exact Equiv.sum_comp σ
    (fun k ↦ (B.exponent (σ i) r k : R) • (MvPolynomial.X k : MvPolynomial (Fin h) R))

private lemma rename_permute_stageRelationPoly (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) (i : Fin h) :
    MvPolynomial.rename σ ((B.permute σ hσ).stageRelationPoly R i) =
      B.stageRelationPoly R (σ i) := by
  rw [stageRelationPoly_def, stageRelationPoly_def, map_mul, MvPolynomial.rename_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun (r : Fin (B.fiberDim (σ i))) _ ↦ by
    rw [map_add, MvPolynomial.rename_X, B.rename_permute_lineBundleRootPoly R σ hσ i r]

/-- The $R$-algebra isomorphism $H^*(B^\sigma; R) \simeq_R H^*(B; R)$ induced by an admissible
stage permutation $\sigma$, sending $x_i \mapsto x_{\sigma(i)}$. -/
noncomputable def permuteCohomologyAlgEquiv (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) :
    (B.permute σ hσ).BottCohomologyRing R ≃ₐ[R] B.BottCohomologyRing R := by
  let toB : (B.permute σ hσ).BottCohomologyRing R →ₐ[R] B.BottCohomologyRing R :=
    (B.permute σ hσ).bottCohomologyLift R ((B.bottCohomologyMk R).comp (MvPolynomial.rename σ))
      fun i ↦ by
        rw [AlgHom.comp_apply, rename_permute_stageRelationPoly, bottCohomologyMk_stageRelationPoly]
  let fromB : B.BottCohomologyRing R →ₐ[R] (B.permute σ hσ).BottCohomologyRing R :=
    B.bottCohomologyLift R (((B.permute σ hσ).bottCohomologyMk R).comp (MvPolynomial.rename σ.symm))
      fun i ↦ by
        have hcomp : (MvPolynomial.rename σ.symm).comp (MvPolynomial.rename σ) =
            AlgHom.id R (MvPolynomial (Fin h) R) := MvPolynomial.algHom_ext fun j ↦ by simp
        have h1 := B.rename_permute_stageRelationPoly R σ hσ (σ.symm i)
        rw [Equiv.apply_symm_apply] at h1
        have hrel : MvPolynomial.rename σ.symm (B.stageRelationPoly R i) =
            (B.permute σ hσ).stageRelationPoly R (σ.symm i) := by
          rw [← h1]
          exact DFunLike.congr_fun hcomp ((B.permute σ hσ).stageRelationPoly R (σ.symm i))
        rw [AlgHom.comp_apply, hrel, bottCohomologyMk_stageRelationPoly]
  exact AlgEquiv.ofAlgHom toB fromB
    (bottCohomologyAlgHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toB, fromB, bottCohomologyLift_mk,
        MvPolynomial.rename_X, Equiv.apply_symm_apply])
    (bottCohomologyAlgHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toB, fromB, bottCohomologyLift_mk,
        MvPolynomial.rename_X, Equiv.symm_apply_apply])

@[simp, grind =]
lemma permuteCohomologyAlgEquiv_mk (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ)
    (p : MvPolynomial (Fin h) R) :
    B.permuteCohomologyAlgEquiv R σ hσ ((B.permute σ hσ).bottCohomologyMk R p) =
      B.bottCohomologyMk R (MvPolynomial.rename σ p) := by
  rfl

@[simp, grind =]
lemma permuteCohomologyAlgEquiv_gen (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ)
    (i : Fin h) :
    B.permuteCohomologyAlgEquiv R σ hσ ((B.permute σ hσ).bottCohomologyGen R i) =
      B.bottCohomologyGen R (σ i) := by
  rw [bottCohomologyGen_def, permuteCohomologyAlgEquiv_mk, MvPolynomial.rename_X,
    bottCohomologyGen_def]

@[simp, grind =]
lemma permuteCohomologyAlgEquiv_symm_mk (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ)
    (p : MvPolynomial (Fin h) R) :
    (B.permuteCohomologyAlgEquiv R σ hσ).symm (B.bottCohomologyMk R p) =
      (B.permute σ hσ).bottCohomologyMk R (MvPolynomial.rename σ.symm p) := by
  rfl

@[simp, grind =]
lemma permuteCohomologyAlgEquiv_symm_gen (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ)
    (i : Fin h) :
    (B.permuteCohomologyAlgEquiv R σ hσ).symm (B.bottCohomologyGen R i) =
      (B.permute σ hσ).bottCohomologyGen R (σ.symm i) := by
  rw [bottCohomologyGen_def, permuteCohomologyAlgEquiv_symm_mk, MvPolynomial.rename_X,
    bottCohomologyGen_def]

/-- `permuteCohomologyAlgEquiv` is a graded ring isomorphism. -/
theorem isGradedRingEquiv_permuteCohomologyAlgEquiv (σ : Equiv.Perm (Fin h))
    (hσ : B.IsAdmissibleStagePerm σ) :
    IsGradedRingEquiv
      (fun d ↦ ((B.permute σ hσ).bottHomogeneousSubmodule R d : Set _))
      (fun d ↦ (B.bottHomogeneousSubmodule R d : Set _))
      (B.permuteCohomologyAlgEquiv R σ hσ).toRingEquiv :=
  isGradedRingEquiv_iff.mpr
    ⟨fun _ _ hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hx
      exact mem_bottHomogeneousSubmodule_iff.mpr
        ⟨MvPolynomial.rename σ p, hp.rename_isHomogeneous, by rfl⟩,
    fun _ _ hy ↦ by
      obtain ⟨q, hq, rfl⟩ := mem_bottHomogeneousSubmodule_iff.mp hy
      exact mem_bottHomogeneousSubmodule_iff.mpr
        ⟨MvPolynomial.rename σ.symm q, hq.rename_isHomogeneous, by rfl⟩⟩

/-- Admissible stage permutations preserve $R$-triviality over every commutative ring $R$. -/
theorem isRingTrivial_permute (σ : Equiv.Perm (Fin h)) (hσ : B.IsAdmissibleStagePerm σ) :
    (B.permute σ hσ).IsRingTrivial R ↔ B.IsRingTrivial R := by
  let B₀ := trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos
  have hσ₀ : B₀.IsAdmissibleStagePerm σ :=
    isAdmissibleStagePerm_trivialGeneralizedBottTower B.fiberDim B.fiberDim_pos σ
  let eB := (B.permuteCohomologyAlgEquiv R σ hσ).toRingEquiv
  let e₀ := (B₀.permuteCohomologyAlgEquiv R σ hσ₀).toRingEquiv
  have heB := B.isGradedRingEquiv_permuteCohomologyAlgEquiv R σ hσ
  have he₀ := B₀.isGradedRingEquiv_permuteCohomologyAlgEquiv R σ hσ₀
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨(eB.symm.trans Φ).trans e₀, (heB.symm.trans hΦ).trans he₀⟩,
    fun ⟨Φ, hΦ⟩ ↦ ⟨(eB.trans Φ).trans e₀.symm, (heB.trans hΦ).trans he₀.symm⟩⟩

end StagePerm

end SingleFiberScalarChangeAndPerm

end GeneralizedBottTower

end PaperLib.AlgebraicTopology
