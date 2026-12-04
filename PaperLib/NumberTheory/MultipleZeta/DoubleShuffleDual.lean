module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleLie
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Coalgebra.Convolution
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra

/-!
# Weight-Graded Universal Enveloping Algebra and Graded Dual $\mathcal{U}(L)^\vee$

For any Lie subalgebra `L : LieSubalgebra ℚ IharaLie`, this module defines:
1. The weight-$n$ subspace `ueaWeight L n : Submodule ℚ (UniversalEnvelopingAlgebra ℚ L)` spanned
   by products of weight-homogeneous elements of `L` with total weight $n$, proved mutually
   independent (`iSupIndep_ueaWeight`) via PBW injectivity into
   `UniversalEnvelopingAlgebra ℚ IharaLie.polyLieSubalgebra`.
2. The canonical cocommutative coproduct `ueaComul L` (from `TauCeti.UniversalEnvelopingAlgebra`),
   proved weight-graded (`ueaComul_mem_ueaTensorWeight`).
3. The graded dual `GradedDualUEA L := DirectSum ℕ (fun n ↦ Module.Dual ℚ (ueaWeight L n))`
   built on canonical Mathlib `DirectSum` and `Module.Dual`, equipped with its genuine Mathlib
   `CommRing`, `Algebra ℚ`, and canonical counit `GradedDualUEA.counit : GradedDualUEA L →ₐ[ℚ] ℚ`
   (dual to `ueaComul L`).

## Main definitions

- `PaperLib.MultipleZeta.lieWeight`, `PaperLib.MultipleZeta.ueaWeight`,
  `PaperLib.MultipleZeta.ueaComul`, `PaperLib.MultipleZeta.ueaTensorWeight`,
  `PaperLib.MultipleZeta.ueaGradedSpan`, `PaperLib.MultipleZeta.ueaGradedPiece`,
  `PaperLib.MultipleZeta.ueaGradedEquiv`, `PaperLib.MultipleZeta.ueaWeightProj`,
  `PaperLib.MultipleZeta.ueaGradedRetract`, `PaperLib.MultipleZeta.liftDual`: weight subspaces of
  $L \le \mathrm{IharaLie}$ and $\mathcal{U}(L)$, cocommutative coproduct, and dual projections.
- `PaperLib.MultipleZeta.GradedDualUEA`, `PaperLib.MultipleZeta.GradedDualUEA.gmul`,
  `PaperLib.MultipleZeta.GradedDualUEA.gone`, `PaperLib.MultipleZeta.GradedDualUEA.counitPiece`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit`: graded dual algebra $\mathcal{U}(L)^\vee$ and
  canonical counit.

## Main results

- `PaperLib.MultipleZeta.ueaComul_mem_ueaTensorWeight`,
  `PaperLib.MultipleZeta.iSupIndep_ueaWeight`, `PaperLib.MultipleZeta.isInternal_ueaGradedPiece`:
  weight-grading compatibility of the coproduct and PBW mutual independence of the weight pieces.
- `PaperLib.MultipleZeta.GradedDualUEA.instGCommRing`,
  `PaperLib.MultipleZeta.GradedDualUEA.instGAlgebra`,
  `PaperLib.MultipleZeta.GradedDualUEA.instCommRing`,
  `PaperLib.MultipleZeta.GradedDualUEA.instAlgebra`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit_of_zero`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit_of_ne_zero`: commutative $\mathbb{Q}$-algebra
  structure and counit evaluations on `GradedDualUEA L`.

- `\label{def:mz_ds_dual_uea_weight}`: `PaperLib.MultipleZeta.lieWeight`,
  `PaperLib.MultipleZeta.ueaWeight`, `PaperLib.MultipleZeta.ueaComul`,
  `PaperLib.MultipleZeta.ueaTensorWeight`.
- `\label{thm:mz_ds_dual_uea_grading}`: `PaperLib.MultipleZeta.ueaComul_mem_ueaTensorWeight`,
  `PaperLib.MultipleZeta.iSupIndep_ueaWeight`, `PaperLib.MultipleZeta.ueaGradedSpan`,
  `PaperLib.MultipleZeta.isInternal_ueaGradedPiece`, `PaperLib.MultipleZeta.ueaGradedEquiv`,
  `PaperLib.MultipleZeta.ueaWeightProj`, `PaperLib.MultipleZeta.ueaGradedRetract`,
  `PaperLib.MultipleZeta.ueaGradedRetract_apply_of_mem`.
- `\label{def:mz_ds_dual_graded_dual}`: `PaperLib.MultipleZeta.liftDual`,
  `PaperLib.MultipleZeta.GradedDualUEA`, `PaperLib.MultipleZeta.GradedDualUEA.gmul`,
  `PaperLib.MultipleZeta.GradedDualUEA.gone`, `PaperLib.MultipleZeta.GradedDualUEA.counitPiece`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit`.
- `\label{thm:mz_ds_dual_algebra}`: `PaperLib.MultipleZeta.GradedDualUEA.instGCommRing`,
  `PaperLib.MultipleZeta.GradedDualUEA.instGAlgebra`,
  `PaperLib.MultipleZeta.GradedDualUEA.instCommRing`,
  `PaperLib.MultipleZeta.GradedDualUEA.instAlgebra`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit_of_zero`,
  `PaperLib.MultipleZeta.GradedDualUEA.counit_of_ne_zero`.

## References

- G. Racinet (2002), "Doubles mélanges des polylogarithmes multiples aux racines de l'unité",
  *Publications Mathématiques de l'IHÉS* **95**, 185–231, doi:10.1007/s102400200004.
- K. Ihara, M. Kaneko, and D. Zagier (2006), "Derivation and double shuffle relations for
  multiple zeta values", *Compositio Mathematica* **142**(2), 307–338,
  doi:10.1112/s0010437x0500182x.
- J. Zhao (2016), *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications **12**, World Scientific, doi:10.1142/9634.
- J. E. Humphreys (1972), *Introduction to Lie Algebras and Representation Theory*,
  Graduate Texts in Mathematics **9**, Springer, doi:10.1007/978-1-4612-6398-2.
- M. Aguiar and S. Mahajan (2010), *Monoidal Functors, Species and Hopf Algebras*,
  CRM Monograph Series **29**, American Mathematical Society, doi:10.1090/crmm/029.

## Tags

multiple zeta values, universal enveloping algebra, graded dual, bialgebra, Ihara Lie algebra
-/

public section

namespace PaperLib.MultipleZeta

open scoped DirectSum TensorProduct

section GradedDualUEASection

variable (L : LieSubalgebra ℚ IharaLie)

/-- The weight-$n$ subspace of a Lie subalgebra `L ≤ IharaLie`. -/
@[expose] noncomputable def lieWeight (n : ℕ) : Submodule ℚ L :=
  (IharaLie.weightSubmodule n).comap L.incl.toLinearMap

/-- The weight-$n$ subspace `ueaWeight L n` of `UniversalEnvelopingAlgebra ℚ L`, spanned by
products of weight-homogeneous elements of `L` with total weight $n$. -/
@[expose] noncomputable def ueaWeight (n : ℕ) : Submodule ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  Submodule.span ℚ
    { a | ∃ l : List (Σ i : ℕ, lieWeight L i), (l.map Sigma.fst).sum = n ∧
      (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : L)).prod = a }

lemma one_mem_ueaWeight_zero : (1 : UniversalEnvelopingAlgebra ℚ L) ∈ ueaWeight L 0 :=
  Submodule.subset_span ⟨[], rfl, rfl⟩

lemma mul_mem_ueaWeight {m n : ℕ} {a b : UniversalEnvelopingAlgebra ℚ L}
    (ha : a ∈ ueaWeight L m) (hb : b ∈ ueaWeight L n) : a * b ∈ ueaWeight L (m + n) := by
  have hle : ueaWeight L m * ueaWeight L n ≤ ueaWeight L (m + n) := by
    rw [ueaWeight, ueaWeight, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l₁, hl₁, rfl⟩, _, ⟨l₂, hl₂, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨l₁ ++ l₂, by simp [hl₁, hl₂], by simp⟩
  exact hle (Submodule.mul_mem_mul ha hb)

lemma ι_mem_ueaWeight {n : ℕ} (x : lieWeight L n) :
    UniversalEnvelopingAlgebra.ι ℚ (x : L) ∈ ueaWeight L n :=
  Submodule.subset_span ⟨[⟨n, x⟩], by simp, by simp⟩

/-- The canonical cocommutative coproduct on `UniversalEnvelopingAlgebra ℚ L` sending
$\iota(x) \mapsto \iota(x) \otimes 1 + 1 \otimes \iota(x)$. -/
@[expose] noncomputable def ueaComul :
    UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ]
      TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L) :=
  Bialgebra.comulAlgHom ℚ (UniversalEnvelopingAlgebra ℚ L)

lemma ueaComul_ι (x : L) :
    ueaComul L (UniversalEnvelopingAlgebra.ι ℚ x) =
      UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x :=
  TauCeti.UniversalEnvelopingAlgebra.comul_ι ℚ L x

/-- The total weight-$n$ subspace of $\mathcal{U}(L) \otimes_{\mathbb{Q}} \mathcal{U}(L)$. -/
noncomputable def ueaTensorWeight (n : ℕ) :
    Submodule ℚ
      (TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L)) :=
  ⨆ p ∈ Finset.antidiagonal n,
    Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2)

private lemma mem_ueaTensorWeight_ind {n : ℕ}
    {P : TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L) → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hpure : ∀ p ∈ Finset.antidiagonal n,
      ∀ z ∈ Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2), P z)
    {t : TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L)}
    (ht : t ∈ ueaTensorWeight L n) : P t :=
  Submodule.iSup_induction
    (fun p : ℕ × ℕ ↦ ⨆ (_ : p ∈ Finset.antidiagonal n),
      Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2))
    (motive := P) ht
    (fun p _ hz ↦ Submodule.iSup_induction
      (fun (_ : p ∈ Finset.antidiagonal n) ↦
        Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2))
      (motive := P) hz (fun hp u hu ↦ hpure p hp u hu) h0 hadd)
    h0 hadd

/-- `ueaComul L` is weight-graded: it maps `ueaWeight L n` into `ueaTensorWeight L n`. -/
theorem ueaComul_mem_ueaTensorWeight {n : ℕ} {a : UniversalEnvelopingAlgebra ℚ L}
    (ha : a ∈ ueaWeight L n) : ueaComul L a ∈ ueaTensorWeight L n := by
  have hmul_left : ∀ {m k : ℕ} {u v : UniversalEnvelopingAlgebra ℚ L}
      {t : TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L)},
      u ∈ ueaWeight L m → v ∈ ueaWeight L 0 → t ∈ ueaTensorWeight L k →
      (u ⊗ₜ[ℚ] v) * t ∈ ueaTensorWeight L (m + k) := fun {m k u v t} hu hv ht ↦
    mem_ueaTensorWeight_ind L (P := fun z ↦ (u ⊗ₜ[ℚ] v) * z ∈ ueaTensorWeight L (m + k))
      (by simp) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun p hp z hz ↦ by
        have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2) ≤
            (ueaTensorWeight L (m + k)).comap (LinearMap.mulLeft ℚ (u ⊗ₜ[ℚ] v)) := by
          rw [Submodule.map₂_le]; intro a ha b hb
          change (u ⊗ₜ[ℚ] v) * (a ⊗ₜ[ℚ] b) ∈ ueaTensorWeight L (m + k)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          have hanti : (m + p.1, p.2) ∈ Finset.antidiagonal (m + k) := by
            rw [Finset.mem_antidiagonal] at hp ⊢; omega
          refine Submodule.mem_iSup_of_mem (m + p.1, p.2) (Submodule.mem_iSup_of_mem hanti ?_)
          exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
            (mul_mem_ueaWeight L hu ha) (by simpa using mul_mem_ueaWeight L hv hb)
        exact hle hz) ht
  have hmul_right : ∀ {m k : ℕ} {u v : UniversalEnvelopingAlgebra ℚ L}
      {t : TensorProduct ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra ℚ L)},
      u ∈ ueaWeight L 0 → v ∈ ueaWeight L m → t ∈ ueaTensorWeight L k →
      (u ⊗ₜ[ℚ] v) * t ∈ ueaTensorWeight L (m + k) := fun {m k u v t} hu hv ht ↦
    mem_ueaTensorWeight_ind L (P := fun z ↦ (u ⊗ₜ[ℚ] v) * z ∈ ueaTensorWeight L (m + k))
      (by simp) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun p hp z hz ↦ by
        have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2) ≤
            (ueaTensorWeight L (m + k)).comap (LinearMap.mulLeft ℚ (u ⊗ₜ[ℚ] v)) := by
          rw [Submodule.map₂_le]; intro a ha b hb
          change (u ⊗ₜ[ℚ] v) * (a ⊗ₜ[ℚ] b) ∈ ueaTensorWeight L (m + k)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          have hanti : (p.1, m + p.2) ∈ Finset.antidiagonal (m + k) := by
            rw [Finset.mem_antidiagonal] at hp ⊢; omega
          refine Submodule.mem_iSup_of_mem (p.1, m + p.2) (Submodule.mem_iSup_of_mem hanti ?_)
          exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
            (by simpa using mul_mem_ueaWeight L hu ha) (mul_mem_ueaWeight L hv hb)
        exact hle hz) ht
  have hprod : ∀ l : List (Σ i : ℕ, lieWeight L i),
      ueaComul L (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : L)).prod ∈
        ueaTensorWeight L (l.map Sigma.fst).sum := by
    intro l; induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one]
      refine Submodule.mem_iSup_of_mem (0, 0) (Submodule.mem_iSup_of_mem (by simp) ?_)
      exact Submodule.apply_mem_map₂ (TensorProduct.mk ℚ _ _)
        (one_mem_ueaWeight_zero L) (one_mem_ueaWeight_zero L)
    | cons x l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ueaComul_ι, add_mul]
      exact Submodule.add_mem _
        (hmul_left (ι_mem_ueaWeight L x.2) (one_mem_ueaWeight_zero L) ih)
        (hmul_right (one_mem_ueaWeight_zero L) (ι_mem_ueaWeight L x.2) ih)
  induction ha using Submodule.span_induction with
  | mem a h => rcases h with ⟨l, rfl, rfl⟩; exact hprod l
  | zero => simp
  | add a b _ _ ha' hb' => rw [map_add]; exact Submodule.add_mem _ ha' hb'
  | smul c a _ ha' => rw [map_smul]; exact Submodule.smul_mem _ c ha'

/-- The polynomial-weight subalgebra `L ∩ polyLieSubalgebra` of `L`. -/
private noncomputable def liePolySub : LieSubalgebra ℚ L where
  __ := ⨆ n : ℕ, lieWeight L n
  lie_mem' {x y} hx hy := by
    refine Submodule.iSup_induction (lieWeight L)
      (motive := fun a ↦ ⁅a, y⁆ ∈ ⨆ n : ℕ, lieWeight L n) hx (fun m a ha ↦ ?_) (by simp)
      (fun a b h1 h2 ↦ by rw [add_lie]; exact Submodule.add_mem _ h1 h2)
    exact Submodule.iSup_induction (lieWeight L)
      (motive := fun b ↦ ⁅a, b⁆ ∈ ⨆ n : ℕ, lieWeight L n) hy
      (fun n b hb ↦ Submodule.mem_iSup_of_mem (m + n) (IharaLie.bracket_mem_weightSubmodule ha hb))
      (by simp) (fun b₁ b₂ h1 h2 ↦ by rw [lie_add]; exact Submodule.add_mem _ h1 h2)

/-- Lie inclusion `liePolySub L →ₗ⁅ℚ⁆ IharaLie.polyLieSubalgebra`. -/
private noncomputable def liePolyToAmbient : liePolySub L →ₗ⁅ℚ⁆ IharaLie.polyLieSubalgebra where
  toFun x := ⟨x.1.1, Submodule.iSup_induction (lieWeight L)
    (motive := fun a ↦ a.1 ∈ ⨆ n : ℕ, IharaLie.weightSubmodule n) x.2
    (fun n _ ha ↦ Submodule.mem_iSup_of_mem n ha) (Submodule.zero_mem _)
    (fun _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

private lemma liePolyToAmbient_injective : Function.Injective (liePolyToAmbient L) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : IharaLie.polyLieSubalgebra ↦ z.1) h))

/-- Weight-$n$ graded pieces `ueaWeight L n` are mutually independent inside
`UniversalEnvelopingAlgebra ℚ L` (proved via PBW injectivity into
`UniversalEnvelopingAlgebra ℚ IharaLie.polyLieSubalgebra`). -/
theorem iSupIndep_ueaWeight : iSupIndep (ueaWeight L) := by
  let U := UniversalEnvelopingAlgebra ℚ L
  let U0 := UniversalEnvelopingAlgebra ℚ (liePolySub L)
  let UP := UniversalEnvelopingAlgebra ℚ IharaLie.polyLieSubalgebra
  let j0 : U0 →ₐ[ℚ] U := TauCeti.UniversalEnvelopingAlgebra.map ℚ (liePolySub L).incl
  let jP : U0 →ₐ[ℚ] UP := TauCeti.UniversalEnvelopingAlgebra.map ℚ (liePolyToAmbient L)
  have hj0_inj : Function.Injective j0 :=
    TauCeti.UniversalEnvelopingAlgebra.map_injective ℚ (liePolySub L).incl Subtype.val_injective
  have hjP_inj : Function.Injective jP :=
    TauCeti.UniversalEnvelopingAlgebra.map_injective ℚ (liePolyToAmbient L)
      (liePolyToAmbient_injective L)
  let W0 (n : ℕ) : Submodule ℚ U0 :=
    Submodule.span ℚ
      { a | ∃ l : List (Σ i : ℕ, lieWeight L i), (l.map Sigma.fst).sum = n ∧
        (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ
          (⟨x.2.1, Submodule.mem_iSup_of_mem x.1 x.2.2⟩ : liePolySub L)).prod = a }
  have hj0_ι : ∀ (x : Σ i : ℕ, lieWeight L i),
      j0 (UniversalEnvelopingAlgebra.ι ℚ
        (⟨x.2.1, Submodule.mem_iSup_of_mem x.1 x.2.2⟩ : liePolySub L)) =
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : L) := fun x ↦
    TauCeti.UniversalEnvelopingAlgebra.map_ι ℚ (liePolySub L).incl _
  have hmap0 : ∀ n, (W0 n).map j0.toLinearMap = ueaWeight L n := fun n ↦ by
    rw [Submodule.map_span, ueaWeight]; congr 1; ext a; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨l, hl, ?_⟩
      change (l.map _).prod = j0 (l.map _).prod
      rw [map_list_prod, List.map_map]; congr 1; apply List.map_congr_left; intro x _
      exact (hj0_ι x).symm
    · rintro ⟨l, hl, rfl⟩
      refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
      change j0 (l.map _).prod = (l.map _).prod
      rw [map_list_prod, List.map_map]; congr 1; apply List.map_congr_left; intro x _
      exact hj0_ι x
  have hmapP : ∀ n, (W0 n).map jP.toLinearMap ≤
      TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule IharaLie.polyLieWeight n := fun n ↦ by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl, rfl⟩, rfl⟩
    change jP (l.map _).prod ∈ _
    rw [map_list_prod, List.map_map]
    let l' : List (Σ i : ℕ, IharaLie.polyLieWeight i) :=
      l.map fun x ↦ ⟨x.1, ⟨liePolyToAmbient L ⟨x.2.1, Submodule.mem_iSup_of_mem x.1 x.2.2⟩, x.2.2⟩⟩
    have hsum : (l'.map Sigma.fst).sum = (l.map Sigma.fst).sum := by
      simp [l', List.map_map, Function.comp_def]
    have hprod : (l'.map fun x ↦
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : IharaLie.polyLieSubalgebra)).prod =
        (l.map (⇑jP ∘ fun x ↦ UniversalEnvelopingAlgebra.ι ℚ
          (⟨x.2.1, Submodule.mem_iSup_of_mem x.1 x.2.2⟩ : liePolySub L))).prod := by
      simp only [l', List.map_map]; congr 1; apply List.map_congr_left; intro x _
      exact (TauCeti.UniversalEnvelopingAlgebra.map_ι ℚ (liePolyToAmbient L) _).symm
    rw [← hprod, ← hsum]
    exact TauCeti.UniversalEnvelopingAlgebra.prod_mem_homogeneousSubmodule IharaLie.polyLieWeight l'
  have hindP : iSupIndep
      (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule IharaLie.polyLieWeight) :=
    (TauCeti.UniversalEnvelopingAlgebra.isInternal_homogeneousSubmodule
      IharaLie.polyLieWeight).submodule_iSupIndep
  have hind0 : iSupIndep W0 := by
    rw [iSupIndep_def] at hindP ⊢
    intro n; rw [Submodule.disjoint_def]; intro x hx1 hx2
    apply hjP_inj; rw [map_zero]
    have h1 : jP x ∈ TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
        IharaLie.polyLieWeight n := hmapP n (Submodule.mem_map_of_mem hx1)
    have h2 : jP x ∈ ⨆ i, ⨆ (_ : i ≠ n), TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
        IharaLie.polyLieWeight i :=
      Submodule.iSup_induction (fun i ↦ ⨆ (_ : i ≠ n), W0 i)
        (motive := fun z ↦ jP z ∈ ⨆ i, ⨆ (_ : i ≠ n),
          TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule IharaLie.polyLieWeight i)
        hx2 (fun i _ hz ↦ Submodule.iSup_induction (fun (_ : i ≠ n) ↦ W0 i)
          (motive := fun u ↦ jP u ∈ ⨆ j, ⨆ (_ : j ≠ n),
            TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule IharaLie.polyLieWeight j)
          hz (fun hi _ hu ↦ Submodule.mem_iSup_of_mem i
            (Submodule.mem_iSup_of_mem hi (hmapP i (Submodule.mem_map_of_mem hu))))
          (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb))
        (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    exact Submodule.disjoint_def.mp (hindP n) (jP x) h1 h2
  rw [iSupIndep_def] at hind0 ⊢
  intro n; rw [Submodule.disjoint_def]; intro y hy1 hy2
  rw [← hmap0 n] at hy1
  rcases Submodule.mem_map.mp hy1 with ⟨x, hx1, rfl⟩
  have hx2 : x ∈ ⨆ i, ⨆ (_ : i ≠ n), W0 i := by
    have hmapSup : (⨆ i, ⨆ (_ : i ≠ n), W0 i).map j0.toLinearMap =
        ⨆ i, ⨆ (_ : i ≠ n), ueaWeight L i := by simp_rw [Submodule.map_iSup, hmap0]
    rw [← hmapSup] at hy2
    rcases Submodule.mem_map.mp hy2 with ⟨x', hx', hxx'⟩
    exact hj0_inj hxx' ▸ hx'
  rw [Submodule.disjoint_def.mp (hind0 n) x hx1 hx2, map_zero]

/-- The graded enveloping subspace $\mathcal{U}(L)_{\mathrm{gr}} =
\bigoplus_{n \ge 0} \mathcal{U}(L)_n \subseteq \mathcal{U}(L)$. -/
@[expose] noncomputable def ueaGradedSpan : Submodule ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  ⨆ n : ℕ, ueaWeight L n

/-- The canonical weight-$n$ piece inside `ueaGradedSpan L`. -/
@[expose] noncomputable def ueaGradedPiece (k : ℕ) : Submodule ℚ (ueaGradedSpan L) :=
  (ueaWeight L k).comap (ueaGradedSpan L).subtype

/-- Internal direct-sum decomposition of `ueaGradedSpan L` into `ueaGradedPiece L k`. -/
theorem isInternal_ueaGradedPiece : DirectSum.IsInternal (ueaGradedPiece L) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]; intro k; rw [Submodule.disjoint_def]
    intro x hx1 hx2; apply Subtype.ext
    have h2 : x.1 ∈ ⨆ i, ⨆ (_ : i ≠ k), ueaWeight L i :=
      Submodule.iSup_induction (fun i ↦ ⨆ (_ : i ≠ k), ueaGradedPiece L i)
        (motive := fun z ↦ z.1 ∈ ⨆ i, ⨆ (_ : i ≠ k), ueaWeight L i) hx2
        (fun i _ hz ↦ Submodule.iSup_induction (fun (_ : i ≠ k) ↦ ueaGradedPiece L i)
          (motive := fun u ↦ u.1 ∈ ⨆ j, ⨆ (_ : j ≠ k), ueaWeight L j) hz
          (fun hi _ hu ↦ Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hu))
          (Submodule.zero_mem _) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb))
        (Submodule.zero_mem _) (fun _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    exact Submodule.disjoint_def.mp (iSupIndep_def.mp (iSupIndep_ueaWeight L) k) x.1 hx1 h2
  · rw [eq_top_iff]; intro x _
    have hmem : ∀ y : UniversalEnvelopingAlgebra ℚ L, (hy : y ∈ ⨆ k : ℕ, ueaWeight L k) →
        (⟨y, hy⟩ : ueaGradedSpan L) ∈ ⨆ k : ℕ, ueaGradedPiece L k := fun y hy ↦
      Submodule.iSup_induction' (ueaWeight L)
        (motive := fun z hz ↦ (⟨z, hz⟩ : ueaGradedSpan L) ∈ ⨆ k : ℕ, ueaGradedPiece L k)
        (fun k _ hz ↦ Submodule.mem_iSup_of_mem k hz) (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) hy
    exact hmem x.1 x.2

/-- Linear equivalence decomposing `ueaGradedSpan L` into `⨁ k, ueaGradedPiece L k`. -/
@[expose] noncomputable def ueaGradedEquiv :
    (⨁ k, ueaGradedPiece L k) ≃ₗ[ℚ] ueaGradedSpan L :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (ueaGradedPiece L))
    (isInternal_ueaGradedPiece L)

/-- The canonical weight-$n$ projection on `ueaGradedSpan L`, landing in `ueaWeight L n`. -/
@[expose] noncomputable def ueaWeightProj (n : ℕ) : ueaGradedSpan L →ₗ[ℚ] ueaWeight L n where
  toFun x := ⟨((ueaGradedEquiv L).symm x n).1.1, ((ueaGradedEquiv L).symm x n).2⟩
  map_add' x y := Subtype.ext (by
    change (((ueaGradedEquiv L).symm (x + y)) n).1.1 = _
    rw [map_add, DirectSum.add_apply]; rfl)
  map_smul' r x := Subtype.ext (by
    change (((ueaGradedEquiv L).symm (r • x)) n).1.1 = _
    rw [map_smul, DirectSum.smul_apply]; rfl)

lemma ueaWeightProj_apply_of_mem {n k : ℕ} (a : ueaWeight L k) :
    (ueaWeightProj L n ⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩ : UniversalEnvelopingAlgebra ℚ L) =
      if k = n then a.1 else 0 := by
  let xk : ueaGradedPiece L k := ⟨⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩, a.2⟩
  have hof : ueaGradedEquiv L (DirectSum.of (fun j ↦ ↥(ueaGradedPiece L j)) k xk) =
      ⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩ := by
    change DirectSum.coeLinearMap (ueaGradedPiece L) (DirectSum.of _ k xk) = _
    rw [DirectSum.coeLinearMap_of]
  have hsymm : (ueaGradedEquiv L).symm ⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩ =
      DirectSum.of (fun j ↦ ↥(ueaGradedPiece L j)) k xk :=
    (ueaGradedEquiv L).injective (by rw [(ueaGradedEquiv L).apply_symm_apply, hof])
  change (((ueaGradedEquiv L).symm ⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩) n).1.1 = _
  rw [hsymm]
  by_cases hkn : k = n
  · subst hkn; rw [ite_eq_left rfl, DirectSum.of_eq_same]
  · rw [ite_eq_right hkn, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]; rfl

/-- Linear retraction `UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ueaGradedSpan L`. -/
@[expose] noncomputable def ueaGradedRetract :
    UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ueaGradedSpan L :=
  ((ueaGradedSpan L).subtype.exists_leftInverse_of_injective (ueaGradedSpan L).ker_subtype).choose

/-- Retraction property of `ueaGradedRetract`: every element of `ueaGradedSpan L` maps to itself. -/
lemma ueaGradedRetract_apply_of_mem {x : UniversalEnvelopingAlgebra ℚ L}
    (hx : x ∈ ueaGradedSpan L) : ueaGradedRetract L x = ⟨x, hx⟩ := by
  have hp := ((ueaGradedSpan L).subtype.exists_leftInverse_of_injective
    (ueaGradedSpan L).ker_subtype).choose_spec
  exact LinearMap.congr_fun hp ⟨x, hx⟩

/-- The canonical weight-$n$ extension of a functional `φ : Module.Dual ℚ (ueaWeight L n)` to
a functional on `UniversalEnvelopingAlgebra ℚ L` vanishing on `ueaWeight L k` for all `k ≠ n`. -/
@[expose] noncomputable def liftDual {n : ℕ} (φ : Module.Dual ℚ (ueaWeight L n)) :
    Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  (φ.comp (ueaWeightProj L n)).comp (ueaGradedRetract L)

lemma liftDual_zero (n : ℕ) :
    liftDual L (0 : Module.Dual ℚ (ueaWeight L n)) = 0 := by ext; simp [liftDual]

lemma liftDual_add {n : ℕ} (f g : Module.Dual ℚ (ueaWeight L n)) :
    liftDual L (f + g) = liftDual L f + liftDual L g := by ext; simp [liftDual]

lemma liftDual_smul {n : ℕ} (c : ℚ) (f : Module.Dual ℚ (ueaWeight L n)) :
    liftDual L (c • f) = c • liftDual L f := by ext; simp [liftDual]

lemma liftDual_apply_of_mem {n k : ℕ} (φ : Module.Dual ℚ (ueaWeight L n))
    (a : ueaWeight L k) :
    liftDual L φ (a : UniversalEnvelopingAlgebra ℚ L) =
      if h : k = n then φ ⟨a.1, h ▸ a.2⟩ else 0 := by
  change φ (ueaWeightProj L n (ueaGradedRetract L a.1)) = _
  rw [ueaGradedRetract_apply_of_mem L (Submodule.mem_iSup_of_mem k a.2)]
  have hproj := ueaWeightProj_apply_of_mem L (n := n) a
  by_cases hkn : k = n
  · subst hkn; rw [dite_eq_left rfl]; congr 1; apply Subtype.ext; simpa using hproj
  · rw [dite_eq_right hkn]
    have hz : ueaWeightProj L n ⟨a.1, Submodule.mem_iSup_of_mem k a.2⟩ = 0 :=
      Subtype.ext (by simpa [hkn] using hproj)
    rw [hz, map_zero]

/-- The **graded dual** $\mathcal{U}(L)^\vee = \bigoplus_{n \ge 0} \mathrm{Hom}_{\mathbb{Q}}
(\mathcal{U}(L)_n, \mathbb{Q})$ of the universal enveloping algebra of `L : LieSubalgebra ℚ
IharaLie`, built on canonical Mathlib `DirectSum` and `Module.Dual`. -/
abbrev GradedDualUEA : Type := DirectSum ℕ (fun n ↦ Module.Dual ℚ (ueaWeight L n))

namespace GradedDualUEA

/-- Graded multiplication on `Module.Dual ℚ (ueaWeight L ·)` dual to the cocommutative
enveloping coproduct `ueaComul L`. -/
@[expose] noncomputable def gmul {m n : ℕ} (f : Module.Dual ℚ (ueaWeight L m))
    (g : Module.Dual ℚ (ueaWeight L n)) : Module.Dual ℚ (ueaWeight L (m + n)) :=
  ((WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L g)).ofConv).comp
    (ueaWeight L (m + n)).subtype

/-- Graded unit in weight `0`, given by restricting the enveloping algebra counit to
`ueaWeight L 0`. -/
@[expose] noncomputable def gone : Module.Dual ℚ (ueaWeight L 0) :=
  (Coalgebra.counit (R := ℚ) (A := UniversalEnvelopingAlgebra ℚ L)).comp (ueaWeight L 0).subtype

private lemma convMul_apply_eq (φ ψ : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ L))
    (a : UniversalEnvelopingAlgebra ℚ L) :
    (WithConv.toConv φ * WithConv.toConv ψ).ofConv a =
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ ψ) (ueaComul L a) := by
  change (WithConv.toConv φ * WithConv.toConv ψ) a = _
  rw [LinearMap.convMul_apply]; rfl

private lemma liftDual_gmul_eq_on_ueaWeight {m n k : ℕ} (f : Module.Dual ℚ (ueaWeight L m))
    (g : Module.Dual ℚ (ueaWeight L n)) (a : ueaWeight L k) :
    liftDual L (gmul L f g) a.1 =
      (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L g)).ofConv a.1 := by
  have hvanish : k ≠ m + n →
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L f) (liftDual L g))
        (ueaComul L a.1) = 0 := fun hne ↦
    mem_ueaTensorWeight_ind L
      (P := fun z ↦ (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L f) (liftDual L g)) z = 0)
      (by simp) (fun _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun p hp z hz ↦ by
        have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2) ≤
            LinearMap.ker (LinearMap.mul' ℚ ℚ ∘ₗ
              TensorProduct.map (liftDual L f) (liftDual L g)) := by
          rw [Submodule.map₂_le]; intro u hu v hv
          change liftDual L f u * liftDual L g v = 0
          rw [liftDual_apply_of_mem L f ⟨u, hu⟩, liftDual_apply_of_mem L g ⟨v, hv⟩]
          rw [Finset.mem_antidiagonal] at hp
          by_cases h1 : p.1 = m
          · have h2 : p.2 ≠ n := by omega
            rw [dite_eq_right h2, mul_zero]
          · rw [dite_eq_right h1, zero_mul]
        exact hle hz)
      (ueaComul_mem_ueaTensorWeight L a.2)
  rw [liftDual_apply_of_mem L (gmul L f g) a]
  by_cases hk : k = m + n
  · subst hk; rw [dite_eq_left rfl]; rfl
  · rw [dite_eq_right hk, convMul_apply_eq, hvanish hk]

private lemma liftDual_gone_eq_on_ueaWeight {k : ℕ} (a : ueaWeight L k) :
    liftDual L (gone L) a.1 = Coalgebra.counit (R := ℚ) a.1 := by
  rw [liftDual_apply_of_mem L (gone L) a]
  by_cases hk : k = 0
  · subst hk; rw [dite_eq_left rfl]; rfl
  · rw [dite_eq_right hk]; symm
    have h0 : ∀ x : UniversalEnvelopingAlgebra ℚ L, x ∈ ueaWeight L k →
        Coalgebra.counit (R := ℚ) x = 0 := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem _ hz =>
        rcases hz with ⟨l, hl, rfl⟩
        cases l with
        | nil => simp at hl; exact absurd hl.symm hk
        | cons _ _ =>
          simp only [List.map_cons, List.prod_cons, Bialgebra.counit_mul,
            TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | smul _ _ _ hz => rw [map_smul, hz, smul_zero]
    exact h0 a.1 a.2

private lemma liftDual_conv_eq_of_eq_on_ueaWeight
    {φ₁ φ₂ ψ₁ ψ₂ : Module.Dual ℚ (UniversalEnvelopingAlgebra ℚ L)}
    (hφ : ∀ n (a : ueaWeight L n), φ₁ a.1 = φ₂ a.1)
    (hψ : ∀ n (a : ueaWeight L n), ψ₁ a.1 = ψ₂ a.1)
    {k : ℕ} (a : ueaWeight L k) :
    (WithConv.toConv φ₁ * WithConv.toConv ψ₁).ofConv a.1 =
      (WithConv.toConv φ₂ * WithConv.toConv ψ₂).ofConv a.1 := by
  rw [convMul_apply_eq, convMul_apply_eq]
  exact mem_ueaTensorWeight_ind L
    (P := fun z ↦ (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ₁ ψ₁) z =
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ₂ ψ₂) z)
    (by simp) (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
    (fun p _ z hz ↦ by
      have hle : Submodule.map₂ (TensorProduct.mk ℚ _ _) (ueaWeight L p.1) (ueaWeight L p.2) ≤
          LinearMap.eqLocus (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ₁ ψ₁)
            (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ₂ ψ₂) := by
        rw [Submodule.map₂_le]; intro u hu v hv
        change φ₁ u * ψ₁ v = φ₂ u * ψ₂ v
        rw [hφ p.1 ⟨u, hu⟩, hψ p.2 ⟨v, hv⟩]
      exact hle hz)
    (ueaComul_mem_ueaTensorWeight L a.2)

lemma gradedMonoid_mk_ext {m n : ℕ} (h : m = n)
    {φ : Module.Dual ℚ (ueaWeight L m)} {ψ : Module.Dual ℚ (ueaWeight L n)}
    (heval : ∀ x : ueaWeight L n, φ ⟨x.1, h.symm ▸ x.2⟩ = ψ x) :
    (GradedMonoid.mk m φ : GradedMonoid (fun k ↦ Module.Dual ℚ (ueaWeight L k))) =
      GradedMonoid.mk n ψ := by
  subst h; congr 1; exact LinearMap.ext heval

/-- `GradedMonoid.GOne` instance on `fun n ↦ Module.Dual ℚ (ueaWeight L n)`. -/
noncomputable instance instGOne :
    GradedMonoid.GOne (fun n ↦ Module.Dual ℚ (ueaWeight L n)) :=
  ⟨gone L⟩

/-- `GradedMonoid.GMul` instance on `fun n ↦ Module.Dual ℚ (ueaWeight L n)`. -/
noncomputable instance instGMul :
    GradedMonoid.GMul (fun n ↦ Module.Dual ℚ (ueaWeight L n)) :=
  ⟨fun f g ↦ gmul L f g⟩

/-- `DirectSum.GCommRing` instance on the family `fun n ↦ Module.Dual ℚ (ueaWeight L n)`. -/
noncomputable instance instGCommRing :
    DirectSum.GCommRing (fun n ↦ Module.Dual ℚ (ueaWeight L n)) where
  mul_zero {i j} f := by
    ext x; change (WithConv.toConv (liftDual L f) *
      WithConv.toConv (liftDual L (0 : Module.Dual ℚ (ueaWeight L j)))).ofConv x.1 = 0
    rw [liftDual_zero]; simp
  zero_mul {i j} g := by
    ext x; change (WithConv.toConv (liftDual L (0 : Module.Dual ℚ (ueaWeight L i))) *
      WithConv.toConv (liftDual L g)).ofConv x.1 = 0
    rw [liftDual_zero]; simp
  mul_add {i j} f g₁ g₂ := by
    ext x
    change (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L (g₁ + g₂))).ofConv x.1 =
      (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L g₁)).ofConv x.1 +
      (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L g₂)).ofConv x.1
    rw [liftDual_add, WithConv.toConv_add, mul_add]; rfl
  add_mul {i j} f₁ f₂ g := by
    ext x
    change (WithConv.toConv (liftDual L (f₁ + f₂)) * WithConv.toConv (liftDual L g)).ofConv x.1 =
      (WithConv.toConv (liftDual L f₁) * WithConv.toConv (liftDual L g)).ofConv x.1 +
      (WithConv.toConv (liftDual L f₂) * WithConv.toConv (liftDual L g)).ofConv x.1
    rw [liftDual_add, WithConv.toConv_add, add_mul]; rfl
  one_mul := fun ⟨n, f⟩ ↦ gradedMonoid_mk_ext L (zero_add n) fun x ↦ by
    change (WithConv.toConv (liftDual L (gone L)) * WithConv.toConv (liftDual L f)).ofConv x.1 = f x
    have hx : x.1 ∈ ueaWeight L (0 + n) := by simp [x.2]
    rw [liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ a ↦ liftDual_gone_eq_on_ueaWeight L a)
      (fun _ _ ↦ rfl) ⟨x.1, hx⟩]
    have h1 : WithConv.toConv (Coalgebra.counit (R := ℚ) (A := UniversalEnvelopingAlgebra ℚ L)) =
        (1 : WithConv (UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ℚ)) := rfl
    rw [h1, one_mul, WithConv.ofConv_toConv, liftDual_apply_of_mem L f x, dite_eq_left rfl]
  mul_one := fun ⟨n, f⟩ ↦ gradedMonoid_mk_ext L (add_zero n) fun x ↦ by
    change (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L (gone L))).ofConv x.1 = f x
    have hx : x.1 ∈ ueaWeight L (n + 0) := by simp [x.2]
    rw [liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ _ ↦ rfl)
      (fun _ a ↦ liftDual_gone_eq_on_ueaWeight L a) ⟨x.1, hx⟩]
    have h1 : WithConv.toConv (Coalgebra.counit (R := ℚ) (A := UniversalEnvelopingAlgebra ℚ L)) =
        (1 : WithConv (UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ℚ)) := rfl
    rw [h1, mul_one, WithConv.ofConv_toConv, liftDual_apply_of_mem L f x, dite_eq_left rfl]
  mul_assoc := fun ⟨a, f⟩ ⟨b, g⟩ ⟨c, h⟩ ↦ gradedMonoid_mk_ext L (add_assoc a b c) fun x ↦ by
    change (WithConv.toConv (liftDual L (gmul L f g)) * WithConv.toConv (liftDual L h)).ofConv x.1 =
      (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L (gmul L g h))).ofConv x.1
    rw [liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ y ↦ liftDual_gmul_eq_on_ueaWeight L f g y)
        (fun _ _ ↦ rfl) x,
      liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ _ ↦ rfl)
        (fun _ y ↦ liftDual_gmul_eq_on_ueaWeight L g h y) x,
      WithConv.toConv_ofConv, WithConv.toConv_ofConv, mul_assoc]
  mul_comm := fun ⟨a, f⟩ ⟨b, g⟩ ↦ gradedMonoid_mk_ext L (add_comm a b) fun x ↦ by
    change (WithConv.toConv (liftDual L f) * WithConv.toConv (liftDual L g)).ofConv x.1 =
      (WithConv.toConv (liftDual L g) * WithConv.toConv (liftDual L f)).ofConv x.1
    rw [mul_comm]
  natCast n := (n : ℚ) • gone L
  natCast_zero := by simp
  natCast_succ n := by push_cast; rw [add_smul, one_smul]; rfl
  intCast z := (z : ℚ) • gone L
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp only [Int.cast_negSucc]; rw [neg_smul]

/-- `DirectSum.GAlgebra ℚ` instance on `fun n ↦ Module.Dual ℚ (ueaWeight L n)`. -/
noncomputable instance instGAlgebra :
    DirectSum.GAlgebra ℚ (fun n ↦ Module.Dual ℚ (ueaWeight L n)) where
  toFun :=
    { toFun := fun r ↦ r • gone L
      map_zero' := zero_smul ℚ _
      map_add' := fun r s ↦ add_smul r s _ }
  map_one := one_smul ℚ _
  map_mul r s := gradedMonoid_mk_ext L rfl fun x ↦ by
    change (r * s) * Coalgebra.counit (R := ℚ) x.1 =
      (WithConv.toConv (liftDual L (r • gone L)) *
        WithConv.toConv (liftDual L (s • gone L))).ofConv x.1
    rw [liftDual_smul, liftDual_smul, WithConv.toConv_smul, WithConv.toConv_smul,
      smul_mul_smul_comm]
    change _ = (r * s) * (WithConv.toConv (liftDual L (gone L)) *
      WithConv.toConv (liftDual L (gone L))).ofConv x.1
    rw [liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ a ↦ liftDual_gone_eq_on_ueaWeight L a)
      (fun _ a ↦ liftDual_gone_eq_on_ueaWeight L a) x]
    have h1 : WithConv.toConv (Coalgebra.counit (R := ℚ) (A := UniversalEnvelopingAlgebra ℚ L)) =
        (1 : WithConv (UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ℚ)) := rfl
    rw [h1, mul_one]; rfl
  commutes r x := mul_comm _ _
  smul_def r := fun ⟨n, f⟩ ↦ gradedMonoid_mk_ext L (zero_add n).symm fun x ↦ by
    have hx : x.1 ∈ ueaWeight L n := by simpa using x.2
    change r * f ⟨x.1, hx⟩ =
      (WithConv.toConv (liftDual L (r • gone L)) * WithConv.toConv (liftDual L f)).ofConv x.1
    rw [liftDual_smul, WithConv.toConv_smul, smul_mul_assoc]
    change _ = r * (WithConv.toConv (liftDual L (gone L)) *
      WithConv.toConv (liftDual L f)).ofConv x.1
    rw [liftDual_conv_eq_of_eq_on_ueaWeight L (fun _ a ↦ liftDual_gone_eq_on_ueaWeight L a)
      (fun _ _ ↦ rfl) x]
    have h1 : WithConv.toConv (Coalgebra.counit (R := ℚ) (A := UniversalEnvelopingAlgebra ℚ L)) =
        (1 : WithConv (UniversalEnvelopingAlgebra ℚ L →ₗ[ℚ] ℚ)) := rfl
    rw [h1, one_mul, WithConv.ofConv_toConv, liftDual_apply_of_mem L f x,
      dite_eq_left (zero_add n)]

/-- Genuine Mathlib `CommRing` instance on `GradedDualUEA L`. -/
noncomputable instance instCommRing : CommRing (GradedDualUEA L) := inferInstance

/-- Genuine Mathlib `Algebra ℚ` instance on `GradedDualUEA L`. -/
noncomputable instance instAlgebra : Algebra ℚ (GradedDualUEA L) := inferInstance

/-- Weight-$n$ component map of the canonical counit on `GradedDualUEA L`. -/
noncomputable def counitPiece (n : ℕ) : Module.Dual ℚ (ueaWeight L n) →ₗ[ℚ] ℚ :=
  if h : n = 0 then
    { toFun := fun f ↦ f ⟨1, h ▸ one_mem_ueaWeight_zero L⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  else 0

private lemma counitPiece_zero (f : Module.Dual ℚ (ueaWeight L 0)) :
    counitPiece L 0 f = f ⟨1, one_mem_ueaWeight_zero L⟩ := by
  rw [counitPiece, dite_eq_left rfl]; rfl

private lemma counitPiece_ne_zero {n : ℕ} (hn : n ≠ 0) (f : Module.Dual ℚ (ueaWeight L n)) :
    counitPiece L n f = 0 := by
  rw [counitPiece, dite_eq_right hn]; rfl

/-- Canonical counit $\varepsilon : \mathcal{U}(L)^\vee \toₐ[\mathbb{Q}] \mathbb{Q}$, evaluating
the weight-$0$ functional at $1 \in \mathcal{U}(L)_0$. -/
noncomputable def counit : GradedDualUEA L →ₐ[ℚ] ℚ :=
  DirectSum.toAlgebra ℚ (fun n ↦ Module.Dual ℚ (ueaWeight L n)) (counitPiece L)
    (by
      change counitPiece L 0 (gone L) = 1
      rw [counitPiece_zero]
      change Coalgebra.counit (R := ℚ) (1 : UniversalEnvelopingAlgebra ℚ L) = 1
      exact Bialgebra.counit_one)
    (fun {i j} fi fj ↦ by
      change counitPiece L (i + j) (gmul L fi fj) = counitPiece L i fi * counitPiece L j fj
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi hj
          rw [counitPiece_zero, counitPiece_zero, counitPiece_zero]
          change (WithConv.toConv (liftDual L fi) * WithConv.toConv (liftDual L fj)).ofConv 1 =
            fi ⟨1, one_mem_ueaWeight_zero L⟩ * fj ⟨1, one_mem_ueaWeight_zero L⟩
          rw [convMul_apply_eq]
          change (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (liftDual L fi) (liftDual L fj))
              (Coalgebra.comul (R := ℚ) (1 : UniversalEnvelopingAlgebra ℚ L)) = _
          rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
          change liftDual L fi 1 * liftDual L fj 1 = _
          rw [liftDual_apply_of_mem L fi ⟨1, one_mem_ueaWeight_zero L⟩,
            liftDual_apply_of_mem L fj ⟨1, one_mem_ueaWeight_zero L⟩,
            dite_eq_left rfl, dite_eq_left rfl]
        · have hij : i + j ≠ 0 := by omega
          rw [counitPiece_ne_zero L hij, counitPiece_ne_zero L hj, mul_zero]
      · have hij : i + j ≠ 0 := by omega
        rw [counitPiece_ne_zero L hij, counitPiece_ne_zero L hi, zero_mul])

@[simp] lemma counit_of_zero (f : Module.Dual ℚ (ueaWeight L 0)) :
    counit L (DirectSum.of (fun n ↦ Module.Dual ℚ (ueaWeight L n)) 0 f) =
      f ⟨1, one_mem_ueaWeight_zero L⟩ := by
  change DirectSum.toAddMonoid (fun i ↦ (counitPiece L i).toAddMonoidHom)
    (DirectSum.of (fun n ↦ Module.Dual ℚ (ueaWeight L n)) 0 f) = _
  rw [DirectSum.toAddMonoid_of]; exact counitPiece_zero L f

@[simp] lemma counit_of_ne_zero {n : ℕ} (hn : n ≠ 0) (f : Module.Dual ℚ (ueaWeight L n)) :
    counit L (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) n f) = 0 := by
  change DirectSum.toAddMonoid (fun i ↦ (counitPiece L i).toAddMonoidHom)
    (DirectSum.of (fun k ↦ Module.Dual ℚ (ueaWeight L k)) n f) = _
  rw [DirectSum.toAddMonoid_of]; exact counitPiece_ne_zero L hn f

end GradedDualUEA

end GradedDualUEASection

end PaperLib.MultipleZeta
