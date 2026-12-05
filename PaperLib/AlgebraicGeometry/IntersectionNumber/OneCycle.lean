module

public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Regular
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.UniversallyJapanese
/-!
# Effective Cartier Calculus on Curves and the Algebraic One-Cycle Pairing
Effective Cartier divisor calculus on proper curves
(`\label{prop:intnum-effective-cartier-calculus}`) and the `ℤ`-bilinear `Pic(X) × Z_1(X)` pairing,
closed-immersion projection formula, and `CH_1(X)` descent (`\label{def:intnum-one-cycle-pairing}`,
`\label{thm:intnum-one-cycle-properties}`).

## Main declarations
* `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_mul`,
  `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_mono`,
  `LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_eq_iff`,
  `LineBundleClass.intersectionNumber_inv_mk_ker_section`, `Chow.pointCycle`,
  `LineBundleClass.pointClosureIntersection`, `LineBundleClass.oneCycleIntersection`,
  `LineBundleClass.oneCycleIntersectionPairing`,
  `LineBundleClass.oneCycleIntersection_cyclesPushforward`,
  `LineBundleClass.oneCycleIntersection_cyclesMap`, `LineBundleClass.chowOneIntersection`,
  `LineBundleClass.chowOneIntersectionOfPointsTwoEmpty`,
  `LineBundleClass.chowOneIntersectionOfDimLEOne`.
-/
public section
open CategoryTheory Limits AlgebraicGeometry Order Topology TopologicalSpace
open AlgebraicGeometry.Scheme (IdealSheafData)
open AlgebraicGeometry.Scheme.Modules (baseRingToGlobalSections baseRingToGlobalSections_apply
  cohomologyZeroBaseLinearEquiv)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
namespace TauCeti.AlgebraicGeometry
universe u
noncomputable section
namespace Chow
/-- The fundamental `d`-cycle `n • [{x}⁻]` supported at a `d`-dimensional point `x` of `X`. -/
def pointCycle {X : Scheme.{u}} {d : ℤ} {x : X} (hx : x ∈ pointsOfDimension X d) (n : ℤ) :
    cyclesOfDimension X d := by
  classical
  exact ⟨Function.locallyFinsuppWithin.single x n, mem_cyclesOfDimension_iff.mpr fun y hy ↦ by
    rw [Function.mem_support, Function.locallyFinsuppWithin.single_apply] at hy
    split_ifs at hy with h; exacts [h ▸ hx, absurd rfl hy]⟩

/-- Definitional unfolding of `pointCycle hx n` as the single-point locally finite support cycle. -/
lemma pointCycle_def {X : Scheme.{u}} {d : ℤ} {x : X} (hx : x ∈ pointsOfDimension X d) (n : ℤ) :
    (pointCycle hx n : AlgebraicCycle X ℤ) =
      @Function.locallyFinsuppWithin.single X _ ℤ (Classical.typeDecidableEq X) _ x n := by
  rw [pointCycle]; rfl

/-- The multiplicity of `pointCycle hx n` at its supporting point `x` is `n`. -/
@[simp, grind =] lemma pointCycle_apply_self {X : Scheme.{u}} {d : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X d) (n : ℤ) : (pointCycle hx n : AlgebraicCycle X ℤ) x = n := by
  classical rw [pointCycle_def]; change Function.locallyFinsuppWithin.single x n x = n; simp

/-- The multiplicity of `pointCycle hx n` at any point `y ≠ x` is `0`. -/
@[simp, grind =] lemma pointCycle_apply_of_ne {X : Scheme.{u}} {d : ℤ} {x y : X}
    (hx : x ∈ pointsOfDimension X d) (n : ℤ) (hy : y ≠ x) :
    (pointCycle hx n : AlgebraicCycle X ℤ) y = 0 := by
  classical rw [pointCycle_def]; change Function.locallyFinsuppWithin.single x n y = 0; simp [hy]

/-- The zero-multiplicity point cycle `pointCycle hx 0` is `0`. -/
@[simp, grind =] lemma pointCycle_zero {X : Scheme.{u}} {d : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X d) : pointCycle hx 0 = 0 := by
  apply Subtype.ext; ext y; by_cases hy : y = x <;> simp [hy]

/-- Additivity of `pointCycle hx` in the integer multiplicity `m + n`. -/
lemma pointCycle_add {X : Scheme.{u}} {d : ℤ} {x : X} (hx : x ∈ pointsOfDimension X d) (m n : ℤ) :
    pointCycle hx (m + n) = pointCycle hx m + pointCycle hx n := by
  apply Subtype.ext; ext y; by_cases hy : y = x <;> simp [hy]
end Chow
namespace LineBundleClass
section EffectiveCalculus
private lemma finrank_comap_mul_eq (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))] (ι : C ⟶ X)
    {I J : X.IdealSheafData} (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) :
    (((I * J).comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank default =
      ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank default +
        ((J.comap ι).subschemeι ≫ C ↘ Spec (.of k)).finrank default := by
  have : IsFinite (((I.comap ι) * (J.comap ι)).subschemeι ≫ C ↘ Spec (.of k)) :=
    (TauCeti.isEffectiveCartier_mul hI' hJ').isFinite_subschemeι_comp
  rw [← IdealSheafData.IsEffectiveCartier.finrank_mul_subschemeι_comp_of_field (C ↘ Spec (.of k))
    hI' (J.comap ι) default]; exact IdealSheafData.comap_mul I J ι ▸ rfl

private lemma intersectionNumber_mk_eq_neg_inv (k : Type u) [Field k] {X C : Scheme.{u}}
    [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)] (ι : C ⟶ X)
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf) =
      -intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  rw [intersectionNumber_mk_toInvertibleSheaf k ι hI hI' default,
    intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default]
variable (k : Type u) [Field k] {X C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [RelativeDimensionLE 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)] (ι : C ⟶ X)
/-- **Divisor-sum additivity:** `([𝒪_X(D₁ + D₂)] · ι)_k = ([𝒪_X(D₁)] · ι)_k + ([𝒪_X(D₂)] · ι)_k`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_mul {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_mul hI hJ).toInvertibleSheaf)⁻¹ =
      intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ +
        intersectionNumber k ι (mk hJ.toInvertibleSheaf)⁻¹ := by
  have hIJ' := IdealSheafData.comap_mul I J ι ▸ TauCeti.isEffectiveCartier_mul hI' hJ'
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι (TauCeti.isEffectiveCartier_mul hI hJ) hIJ'
      default, intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default,
    intersectionNumber_inv_mk_toInvertibleSheaf k ι hJ hJ' default,
    finrank_comap_mul_eq k ι hI' hJ', Nat.cast_add]

/-- Intersecting `C` with `I * J` for effective Cartier ideals meeting `C` properly is additive. -/
theorem intersectionNumber_mk_toInvertibleSheaf_mul {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_mul hI hJ).toInvertibleSheaf) =
      intersectionNumber k ι (mk hI.toInvertibleSheaf) +
        intersectionNumber k ι (mk hJ.toInvertibleSheaf) := by
  rw [intersectionNumber_mk_eq_neg_inv k ι (TauCeti.isEffectiveCartier_mul hI hJ)
      (IdealSheafData.comap_mul I J ι ▸ TauCeti.isEffectiveCartier_mul hI' hJ'),
    intersectionNumber_mk_eq_neg_inv k ι hI hI', intersectionNumber_mk_eq_neg_inv k ι hJ hJ',
    intersectionNumber_inv_mk_toInvertibleSheaf_mul k ι hI hJ hI' hJ']; ring

/-- Product-of-classes form of `intersectionNumber_mk_toInvertibleSheaf_mul`. -/
theorem intersectionNumber_mul_mk_toInvertibleSheaf {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf * mk hJ.toInvertibleSheaf) =
      intersectionNumber k ι (mk hI.toInvertibleSheaf) +
        intersectionNumber k ι (mk hJ.toInvertibleSheaf) :=
  mk_toInvertibleSheaf_mul hI hJ ▸ intersectionNumber_mk_toInvertibleSheaf_mul k ι hI hJ hI' hJ'

/-- Product-of-inverses form of `intersectionNumber_inv_mk_toInvertibleSheaf_mul`. -/
theorem intersectionNumber_mul_inv_mk_toInvertibleSheaf {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) :
    intersectionNumber k ι ((mk hI.toInvertibleSheaf)⁻¹ * (mk hJ.toInvertibleSheaf)⁻¹) =
      intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ +
        intersectionNumber k ι (mk hJ.toInvertibleSheaf)⁻¹ := by
  rw [← mul_inv, ← mk_toInvertibleSheaf_mul hI hJ]
  exact intersectionNumber_inv_mk_toInvertibleSheaf_mul k ι hI hJ hI' hJ'

/-- Finite-sum additivity for `𝒪_X(∑_{i ∈ s} D_i)` on a proper curve `C` over `k`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_prod {α : Type*} (s : Finset α)
    {I : α → X.IdealSheafData} (hI : ∀ i ∈ s, (I i).IsEffectiveCartier)
    (hI' : ∀ i ∈ s, ((I i).comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_prod hI).toInvertibleSheaf)⁻¹ =
      ∑ i ∈ s.attach, intersectionNumber k ι (mk (hI i.1 i.2).toInvertibleSheaf)⁻¹ := by
  classical induction s using Finset.induction_on with
  | empty => rw [mk_toInvertibleSheaf_prod ∅ hI, Finset.attach_empty, Finset.prod_empty,
      Finset.sum_empty, inv_one, intersectionNumber_one]
  | @insert a s ha ih =>
    have hs := fun j hj ↦ hI j (Finset.mem_insert_of_mem hj)
    have hs' := fun j hj ↦ hI' j (Finset.mem_insert_of_mem hj)
    rw [mk_toInvertibleSheaf_congr (TauCeti.isEffectiveCartier_prod hI)
        (TauCeti.isEffectiveCartier_mul (hI a (Finset.mem_insert_self a s))
          (TauCeti.isEffectiveCartier_prod hs)) (Finset.prod_insert ha),
      intersectionNumber_inv_mk_toInvertibleSheaf_mul k ι (hI a (Finset.mem_insert_self a s))
        (TauCeti.isEffectiveCartier_prod hs) (hI' a (Finset.mem_insert_self a s))
        (IdealSheafData.comap_prod s I ι ▸ TauCeti.isEffectiveCartier_prod hs'),
      ih hs hs', Finset.attach_insert, Finset.sum_insert, Finset.sum_image]
    exacts [fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h :), by simpa using ha]

/-- Product-of-inverses form of `intersectionNumber_inv_mk_toInvertibleSheaf_prod`. -/
theorem intersectionNumber_prod_inv_mk_toInvertibleSheaf {α : Type*} (s : Finset α)
    {I : α → X.IdealSheafData} (hI : ∀ i ∈ s, (I i).IsEffectiveCartier)
    (hI' : ∀ i ∈ s, ((I i).comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (∏ i ∈ s.attach, (mk (hI i.1 i.2).toInvertibleSheaf)⁻¹) =
      ∑ i ∈ s.attach, intersectionNumber k ι (mk (hI i.1 i.2).toInvertibleSheaf)⁻¹ := by
  rw [Finset.prod_inv_distrib, ← mk_toInvertibleSheaf_prod s hI]
  exact intersectionNumber_inv_mk_toInvertibleSheaf_prod k ι s hI hI'

/-- Finite-product additivity for effective Cartier ideal sheaves meeting `C` properly. -/
theorem intersectionNumber_mk_toInvertibleSheaf_prod {α : Type*} (s : Finset α)
    {I : α → X.IdealSheafData} (hI : ∀ i ∈ s, (I i).IsEffectiveCartier)
    (hI' : ∀ i ∈ s, ((I i).comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_prod hI).toInvertibleSheaf) =
      ∑ i ∈ s.attach, intersectionNumber k ι (mk (hI i.1 i.2).toInvertibleSheaf) := by
  rw [intersectionNumber_mk_eq_neg_inv k ι (TauCeti.isEffectiveCartier_prod hI)
      (IdealSheafData.comap_prod s I ι ▸ TauCeti.isEffectiveCartier_prod hI'),
    intersectionNumber_inv_mk_toInvertibleSheaf_prod k ι s hI hI', ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    (intersectionNumber_mk_eq_neg_inv k ι (hI i.1 i.2) (hI' i.1 i.2)).symm

/-- Product-of-classes form of `intersectionNumber_mk_toInvertibleSheaf_prod`. -/
theorem intersectionNumber_prod_mk_toInvertibleSheaf {α : Type*} (s : Finset α)
    {I : α → X.IdealSheafData} (hI : ∀ i ∈ s, (I i).IsEffectiveCartier)
    (hI' : ∀ i ∈ s, ((I i).comap ι).IsEffectiveCartier) :
    intersectionNumber k ι (∏ i ∈ s.attach, mk (hI i.1 i.2).toInvertibleSheaf) =
      ∑ i ∈ s.attach, intersectionNumber k ι (mk (hI i.1 i.2).toInvertibleSheaf) :=
  mk_toInvertibleSheaf_prod s hI ▸ intersectionNumber_mk_toInvertibleSheaf_prod k ι s hI hI'

/-- Multiples `n D` of an effective Cartier divisor meeting `C` properly scale by `n`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_pow {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (n : ℕ) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_pow hI n).toInvertibleSheaf)⁻¹ =
      n * intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  rw [mk_toInvertibleSheaf_congr (TauCeti.isEffectiveCartier_pow hI n)
    (TauCeti.isEffectiveCartier_prod (s := Finset.range n) (I := fun _ ↦ I) (fun _ _ ↦ hI))
    (by simp [Finset.prod_const, Finset.card_range]),
    intersectionNumber_inv_mk_toInvertibleSheaf_prod k ι (Finset.range n) (fun _ _ ↦ hI)
      (fun _ _ ↦ hI')]; simp [Finset.sum_const, Finset.card_attach]

/-- Power-of-inverse form of `intersectionNumber_inv_mk_toInvertibleSheaf_pow`. -/
theorem intersectionNumber_pow_inv_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (n : ℕ) :
    intersectionNumber k ι ((mk hI.toInvertibleSheaf)⁻¹ ^ n) =
      n * intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ :=
  inv_pow (mk hI.toInvertibleSheaf) n ▸ mk_toInvertibleSheaf_pow hI n ▸
    intersectionNumber_inv_mk_toInvertibleSheaf_pow k ι hI hI' n

/-- Powers `I ^ n` of an effective Cartier ideal sheaf meeting `C` properly scale by `n`. -/
theorem intersectionNumber_mk_toInvertibleSheaf_pow {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (n : ℕ) :
    intersectionNumber k ι (mk (TauCeti.isEffectiveCartier_pow hI n).toInvertibleSheaf) =
      n * intersectionNumber k ι (mk hI.toInvertibleSheaf) := by
  rw [intersectionNumber_mk_eq_neg_inv k ι (TauCeti.isEffectiveCartier_pow hI n)
      (IdealSheafData.comap_pow I ι n ▸ TauCeti.isEffectiveCartier_pow hI' n),
    intersectionNumber_mk_eq_neg_inv k ι hI hI',
    intersectionNumber_inv_mk_toInvertibleSheaf_pow k ι hI hI' n, mul_neg]

/-- Power-of-class form of `intersectionNumber_mk_toInvertibleSheaf_pow`. -/
theorem intersectionNumber_pow_mk_toInvertibleSheaf {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier) (n : ℕ) :
    intersectionNumber k ι (mk hI.toInvertibleSheaf ^ n) =
      n * intersectionNumber k ι (mk hI.toInvertibleSheaf) :=
  mk_toInvertibleSheaf_pow hI n ▸ intersectionNumber_mk_toInvertibleSheaf_pow k ι hI hI' n

/-- **Monotonicity under subscheme containment:** `([𝒪_X(D₂)] · ι)_k ≤ ([𝒪_X(D₁)] · ι)_k`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_mono {I J : X.IdealSheafData} (hle : I ≤ J)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) : intersectionNumber k ι (mk hJ.toInvertibleSheaf)⁻¹ ≤
      intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ := by
  let IC := I.comap ι; let JC := J.comap ι
  let inc := IdealSheafData.inclusion (IdealSheafData.comap_mono ι hle)
  have : IsFinite (IC.subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  have : IsFinite (JC.subschemeι ≫ C ↘ Spec (.of k)) := hJ'.isFinite_subschemeι_comp
  have : IsAffine IC.subscheme := isAffine_of_isAffineHom (IC.subschemeι ≫ C ↘ Spec (.of k))
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hJ hJ' default,
    intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default]
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ (IC.subschemeι ≫ C ↘ Spec (.of k)).appTop).hom.toAlgebra
  let _ := (inc.appTop.hom.comp (algebraMap k Γ(IC.subscheme, ⊤))).toAlgebra
  have hJC : JC.subschemeι ≫ C ↘ Spec (.of k) = inc ≫ IC.subschemeι ≫ C ↘ Spec (.of k) := by
    rw [← Category.assoc, IdealSheafData.inclusion_subschemeι]
  have := (IC.subschemeι ≫ C ↘ Spec (.of k)).moduleFinite_appTop (R := k) rfl
  rw [(IC.subschemeι ≫ C ↘ Spec (.of k)).finrank_eq_finrank_of_field rfl default, hJC,
    (inc ≫ IC.subschemeι ≫ C ↘ Spec (.of k)).finrank_eq_finrank_of_field
      (by rw [Scheme.Hom.comp_appTop]; rfl) default]
  let φ : Γ(IC.subscheme, ⊤) →ₗ[k] Γ(JC.subscheme, ⊤) :=
    { toFun := inc.appTop.hom
      map_add' := map_add _
      map_smul' _ _ := by simp only [Algebra.smul_def, map_mul, RingHom.id_apply]; rfl }
  exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_surjective (f := φ)
    (inc.app_surjective ⊤ (isAffineOpen_top _)))

/-- Non-inverted counterpart of `intersectionNumber_inv_mk_toInvertibleSheaf_mono`. -/
theorem intersectionNumber_mk_toInvertibleSheaf_mono {I J : X.IdealSheafData} (hle : I ≤ J)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) : intersectionNumber k ι (mk hI.toInvertibleSheaf) ≤
      intersectionNumber k ι (mk hJ.toInvertibleSheaf) := by
  rw [intersectionNumber_mk_eq_neg_inv k ι hI hI', intersectionNumber_mk_eq_neg_inv k ι hJ hJ',
    neg_le_neg_iff]; exact intersectionNumber_inv_mk_toInvertibleSheaf_mono k ι hle hI hJ hI' hJ'

/-- **Rigidity:** `([𝒪_X(D₂)] · ι)_k = ([𝒪_X(D₁)] · ι)_k ↔ I.comap ι = J.comap ι` for `I ≤ J`. -/
theorem intersectionNumber_inv_mk_toInvertibleSheaf_eq_iff {I J : X.IdealSheafData} (hle : I ≤ J)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) : intersectionNumber k ι (mk hJ.toInvertibleSheaf)⁻¹ =
      intersectionNumber k ι (mk hI.toInvertibleSheaf)⁻¹ ↔ I.comap ι = J.comap ι := by
  refine ⟨fun heq ↦ ?_, fun hc ↦ by rw [intersectionNumber_inv_mk_toInvertibleSheaf k ι hJ hJ'
    default, intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default, hc]⟩
  have : IsFinite ((I.comap ι).subschemeι ≫ C ↘ Spec (.of k)) := hI'.isFinite_subschemeι_comp
  have := ((IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier (I.comap ι)
    (C ↘ Spec (.of k))).mpr hI').flat
  have := ((IdealSheafData.isRelativeEffectiveCartier_iff_isEffectiveCartier (J.comap ι)
    (C ↘ Spec (.of k))).mpr hJ').flat
  refine IdealSheafData.eq_of_le_of_finrank_eq (IdealSheafData.comap_mono ι hle) (C ↘ Spec (.of k))
    (funext fun s ↦ ?_); rw [Subsingleton.elim s default]; rw [
      intersectionNumber_inv_mk_toInvertibleSheaf k ι hJ hJ' default,
      intersectionNumber_inv_mk_toInvertibleSheaf k ι hI hI' default] at heq
  exact Nat.cast_inj.mp heq.symm

/-- Non-inverted counterpart of `intersectionNumber_inv_mk_toInvertibleSheaf_eq_iff`. -/
theorem intersectionNumber_mk_toInvertibleSheaf_eq_iff {I J : X.IdealSheafData} (hle : I ≤ J)
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier) (hI' : (I.comap ι).IsEffectiveCartier)
    (hJ' : (J.comap ι).IsEffectiveCartier) : intersectionNumber k ι (mk hI.toInvertibleSheaf) =
      intersectionNumber k ι (mk hJ.toInvertibleSheaf) ↔ I.comap ι = J.comap ι := by
  rw [intersectionNumber_mk_eq_neg_inv k ι hI hI', intersectionNumber_mk_eq_neg_inv k ι hJ hJ',
    neg_inj, eq_comm, intersectionNumber_inv_mk_toInvertibleSheaf_eq_iff k ι hle hI hJ hI' hJ']

/-- **Smooth rational section normalization (ideal sheaf):** `([ℐ_s] · id_C)_k = -1`. -/
theorem intersectionNumber_mk_ker_section (s : Spec (.of k) ⟶ C) [IsClosedImmersion s]
    (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _) (U : C.Opens) (hU : Set.range s ⊆ U)
    [SmoothOfRelativeDimension 1 (U.ι ≫ (C ↘ Spec (.of k)))] : intersectionNumber k (𝟙 C)
      (mk (Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs U hU).toInvertibleSheaf) = -1 := by
  let hI := Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs U hU
  have : IsFinite (s.ker.subschemeι ≫ C ↘ Spec (.of k)) := hI.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_id, eulerDegree_mk,
    hI.eulerDegree_toInvertibleSheaf k s.ker default,
    congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id s hs) default]; rfl

/-- **Smooth rational section normalization:** `([𝒪_C([s])] · id_C)_k = 1`. -/
theorem intersectionNumber_inv_mk_ker_section (s : Spec (.of k) ⟶ C) [IsClosedImmersion s]
    (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _) (U : C.Opens) (hU : Set.range s ⊆ U)
    [SmoothOfRelativeDimension 1 (U.ι ≫ (C ↘ Spec (.of k)))] : intersectionNumber k (𝟙 C)
      (mk (Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs U hU).toInvertibleSheaf)⁻¹ = 1 := by
  let hI := Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs U hU
  have : IsFinite (s.ker.subschemeι ≫ C ↘ Spec (.of k)) := hI.isFinite_subschemeι_comp
  rw [intersectionNumber_def, pullback_id, hI.eulerDegree_inv_mk_toInvertibleSheaf k s.ker default,
    congrFun (Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id s hs) default]; rfl
end EffectiveCalculus
section SmoothCurveSection
private lemma relativeDimensionLE_one_of_smooth (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] :
    RelativeDimensionLE 1 (C ↘ Spec (.of k)) := by
  cases isEmpty_or_nonempty C
  · exact (relativeDimensionLE_iff_of_field _).mpr
      ((topologicalKrullDim_zero_of_discreteTopology C).trans (by decide))
  · exact (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of k))).le)
variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 0)]
  [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial C).obj 1)]
/-- On a proper curve smooth of relative dimension one over `k`, `([ℐ_s] · id_C)_k = -1`. -/
theorem intersectionNumber_mk_ker_section_of_smooth (s : Spec (.of k) ⟶ C)
    (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _) : intersectionNumber k (𝟙 C)
      (mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        s hs).isEffectiveCartier.toInvertibleSheaf) = -1 := by
  have := s.isClosedImmersion_of_comp_eq_id hs; have := relativeDimensionLE_one_of_smooth k (C := C)
  have : SmoothOfRelativeDimension 1 ((⊤ : C.Opens).ι ≫ (C ↘ Spec (.of k))) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  exact intersectionNumber_mk_ker_section k s hs ⊤ (Set.subset_univ _)

/-- On a proper curve smooth of relative dimension one over `k`, `([𝒪_C([s])] · id_C)_k = 1`. -/
theorem intersectionNumber_inv_mk_ker_section_of_smooth (s : Spec (.of k) ⟶ C)
    (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _) : intersectionNumber k (𝟙 C)
      (mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
        s hs).isEffectiveCartier.toInvertibleSheaf)⁻¹ = 1 := by
  have := s.isClosedImmersion_of_comp_eq_id hs; have := relativeDimensionLE_one_of_smooth k (C := C)
  have : SmoothOfRelativeDimension 1 ((⊤ : C.Opens).ι ≫ (C ↘ Spec (.of k))) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
  exact intersectionNumber_inv_mk_ker_section k s hs ⊤ (Set.subset_univ _)
end SmoothCurveSection
private lemma finiteDimensional_cokernel_normalization_zero (k : Type u) [Field k] (Z : Scheme.{u})
    [Z.Over (Spec (.of k))] [IsIntegral Z] [IsProper (Z ↘ Spec (.of k))]
    (hZ : topologicalKrullDim Z = 1) (ν : (Z.fromSpecStalk (genericPoint Z)).normalization ⟶ Z)
    [IsFinite ν] [IsModification ν] (Q : Z.Modules) [Q.IsQuasicoherent]
    (hQfin : ∀ U : Z.affineOpens, Module.Finite Γ(Z, U) Γ(Q, U)) (hcond : ∀ U : Z.affineOpens,
      ν.conductor.subschemeι.ker.ideal U ≤ Module.annihilator Γ(Z, U) Γ(Q, U)) :
    FiniteDimensional k (Cohomology Q 0) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of k))
  have : CompactSpace Z := (quasiCompact_iff_compactSpace (Z ↘ Spec (.of k))).mp inferInstance
  have : IsNoetherian Z := {}; obtain ⟨U0, hU0d, -, _⟩ :=
    IsModification.exists_isIso_morphismRestrict (f := ν)
  have := Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator ν.conductor.subschemeι Q hcond
  let eQ := asIso ((Scheme.Modules.pullbackPushforwardAdjunction ν.conductor.subschemeι).unit.app Q)
  have hsub : (ν.conductor.support : Set Z) ⊆ (U0 : Set Z)ᶜ := fun z hz hzU0 ↦ by
    obtain ⟨V, hVa, hzV, hVU0⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := U0) hzU0
    have : IsIso (ν.app V) := (isIso_morphismRestrict_iff_isIso_app ν hVa).mp
      (IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme) ‹_› hVU0)
    exact (ν.notMem_support_conductor_iff.mpr
      ⟨⟨V, hVa⟩, hzV, (ConcreteCategory.bijective_of_isIso (ν.app V)).surjective⟩) hz
  have hdim : topologicalKrullDim ν.conductor.subscheme ≤ 0 := by
    rw [← topologicalKrullDim_range_of_isPreimmersion ν.conductor.subschemeι,
      IdealSheafData.range_subschemeι]
    have h3 : topologicalKrullDim ↥(ν.conductor.support : Set Z) < 1 :=
      (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans_lt
        (hZ ▸ U0.isOpen.topologicalKrullDim_compl_lt hU0d (by rw [hZ]; decide))
    cases h : topologicalKrullDim ↥(ν.conductor.support : Set Z) with
    | bot => exact bot_le
    | coe a => rw [h] at h3; cases a with
      | top => exact absurd h3 (by decide)
      | coe n => obtain rfl : n = 0 := by have : n < 1 := mod_cast h3; omega
                 rfl
  let C0 := ν.conductor.subscheme
  have := LocallyOfFiniteType.isLocallyNoetherian ν.conductor.subschemeι
  have : IsLocallyArtinian C0 := .of_topologicalKrullDim_le_zero hdim
  have : IsProper (C0 ↘ Spec (.of k)) := MorphismProperty.comp_mem _ ν.conductor.subschemeι
    (Z ↘ Spec (.of k)) inferInstance inferInstance
  have : LocallyQuasiFinite (C0 ↘ Spec (.of k)) :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr fun _ ↦
      IsDiscrete.univ.mono (Set.subset_univ _)
  have : IsFinite (C0 ↘ Spec (.of k)) := (IsFinite.iff_isProper_and_locallyQuasiFinite
    (f := C0 ↘ Spec (.of k))).mpr ⟨inferInstance, inferInstance⟩
  have : IsAffine C0 := isAffine_of_isAffineHom (C0 ↘ Spec (.of k))
  let G0 := (Scheme.Modules.pullback ν.conductor.subschemeι).obj Q
  have := Scheme.Modules.isFiniteType_of_finite_sections Q fun U hU ↦ hQfin ⟨U, hU⟩
  have := G0.finite_sections_of_isAffineOpen ⊤ (isAffineOpen_top _)
  let _ : Algebra k Γ(C0, ⊤) := (baseRingToGlobalSections k C0).toAlgebra
  have : Module.Finite k Γ(C0, ⊤) := (C0 ↘ Spec (.of k)).moduleFinite_appTop
    (RingHom.ext fun r ↦ baseRingToGlobalSections_apply k C0 r)
  have : IsScalarTower k Γ(C0, ⊤) Γ(G0, ⊤) := .of_algebraMap_smul fun r x ↦
    (Scheme.Modules.base_smul_globalSections k _ G0 r x).symm
  have : Module.Finite k Γ(G0, ⊤) := Module.Finite.trans Γ(C0, ⊤) Γ(G0, ⊤)
  exact (Scheme.Modules.finiteDimensional_cohomology_congr k eQ 0).mpr
    ((Scheme.Hom.moduleFinite_cohomology_pushforward_iff ν.conductor.subschemeι k G0 0).mpr
      (Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k C0 G0).symm))

private theorem finiteDimensional_cohomology_trivial_of_isProper_dim_one (k : Type u) [Field k]
    (Z : Scheme.{u}) [Z.Over (Spec (.of k))] [IsIntegral Z] [IsProper (Z ↘ Spec (.of k))]
    (hZ : topologicalKrullDim Z = 1) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Z).obj 0) ∧
      FiniteDimensional k (Cohomology (InvertibleSheaf.trivial Z).obj 1) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of k))
  have : CompactSpace Z := (quasiCompact_iff_compactSpace (Z ↘ Spec (.of k))).mp inferInstance
  have : Z.IsSeparated := ⟨by rw [← terminal.comp_from (Z ↘ Spec (.of k))]; infer_instance⟩
  let gZ := Z.fromSpecStalk (genericPoint Z); have : IsFinite gZ.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_iff.mpr fun U hU _ ↦ by
      obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = hU.fromSpec ≫ (Z ↘ Spec (.of k)) :=
        ⟨_, Spec.map_preimage _⟩
      let _ := φ.hom.toAlgebra; have : Algebra.FiniteType k Γ(Z, U) := (HasRingHomProperty.Spec_iff
        (P := @LocallyOfFiniteType) (φ := φ)).mp (by rw [hφ]; infer_instance)
      have := Ring.IsUniversallyJapanese.isJapanese k Γ(Z, U); infer_instance
  let ν := gZ.fromNormalization; let W := gZ.normalization
  have : IsModification ν := isModification_fromNormalization_fromSpecStalk_genericPoint
  let _ : W.Over (Spec (.of k)) := ⟨ν ≫ (Z ↘ Spec (.of k))⟩; have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (W ↘ Spec (.of k)) := MorphismProperty.comp_mem _ ν (Z ↘ Spec (.of k))
    inferInstance inferInstance
  have hReg : IsRegular W := isRegular_normalization_fromSpecStalk_genericPoint hZ.le
  have : IrreducibleSpace W := (IsModification.birational ν).irreducibleSpace
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have : IsDominant gZ := ⟨fun x ↦ (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure ⟨IsLocalRing.closedPoint _, Z.fromSpecStalk_closedPoint⟩)⟩
  have : IsSchemeTheoreticallyDominant gZ := .of_isDominant _
  have : IsSchemeTheoreticallyDominant ν :=
    Scheme.Hom.isSchemeTheoreticallyDominant_fromNormalization gZ
  obtain ⟨e⟩ := IsModification.birational ν
  have : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  have : Nonempty e.target := ⟨⟨_, e.dense_target.nonempty.some_mem⟩⟩
  have : W.IsCurveOver k := ⟨by rw [
    ← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (W ↘ Spec (.of k))
      e.source.ι.isOpenEmbedding, e.iso.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (Z ↘ Spec (.of k))
      e.target.ι.isOpenEmbedding, hZ]⟩
  have (y : CodimensionOnePoint W) : IsDiscreteValuationRing (W.presheaf.stalk (y : W)) := by
    have := hReg.isRegularLocalRing_stalk y.1; infer_instance
  let OW : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let OZ : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have : OW.IsQuasicoherent := isQuasicoherent_structureSheaf W
  have : OW.IsFiniteType := inferInstance
  have := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k OW 0
  have := Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver k OW 1
  let 𝒰 := Z.affineCover.finiteSubcover
  let fOW : Z.Modules := (Scheme.Modules.pushforward ν).obj OW
  have : FiniteDimensional k (Cohomology fOW 0) := Module.Finite.equiv
    (ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom (fun i ↦ (𝒰.f i).opensRange)
      (fun i ↦ isAffineOpen_opensRange (𝒰.f i)) 𝒰.iSup_opensRange k OW 0).symm
  have : FiniteDimensional k (Cohomology fOW 1) := Module.Finite.equiv
    (ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom (fun i ↦ (𝒰.f i).opensRange)
      (fun i ↦ isAffineOpen_opensRange (𝒰.f i)) 𝒰.iSup_opensRange k OW 1).symm
  let u : OZ ⟶ fOW := SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom
  have : Mono u := ν.mono_unitToPushforwardObjUnit
  have hZ0 := Scheme.Modules.finiteDimensional_cohomology_zero_of_mono k Z u
  let Q : Z.Modules := cokernel u; have : OZ.IsQuasicoherent := isQuasicoherent_structureSheaf Z
  have : fOW.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward OW ν
  have : Q.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel u
  have hQfin (U : Z.affineOpens) : Module.Finite Γ(Z, U) Γ(Q, U) := by
    have := OW.finite_sections_pushforward ν U.1 U.2
    let πU : Γ(fOW, U) →ₗ[Γ(Z, U)] Γ(Q, U) :=
      { toFun := (cokernel.π u : fOW ⟶ Q).app U.1
        map_add' := map_add _
        map_smul' r x := Scheme.Modules.Hom.app_smul _ r x }
    exact Module.Finite.of_surjective πU
      (Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen (cokernel.π u : fOW ⟶ Q) U.1 U.2)
  have hcond (U : Z.affineOpens) :
      ν.conductor.subschemeι.ker.ideal U ≤ Module.annihilator Γ(Z, U) Γ(Q, U) := fun r hr ↦ by
    rw [IdealSheafData.ker_subschemeι] at hr; refine Module.mem_annihilator.mpr fun q ↦ ?_
    obtain ⟨b, rfl⟩ := Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen
      (cokernel.π u : fOW ⟶ Q) U.1 U.2 q
    obtain ⟨c, hc⟩ := (ν.mem_conductor_ideal_iff (U := U) (a := r)).mp hr b
    let c' : Γ(OZ, U.1) := c; rw [← Scheme.Modules.Hom.app_smul, (pushforward_obj_smul ν OW r
      b).trans ((smul_eq_mul (α := Γ(W, ν ⁻¹ᵁ U)) _ _).trans (hc.symm.trans rfl))]
    exact ConcreteCategory.congr_hom (by rw [← Scheme.Modules.Hom.comp_app, cokernel.condition,
      Scheme.Modules.Hom.zero_app] : u.app U.1 ≫ (cokernel.π u : fOW ⟶ Q).app U.1 = 0) c'
  have : FiniteDimensional k (Cohomology (ShortComplex.cokernelSequence u).X₃ 0) :=
    finiteDimensional_cokernel_normalization_zero k Z hZ ν Q hQfin hcond
  have : FiniteDimensional k (Cohomology (ShortComplex.cokernelSequence u).X₂ 1) := ‹_›
  have hZ1 := Scheme.Modules.finiteDimensional_cohomology_X₁ k Z (cokernelSequence_shortExact u) 0
    1 rfl
  let eT : OZ ≅ (InvertibleSheaf.trivial Z).obj :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ eqToIso (InvertibleSheaf.trivial_obj Z).symm
  exact ⟨(Scheme.Modules.finiteDimensional_cohomology_congr k eT 0).mp hZ0,
    (Scheme.Modules.finiteDimensional_cohomology_congr k eT 1).mp hZ1⟩
section PointClosure
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
/-- The **point-closure intersection number** `(a · {x}⁻)_k` of `a ∈ Pic(X)` at `x : X`. -/
def pointClosureIntersection (x : X) (a : LineBundleClass X) : ℤ :=
  intersectionNumber k (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a

/-- Definitional unfolding of `pointClosureIntersection k x a` as `intersectionNumber` along the
reduced closure subscheme `{x}⁻`. -/
lemma pointClosureIntersection_def (x : X) (a : LineBundleClass X) : pointClosureIntersection k x
    a = intersectionNumber k
      (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι a := by
  rw [pointClosureIntersection]

/-- The point-closure intersection number of the trivial line bundle `1` is `0`. -/
@[simp, grind =] lemma pointClosureIntersection_one (x : X) :
    pointClosureIntersection k x (1 : LineBundleClass X) = 0 := by
  rw [pointClosureIntersection_def, intersectionNumber_one]
end PointClosure
section OneCycle
variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [CompactSpace X]
/-- The **one-cycle intersection homomorphism** `(a · -)_k : Z_1(X) →+ ℤ` on quasi-compact `X`. -/
def oneCycleIntersection (a : LineBundleClass X) : Chow.cyclesOfDimension X 1 →+ ℤ where
  toFun α := ∑ᶠ x, (α : AlgebraicCycle X ℤ) x * pointClosureIntersection k x a
  map_zero' := by simp
  map_add' α β := by
    simp only [AddSubgroup.coe_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, add_mul]
    exact finsum_add_distrib ((Function.locallyFinsupp.finite_support (α : AlgebraicCycle X
      ℤ)).subset fun _ hx h ↦ hx (by simp [h])) ((Function.locallyFinsupp.finite_support
        (β : AlgebraicCycle X ℤ)).subset fun _ hx h ↦ hx (by simp [h]))
variable {X}
/-- Evaluation formula for `oneCycleIntersection k X a α` as a finite sum over `x : X`. -/
@[grind =] lemma oneCycleIntersection_apply (a : LineBundleClass X)
    (α : Chow.cyclesOfDimension X 1) : oneCycleIntersection k X a α =
      ∑ᶠ x, (α : AlgebraicCycle X ℤ) x * pointClosureIntersection k x a := by
  rw [oneCycleIntersection]; rfl

variable (X) in
/-- Normalization at the trivial bundle: `([𝒪_X] · α)_k = 0` for every `1`-cycle `α`. -/
@[simp, grind =] lemma oneCycleIntersection_one :
    oneCycleIntersection k X (1 : LineBundleClass X) = 0 := by
  ext α; simp [oneCycleIntersection_apply]

/-- Evaluating `oneCycleIntersection` on a fundamental `1`-cycle `n • [{x}⁻]` yields
`n * pointClosureIntersection k x a`. -/
@[simp, grind =] lemma oneCycleIntersection_pointCycle {x : X} (hx : x ∈ Chow.pointsOfDimension X 1)
    (n : ℤ) (a : LineBundleClass X) :
    oneCycleIntersection k X a (Chow.pointCycle hx n) = n * pointClosureIntersection k x a := by
  rw [oneCycleIntersection_apply, finsum_eq_single _ x]; · simp
  intro y hy; simp [hy]

/-- Uniqueness of `oneCycleIntersection` from its values on fundamental `1`-cycles `[{x}⁻]`. -/
theorem eq_oneCycleIntersection_of_forall_pointCycle (a : LineBundleClass X)
    {φ : Chow.cyclesOfDimension X 1 →+ ℤ} (hφ : ∀ (x : X) (hx : x ∈ Chow.pointsOfDimension X 1),
      φ (Chow.pointCycle hx 1) = pointClosureIntersection k x a) :
    φ = oneCycleIntersection k X a := by
  classical
  ext α; have hfin := Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)
  have hmem (x : hfin.toFinset) : x.1 ∈ Chow.pointsOfDimension X 1 :=
    Chow.mem_cyclesOfDimension_iff.mp α.2 (hfin.mem_toFinset.mp x.2)
  have hdecomp : α = ∑ x : hfin.toFinset, Chow.pointCycle (hmem x)
      ((α : AlgebraicCycle X ℤ) x.1) := by
    apply Subtype.ext; ext y; rw [← AddSubgroup.subtype_apply (∑ x : hfin.toFinset, _), map_sum,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    simp only [AddSubgroup.subtype_apply]; by_cases hy : y ∈ (α : AlgebraicCycle X ℤ).support
    · rw [Finset.sum_eq_single ⟨y, hfin.mem_toFinset.mpr hy⟩]; · simp
      · rintro ⟨z, _⟩ _ hne; simp [show y ≠ z from fun h ↦ hne (Subtype.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]; · exact Function.notMem_support.mp hy
      rintro ⟨z, hz⟩ _; simp [show y ≠ z from fun h ↦ hy (h ▸ hfin.mem_toFinset.mp hz)]
  have hsmul (x : X) (hx : x ∈ Chow.pointsOfDimension X 1) (m : ℤ) :
      Chow.pointCycle hx m = m • Chow.pointCycle hx 1 := by
    apply Subtype.ext; ext y; rw [AddSubgroup.coe_zsmul]; change (Chow.pointCycle hx m :
      AlgebraicCycle X ℤ) y = m • (Chow.pointCycle hx 1 : AlgebraicCycle X ℤ) y
    by_cases hy : y = x <;> simp [hy]
  rw [hdecomp, map_sum, map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [hsmul, map_zsmul, map_zsmul, hφ x.1 (hmem x), oneCycleIntersection_pointCycle, one_mul]
end OneCycle
private lemma topologicalKrullDim_vanishingIdeal_closure_singleton {X : Scheme.{u}} {x : X}
    (hx : x ∈ Chow.pointsOfDimension X 1) : topologicalKrullDim
      (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme = 1 := by
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  obtain ⟨n, hn, hn1⟩ := Chow.mem_pointsOfDimension.mp hx; obtain rfl : n = 1 := by omega
  rw [← topologicalKrullDim_range_of_isPreimmersion ZX.subschemeι, ZX.range_subschemeι,
    IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
    ← height_eq_topologicalKrullDim_closure_singleton, hn]; rfl
section ProperBilinearity
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
/-- Additivity of `pointClosureIntersection` at `x ∈ X_{(1)}` under `H⁰, H¹` finiteness. -/
theorem pointClosureIntersection_mul_of_finiteDimensional {x : X}
    (hx : x ∈ Chow.pointsOfDimension X 1) [IsProper ((IdealSheafData.vanishingIdeal
      ⟨closure {x}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 0)]
    [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1)]
    (a b : LineBundleClass X) : pointClosureIntersection k x (a * b) =
      pointClosureIntersection k x a + pointClosureIntersection k x b := by
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have : RelativeDimensionLE 1 (ZX.subscheme ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field
    _).mpr (topologicalKrullDim_vanishingIdeal_closure_singleton hx).le
  rw [pointClosureIntersection_def, pointClosureIntersection_def, pointClosureIntersection_def]
  exact intersectionNumber_mul_of_isIntegral k ZX.subschemeι a b

/-- On a proper `k`-scheme `X`, `pointClosureIntersection` at `x ∈ X_{(1)}` is additive. -/
theorem pointClosureIntersection_mul_of_mem_pointsOfDimension_one [IsProper (X ↘ Spec (.of k))]
    {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) (a b : LineBundleClass X) :
    pointClosureIntersection k x (a * b) =
      pointClosureIntersection k x a + pointClosureIntersection k x b := by
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have : IsProper (ZX.subscheme ↘ Spec (.of k)) := MorphismProperty.comp_mem _ ZX.subschemeι
    (X ↘ Spec (.of k)) inferInstance inferInstance
  obtain ⟨_, _⟩ := finiteDimensional_cohomology_trivial_of_isProper_dim_one k ZX.subscheme
    (topologicalKrullDim_vanishingIdeal_closure_singleton hx)
  exact pointClosureIntersection_mul_of_finiteDimensional k hx a b

/-- On a proper `k`-scheme `X`, `(a⁻¹ · {x}⁻)_k = -(a · {x}⁻)_k` for `x ∈ X_{(1)}`. -/
theorem pointClosureIntersection_inv_of_mem_pointsOfDimension_one [IsProper (X ↘ Spec (.of k))]
    {x : X} (hx : x ∈ Chow.pointsOfDimension X 1) (a : LineBundleClass X) :
    pointClosureIntersection k x a⁻¹ = -pointClosureIntersection k x a := by
  have h := pointClosureIntersection_mul_of_mem_pointsOfDimension_one k hx a⁻¹ a
  rw [inv_mul_cancel, pointClosureIntersection_one] at h; linarith

/-- Additivity of `oneCycleIntersection` in `Pic(X)` under explicit `H⁰, H¹` finiteness on `Z_x`. -/
theorem oneCycleIntersection_mul_of_forall_finiteDimensional [IsProper (X ↘ Spec (.of k))]
    [CompactSpace X] (h₀ : ∀ x ∈ Chow.pointsOfDimension X 1, FiniteDimensional k (Cohomology
      (InvertibleSheaf.trivial (IdealSheafData.vanishingIdeal ⟨closure {x},
        isClosed_closure⟩).subscheme).obj 0))
    (h₁ : ∀ x ∈ Chow.pointsOfDimension X 1, FiniteDimensional k (Cohomology (InvertibleSheaf.trivial
      (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme).obj 1))
    (a b : LineBundleClass X) (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k X (a * b) α =
      oneCycleIntersection k X a α + oneCycleIntersection k X b α := by
  have hfin := Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)
  rw [oneCycleIntersection_apply, oneCycleIntersection_apply, oneCycleIntersection_apply,
    ← finsum_add_distrib (hfin.subset fun _ hx h ↦ hx (by simp [h]))
      (hfin.subset fun _ hx h ↦ hx (by simp [h]))]; refine finsum_congr fun x ↦ ?_
  by_cases hx : (α : AlgebraicCycle X ℤ) x = 0; · simp [hx]
  have hx1 : x ∈ Chow.pointsOfDimension X 1 := Chow.mem_cyclesOfDimension_iff.mp α.2 hx
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have : IsProper (ZX.subscheme ↘ Spec (.of k)) := MorphismProperty.comp_mem _ ZX.subschemeι
    (X ↘ Spec (.of k)) inferInstance inferInstance
  have := h₀ x hx1; have := h₁ x hx1
  rw [pointClosureIntersection_mul_of_finiteDimensional k hx1 a b, mul_add]
section ProperAutomatic
variable (X) [IsProper (X ↘ Spec (.of k))] [CompactSpace X]
/-- **Bilinearity on proper schemes (product):** `((a * b) · α)_k = (a · α)_k + (b · α)_k`. -/
@[simp, grind =] theorem oneCycleIntersection_mul (a b : LineBundleClass X)
    (α : Chow.cyclesOfDimension X 1) : oneCycleIntersection k X (a * b) α =
      oneCycleIntersection k X a α + oneCycleIntersection k X b α := by
  refine oneCycleIntersection_mul_of_forall_finiteDimensional k (fun x hx ↦ ?_) (fun x hx ↦ ?_) a
    b α <;>
  · let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
    have : IsProper (ZX.subscheme ↘ Spec (.of k)) := MorphismProperty.comp_mem _ ZX.subschemeι
      (X ↘ Spec (.of k)) inferInstance inferInstance
    have h := finiteDimensional_cohomology_trivial_of_isProper_dim_one k ZX.subscheme
      (topologicalKrullDim_vanishingIdeal_closure_singleton hx)
    first | exact h.1 | exact h.2

/-- **Bilinearity on proper schemes (inverse):** `(a⁻¹ · α)_k = -(a · α)_k`. -/
@[simp, grind =] theorem oneCycleIntersection_inv (a : LineBundleClass X)
    (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k X a⁻¹ α = -oneCycleIntersection k X a α := by
  have h := oneCycleIntersection_mul k X a⁻¹ a α
  rw [inv_mul_cancel, oneCycleIntersection_one, AddMonoidHom.zero_apply] at h; linarith

/-- **Bilinearity on proper schemes (natural power):** `((a ^ n) · α)_k = n * (a · α)_k`. -/
@[simp, grind =] theorem oneCycleIntersection_pow (a : LineBundleClass X) (n : ℕ)
    (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k X (a ^ n) α = n * oneCycleIntersection k X a α := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, oneCycleIntersection_mul, ih]; push_cast; ring

/-- **Bilinearity on proper schemes (integer power):** `((a ^ n) · α)_k = n * (a · α)_k`. -/
@[simp, grind =] theorem oneCycleIntersection_zpow (a : LineBundleClass X) (n : ℤ)
    (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k X (a ^ n) α = n * oneCycleIntersection k X a α := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, oneCycleIntersection_pow]
  | negSucc n =>
    rw [zpow_negSucc, oneCycleIntersection_inv, oneCycleIntersection_pow, Int.negSucc_eq]
    push_cast; ring

/-- The **bilinear one-cycle intersection pairing** `Pic(X) × Z_1(X) → ℤ` on a proper `k`-scheme. -/
def oneCycleIntersectionPairing :
    Additive (LineBundleClass X) →+ Chow.cyclesOfDimension X 1 →+ ℤ where
  toFun a := oneCycleIntersection k X a.toMul; map_zero' := oneCycleIntersection_one k X
  map_add' a b := by ext α; exact oneCycleIntersection_mul k X a.toMul b.toMul α

/-- Definitional unfolding of `oneCycleIntersectionPairing k X a` as `oneCycleIntersection`. -/
lemma oneCycleIntersectionPairing_def (a : Additive (LineBundleClass X)) :
    oneCycleIntersectionPairing k X a = oneCycleIntersection k X a.toMul := by
  rw [oneCycleIntersectionPairing]; rfl

/-- Pointwise evaluation of `oneCycleIntersectionPairing k X a α`. -/
@[simp, grind =] lemma oneCycleIntersectionPairing_apply (a : Additive (LineBundleClass X))
    (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersectionPairing k X a α = oneCycleIntersection k X a.toMul α :=
  congrArg (· α) (oneCycleIntersectionPairing_def k X a)
end ProperAutomatic
end ProperBilinearity
private theorem eulerDegree_pullback_of_isIso_over (k : Type u) [Field k] {Y Z : Scheme.{u}}
    [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))] (e : Y ⟶ Z) [IsIso e]
    [e.IsOver (Spec (.of k))] (a : LineBundleClass Z) :
    eulerDegree k (pullback e a) = eulerDegree k a := by
  obtain ⟨L, rfl⟩ := mk_surjective a; rw [pullback_mk, eulerDegree_mk, eulerDegree_mk,
    InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
  have h1 (M : Z.Modules) : Scheme.Modules.eulerCharBelow k Y ((Scheme.Modules.pullback e).obj M)
      2 = Scheme.Modules.eulerCharBelow k Z M 2 := by
    let iso : Y ≅ Z := asIso e; rw [← Scheme.Hom.eulerCharBelow_pushforward e k _ 2]
    exact Scheme.Modules.eulerCharBelow_congr k ((pushforwardIsoRestrictFunctor iso).app _ ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback iso.inv).app _ ≪≫
      (Scheme.Modules.pullbackComp iso.inv iso.hom).app M ≪≫
      (Scheme.Modules.pullbackCongr iso.inv_hom_id).app M ≪≫ (Scheme.Modules.pullbackId Z).app M) 2
  rw [InvertibleSheaf.pullback_obj_obj, h1 L.obj, ← h1 (InvertibleSheaf.trivial Z).obj]; congr 1
  exact (Scheme.Modules.eulerCharBelow_congr k ((Scheme.Modules.pullback e).mapIso
    (InvertibleSheaf.trivialObjIsoUnit Z) ≪≫ Scheme.Modules.pullbackObjUnitIso e ≪≫
      (InvertibleSheaf.trivialObjIsoUnit Y).symm) 2).symm

private theorem pointClosure_iso {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (x : X) :
    ∃ e : (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subscheme ≅
      (IdealSheafData.vanishingIdeal ⟨closure {i x}, isClosed_closure⟩).subscheme,
      e.hom ≫ (IdealSheafData.vanishingIdeal ⟨closure {i x}, isClosed_closure⟩).subschemeι =
        (IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).subschemeι ≫ i := by
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  let ZY := IdealSheafData.vanishingIdeal ⟨closure {i x}, isClosed_closure⟩
  have himg : i '' closure {x} = closure {i x} := by rw [
    ← i.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous i.continuous,
    Set.image_singleton]
  let f := IsClosedImmersion.lift ZY.subschemeι (ZX.subschemeι ≫ i) (by
    rw [ZY.ker_subschemeι]; apply IdealSheafData.vanishingIdeal_le_ker_of_range_subset
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, ZX.range_subschemeι,
      IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, Closeds.coe_mk, himg])
  have hf : f ≫ ZY.subschemeι = ZX.subschemeι ≫ i := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (f ≫ ZY.subschemeι) := hf ▸ inferInstance
  have := IsClosedImmersion.of_comp_isClosedImmersion f ZY.subschemeι
  have : Surjective f := ⟨fun z ↦ by
    have hz : ZY.subschemeι z ∈ (ZY.support : Set Y) := ZY.range_subschemeι ▸ ⟨z, rfl⟩
    rw [IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, ← himg] at hz
    obtain ⟨w, hw, hwz⟩ := hz; obtain ⟨u, rfl⟩ := ZX.range_subschemeι ▸ (show w ∈ (ZX.support :
      Set X) by rw [IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk]; exact hw)
    exact ⟨u, ZY.subschemeι.isClosedEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply, hwz])⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective f; exact ⟨asIso f, hf⟩
section ClosedImmersionProjection
variable (k : Type u) [Field k] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [Scheme.Over Y (Spec (.of k))] (i : X ⟶ Y) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
/-- Point-closure invariance along `i : X ↪ Y` over `k`: `(b · {i(x)}⁻)_k = (i^* b · {x}⁻)_k`. -/
theorem pointClosureIntersection_apply_closedImmersion (x : X) (b : LineBundleClass Y) :
    pointClosureIntersection k (i x) b = pointClosureIntersection k x (pullback i b) := by
  obtain ⟨e, he⟩ := pointClosure_iso i x
  let ZX := IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  let ZY := IdealSheafData.vanishingIdeal ⟨closure {i x}, isClosed_closure⟩
  have : e.hom.IsOver (Spec (.of k)) := ⟨by
    change e.hom ≫ ZY.subschemeι ≫ (Y ↘ Spec (.of k)) = ZX.subschemeι ≫ (X ↘ Spec (.of k))
    rw [← Category.assoc, he, Category.assoc, HomIsOver.comp_over]⟩
  rw [pointClosureIntersection_def, pointClosureIntersection_def, intersectionNumber_pullback,
    ← he, intersectionNumber_def, intersectionNumber_def, ← pullback_comp,
    eulerDegree_pullback_of_isIso_over k e.hom]

/-- **Projection formula for closed immersions (`cyclesPushforward`).** -/
theorem oneCycleIntersection_cyclesPushforward [CompactSpace X] [CompactSpace Y]
    (b : LineBundleClass Y) (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k Y b (Chow.cyclesPushforward i α) =
      oneCycleIntersection k X (pullback i b) α := by
  classical
  have hfin := Function.locallyFinsupp.finite_support (α : AlgebraicCycle X ℤ)
  rw [oneCycleIntersection_apply, oneCycleIntersection_apply, finsum_eq_sum_of_support_subset _
      (s := hfin.toFinset.image i) (fun y hy ↦ by
        have hy0 := left_ne_zero_of_mul hy; by_cases hyr : y ∈ Set.range i
        · obtain ⟨x, rfl⟩ := hyr; rw [Chow.cyclesPushforward_apply] at hy0
          exact Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hy0, rfl⟩
        · exact absurd (Chow.cyclesPushforward_apply_of_notMem_range α hyr) hy0),
    finsum_eq_sum_of_support_subset _ (fun x hx ↦ hfin.mem_toFinset.mpr (left_ne_zero_of_mul hx)),
    Finset.sum_image fun _ _ _ _ h ↦ i.isClosedEmbedding.injective h]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Chow.cyclesPushforward_apply, pointClosureIntersection_apply_closedImmersion k i x b]

/-- **Projection formula for closed immersions (`cyclesMap`):** `(b · i_* α)_k = (i^* b · α)_k`. -/
@[simp, grind =] theorem oneCycleIntersection_cyclesMap [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [CompactSpace X] [CompactSpace Y]
    (b : LineBundleClass Y) (α : Chow.cyclesOfDimension X 1) :
    oneCycleIntersection k Y b (Chow.cyclesMap k i α) =
      oneCycleIntersection k X (pullback i b) α := by
  rw [Chow.cyclesMap_eq_cyclesPushforward k i]; exact oneCycleIntersection_cyclesPushforward k i b α
end ClosedImmersionProjection
/-- If `topologicalKrullDim X ≤ 1`, then `X` has no points of dimension two. -/
lemma pointsOfDimension_two_eq_empty_of_topologicalKrullDim_le_one (X : Scheme.{u})
    (hdim : topologicalKrullDim X ≤ 1) : Chow.pointsOfDimension X 2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨n, hn, hn2⟩ := Chow.mem_pointsOfDimension.mp hx; obtain rfl : n = 2 := by omega
  exact absurd (calc (2 : WithBot ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
    _ = height x := by rw [hn]
    _ ≤ topologicalKrullDim X := (height_eq_topologicalKrullDim_closure_singleton x).trans_le
        (topologicalKrullDim_subspace_le X _)
    _ ≤ 1 := hdim) (by decide)
section ChowDescent
variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsLocallyNoetherian X]
  [CompactSpace X]
/-- **Descent of `oneCycleIntersection` to `CH_1(X)`** when `Rat_1(X) ≤ ker (a · -)_k`. -/
def chowOneIntersection (a : LineBundleClass X)
    (ha : Chow.RatEquiv X 1 ≤ (oneCycleIntersection k X a).ker) : Chow.ChowGroup X 1 →+ ℤ :=
  Chow.ChowGroup.lift (oneCycleIntersection k X a) ha
variable {X}
/-- Definitional unfolding of `chowOneIntersection k X a ha` as `ChowGroup.lift`. -/
lemma chowOneIntersection_def (a : LineBundleClass X)
    (ha : Chow.RatEquiv X 1 ≤ (oneCycleIntersection k X a).ker) :
    chowOneIntersection k X a ha = Chow.ChowGroup.lift (oneCycleIntersection k X a) ha := by
  rw [chowOneIntersection]

/-- Evaluating `chowOneIntersection` on the rational-equivalence class `[α]` recovers
`oneCycleIntersection k X a α`. -/
@[simp, grind =] lemma chowOneIntersection_cycleClass (a : LineBundleClass X)
    (ha : Chow.RatEquiv X 1 ≤ (oneCycleIntersection k X a).ker) (α : Chow.cyclesOfDimension X 1) :
    chowOneIntersection k X a ha (Chow.cycleClass α) = oneCycleIntersection k X a α := by
  rw [chowOneIntersection_def, Chow.ChowGroup.lift_cycleClass]

variable (X) in
/-- Uniqueness of the Chow-group descent `chowOneIntersection`. -/
theorem eq_chowOneIntersection {a : LineBundleClass X}
    (ha : Chow.RatEquiv X 1 ≤ (oneCycleIntersection k X a).ker) {ψ : Chow.ChowGroup X 1 →+ ℤ}
    (hψ : ∀ α : Chow.cyclesOfDimension X 1, ψ (Chow.cycleClass α) = oneCycleIntersection k X a α) :
    ψ = chowOneIntersection k X a ha := by ext α; simpa using hψ α

variable (X) in
/-- **Unconditional Chow-group descent when `X_{(2)} = ∅`.** -/
def chowOneIntersectionOfPointsTwoEmpty (hX : Chow.pointsOfDimension X 2 = ∅)
    (a : LineBundleClass X) : Chow.ChowGroup X 1 →+ ℤ := chowOneIntersection k X a
  (by rw [Chow.ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X hX]; exact bot_le)

/-- Definitional unfolding of `chowOneIntersectionOfPointsTwoEmpty` via `chowOneIntersection`. -/
lemma chowOneIntersectionOfPointsTwoEmpty_def (hX : Chow.pointsOfDimension X 2 = ∅)
    (a : LineBundleClass X) : chowOneIntersectionOfPointsTwoEmpty k X hX a = chowOneIntersection k
      X a (by rw [Chow.ratEquiv_eq_bot_of_pointsOfDimension_eq_empty X hX]; exact bot_le) := by
  rw [chowOneIntersectionOfPointsTwoEmpty]

/-- Evaluating `chowOneIntersectionOfPointsTwoEmpty` on `[α]` recovers
`oneCycleIntersection k X a α`. -/
@[simp, grind =] lemma chowOneIntersectionOfPointsTwoEmpty_cycleClass
    (hX : Chow.pointsOfDimension X 2 = ∅) (a : LineBundleClass X)
    (α : Chow.cyclesOfDimension X 1) : chowOneIntersectionOfPointsTwoEmpty k X hX a
      (Chow.cycleClass α) = oneCycleIntersection k X a α := by
  rw [chowOneIntersectionOfPointsTwoEmpty_def, chowOneIntersection_cycleClass]

variable (X) in
/-- **Unconditional Chow-group descent when `topologicalKrullDim X ≤ 1`.** -/
def chowOneIntersectionOfDimLEOne (hdim : topologicalKrullDim X ≤ 1) (a : LineBundleClass X) :
    Chow.ChowGroup X 1 →+ ℤ := chowOneIntersectionOfPointsTwoEmpty k X
  (pointsOfDimension_two_eq_empty_of_topologicalKrullDim_le_one X hdim) a

/-- Definitional unfolding of `chowOneIntersectionOfDimLEOne` via
`chowOneIntersectionOfPointsTwoEmpty`. -/
lemma chowOneIntersectionOfDimLEOne_def (hdim : topologicalKrullDim X ≤ 1) (a : LineBundleClass X) :
    chowOneIntersectionOfDimLEOne k X hdim a = chowOneIntersectionOfPointsTwoEmpty k X
      (pointsOfDimension_two_eq_empty_of_topologicalKrullDim_le_one X hdim) a := by
  rw [chowOneIntersectionOfDimLEOne]

/-- Evaluating `chowOneIntersectionOfDimLEOne` on `[α]` recovers `oneCycleIntersection k X a α`.
-/
@[simp, grind =] lemma chowOneIntersectionOfDimLEOne_cycleClass (hdim : topologicalKrullDim X ≤ 1)
    (a : LineBundleClass X) (α : Chow.cyclesOfDimension X 1) : chowOneIntersectionOfDimLEOne k X
      hdim a (Chow.cycleClass α) = oneCycleIntersection k X a α := by
  rw [chowOneIntersectionOfDimLEOne_def, chowOneIntersectionOfPointsTwoEmpty_cycleClass]
end ChowDescent
section Witnesses
private lemma genericPoint_mem_pointsOfDimension_projectiveLine_rat :
    genericPoint (projectiveLine ℚ) ∈ Chow.pointsOfDimension (projectiveLine ℚ) 1 :=
  (Chow.mem_pointsOfDimension_iff_eq_genericPoint ℚ (n := 1)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ)).mpr rfl

private lemma pointClosureIntersection_genericPoint_projectiveLine_rat
    (a : LineBundleClass (projectiveLine ℚ)) :
    pointClosureIntersection ℚ (genericPoint (projectiveLine ℚ)) a = eulerDegree ℚ a := by
  let Z := IdealSheafData.vanishingIdeal
    ⟨closure {genericPoint (projectiveLine ℚ)}, isClosed_closure⟩
  have : Surjective Z.subschemeι := ⟨fun x ↦ by
    have hx : x ∈ (Z.support : Set (projectiveLine ℚ)) := by
      rw [IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
        genericPoint_spec (projectiveLine ℚ)]; exact Set.mem_univ x
    rwa [← Z.range_subschemeι] at hx⟩
  have := isIso_of_isClosedImmersion_of_surjective Z.subschemeι
  rw [pointClosureIntersection_def, intersectionNumber_def]
  exact eulerDegree_pullback_of_isIso_over ℚ Z.subschemeι a

/-- **Positive and contrasting witnesses on `ℙ¹_ℚ`:** `[𝒪(1)] · [ℙ¹_ℚ] = 1` vs `1 · [ℙ¹_ℚ] = 0`. -/
theorem exists_chowOneIntersection_projectiveLine_rat_eq_one_and_eq_zero :
    ∃ (hdim : topologicalKrullDim (projectiveLine ℚ) ≤ 1) (c : Chow.ChowGroup (projectiveLine ℚ) 1)
      (a₁ a₀ : LineBundleClass (projectiveLine ℚ)),
      chowOneIntersectionOfDimLEOne ℚ (projectiveLine ℚ) hdim a₁ c = 1 ∧
        chowOneIntersectionOfDimLEOne ℚ (projectiveLine ℚ) hdim a₀ c = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveLine ℚ ↘ Spec (.of ℚ))
  have hdim : topologicalKrullDim (projectiveLine ℚ) ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le
  let α := Chow.pointCycle genericPoint_mem_pointsOfDimension_projectiveLine_rat 1
  let L1 : InvertibleSheaf (projectiveLine ℚ) := ObjectProperty.FullSubcategory.mk
    (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1) inferInstance
  refine ⟨hdim, Chow.cycleClass α, mk L1, 1, ?_, by simp⟩
  rw [chowOneIntersectionOfDimLEOne_cycleClass, oneCycleIntersection_pointCycle, one_mul,
    pointClosureIntersection_genericPoint_projectiveLine_rat, eulerDegree_mk,
    projectiveLine.eulerDegree_twistingSheaf ℚ 1]
end Witnesses
end LineBundleClass
end
end TauCeti.AlgebraicGeometry
