module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ArchimedeanSiegelMeasure
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# Local $S$-Arithmetic Norms, Discreteness, Non-Archimedean Iwasawa, and Haar Scaling

Under standard Lean axioms, local and discrete foundations for $S$-arithmetic projective linear
groups over a number
field $F$ with a finite place set $S$ containing all archimedean places:

1. Place decompositions (`finitePlacesFinset`, `sPlaceEquiv`), unified local norms
   (`localScalarNorm`, `localVecNorm`), global $S$-determinant norm (`sDetNorm`), global $S$-height
   (`sHeight`), and product-formula bounds for $S$-integers and $S$-units.
2. Discreteness of $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \le \mathrm{PGL}_n(F_S)$ via the
   continuous scalar-invariant adjoint coordinate map `pglAdjointCoord`, plus compact-intersection
   finiteness of $\mathcal{O}_{F, S}^n$ inside the $S$-adelic vector space.
3. Non-archimedean compact open subgroups $\mathrm{GL}_n(\mathcal{O}_K)$ (`glIntSubgroup`) and
   $\mathrm{PGL}_n(\mathcal{O}_K)$ (`pglCompactOpenSubgroup`), non-archimedean Iwasawa
   decomposition $\mathrm{GL}_n(K) = K_p A N$ (`exists_iwasawa_nonarch`), and non-archimedean
   additive Haar scaling (`addHaar_image_mulVec_adicCompletion`).
-/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology ValuativeRel
open scoped ENNReal Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Place decompositions, local norms, and global $S$-height -/

@[expose] public section

section PlaceUtils

variable {F : Type*} [Field F] [NumberField F]

/-- The finite places occurring in a `Finset (NumberFieldPlace F)`. -/
noncomputable def finitePlacesFinset (S : Finset (NumberFieldPlace F)) :
    Finset (HeightOneSpectrum (RingOfIntegers F)) :=
  S.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)

omit [NumberField F] in
@[simp] lemma mem_finitePlacesFinset {S : Finset (NumberFieldPlace F)}
    {p : HeightOneSpectrum (RingOfIntegers F)} :
    p ∈ finitePlacesFinset S ↔ (Sum.inr p : NumberFieldPlace F) ∈ S :=
  Finset.mem_preimage

omit [NumberField F] in
lemma coe_finitePlacesFinset (S : Finset (NumberFieldPlace F)) :
    (finitePlacesFinset S : Set (HeightOneSpectrum (RingOfIntegers F))) =
      finitePlacesOf (S : Set (NumberFieldPlace F)) := by
  ext p
  exact mem_finitePlacesFinset

/-- Decomposition of `S` into infinite places and finite places when `S` contains all infinite
places. -/
noncomputable def sPlaceEquiv {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    (InfinitePlace F ⊕ finitePlacesFinset S) ≃ S where
  toFun
    | .inl w => ⟨Sum.inl w, hS w⟩
    | .inr p => ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩
  invFun v :=
    match hv : v.1 with
    | .inl w => Sum.inl w
    | .inr p => Sum.inr ⟨p, mem_finitePlacesFinset.mpr (hv ▸ v.2)⟩
  left_inv x := by
    cases x with
    | inl w => rfl
    | inr p => rfl
  right_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | inl w => rfl
    | inr p => rfl

end PlaceUtils

section SAdeles

/-- The $S$-adele ring $\prod_{v \in S} F_v$. -/
abbrev SAdele (F : Type*) [Field F] [NumberField F] (S : Finset (NumberFieldPlace F)) : Type _ :=
  ∀ v : S, NumberFieldCompletion F v.1

/-- Diagonal embedding of $F$ into the $S$-adele ring. -/
noncomputable def toSAdele (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F)) : F →+* SAdele F S :=
  RingHom.pi fun v ↦ toNumberFieldCompletion F v.1

@[simp] lemma toSAdele_apply {F : Type*} [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F)) (x : F) (v : S) :
    toSAdele F S x v = toNumberFieldCompletion F v.1 x := rfl

/-- The $S$-adelic vector space $\prod_{v \in S} F_v^n$. -/
abbrev SAdeleVec (n : ℕ) (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F)) : Type _ :=
  ∀ v : S, Fin n → NumberFieldCompletion F v.1

/-- Diagonal embedding of $F^n$ into $\prod_{v \in S} F_v^n$. -/
noncomputable def toSAdeleVec (n : ℕ) (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F)) (x : Fin n → F) : SAdeleVec n F S :=
  fun v i ↦ toNumberFieldCompletion F v.1 (x i)

@[simp] lemma toSAdeleVec_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (S : Finset (NumberFieldPlace F)) (x : Fin n → F) (v : S) (i : Fin n) :
    toSAdeleVec n F S x v i = toNumberFieldCompletion F v.1 (x i) := rfl

end SAdeles

section PlaceUtils

variable {F : Type*} [Field F] [NumberField F]

/-- Normalized local scalar modulus on `NumberFieldCompletion F v`: `‖x‖ ^ w.mult` at an infinite
place `w`, and `‖x‖` at a finite place `p`. -/
noncomputable def localScalarNorm : (v : NumberFieldPlace F) → NumberFieldCompletion F v → ℝ
  | .inl w => fun (x : w.Completion) ↦ ‖x‖ ^ w.mult
  | .inr p => fun (x : p.adicCompletion F) ↦ ‖x‖

/-- Normalized local vector norm on `Fin n → NumberFieldCompletion F v`: Euclidean $2$-norm raised
to `w.mult` at an infinite place `w`, and Pi sup-norm at a finite place `p`. -/
noncomputable def localVecNorm {n : ℕ} :
    (v : NumberFieldPlace F) → (Fin n → NumberFieldCompletion F v) → ℝ
  | .inl w => fun (x : Fin n → w.Completion) ↦
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ^ w.mult
  | .inr p => fun (x : Fin n → p.adicCompletion F) ↦ ‖x‖

/-- Global $S$-determinant modulus $\prod_{v \in S} |\det h_v|_v$. -/
noncomputable def sDetNorm {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) : ℝ :=
  ∏ v : S, localScalarNorm v.1 (h v : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)).det

/-- Global $S$-height $\prod_{v \in S} \|h_v x\|_v$ of a vector $x \in F^n$. -/
noncomputable def sHeight {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) (x : Fin n → F) : ℝ :=
  ∏ v : S, localVecNorm v.1
    ((h v : Matrix (Fin n) (Fin n) (NumberFieldCompletion F v.1)).mulVec
      (toSAdeleVec n F S x v))

/-- Product of normalized diagonal moduli $\prod_{v \in S} |d_{v,i}|_v$. -/
noncomputable def sDiagNorm {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (d : ∀ v : S, Fin n → NumberFieldCompletion F v.1) (i : Fin n) : ℝ :=
  ∏ v : S, localScalarNorm v.1 (d v i)

/-- The compact open integral subgroup $\mathrm{GL}_n(\mathcal{O}_K) \le \mathrm{GL}_n(K)$ of a
valuated field $K$. -/
def glIntSubgroup (K : Type*) [Field K] [ValuativeRel K] (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := { g | (∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) ∧
    (∀ i j, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) }
  one_mem' := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    · simp only [Units.val_one, inv_one, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun k _ ↦ mul_mem (ha i k) (hb k j)
    · simp only [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun k _ ↦ mul_mem (hb' i k) (ha' k j)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by simpa using ha⟩

/-- The compact open subgroup $\mathrm{PGL}_n(\mathcal{O}_K) \le \mathrm{PGL}_n(K)$. -/
def pglCompactOpenSubgroup (K : Type*) [Field K] [ValuativeRel K] (n : ℕ) :
    Subgroup PGL(n, K) :=
  (glIntSubgroup K n).map (Matrix.ProjGenLinGroup.mk (n := Fin n) (R := K))

/-- Continuous scalar-invariant adjoint coordinate map on $\mathrm{PGL}_n(K)$, sending
$[g] \mapsto (i, j, k, l \mapsto g_{ij} (g^{-1})_{kl})$. -/
def pglAdjointCoord (K : Type*) [Field K] (n : ℕ) :
    PGL(n, K) → (Fin n → Fin n → Fin n → Fin n → K) :=
  fun x ↦ Quotient.liftOn' x
    (fun g : GL (Fin n) K ↦ fun i j k l ↦
      (g : Matrix (Fin n) (Fin n) K) i j *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l)
    (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ Subgroup.center (GL (Fin n) K) :=
        QuotientGroup.leftRel_apply.mp hab
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hb : b = a * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
        rw [hc, mul_inv_cancel_left]
      have hbinv : b⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ * a⁻¹ := by
        rw [hb, mul_inv_rev, map_inv]
      funext i j k l
      rw [hbinv, hb]
      have h1 : ((a * Matrix.GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) i j =
          (a : Matrix (Fin n) (Fin n) K) i j * (c : K) := by
        rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.mul_diagonal]
      have h2 : ((Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ * a⁻¹ : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) k l =
          (c : K)⁻¹ * ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l := by
        rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.diagonal_mul, Units.val_inv_eq_inv_val]
      rw [h1, h2]
      have hmul : (c : K) * ((c : K)⁻¹) = 1 := mul_inv_cancel₀ c.ne_zero
      symm
      calc (a : Matrix (Fin n) (Fin n) K) i j * (c : K) *
            ((c : K)⁻¹ * ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l)
          = ((c : K) * (c : K)⁻¹) * ((a : Matrix (Fin n) (Fin n) K) i j *
            ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l) := by ring
        _ = (a : Matrix (Fin n) (Fin n) K) i j *
            ((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l := by rw [hmul, one_mul])

end PlaceUtils

end

public section

/-! ### 1b. Basic properties of local norms, heights, and the product formula -/

section LocalNormProps

variable {F : Type*} [Field F] [NumberField F]

@[simp] lemma localScalarNorm_inl (w : InfinitePlace F) (x : w.Completion) :
    localScalarNorm (.inl w : NumberFieldPlace F) x = ‖x‖ ^ w.mult := rfl

@[simp] lemma localScalarNorm_inr (p : HeightOneSpectrum (RingOfIntegers F))
    (x : p.adicCompletion F) :
    localScalarNorm (.inr p : NumberFieldPlace F) x = ‖x‖ := rfl

@[simp] lemma localVecNorm_inl {n : ℕ} (w : InfinitePlace F) (x : Fin n → w.Completion) :
    localVecNorm (.inl w : NumberFieldPlace F) x =
      ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ^ w.mult := rfl

@[simp] lemma localVecNorm_inr {n : ℕ} (p : HeightOneSpectrum (RingOfIntegers F))
    (x : Fin n → p.adicCompletion F) :
    localVecNorm (.inr p : NumberFieldPlace F) x = ‖x‖ := rfl

lemma localScalarNorm_nonneg :
    ∀ (v : NumberFieldPlace F) (x : NumberFieldCompletion F v), 0 ≤ localScalarNorm v x
  | .inl w, (x : w.Completion) => pow_nonneg (norm_nonneg x) w.mult
  | .inr _p, (x : _p.adicCompletion F) => norm_nonneg x

lemma localScalarNorm_mul :
    ∀ (v : NumberFieldPlace F) (x y : NumberFieldCompletion F v),
      localScalarNorm v (x * y) = localScalarNorm v x * localScalarNorm v y
  | .inl w, (x : w.Completion), (y : w.Completion) => by
      change ‖x * y‖ ^ w.mult = ‖x‖ ^ w.mult * ‖y‖ ^ w.mult
      rw [norm_mul, mul_pow]
  | .inr p, (x : p.adicCompletion F), (y : p.adicCompletion F) => by
      change ‖x * y‖ = ‖x‖ * ‖y‖
      exact norm_mul x y

lemma localScalarNorm_one :
    ∀ (v : NumberFieldPlace F), localScalarNorm v (1 : NumberFieldCompletion F v) = 1
  | .inl w => by
      change ‖(1 : w.Completion)‖ ^ w.mult = 1
      simp
  | .inr p => by
      change ‖(1 : p.adicCompletion F)‖ = 1
      simp

lemma localScalarNorm_inv :
    ∀ (v : NumberFieldPlace F) (x : NumberFieldCompletion F v),
      localScalarNorm v x⁻¹ = (localScalarNorm v x)⁻¹
  | .inl w, (x : w.Completion) => by
      change ‖x⁻¹‖ ^ w.mult = (‖x‖ ^ w.mult)⁻¹
      rw [norm_inv, inv_pow]
  | .inr p, (x : p.adicCompletion F) => by
      change ‖x⁻¹‖ = ‖x‖⁻¹
      exact norm_inv x

lemma localScalarNorm_eq_zero_iff :
    ∀ (v : NumberFieldPlace F) (x : NumberFieldCompletion F v),
      localScalarNorm v x = 0 ↔ x = 0
  | .inl w, (x : w.Completion) => by
      change ‖x‖ ^ w.mult = 0 ↔ x = 0
      simp [pow_eq_zero_iff InfinitePlace.mult_ne_zero]
  | .inr p, (x : p.adicCompletion F) => by
      change ‖x‖ = 0 ↔ x = 0
      exact norm_eq_zero

lemma localScalarNorm_pos {v : NumberFieldPlace F} {x : NumberFieldCompletion F v}
    (hx : x ≠ 0) : 0 < localScalarNorm v x :=
  (localScalarNorm_nonneg v x).lt_of_ne' fun h ↦ hx ((localScalarNorm_eq_zero_iff v x).mp h)

lemma localVecNorm_nonneg {n : ℕ} :
    ∀ (v : NumberFieldPlace F) (x : Fin n → NumberFieldCompletion F v), 0 ≤ localVecNorm v x
  | .inl w, (x : Fin n → w.Completion) =>
      pow_nonneg (norm_nonneg ((WithLp.equiv 2 (Fin n → w.Completion)).symm x)) w.mult
  | .inr _p, (x : Fin n → _p.adicCompletion F) => norm_nonneg x

lemma localVecNorm_eq_zero_iff {n : ℕ} :
    ∀ (v : NumberFieldPlace F) (x : Fin n → NumberFieldCompletion F v),
      localVecNorm v x = 0 ↔ x = 0
  | .inl w, (x : Fin n → w.Completion) => by
      change ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ^ w.mult = 0 ↔ x = 0
      rw [pow_eq_zero_iff InfinitePlace.mult_ne_zero, norm_eq_zero]
      exact ⟨fun h ↦ (WithLp.equiv 2 (Fin n → w.Completion)).symm.injective (by simpa using h),
        fun h ↦ by simp [h]⟩
  | .inr p, (x : Fin n → p.adicCompletion F) => norm_eq_zero

lemma localVecNorm_pos {n : ℕ} {v : NumberFieldPlace F}
    {x : Fin n → NumberFieldCompletion F v} (hx : x ≠ 0) :
    0 < localVecNorm v x :=
  (localVecNorm_nonneg v x).lt_of_ne' fun h ↦ hx ((localVecNorm_eq_zero_iff v x).mp h)

lemma localVecNorm_smul {n : ℕ} :
    ∀ (v : NumberFieldPlace F) (c : NumberFieldCompletion F v)
      (x : Fin n → NumberFieldCompletion F v),
      localVecNorm v (c • x) = localScalarNorm v c * localVecNorm v x
  | .inl w, (c : w.Completion), (x : Fin n → w.Completion) => by
      change ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm (c • x)‖ ^ w.mult =
        ‖c‖ ^ w.mult * ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm x‖ ^ w.mult
      have hsmul : (WithLp.equiv 2 (Fin n → w.Completion)).symm (c • x) =
          c • (WithLp.equiv 2 (Fin n → w.Completion)).symm x := rfl
      rw [hsmul, norm_smul, mul_pow]
  | .inr p, (c : p.adicCompletion F), (x : Fin n → p.adicCompletion F) => by
      change ‖c • x‖ = ‖c‖ * ‖x‖
      exact norm_smul c x

lemma localVecNorm_single {n : ℕ} :
    ∀ (v : NumberFieldPlace F) (i : Fin n) (c : NumberFieldCompletion F v),
      localVecNorm v (Pi.single i c) = localScalarNorm v c
  | .inl w, i, (c : w.Completion) => by
      classical
      change ‖(WithLp.equiv 2 (Fin n → w.Completion)).symm (Pi.single i c)‖ ^ w.mult =
        ‖c‖ ^ w.mult
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ j : Fin n, ‖((WithLp.equiv 2 (Fin n → w.Completion)).symm
          (Pi.single i c)) j‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum, Real.sqrt_sq (norm_nonneg c)]
  | .inr p, i, (c : p.adicCompletion F) => by
      classical
      change ‖(Pi.single i c : Fin n → p.adicCompletion F)‖ = ‖c‖
      rw [Pi.norm_def]
      have hsup : (Finset.univ.sup fun j : Fin n ↦
          ‖(Pi.single i c : Fin n → p.adicCompletion F) j‖₊) = ‖c‖₊ := by
        apply le_antisymm
        · refine Finset.sup_le fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji]
        · simpa using Finset.le_sup
            (f := fun j : Fin n ↦ ‖(Pi.single i c : Fin n → p.adicCompletion F) j‖₊)
            (Finset.mem_univ i)
      rw [hsup, coe_nnNorm]

lemma localScalarNorm_toNumberFieldCompletion (v : NumberFieldPlace F) (x : F) :
    localScalarNorm v (toNumberFieldCompletion F v x) =
      TauCeti.GlobalNumberFields.normalizedAbsValue v.swap x := by
  cases v with
  | inl w =>
      change ‖algebraMap F w.Completion x‖ ^ w.mult =
        TauCeti.GlobalNumberFields.normalizedAbsValue (.inr w) x
      rw [TauCeti.GlobalNumberFields.normalizedAbsValue_inr,
        InfinitePlace.Completion.norm_algebraMap]
  | inr p =>
      change ‖algebraMap F (p.adicCompletion F) x‖ =
        TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x
      exact (TauCeti.GlobalNumberFields.normalizedAbsValue_inl_eq_norm_coe p x).symm

lemma one_le_prod_localScalarNorm_of_mem_sInteger {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {x : F} (hxR : x ∈ (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)
    (hx0 : x ≠ 0) :
    1 ≤ ∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 x) := by
  classical
  have hprod := TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_eq_one hx0
  have hfin_supp : Function.HasFiniteMulSupport
      ((fun v ↦ TauCeti.GlobalNumberFields.normalizedAbsValue v x) ∘ Sum.inl) := by
    have h0 := TauCeti.GlobalNumberFields.hasFiniteMulSupport_adicAbv hx0
    convert h0 using 1
    funext p
    exact TauCeti.GlobalNumberFields.normalizedAbsValue_inl p x
  have hsplit := TauCeti.finprod_sum_type
    (fun v ↦ TauCeti.GlobalNumberFields.normalizedAbsValue v x)
    hfin_supp (Set.toFinite _)
  let T : Finset (HeightOneSpectrum (RingOfIntegers F)) :=
    finitePlacesFinset S ∪ hfin_supp.toFinset
  have hsuppT : Function.mulSupport (fun p : HeightOneSpectrum (RingOfIntegers F) ↦
      TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) ⊆ T := by
    intro p hp
    exact Finset.mem_union_right _ (hfin_supp.mem_toFinset.mpr hp)
  rw [hsplit, finprod_eq_prod_of_mulSupport_subset _ hsuppT, finprod_eq_prod_of_fintype] at hprod
  have hTsplit : ∏ p ∈ T, TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x =
      (∏ p ∈ finitePlacesFinset S, TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) *
        ∏ p ∈ T \ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset Finset.subset_union_left]
  have hout_le : ∏ p ∈ T \ finitePlacesFinset S,
      TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x ≤ 1 := by
    refine (Finset.prod_le_prod₀ (fun p _ ↦
      TauCeti.GlobalNumberFields.normalizedAbsValue_nonneg _ _) fun p hp ↦ ?_).trans_eq
      Finset.prod_const_one
    have hp_not : p ∉ finitePlacesOf (S : Set (NumberFieldPlace F)) := by
      rw [← coe_finitePlacesFinset]
      exact (Finset.mem_sdiff.mp hp).2
    exact (TauCeti.GlobalNumberFields.normalizedAbsValue_inl_le_one_iff p x).mpr (hxR p hp_not)
  have hS_eq : ∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 x) =
      (∏ w : InfinitePlace F, TauCeti.GlobalNumberFields.normalizedAbsValue (.inr w) x) *
        ∏ p ∈ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x := by
    rw [← Fintype.prod_equiv (sPlaceEquiv hS)
      (fun u ↦ localScalarNorm (sPlaceEquiv hS u).1
        (toNumberFieldCompletion F (sPlaceEquiv hS u).1 x))
      (fun v ↦ localScalarNorm v.1 (toNumberFieldCompletion F v.1 x)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    change (∏ w : InfinitePlace F,
        localScalarNorm (.inl w : NumberFieldPlace F)
          (toNumberFieldCompletion F (.inl w : NumberFieldPlace F) x)) *
      (∏ p : finitePlacesFinset S,
        localScalarNorm (.inr p.1 : NumberFieldPlace F)
          (toNumberFieldCompletion F (.inr p.1 : NumberFieldPlace F) x)) = _
    rw [Finset.prod_coe_sort (s := finitePlacesFinset S)
      (f := fun p ↦ localScalarNorm (.inr p : NumberFieldPlace F)
        (toNumberFieldCompletion F (.inr p : NumberFieldPlace F) x))]
    congr 1
    · refine Fintype.prod_congr _ _ fun w ↦ ?_
      exact localScalarNorm_toNumberFieldCompletion (.inl w) x
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      exact localScalarNorm_toNumberFieldCompletion (.inr p) x
  have hS_pos : 0 < ∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 x) :=
    Finset.prod_pos fun v _ ↦ localScalarNorm_pos <| by
      intro h0
      exact hx0 ((toNumberFieldCompletion F v.1).injective (by simpa using h0))
  rw [hTsplit] at hprod
  have h1 : (∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 x)) *
      (∏ p ∈ T \ finitePlacesFinset S,
        TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) = 1 := by
    rw [hS_eq]
    linarith [show (∏ w : InfinitePlace F,
        TauCeti.GlobalNumberFields.normalizedAbsValue (.inr w) x) *
        (∏ p ∈ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) *
        (∏ p ∈ T \ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) =
        (∏ p ∈ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) *
        (∏ p ∈ T \ finitePlacesFinset S,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inl p) x) *
        (∏ w : InfinitePlace F,
          TauCeti.GlobalNumberFields.normalizedAbsValue (.inr w) x) by ring, hprod]
  nlinarith

lemma prod_localScalarNorm_sUnit_eq_one {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (u : ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)ˣ) :
    ∏ v : S, localScalarNorm v.1
      (toNumberFieldCompletion F v.1
        ((u : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F)) = 1 := by
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  have hu0 : ((u : R) : F) ≠ 0 := by
    intro h0
    exact Units.ne_zero u (Subtype.ext h0)
  have huinv0 : (((u⁻¹ : Rˣ) : R) : F) ≠ 0 := by
    intro h0
    exact Units.ne_zero u⁻¹ (Subtype.ext h0)
  have h1 := one_le_prod_localScalarNorm_of_mem_sInteger hS (u : R).2 hu0
  have h2 := one_le_prod_localScalarNorm_of_mem_sInteger hS ((u⁻¹ : Rˣ) : R).2 huinv0
  have hmul : (∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 ((u : R) : F))) *
      (∏ v : S,
        localScalarNorm v.1 (toNumberFieldCompletion F v.1 (((u⁻¹ : Rˣ) : R) : F))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [← localScalarNorm_mul, ← map_mul]
    have hprod1 : ((u : R) : F) * (((u⁻¹ : Rˣ) : R) : F) = 1 :=
      congrArg Subtype.val (Units.mul_inv u)
    rw [hprod1, map_one, localScalarNorm_one]
  nlinarith

lemma sDetNorm_pos {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) : 0 < sDetNorm h :=
  Finset.prod_pos fun v _ ↦
    localScalarNorm_pos ((Matrix.isUnit_iff_isUnit_det _).mp (h v).isUnit).ne_zero

lemma sHeight_nonneg {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) (x : Fin n → F) :
    0 ≤ sHeight h x :=
  Finset.prod_nonneg fun _ _ ↦ localVecNorm_nonneg _ _

lemma sHeight_pos {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) {x : Fin n → F} (hx : x ≠ 0) :
    0 < sHeight h x := by
  refine Finset.prod_pos fun v _ ↦ localVecNorm_pos ?_
  intro h0
  have hmul : toSAdeleVec n F S x v = 0 :=
    Matrix.mulVec_injective_of_isUnit (h v).isUnit (h0.trans (Matrix.mulVec_zero _).symm)
  apply hx
  funext i
  exact (toNumberFieldCompletion F v.1).injective (by
    simpa [toSAdeleVec] using congrFun hmul i)

lemma sHeight_smul {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1)) (c : F) (x : Fin n → F) :
    sHeight h (c • x) =
      (∏ v : S, localScalarNorm v.1 (toNumberFieldCompletion F v.1 c)) * sHeight h x := by
  unfold sHeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hsmul : toSAdeleVec n F S (c • x) v =
      toNumberFieldCompletion F v.1 c • toSAdeleVec n F S x v := by
    funext i
    simp [toSAdeleVec, map_mul]
  rw [hsmul, Matrix.mulVec_smul, localVecNorm_smul]

lemma sHeight_smul_sUnit {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1))
    (u : ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)ˣ)
    (x : Fin n → F) :
    sHeight h (((u : (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) : F) • x) =
      sHeight h x := by
  rw [sHeight_smul, prod_localScalarNorm_sUnit_eq_one hS u, one_mul]

lemma sHeight_mul_gl {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (h : ∀ v : S, GL (Fin n) (NumberFieldCompletion F v.1))
    (γ : GL (Fin n) F) (x : Fin n → F) :
    sHeight (fun v ↦ h v * Matrix.GeneralLinearGroup.map (toNumberFieldCompletion F v.1) γ) x =
      sHeight h ((γ : Matrix (Fin n) (Fin n) F).mulVec x) := by
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [toSAdeleVec, Matrix.mulVec, dotProduct, map_sum, map_mul]

end LocalNormProps

/-! ### 2. Discreteness of $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ and $\mathcal{O}_{F, S}^n$ -/

section Discreteness

lemma pglAdjointCoord_mk {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K) (i j k l : Fin n) :
    pglAdjointCoord K n (Matrix.ProjGenLinGroup.mk g) i j k l =
      (g : Matrix (Fin n) (Fin n) K) i j *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l := rfl

lemma continuous_pglAdjointCoord (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (n : ℕ) : Continuous (pglAdjointCoord K n) := by
  refine (QuotientGroup.isOpenQuotientMap_mk
    (N := Subgroup.center (GL (Fin n) K))).isQuotientMap.continuous_iff.mpr ?_
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun k ↦ continuous_pi fun l ↦ ?_
  have h1 : Continuous fun g : GL (Fin n) K ↦ (g : Matrix (Fin n) (Fin n) K) i j :=
    Units.continuous_val.matrix_elem i j
  have h2 : Continuous fun g : GL (Fin n) K ↦
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l :=
    (Units.continuous_val.comp (continuous_inv (G := GL (Fin n) K))).matrix_elem k l
  exact h1.mul h2

lemma pglAdjointCoord_eq_one_iff {K : Type*} [Field K] {n : ℕ} (g : GL (Fin n) K) :
    (∀ i j k l : Fin n,
      (g : Matrix (Fin n) (Fin n) K) i j *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k l =
      (if i = j then 1 else 0) * (if k = l then 1 else 0)) →
    Matrix.ProjGenLinGroup.mk g = 1 := by
  intro h
  rw [Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · refine ⟨1, ?_⟩
    ext i
    exact (hempty.false i).elim
  · obtain ⟨i₀⟩ := hne
    refine ⟨(g : Matrix (Fin n) (Fin n) K) i₀ i₀, ?_⟩
    ext i j
    have hinv_ne : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i₀ i₀ ≠ 0 := by
      intro hz
      have h0 := h i₀ i₀ i₀ i₀
      simp [hz] at h0
    by_cases hij : i = j
    · subst hij
      have h1 := h i i i₀ i₀
      have h2 := h i₀ i₀ i₀ i₀
      simp only [↓reduceIte, mul_one] at h1 h2
      have heq : (g : Matrix (Fin n) (Fin n) K) i i = (g : Matrix (Fin n) (Fin n) K) i₀ i₀ :=
        mul_right_cancel₀ hinv_ne (h1.trans h2.symm)
      simp [heq]
    · have h1 := h i j i₀ i₀
      simp only [hij, ↓reduceIte, zero_mul] at h1
      have hz := (mul_eq_zero.mp h1).resolve_right hinv_ne
      simp [hij, hz]

private lemma isOpen_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) :
    IsOpen (p.adicCompletionIntegers F : Set (p.adicCompletion F)) := by
  have heq : (p.adicCompletionIntegers F : Set (p.adicCompletion F)) =
      (𝒪[p.adicCompletion F] : Set (p.adicCompletion F)) := by
    rw [p.integer_eq_adicCompletionIntegers]
    rfl
  rw [heq]
  exact Valuation.isOpen_integer

private lemma map_ringHom_inv_apply {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (A : GL (Fin n) R) (k l : Fin n) :
    (((Matrix.GeneralLinearGroup.map (n := Fin n) f A)⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) k l =
    f (((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k l) := by
  rw [← map_inv]; rfl

/-- **Discreteness of $\mathrm{PGL}_n(\mathcal{O}_{F, S})$** in $\mathrm{PGL}_n(F_S)$ whenever $S$
contains all archimedean places of $F$. -/
theorem discreteTopology_sIntegralPGLSubgroup {n : ℕ}
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    DiscreteTopology (sIntegralPGLSubgroup n F S) := by
  let δ : Fin n → Fin n → Fin n → Fin n → ℤ :=
    fun i j k l ↦ (if i = j then 1 else 0) * (if k = l then 1 else 0)
  let U : Set (SArithmeticPGL n F S) :=
    (⋂ w : InfinitePlace F, ⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, ⋂ l : Fin n,
      { g : SArithmeticPGL n F S |
        ‖pglAdjointCoord w.Completion n (g ⟨Sum.inl w, hS w⟩) i j k l -
          (δ i j k l : w.Completion)‖ < 1 }) ∩
    (⋂ p : finitePlacesFinset S, ⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, ⋂ l : Fin n,
      { g : SArithmeticPGL n F S |
        pglAdjointCoord (p.1.adicCompletion F) n
          (g ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩) i j k l -
          (δ i j k l : p.1.adicCompletion F) ∈ p.1.adicCompletionIntegers F })
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
        isOpen_iInter_of_finite fun l ↦ ?_
      have hcoord : Continuous fun g : SArithmeticPGL n F S ↦
          (g ⟨Sum.inl w, hS w⟩ : PGL(n, w.Completion)) :=
        continuous_apply (⟨Sum.inl w, hS w⟩ : S)
      have hcont : Continuous fun g : SArithmeticPGL n F S ↦
          ‖pglAdjointCoord w.Completion n (g ⟨Sum.inl w, hS w⟩) i j k l -
            (δ i j k l : w.Completion)‖ :=
        continuous_norm.comp (((((continuous_apply l).comp ((continuous_apply k).comp
          ((continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_pglAdjointCoord w.Completion n).comp hcoord)))))).sub continuous_const))
      exact isOpen_lt hcont continuous_const
    · refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
        isOpen_iInter_of_finite fun l ↦ ?_
      have hcoord : Continuous fun g : SArithmeticPGL n F S ↦
          (g ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩ : PGL(n, p.1.adicCompletion F)) :=
        continuous_apply (⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩ : S)
      have hcont : Continuous fun g : SArithmeticPGL n F S ↦
          pglAdjointCoord (p.1.adicCompletion F) n
            (g ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩) i j k l -
            (δ i j k l : p.1.adicCompletion F) :=
        ((((continuous_apply l).comp ((continuous_apply k).comp
          ((continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_pglAdjointCoord (p.1.adicCompletion F) n).comp hcoord)))))).sub
            continuous_const)
      exact (isOpen_adicCompletionIntegers p.1).preimage hcont
  rw [discreteTopology_iff_isOpen_singleton_one]
  convert hU_open.preimage continuous_subtype_val
  ext ⟨g, hg⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff, OneMemClass.coe_one]
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w i j k l
      have h1w : (1 : SArithmeticPGL n F S) ⟨Sum.inl w, hS w⟩ =
          (1 : PGL(n, w.Completion)) := rfl
      have hone : pglAdjointCoord w.Completion n (1 : PGL(n, w.Completion)) i j k l =
          (δ i j k l : w.Completion) := by
        change pglAdjointCoord w.Completion n
          (Matrix.ProjGenLinGroup.mk (1 : GL (Fin n) w.Completion)) i j k l = _
        rw [pglAdjointCoord_mk]
        simp [δ, Matrix.one_apply]
      rw [h1w, hone, sub_self, norm_zero]
      exact zero_lt_one
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro p i j k l
      have h1p : (1 : SArithmeticPGL n F S) ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩ =
          (1 : PGL(n, p.1.adicCompletion F)) := rfl
      have hone : pglAdjointCoord (p.1.adicCompletion F) n
          (1 : PGL(n, p.1.adicCompletion F)) i j k l =
          (δ i j k l : p.1.adicCompletion F) := by
        change pglAdjointCoord (p.1.adicCompletion F) n
          (Matrix.ProjGenLinGroup.mk (1 : GL (Fin n) (p.1.adicCompletion F))) i j k l = _
        rw [pglAdjointCoord_mk]
        simp [δ, Matrix.one_apply]
      rw [h1p, hone, sub_self]
      exact zero_mem _
  · intro hgU
    obtain ⟨γ, rfl⟩ := hg
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
    let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
    let AF : GL (Fin n) F := Matrix.GeneralLinearGroup.map R.subtype A
    have hcoord : ∀ i j k l : Fin n,
        (AF : Matrix (Fin n) (Fin n) F) i j *
          ((AF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k l - (δ i j k l : F) = 0 := by
      intro i j k l
      let x : F := (AF : Matrix (Fin n) (Fin n) F) i j *
        ((AF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) k l - (δ i j k l : F)
      refine TauCeti.GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles ?_ ?_
      · intro w
        have hw := hgU.1
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hw
        have hval := hw w i j k l
        have heq : (algebraMap F (NumberField.AdeleRing (RingOfIntegers F) F) x).1 w =
            pglAdjointCoord w.Completion n
              (sIntegralPGLToSArithmeticHom n F S (Matrix.ProjGenLinGroup.mk A)
                ⟨Sum.inl w, hS w⟩)
              i j k l - (δ i j k l : w.Completion) := by
          change algebraMap F w.Completion x = _
          have h1 : sIntegralPGLToSArithmeticHom n F S (Matrix.ProjGenLinGroup.mk A)
              ⟨Sum.inl w, hS w⟩ =
              Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map (algebraMap F w.Completion) AF) := by
            rw [sIntegralPGLToSArithmeticHom_apply, globalToSArithmeticPGLHom_apply,
              toNumberFieldCompletion_inl, Matrix.ProjGenLinGroup.map_mk]
            exact Matrix.ProjGenLinGroup.map_mk _ _
          rw [h1, pglAdjointCoord_mk]
          have hinv_map : (Matrix.GeneralLinearGroup.map (algebraMap F w.Completion) AF)⁻¹ =
              Matrix.GeneralLinearGroup.map (algebraMap F w.Completion) AF⁻¹ :=
            (map_inv (Matrix.GeneralLinearGroup.map (algebraMap F w.Completion)) AF).symm
          rw [hinv_map]
          simp only [x, map_sub, map_mul, map_intCast, Matrix.GeneralLinearGroup.val_map_apply,
            Matrix.map_apply]
        rw [heq]
        exact hval
      · rw [FiniteAdeleRing.mem_integralAdeles]
        intro p
        change algebraMap F (p.adicCompletion F) x ∈ p.adicCompletionIntegers F
        by_cases hp : p ∈ finitePlacesFinset S
        · have hfin := hgU.2
          simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hfin
          have hval := hfin ⟨p, hp⟩ i j k l
          have heq : algebraMap F (p.adicCompletion F) x =
              pglAdjointCoord (p.adicCompletion F) n
                (sIntegralPGLToSArithmeticHom n F S (Matrix.ProjGenLinGroup.mk A)
                  ⟨Sum.inr p, mem_finitePlacesFinset.mp hp⟩) i j k l -
                (δ i j k l : p.adicCompletion F) := by
            have h1 : sIntegralPGLToSArithmeticHom n F S (Matrix.ProjGenLinGroup.mk A)
                ⟨Sum.inr p, mem_finitePlacesFinset.mp hp⟩ =
                Matrix.ProjGenLinGroup.mk
                  (Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F)) AF) := by
              rw [sIntegralPGLToSArithmeticHom_apply, globalToSArithmeticPGLHom_apply,
                toNumberFieldCompletion_inr, Matrix.ProjGenLinGroup.map_mk]
              exact Matrix.ProjGenLinGroup.map_mk _ _
            rw [h1, pglAdjointCoord_mk]
            have hinv_map :
                (Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F)) AF)⁻¹ =
                Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F)) AF⁻¹ :=
              (map_inv (Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F))) AF).symm
            rw [hinv_map]
            simp only [x, map_sub, map_mul, map_intCast, Matrix.GeneralLinearGroup.val_map_apply,
              Matrix.map_apply]
          rwa [heq]
        · have hp_not : p ∉ finitePlacesOf (S : Set (NumberFieldPlace F)) := by
            rwa [← coe_finitePlacesFinset]
          have hxR : x ∈ R := by
            refine sub_mem (mul_mem ?_ ?_) (intCast_mem R (δ i j k l))
            · exact ((A : Matrix (Fin n) (Fin n) R) i j).2
            · rw [map_ringHom_inv_apply R.subtype A k l]
              exact (((A⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) k l).2
          rw [HeightOneSpectrum.mem_adicCompletionIntegers,
            HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
            Algebra.algebraMap_self_apply, p.valuedAdicCompletion_eq_valuation' x]
          exact hxR p hp_not
    have hAF_one : Matrix.ProjGenLinGroup.mk AF = 1 := by
      refine pglAdjointCoord_eq_one_iff AF fun i j k l ↦ ?_
      have h0 := sub_eq_zero.mp (hcoord i j k l)
      simpa [δ] using h0
    change globalToSArithmeticPGLHom n F S (Matrix.ProjGenLinGroup.mk AF) = 1
    rw [hAF_one, map_one]

variable {F : Type*} [Field F] [NumberField F]

/-- Only `0` in $\mathcal{O}_{F, S}$ has archimedean norms $< 1$ at all infinite places and
integrality at all finite places in $S$. -/
lemma eq_zero_of_mem_sInteger_of_bounds {S : Finset (NumberFieldPlace F)}
    {x : F} (hxR : x ∈ (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)
    (hinf : ∀ w : InfinitePlace F, ‖algebraMap F w.Completion x‖ < 1)
    (hfin : ∀ p : finitePlacesFinset S,
      algebraMap F (p.1.adicCompletion F) x ∈ p.1.adicCompletionIntegers F) :
    x = 0 := by
  refine TauCeti.GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles ?_ ?_
  · intro w
    exact hinf w
  · rw [FiniteAdeleRing.mem_integralAdeles]
    intro p
    change algebraMap F (p.adicCompletion F) x ∈ p.adicCompletionIntegers F
    by_cases hp : p ∈ finitePlacesFinset S
    · exact hfin ⟨p, hp⟩
    · have hp_not : p ∉ finitePlacesOf (S : Set (NumberFieldPlace F)) := by
        rwa [← coe_finitePlacesFinset]
      rw [HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, p.valuedAdicCompletion_eq_valuation' x]
      exact hxR p hp_not

/-- Only finitely many $S$-integral vectors land in any given compact subset of
`SAdeleVec n F S`. -/
theorem finite_preimage_toSAdeleVec_of_isCompact {n : ℕ} {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    {K : Set (SAdeleVec n F S)} (hK : IsCompact K) :
    { x : Fin n → (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F |
      toSAdeleVec n F S (fun i ↦ (x i : F)) ∈ K }.Finite := by
  let R := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let φ : (Fin n → R) → SAdeleVec n F S := fun x ↦ toSAdeleVec n F S (fun i ↦ (x i : F))
  let coordInf (w : InfinitePlace F) (i : Fin n) (z : SAdeleVec n F S) : w.Completion :=
    z ⟨Sum.inl w, hS w⟩ i
  let coordFin (p : finitePlacesFinset S) (i : Fin n) (z : SAdeleVec n F S) :
      p.1.adicCompletion F :=
    z ⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩ i
  let W : Set (SAdeleVec n F S) :=
    (⋂ w : InfinitePlace F, ⋂ i : Fin n, { z : SAdeleVec n F S | ‖coordInf w i z‖ < 1 }) ∩
    (⋂ p : finitePlacesFinset S, ⋂ i : Fin n,
      { z : SAdeleVec n F S | coordFin p i z ∈ p.1.adicCompletionIntegers F })
  have hW_open : IsOpen W := by
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦ ?_
      have hcoord : Continuous (coordInf w i) :=
        (continuous_apply i).comp (continuous_apply (⟨Sum.inl w, hS w⟩ : S))
      exact isOpen_lt (continuous_norm.comp hcoord) continuous_const
    · refine isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun i ↦ ?_
      have hcoord : Continuous (coordFin p i) :=
        (continuous_apply i).comp
          (continuous_apply (⟨Sum.inr p.1, mem_finitePlacesFinset.mp p.2⟩ : S))
      exact (isOpen_adicCompletionIntegers p.1).preimage hcoord
  have h0W : (0 : SAdeleVec n F S) ∈ W := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro w i
      change ‖(0 : w.Completion)‖ < 1
      rw [norm_zero]
      exact zero_lt_one
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro p i
      change (0 : p.1.adicCompletion F) ∈ p.1.adicCompletionIntegers F
      exact zero_mem _
  obtain ⟨V₀, hV₀_open, h0V₀, hV₀_add⟩ := exists_open_nhds_zero_half (hW_open.mem_nhds h0W)
  let V : Set (SAdeleVec n F S) := V₀ ∩ (-V₀)
  have hV_open : IsOpen V := hV₀_open.inter hV₀_open.neg
  have h0V : (0 : SAdeleVec n F S) ∈ V := ⟨h0V₀, by simpa using h0V₀⟩
  have hVV : ∀ a ∈ V, ∀ b ∈ V, a - b ∈ W := by
    intro a ha b hb
    rw [sub_eq_add_neg]
    exact hV₀_add a ha.1 (-b) hb.2
  have hcover : K ⊆ ⋃ a ∈ K, (a + ·) '' V := by
    intro a ha
    exact Set.mem_biUnion ha ⟨0, h0V, add_zero a⟩
  obtain ⟨t, -, ht_cov⟩ := hK.elim_finite_subcover_image
    (fun a _ ↦ (isOpenMap_add_left a) V hV_open) hcover
  have hfin_each : ∀ a ∈ t, { x : Fin n → R | φ x ∈ (a + ·) '' V }.Finite := by
    intro a _
    refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
    obtain ⟨vx, hvx, hvx_eq⟩ := hx
    obtain ⟨vy, hvy, hvy_eq⟩ := hy
    have hdiff : φ (x - y) ∈ W := by
      have hsub : φ (x - y) = vx - vy := by
        funext v i
        have hx' := congrFun (congrFun hvx_eq v) i
        have hy' := congrFun (congrFun hvy_eq v) i
        change toNumberFieldCompletion F v.1 ((x i : F) - (y i : F)) = vx v i - vy v i
        rw [map_sub]
        simp only [φ, toSAdeleVec_apply, Pi.add_apply] at hx' hy'
        rw [← hx', ← hy']
        ring
      rw [hsub]
      exact hVV vx hvx vy hvy
    have hzero : x - y = 0 := by
      funext i
      apply Subtype.ext
      refine eq_zero_of_mem_sInteger_of_bounds (S := S) (x i - y i).2 ?_ ?_
      · intro w
        have hw := hdiff.1
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hw
        exact hw w i
      · intro p
        have hp := hdiff.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hp
        exact hp p i
    exact sub_eq_zero.mp hzero
  refine (ht_cov.1.biUnion hfin_each).subset ?_
  intro x hx
  have hx_cov := ht_cov.2 hx
  simp only [Set.mem_iUnion] at hx_cov ⊢
  obtain ⟨a, ha, hxa⟩ := hx_cov
  exact ⟨a, ha, hxa⟩

end Discreteness

/-! ### 3. Compact open subgroups, non-archimedean Iwasawa, and unified Haar scaling -/

section NonArchimedean

lemma isOpen_glIntSubgroup (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsValuativeTopology K] [IsTopologicalRing K] (n : ℕ) :
    IsOpen (glIntSubgroup K n : Set (GL (Fin n) K)) := by
  have hopenMat : IsOpen { M : Matrix (Fin n) (Fin n) K | ∀ i j, M i j ∈ 𝒪[K] } := by
    have heq : { M : Matrix (Fin n) (Fin n) K | ∀ i j, M i j ∈ 𝒪[K] } =
        ⋂ i : Fin n, ⋂ j : Fin n, { M | M i j ∈ 𝒪[K] } := by
      ext M; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact Valuation.isOpen_integer.preimage (continuous_id.matrix_elem i j)
  exact (hopenMat.preimage Units.continuous_val).inter
    (hopenMat.preimage (Units.continuous_val.comp continuous_inv))

lemma isCompact_glIntSubgroup (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] [CompactSpace 𝒪[K]] (n : ℕ) :
    IsCompact (glIntSubgroup K n : Set (GL (Fin n) K)) := by
  let B : Set (Matrix (Fin n) (Fin n) K) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ (𝒪[K] : Set K)
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_iff_compactSpace.mpr inferInstance
  have hBop : IsCompact (MulOpposite.op '' B) := hB.image MulOpposite.continuous_op
  have hpre : (glIntSubgroup K n : Set (GL (Fin n) K)) =
      Units.embedProduct (Matrix (Fin n) (Fin n) K) ⁻¹' (B ×ˢ (MulOpposite.op '' B)) := by
    ext g
    constructor
    · rintro ⟨hg, hginv⟩
      refine ⟨fun i _ j _ ↦ hg i j, ?_⟩
      exact ⟨((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K), fun i _ j _ ↦ hginv i j, rfl⟩
    · rintro ⟨hg, M, hM, hMeq⟩
      have hM' : M = ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) :=
        MulOpposite.op_injective hMeq
      subst hM'
      exact ⟨fun i j ↦ hg i (Set.mem_univ i) j (Set.mem_univ j),
        fun i j ↦ hM i (Set.mem_univ i) j (Set.mem_univ j)⟩
  rw [hpre]
  exact Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage (hB.prod hBop)

theorem isOpen_pglCompactOpenSubgroup (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsValuativeTopology K] [IsTopologicalRing K] (n : ℕ) :
    IsOpen (pglCompactOpenSubgroup K n : Set PGL(n, K)) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin n) K))).isOpenMap _
    (isOpen_glIntSubgroup K n)

theorem isCompact_pglCompactOpenSubgroup (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] [CompactSpace 𝒪[K]] (n : ℕ) :
    IsCompact (pglCompactOpenSubgroup K n : Set PGL(n, K)) :=
  (isCompact_glIntSubgroup K n).image QuotientGroup.continuous_mk

lemma mem_integer_iff_normalizedAbsoluteValue_le_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : K) :
    x ∈ 𝒪[K] ↔ TauCeti.normalizedAbsoluteValue K x ≤ 1 := by
  rw [Valuation.mem_integer_iff, ← map_one (TauCeti.normalizedAbsoluteValue K),
    TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_one]

lemma mem_adicCompletion_integer_iff_norm_le_one {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (x : p.adicCompletion F) :
    x ∈ 𝒪[p.adicCompletion F] ↔ ‖x‖ ≤ 1 := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one,
    ← p.coe_normalizedAbsoluteValue_adicCompletion x]
  exact_mod_cast Iff.rfl

lemma norm_add_le_max_adicCompletion {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (x y : p.adicCompletion F) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  rw [← p.coe_normalizedAbsoluteValue_adicCompletion (x + y),
    ← p.coe_normalizedAbsoluteValue_adicCompletion x,
    ← p.coe_normalizedAbsoluteValue_adicCompletion y, ← NNRat.cast_max]
  exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue x y

lemma norm_sum_le_adicCompletion {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {ι : Type*} (s : Finset ι)
    (f : ι → p.adicCompletion F) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max_adicCompletion p _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

lemma norm_mulVec_le_of_mem_integer {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (p.adicCompletion F)}
    (hM : ∀ i j, M i j ∈ 𝒪[p.adicCompletion F]) (v : Fin n → p.adicCompletion F) :
    ‖M.mulVec v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  refine norm_sum_le_adicCompletion p Finset.univ _ (norm_nonneg v) fun j _ ↦ ?_
  rw [norm_mul]
  have hMij : ‖M i j‖ ≤ 1 := (mem_adicCompletion_integer_iff_norm_le_one p (M i j)).mp (hM i j)
  calc ‖M i j‖ * ‖v j‖ ≤ 1 * ‖v‖ :=
        mul_le_mul hMij (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

/-- Elements of `glIntSubgroup (p.adicCompletion F) n` preserve the Pi sup-norm. -/
lemma norm_mulVec_of_mem_glIntSubgroup {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ}
    {k : GL (Fin n) (p.adicCompletion F)} (hk : k ∈ glIntSubgroup (p.adicCompletion F) n)
    (v : Fin n → p.adicCompletion F) :
    ‖(k : Matrix (Fin n) (Fin n) (p.adicCompletion F)).mulVec v‖ = ‖v‖ := by
  apply le_antisymm
  · exact norm_mulVec_le_of_mem_integer p hk.1 v
  · calc ‖v‖ = ‖((k⁻¹ : GL (Fin n) (p.adicCompletion F)) : Matrix (Fin n) (Fin n) _).mulVec
            ((k : Matrix (Fin n) (Fin n) _).mulVec v)‖ := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mulVec]
      _ ≤ ‖(k : Matrix (Fin n) (Fin n) _).mulVec v‖ :=
          norm_mulVec_le_of_mem_integer p hk.2 _

private lemma permMatrix_gl {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ∃ P : GL (Fin n) K, P ∈ glIntSubgroup K n ∧
      (P : Matrix (Fin n) (Fin n) K) = σ.permMatrix K := by
  let P : GL (Fin n) K :=
    { val := σ.permMatrix K
      inv := σ⁻¹.permMatrix K
      val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
      inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one] }
  have hmem (τ : Equiv.Perm (Fin n)) (i j : Fin n) : τ.permMatrix K i j ∈ 𝒪[K] := by
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  exact ⟨P, ⟨hmem σ, hmem σ⁻¹⟩, rfl⟩

private lemma colZeroElim_gl {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (c : Fin n → K) (hc : ∀ i, c i ∈ 𝒪[K]) :
    ∃ L : GL (Fin (n + 1)) K, L ∈ glIntSubgroup K (n + 1) ∧
      (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then
          Fin.cases 0 (fun i' ↦ -c i') i else 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 (fun i' ↦ -c i') i else 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then Fin.cases 0 c i else 0
  have h0s : ∀ k : Fin n, (0 : Fin (n + 1)) ≠ k.succ := fun k ↦ (Fin.succ_ne_zero k).symm
  have hMN : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [M, N, h0s]
    · simp [M, N, h0s, Fin.succ_ne_zero]
    · simp [M, N, Fin.succ_ne_zero]
    · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
        ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
      rw [Finset.sum_eq_single i']
      · simp
      · intro k _ hki
        have hne : i' ≠ k := hki.symm
        simp [hne]
      · intro hi'; exact (hi' (Finset.mem_univ i')).elim
  have hNM : N * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [M, N, h0s]
    · simp [M, N, h0s, Fin.succ_ne_zero]
    · simp [M, N, Fin.succ_ne_zero]
    · simp only [M, N, Matrix.of_apply, Matrix.one_apply, Fin.succ_ne_zero, h0s,
        ↓reduceIte, Fin.cases_succ, Fin.succ_inj, mul_zero, zero_add]
      rw [Finset.sum_eq_single i']
      · simp
      · intro k _ hki
        have hne : i' ≠ k := hki.symm
        simp [hne]
      · intro hi'; exact (hi' (Finset.mem_univ i')).elim
  let L : GL (Fin (n + 1)) K := ⟨M, N, hMN, hNM⟩
  refine ⟨L, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · simp only [L, M, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · refine Fin.cases (zero_mem _) (fun i' ↦ neg_mem (hc i')) i
    · exact zero_mem _
  · change N i j ∈ 𝒪[K]
    simp only [N, Matrix.of_apply]
    split_ifs
    · exact one_mem _
    · refine Fin.cases (zero_mem _) hc i
    · exact zero_mem _

private lemma blockEmbed_glInt {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (k : GL (Fin n) K) (hk : k ∈ glIntSubgroup K n) :
    ∃ K' : GL (Fin (n + 1)) K, K' ∈ glIntSubgroup K (n + 1) ∧
      (K' : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (k : Matrix (Fin n) (Fin n) K) i' j') j) i := by
  let emb (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
  have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
  have hemb_mul (A B : Matrix (Fin n) (Fin n) K) : emb A * emb B = emb (A * B) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [emb]
    · simp [emb, Fin.succ_ne_zero]
    · simp [emb]
    · simp [emb, Matrix.mul_apply]
  have hemb_one : emb 1 = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [emb, Matrix.one_apply, Fin.succ_ne_zero, h0s, Fin.succ_inj]
  let K' : GL (Fin (n + 1)) K :=
    { val := emb k
      inv := emb (k⁻¹ : GL (Fin n) K)
      val_inv := by rw [hemb_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hemb_one]
      inv_val := by rw [hemb_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, hemb_one] }
  refine ⟨K', ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, rfl⟩
  · change emb k i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · refine Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.1 i' j') j
  · change emb (k⁻¹ : GL (Fin n) K) i j ∈ 𝒪[K]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [emb, Matrix.of_apply, Fin.cases_zero]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · refine Fin.cases (by simp [emb]) (fun j' ↦ by simpa [emb] using hk.2 i' j') j

/-- **Non-archimedean Iwasawa decomposition**: every $h \in \mathrm{GL}_n(K)$ over a
non-archimedean local field factors as $h = k \cdot \mathrm{diag}(d) \cdot u$ with
$k \in \mathrm{GL}_n(\mathcal{O}_K)$, $d \in (K^\times)^n$, and upper unitriangular $u$. -/
theorem exists_iwasawa_nonarch {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∀ {n : ℕ} (h : GL (Fin n) K),
      ∃ (k : GL (Fin n) K) (d : Fin n → Kˣ) (u : GL (Fin n) K),
        k ∈ glIntSubgroup K n ∧
        u ∈ TauCeti.upperUnitriangularGroup (Fin n) K ∧
        (h : Matrix (Fin n) (Fin n) K) =
          (k : Matrix (Fin n) (Fin n) K) *
            Matrix.diagonal (fun i ↦ (d i : K)) *
            (u : Matrix (Fin n) (Fin n) K)
  | 0, h => by
    refine ⟨1, Fin.elim0, 1, one_mem _, one_mem _, ?_⟩
    ext i
    exact Fin.elim0 i
  | n + 1, h => by
    classical
    have h0s : ∀ m : Fin n, (0 : Fin (n + 1)) ≠ m.succ := fun m ↦ (Fin.succ_ne_zero m).symm
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (n + 1) ↦ TauCeti.normalizedAbsoluteValue K
        ((h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i 0)) Finset.univ_nonempty
    have hi₀_ne : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i₀ 0 ≠ 0 := by
      intro h0
      have hcol0 : ∀ i, (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i 0 = 0 := by
        intro i
        have hle := hi₀_max i (Finset.mem_univ i)
        rw [h0, map_zero, nonpos_iff_eq_zero] at hle
        exact (TauCeti.normalizedAbsoluteValue K).eq_zero.mp hle
      have hmul0 : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K).mulVec (Pi.single 0 1) = 0 := by
        rw [Matrix.mulVec_single]
        funext i
        simp [hcol0 i]
      have hsing := Matrix.mulVec_injective_of_isUnit h.isUnit
        (hmul0.trans (Matrix.mulVec_zero _).symm)
      simpa using congrFun hsing 0
    obtain ⟨P, hP_mem, hP_eq⟩ := permMatrix_gl (K := K) (Equiv.swap (0 : Fin (n + 1)) i₀)
    let h₁ : GL (Fin (n + 1)) K := P * h
    have hP_mul (i j : Fin (n + 1)) :
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i j =
          (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
            ((Equiv.swap (0 : Fin (n + 1)) i₀) i) j := by
      rw [Units.val_mul, hP_eq, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
      rfl
    have hh₁_00 : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 =
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i₀ 0 := by
      rw [hP_mul 0 0]
      simp
    have hh₁_00_ne : (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 ≠ 0 := by
      rwa [hh₁_00]
    let c : Fin n → K := fun i' ↦
      (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 /
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0
    have hc_int : ∀ i', c i' ∈ 𝒪[K] := by
      intro i'
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hle : TauCeti.normalizedAbsoluteValue K
          ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0) ≤
          TauCeti.normalizedAbsoluteValue K
          ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) := by
        rw [hh₁_00, hP_mul i'.succ 0]
        exact hi₀_max _ (Finset.mem_univ _)
      have hpos : (0 : ℚ≥0) < TauCeti.normalizedAbsoluteValue K
          ((h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) :=
        (TauCeti.normalizedAbsoluteValue K).pos hh₁_00_ne
      rw [map_div₀]
      exact (div_le_one hpos).mpr hle
    obtain ⟨L, hL_mem, hL_eq⟩ := colZeroElim_gl c hc_int
    let h₂ : GL (Fin (n + 1)) K := L * h₁
    have hh₂_0 : ∀ j, (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j =
        (h₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j := by
      intro j
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [h0s, Fin.succ_ne_zero]
    have hh₂_col0 : ∀ i' : Fin n,
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 = 0 := by
      intro i'
      rw [Units.val_mul, hL_eq, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, Fin.succ_inj]
      rw [Finset.sum_eq_single i']
      · simp [c, div_mul_cancel₀ _ hh₁_00_ne]
      · intro k _ hki
        have hne : i' ≠ k := hki.symm
        simp [hne]
      · intro hi'; exact (hi' (Finset.mem_univ i')).elim
    let B : Matrix (Fin n) (Fin n) K :=
      (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.succ Fin.succ
    have hdet_h₂ : (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det =
        (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 * B.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hzero : ∑ i' : Fin n,
          (-1 : K) ^ (i'.succ : ℕ) *
            (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i'.succ 0 *
            ((h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix i'.succ.succAbove Fin.succ).det
          = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by rw [hh₂_col0 i', mul_zero, zero_mul]
      rw [hzero, add_zero]
      simp [B]
    have hB_unit : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hB0
      have hdet0 : (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K).det = 0 := by
        rw [hdet_h₂, hB0, mul_zero]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp h₂.isUnit).ne_zero hdet0
    obtain ⟨B_gl, hB_gl⟩ := hB_unit
    obtain ⟨k', d', u', hk'_mem, hu'_mem, hB_eq⟩ := exists_iwasawa_nonarch B_gl
    obtain ⟨K', hK'_mem, hK'_eq⟩ := blockEmbed_glInt k' hk'_mem
    have hh₂_00_ne : (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0 ≠ 0 := by
      rwa [hh₂_0 0]
    let d₀ : Kˣ := Units.mk0 ((h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 0) hh₂_00_ne
    let d : Fin (n + 1) → Kˣ := Fin.cons d₀ d'
    let U_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦ Fin.cases
        (Fin.cases 1 (fun j' ↦ (d₀ : K)⁻¹ *
          (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) 0 j'.succ) j)
        (fun i' ↦ Fin.cases 0
          (fun j' ↦ (u' : Matrix (Fin n) (Fin n) K) i' j') j) i
    have hU_ut : U_mat.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      have hu'_ut := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu'_mem
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [id_eq] at hij
        refine Fin.cases (fun hlt ↦ (Fin.not_lt_zero j hlt).elim) (fun i' hlt ↦ ?_) i hij
        refine Fin.cases (by simp [U_mat]) (fun j' hlt' ↦ ?_) j hlt
        have hlt'' : j' < i' := Fin.succ_lt_succ_iff.mp hlt'
        simpa [U_mat] using hu'_ut.isUpperTriangular hlt''
      · refine Fin.cases (by simp [U_mat]) (fun i' ↦ ?_) i
        simpa [U_mat] using hu'_ut.apply_diag i'
    let u : GL (Fin (n + 1)) K := hU_ut.toGL
    have hu_mem : u ∈ TauCeti.upperUnitriangularGroup (Fin (n + 1)) K := by
      rw [TauCeti.UpperUnitriangularGroup.mem_iff]
      simpa [u] using hU_ut
    have hh₂_eq : (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        (K' : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          Matrix.diagonal (fun i ↦ (d i : K)) * (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      rw [hK'_eq, show (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = U_mat from hU_ut.coe_toGL]
      ext i j
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Matrix.diagonal_mul]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [d, d₀, U_mat, Fin.succ_ne_zero]
      · simp only [Matrix.of_apply, Fin.cases_zero, ↓reduceIte, Fin.cases_succ, d, Fin.cons_zero,
          d₀, Units.val_mk0, U_mat, Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero,
          one_mul]
        exact (mul_inv_cancel_left₀ hh₂_00_ne _).symm
      · simp [d, U_mat, hh₂_col0]
      · simp only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add, d,
          Fin.cons_succ, U_mat]
        have hmul_entry : (B : Matrix (Fin n) (Fin n) K) i' j' =
            ∑ x : Fin n, (k' : Matrix (Fin n) (Fin n) K) i' x *
              ((d' x : K) * (u' : Matrix (Fin n) (Fin n) K) x j') := by
          have hB' : B = (k' : Matrix (Fin n) (Fin n) K) *
              (Matrix.diagonal (fun x ↦ (d' x : K)) * (u' : Matrix (Fin n) (Fin n) K)) := by
            rw [← hB_gl, hB_eq, Matrix.mul_assoc]
          rw [hB', Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Matrix.diagonal_mul]
        exact hmul_entry
    refine ⟨P⁻¹ * L⁻¹ * K', d, u, mul_mem (mul_mem (inv_mem hP_mem) (inv_mem hL_mem)) hK'_mem,
      hu_mem, ?_⟩
    have hh_eq : (h : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        ((P⁻¹ * L⁻¹ : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *
          (h₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
      have : h = (P⁻¹ * L⁻¹) * h₂ := by
        dsimp [h₂, h₁]
        group
      rw [this, Units.val_mul]
    rw [hh_eq, hh₂_eq]
    simp only [Units.val_mul, Matrix.mul_assoc]

/-- **Non-archimedean additive Haar scaling** for arbitrary $h \in \mathrm{GL}_n(F_p)$. -/
theorem addHaar_image_mulVec_adicCompletion {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ}
    [MeasurableSpace (Fin n → p.adicCompletion F)]
    [BorelSpace (Fin n → p.adicCompletion F)]
    (μ : Measure (Fin n → p.adicCompletion F)) [μ.IsAddHaarMeasure]
    (h : GL (Fin n) (p.adicCompletion F)) (s : Set (Fin n → p.adicCompletion F)) :
    μ ((h : Matrix (Fin n) (Fin n) (p.adicCompletion F)).mulVec '' s) =
      ENNReal.ofReal ‖(h : Matrix (Fin n) (Fin n) (p.adicCompletion F)).det‖ * μ s := by
  have _ : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  let K := p.adicCompletion F
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖK_ne : (ϖ : K) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
  obtain ⟨m, hm⟩ := TauCeti.exists_mem_scaledIntegerBox (K := K) (ι := Fin n × Fin n) hϖ
    (fun ij ↦ (h : Matrix (Fin n) (Fin n) K) ij.1 ij.2)
  rw [TauCeti.mem_scaledIntegerBox] at hm
  let A : Matrix (Fin n) (Fin n) 𝒪[K] :=
    Matrix.of fun i j ↦ ⟨(ϖ : K) ^ m * (h : Matrix (Fin n) (Fin n) K) i j, hm (i, j)⟩
  have hA_map : A.map (algebraMap 𝒪[K] K) =
      ((ϖ : K) ^ m) • (h : Matrix (Fin n) (Fin n) K) := by
    ext i j
    rfl
  have hA_det_coe : algebraMap 𝒪[K] K A.det =
      ((ϖ : K) ^ m) ^ n * (h : Matrix (Fin n) (Fin n) K).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA_map, Matrix.det_smul,
      Fintype.card_fin]
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have h0' := congrArg (algebraMap 𝒪[K] K) h0
    rw [map_zero, hA_det_coe] at h0'
    have hdet_ne : (h : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit).ne_zero
    exact mul_ne_zero (pow_ne_zero n (pow_ne_zero m hϖK_ne)) hdet_ne h0'
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hA_det_ne hϖ
  let q : ℕ := Nat.card 𝓀[K]
  have hq_pos : 0 < q := Nat.card_pos
  have h1 := Measure.addHaar_image_mulVec μ hϖ hk s
  rw [hA_map] at h1
  let D : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.diagonal fun _ : Fin n ↦ ϖ ^ m
  have hD_det : Associated D.det (ϖ ^ (m * n)) := by
    have : D.det = ϖ ^ (m * n) := by
      simp [D, Matrix.det_diagonal, pow_mul]
    rw [this]
  have hD_map : (D.map (algebraMap 𝒪[K] K)).mulVec ''
      ((h : Matrix (Fin n) (Fin n) K).mulVec '' s) =
      (((ϖ : K) ^ m) • (h : Matrix (Fin n) (Fin n) K)).mulVec '' s := by
    rw [← Set.image_comp]
    congr 1
    funext v i
    simp only [Function.comp_apply, D, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rfl
  have h2 := Measure.addHaar_image_mulVec μ hϖ hD_det
    ((h : Matrix (Fin n) (Fin n) K).mulVec '' s)
  rw [hD_map, h1] at h2
  obtain ⟨u, hu⟩ := hk
  have hu_abv : TauCeti.normalizedAbsoluteValue K (algebraMap 𝒪[K] K (u : 𝒪[K])) = 1 := by
    have hu_unit : IsUnit (u : 𝒪[K]) := u.isUnit
    have hval1 : ValuativeRel.valuation K (algebraMap 𝒪[K] K (u : 𝒪[K])) = 1 :=
      (Valuation.integer.integers (ValuativeRel.valuation K)).isUnit_iff_valuation_eq_one.mp hu_unit
    have hle1 : TauCeti.normalizedAbsoluteValue K (algebraMap 𝒪[K] K (u : 𝒪[K])) ≤ 1 := by
      rw [← map_one (TauCeti.normalizedAbsoluteValue K),
        TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_one]
      exact hval1.le
    have hge1 : 1 ≤ TauCeti.normalizedAbsoluteValue K (algebraMap 𝒪[K] K (u : 𝒪[K])) := by
      rw [← map_one (TauCeti.normalizedAbsoluteValue K),
        TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_one]
      exact hval1.ge
    exact le_antisymm hle1 hge1
  have habv_A : TauCeti.normalizedAbsoluteValue K (algebraMap 𝒪[K] K A.det) =
      ((q : ℚ≥0)⁻¹) ^ k := by
    have hcoe : algebraMap 𝒪[K] K A.det =
        (algebraMap 𝒪[K] K (u : 𝒪[K]))⁻¹ * (ϖ : K) ^ k := by
      have hu' := congrArg (algebraMap 𝒪[K] K) hu
      simp only [map_mul, map_pow] at hu'
      have hu0 : algebraMap 𝒪[K] K (u : 𝒪[K]) ≠ 0 := fun h0 ↦
        u.ne_zero (Subtype.ext h0)
      change algebraMap 𝒪[K] K A.det =
        (algebraMap 𝒪[K] K (u : 𝒪[K]))⁻¹ * (algebraMap 𝒪[K] K ϖ) ^ k
      rw [← hu', mul_comm (algebraMap 𝒪[K] K A.det), inv_mul_cancel_left₀ hu0]
    rw [hcoe, map_mul, map_inv₀, hu_abv, inv_one, one_mul, map_pow,
      TauCeti.normalizedAbsoluteValue_irreducible hϖ]
  have habv_det : ‖(h : Matrix (Fin n) (Fin n) K).det‖ =
      ((q : ℝ) ^ (m * n)) / ((q : ℝ) ^ k) := by
    have hcoe_eq := congrArg (TauCeti.normalizedAbsoluteValue K) hA_det_coe
    rw [habv_A, map_mul, map_pow, map_pow, TauCeti.normalizedAbsoluteValue_irreducible hϖ,
      ← pow_mul] at hcoe_eq
    have hq_ne : ((q : ℚ≥0) ^ (m * n)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq_pos.ne')
    have hdet_q : TauCeti.normalizedAbsoluteValue K (h : Matrix (Fin n) (Fin n) K).det =
        (q : ℚ≥0) ^ (m * n) / (q : ℚ≥0) ^ k := by
      change ((q : ℚ≥0)⁻¹) ^ k =
        ((q : ℚ≥0)⁻¹) ^ (m * n) *
          TauCeti.normalizedAbsoluteValue K (h : Matrix (Fin n) (Fin n) K).det at hcoe_eq
      rw [inv_pow, inv_pow] at hcoe_eq
      calc TauCeti.normalizedAbsoluteValue K (h : Matrix (Fin n) (Fin n) K).det
          = (q : ℚ≥0) ^ (m * n) * (((q : ℚ≥0) ^ (m * n))⁻¹ *
              TauCeti.normalizedAbsoluteValue K (h : Matrix (Fin n) (Fin n) K).det) := by
            rw [mul_inv_cancel_left₀ hq_ne]
        _ = (q : ℚ≥0) ^ (m * n) * ((q : ℚ≥0) ^ k)⁻¹ := by rw [← hcoe_eq]
        _ = (q : ℚ≥0) ^ (m * n) / (q : ℚ≥0) ^ k := by rw [div_eq_mul_inv]
    rw [← p.coe_normalizedAbsoluteValue_adicCompletion, hdet_q]
    push_cast
    rfl
  have hq_enn_ne : ((q : ℝ≥0∞) ^ (m * n)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pos.ne')
  have hq_enn_top : ((q : ℝ≥0∞) ^ (m * n)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  have hscaled := congrArg (fun x : ℝ≥0∞ ↦ (q : ℝ≥0∞) ^ (m * n) * x) h2
  change (q : ℝ≥0∞) ^ (m * n) * ((1 / (q : ℝ≥0∞) ^ k) * μ s) =
    (q : ℝ≥0∞) ^ (m * n) * ((1 / (q : ℝ≥0∞) ^ (m * n)) *
      μ ((h : Matrix (Fin n) (Fin n) K).mulVec '' s)) at hscaled
  rw [← mul_assoc, ← mul_assoc, one_div, one_div, ENNReal.mul_inv_cancel hq_enn_ne hq_enn_top,
    one_mul] at hscaled
  rw [← hscaled, habv_det, ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg q), ENNReal.ofReal_pow (Nat.cast_nonneg q),
    ENNReal.ofReal_natCast, div_eq_mul_inv]

end NonArchimedean

end

end Dynamics
