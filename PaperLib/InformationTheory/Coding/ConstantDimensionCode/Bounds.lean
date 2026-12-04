module

public import PaperLib.InformationTheory.Coding.SubspaceCode
public import PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.FlagKneser
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Bounds, Orthogonal Duality, and Quotient Puncturing for Constant-Dimension Codes

This module develops the foundational extremal coding-theoretic API for constant-dimension
subspace codes in the Grassmannian $\mathcal{G}_F(V, l)$ over division rings and fields. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.IsMinDistSubspaceCode`,
  `PaperLib.InformationTheory.HasExactMinSubspaceDist`: minimum-distance and exact
  minimum-distance predicates for subspace codes.
* `PaperLib.InformationTheory.maxConstantDimCodeCard`,
  `PaperLib.InformationTheory.maxConstantDimCard`: extremal constant-dimension code sizes on an
  ambient space $V$ and on $F^n$ ($A_q[n, d, l]$).
* `PaperLib.InformationTheory.IsOptimalConstantDimCode`: optimality predicate for a constant
  dimension code attaining `PaperLib.InformationTheory.maxConstantDimCodeCard`.
* `PaperLib.InformationTheory.johnsonBoundII`: iterated nested-floor Johnson-type Bound II
  $B_J(q, n, \delta, l)$.

## Main results

* `PaperLib.InformationTheory.qBinom_succ_succ_mul_pow_sub_one`: simultaneous diagonal step
  identity for Gaussian $q$-binomial coefficients.
* `PaperLib.InformationTheory.dotOrthogonal_sup`,
  `PaperLib.InformationTheory.dotOrthogonal_inf`,
  `PaperLib.InformationTheory.dotOrthogonal_injective`: lattice De Morgan laws and injectivity
  for `PaperLib.Matrix.dotOrthogonal`.
* `PaperLib.InformationTheory.isMinDistSubspaceCode_two_mul_iff_finrank_inf_le`,
  `PaperLib.InformationTheory.exists_isOptimalConstantDimCode`,
  `PaperLib.InformationTheory.maxConstantDimCodeCard_anti_dist`,
  `PaperLib.InformationTheory.maxConstantDimCard_anti_dist`: intersection-dimension
  characterization, existence of optimal codes, and monotonicity in minimum distance.
* `PaperLib.InformationTheory.subspaceDist_dualAnnihilator_eq`,
  `PaperLib.InformationTheory.subspaceDist_dotOrthogonal`,
  `PaperLib.InformationTheory.maxConstantDimCard_symm`: dual-annihilator and dot-product
  orthogonal distance symmetry ($A_q[n, d, l] = A_q[n, d, n - l]$).
* `PaperLib.InformationTheory.ncard_le_singletonBound`,
  `PaperLib.InformationTheory.maxConstantDimCard_le_singletonBound`: Kötter–Kschischang
  Singleton-type upper bound.
* `PaperLib.InformationTheory.ncard_mul_qBinom_le_of_isMinDistSubspaceCode`,
  `PaperLib.InformationTheory.maxConstantDimCard_mul_qBinom_le`,
  `PaperLib.InformationTheory.maxConstantDimCard_le_wxsBound`: Wang–Xing–Safavi-Naini subspace
  packing bound.
* `PaperLib.InformationTheory.subspaceDist_map_mkQ_eq`,
  `PaperLib.InformationTheory.ncard_containing_vec_le`,
  `PaperLib.InformationTheory.mul_maxConstantDimCard_le_step`,
  `PaperLib.InformationTheory.maxConstantDimCard_le_floor_step`,
  `PaperLib.InformationTheory.maxConstantDimCard_le_johnsonBoundII`,
  `PaperLib.InformationTheory.johnsonBoundII_le_wxsBound`: quotient projection puncturing,
  one-step recurrence, iterated Johnson-type Bound II, and universal domination of the WXS bound.

## References

* R. Kötter and F. R. Kschischang, *Coding for errors and erasures in random network coding*,
  IEEE Transactions on Information Theory **54** (2008), no. 8, 3579–3591.
* T. Etzion and A. Vardy, *Error-correcting codes in projective space*,
  IEEE Transactions on Information Theory **57** (2011), no. 2, 1165–1173,
  doi:10.1109/TIT.2010.2095232.
* H. Wang, C. Xing, and R. Safavi-Naini, *Linear authentication codes: bounds and constructions*,
  IEEE Transactions on Information Theory **49** (2003), no. 4, 866–872,
  doi:10.1109/TIT.2003.809567.
* S.-T. Xia and F.-W. Fu, *Johnson type bounds on constant dimension codes*,
  Designs, Codes and Cryptography **50** (2009), no. 2, 163–172,
  doi:10.1007/s10623-008-9221-7.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, constant-dimension code, subspace code, Grassmannian, Johnson bound,
Singleton bound, Wang-Xing-Safavi-Naini bound
-/

namespace PaperLib.InformationTheory

open _root_.Matrix SubspaceCode
open scoped Finset

public section

/-! ### Diagonal Gaussian Binomial Step Identity -/

/-- Simultaneous top-and-bottom step identity for natural-number Gaussian $q$-binomial
coefficients: for all $q, n, t \in \mathbb{N}$,
$\binom{n+1}{t+1}_q (q^{t+1} - 1) = (q^{n+1} - 1) \binom{n}{t}_q$. -/
theorem qBinom_succ_succ_mul_pow_sub_one (q n t : ℕ) :
    qBinom q (n + 1) (t + 1) * (q ^ (t + 1) - 1) = (q ^ (n + 1) - 1) * qBinom q n t := by
  rcases le_or_gt 2 q with hq | hq_lt
  · induction t with
    | zero =>
      rw [pow_one, qBinom_one_right_mul_sub_one, qBinom_zero_right, mul_one]
    | succ t ih =>
      have hpos : 0 < q ^ (t + 1) - 1 := by
        have h1 : 1 < q ^ (t + 1) := one_lt_pow₀ (by omega) (Nat.succ_ne_zero t)
        omega
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hstep1 := qBinom_mul_pow_sub_one q (n + 1) (t + 1)
      rw [Nat.add_sub_add_right] at hstep1
      have hstep2 := qBinom_mul_pow_sub_one q n t
      calc qBinom q (n + 1) (t + 2) * (q ^ (t + 2) - 1) * (q ^ (t + 1) - 1)
          = qBinom q (n + 1) (t + 1) * (q ^ (n - t) - 1) * (q ^ (t + 1) - 1) := by
            rw [hstep1]
        _ = qBinom q (n + 1) (t + 1) * (q ^ (t + 1) - 1) * (q ^ (n - t) - 1) := by ring
        _ = (q ^ (n + 1) - 1) * (qBinom q n t * (q ^ (n - t) - 1)) := by
            rw [ih, mul_assoc]
        _ = (q ^ (n + 1) - 1) * (qBinom q n (t + 1) * (q ^ (t + 1) - 1)) := by
            rw [hstep2]
        _ = (q ^ (n + 1) - 1) * qBinom q n (t + 1) * (q ^ (t + 1) - 1) := by ring
  · interval_cases q <;> simp

/-! ### Dot-Product Orthogonal Lattice De Morgan Laws -/

section DotOrthogonalLattice

open PaperLib.Matrix

variable {n : Type*} [Fintype n]

/-- Over any commutative semiring $R$, the dot-product orthogonal complement of a supremum of
submodules is the infimum of their dot-product orthogonal complements:
$(U + W)^\perp = U^\perp \cap W^\perp$. -/
@[simp]
lemma dotOrthogonal_sup {R : Type*} [CommSemiring R] (U W : Submodule R (n → R)) :
    dotOrthogonal (U ⊔ W) = dotOrthogonal U ⊓ dotOrthogonal W := by
  ext v
  simp only [mem_dotOrthogonal_iff, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
    fun w hw ↦ h w (Submodule.mem_sup_right hw)⟩, fun ⟨hU, hW⟩ x hx ↦ ?_⟩
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
  rw [dotProduct_add, hU u hu, hW w hw, add_zero]

/-- Over any field $K$, the dot-product orthogonal complement of an intersection of subspaces is
the sum of their dot-product orthogonal complements:
$(U \cap W)^\perp = U^\perp + W^\perp$. -/
@[simp]
lemma dotOrthogonal_inf {K : Type*} [Field K] (U W : Submodule K (n → K)) :
    dotOrthogonal (U ⊓ W) = dotOrthogonal U ⊔ dotOrthogonal W := by
  rw [← dotOrthogonal_dotOrthogonal (dotOrthogonal U ⊔ dotOrthogonal W), dotOrthogonal_sup,
    dotOrthogonal_dotOrthogonal, dotOrthogonal_dotOrthogonal]

/-- Over any field $K$, `PaperLib.Matrix.dotOrthogonal` is injective on subspaces of `n → K`. -/
theorem dotOrthogonal_injective {K : Type*} [Field K] :
    Function.Injective (dotOrthogonal : Submodule K (n → K) → Submodule K (n → K)) := by
  intro U W h
  rw [← dotOrthogonal_dotOrthogonal U, h, dotOrthogonal_dotOrthogonal]

end DotOrthogonalLattice

/-! ### Minimum-Distance Subspace Codes and Extremal Cardinalities -/

section MinDistDefs

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A subspace code `C : Set (Submodule F V)` has minimum subspace distance at least `d` if every
pair of distinct codewords `X, Y ∈ C` satisfies `d ≤ subspaceDist X Y`. -/
@[expose]
def IsMinDistSubspaceCode (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → d ≤ subspaceDist X Y

/-- Definitional unfolding of `PaperLib.InformationTheory.IsMinDistSubspaceCode`. -/
lemma isMinDistSubspaceCode_def (d : ℕ) (C : Set (Submodule F V)) :
    IsMinDistSubspaceCode d C ↔
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → d ≤ subspaceDist X Y := by
  rfl

/-- A subspace code `C : Set (Submodule F V)` has *exact* minimum subspace distance `d` if all
distinct codeword pairs have distance at least `d` and at least one distinct codeword pair attains
distance `d`. -/
@[expose]
def HasExactMinSubspaceDist (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  IsMinDistSubspaceCode d C ∧ ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ subspaceDist X Y = d

/-- Definitional unfolding of `PaperLib.InformationTheory.HasExactMinSubspaceDist`. -/
lemma hasExactMinSubspaceDist_def (d : ℕ) (C : Set (Submodule F V)) :
    HasExactMinSubspaceDist d C ↔
      IsMinDistSubspaceCode d C ∧ ∃ X ∈ C, ∃ Y ∈ C, X ≠ Y ∧ subspaceDist X Y = d := by
  rfl

/-- Elimination lemma for `IsMinDistSubspaceCode`: distinct codewords have distance at least
`d`. -/
lemma IsMinDistSubspaceCode.le_subspaceDist {d : ℕ} {C : Set (Submodule F V)}
    (h : IsMinDistSubspaceCode d C) {X Y : Submodule F V}
    (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) : d ≤ subspaceDist X Y :=
  h X hX Y hY hne

/-- Every constant-distance-`d` subspace code has minimum subspace distance at least `d`. -/
lemma IsConstantDistCode.isMinDistSubspaceCode {d : ℕ} {C : Set (Submodule F V)}
    (h : IsConstantDistCode d C) : IsMinDistSubspaceCode d C :=
  fun X hX Y hY hne ↦ (h X hX Y hY hne).ge

/-- Monotonicity of `IsMinDistSubspaceCode` with respect to subsets and lower distance bounds. -/
lemma IsMinDistSubspaceCode.mono {d₁ d₂ : ℕ} {C₁ C₂ : Set (Submodule F V)}
    (hd : d₁ ≤ d₂) (hsub : C₁ ⊆ C₂) (h : IsMinDistSubspaceCode d₂ C₂) :
    IsMinDistSubspaceCode d₁ C₁ :=
  fun X hX Y hY hne ↦ hd.trans (h X (hsub hX) Y (hsub hY) hne)

/-- Any subsingleton subspace code vacuously satisfies `IsMinDistSubspaceCode d`. -/
lemma isMinDistSubspaceCode_of_subsingleton {d : ℕ} {C : Set (Submodule F V)}
    (hC : C.Subsingleton) : IsMinDistSubspaceCode d C :=
  fun _ hX _ hY hne ↦ False.elim (hne (hC hX hY))

/-- The empty subspace code vacuously has minimum subspace distance at least `d`. -/
@[simp]
lemma isMinDistSubspaceCode_empty (d : ℕ) :
    IsMinDistSubspaceCode d (∅ : Set (Submodule F V)) :=
  isMinDistSubspaceCode_of_subsingleton Set.subsingleton_empty

/-- Any singleton subspace code vacuously has minimum subspace distance at least `d`. -/
@[simp]
lemma isMinDistSubspaceCode_singleton (d : ℕ) (X : Submodule F V) :
    IsMinDistSubspaceCode d ({X} : Set (Submodule F V)) :=
  isMinDistSubspaceCode_of_subsingleton Set.subsingleton_singleton

/-- Every subspace code trivially has minimum subspace distance at least `0`. -/
@[simp]
lemma isMinDistSubspaceCode_zero (C : Set (Submodule F V)) : IsMinDistSubspaceCode 0 C :=
  fun _ _ _ _ _ ↦ Nat.zero_le _

/-- No subsingleton subspace code can have an *exact* minimum subspace distance. -/
lemma not_hasExactMinSubspaceDist_of_subsingleton {d : ℕ} {C : Set (Submodule F V)}
    (hC : C.Subsingleton) : ¬ HasExactMinSubspaceDist d C := by
  rintro ⟨_, X, hX, Y, hY, hne, _⟩
  exact hne (hC hX hY)

/-- The empty subspace code never has an exact minimum subspace distance. -/
@[simp]
lemma not_hasExactMinSubspaceDist_empty (d : ℕ) :
    ¬ HasExactMinSubspaceDist d (∅ : Set (Submodule F V)) :=
  not_hasExactMinSubspaceDist_of_subsingleton Set.subsingleton_empty

/-- A singleton subspace code never has an exact minimum subspace distance. -/
@[simp]
lemma not_hasExactMinSubspaceDist_singleton (d : ℕ) (X : Submodule F V) :
    ¬ HasExactMinSubspaceDist d ({X} : Set (Submodule F V)) :=
  not_hasExactMinSubspaceDist_of_subsingleton Set.subsingleton_singleton

/-- Transport of `IsMinDistSubspaceCode` along a linear equivalence `e : V ≃ₗ[F] W`. -/
lemma IsMinDistSubspaceCode.map {d : ℕ} {C : Set (Submodule F V)}
    (hC : IsMinDistSubspaceCode d C) (e : V ≃ₗ[F] W) :
    IsMinDistSubspaceCode d ((Submodule.map (e : V →ₗ[F] W)) '' C) := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
  have hXY : X ≠ Y := fun h ↦ hne (congrArg _ h)
  rw [subspaceDist_map]
  exact hC X hX Y hY hXY

/-- For a constant-dimension-`l` code `C` in a finite-dimensional space `V`, minimum subspace
distance at least `2 * δ` (`δ ≤ l`) is equivalent to every distinct codeword pair intersecting in
dimension at most `l - δ`. -/
theorem isMinDistSubspaceCode_two_mul_iff_finrank_inf_le [FiniteDimensional F V]
    {l δ : ℕ} (hδl : δ ≤ l) {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C) :
    IsMinDistSubspaceCode (2 * δ) C ↔
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Module.finrank F ↥(X ⊓ Y) ≤ l - δ := by
  refine ⟨fun hd X hX Y hY hne ↦ ?_, fun hinf X hX Y hY hne ↦ ?_⟩
  · have h := hd X hX Y hY hne
    rw [subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim X hX) (hdim Y hY)] at h
    have hle : Module.finrank F ↥(X ⊓ Y) ≤ l :=
      hdim X hX ▸ Submodule.finrank_mono inf_le_left
    omega
  · have h := hinf X hX Y hY hne
    rw [subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim X hX) (hdim Y hY)]
    omega

/-- If `2 * l < d` and `C` is a constant-dimension-`l` code with minimum distance at least `d` in
a finite-dimensional space `V`, then `C` has at most one codeword. -/
lemma subsingleton_of_isConstantDimCode_of_two_mul_lt [FiniteDimensional F V]
    {l d : ℕ} (hlt : 2 * l < d) {C : Set (Submodule F V)}
    (hdim : IsConstantDimCode l C) (hd : IsMinDistSubspaceCode d C) :
    C.Subsingleton := by
  intro X hX Y hY
  by_contra hne
  have hdist := hd X hX Y hY hne
  rw [subspaceDist_eq_two_mul_sub_of_finrank_eq (hdim X hX) (hdim Y hY)] at hdist
  omega

end MinDistDefs

/-! ### Extremal Constant-Dimension Code Cardinality $A_q[n, d, l]$ -/

section ExtremalCard

/-- Maximum cardinality of a constant-dimension-`l` subspace code in `V` with minimum subspace
distance at least `d`. -/
noncomputable def maxConstantDimCodeCard (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] (d l : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Set (Submodule F V),
    IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = k }

/-- Definitional unfolding of `PaperLib.InformationTheory.maxConstantDimCodeCard`. -/
lemma maxConstantDimCodeCard_def (F V : Type*) [DivisionRing F]
    [AddCommGroup V] [Module F V] (d l : ℕ) :
    maxConstantDimCodeCard F V d l =
      sSup { k : ℕ | ∃ C : Set (Submodule F V),
        IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = k } := by
  rfl

/-- Maximum cardinality $A_q[n, d, l]$ of a constant-dimension-`l` subspace code in `Fin n → F`
with minimum subspace distance at least `d`. -/
noncomputable def maxConstantDimCard (F : Type*) [DivisionRing F] (n d l : ℕ) : ℕ :=
  maxConstantDimCodeCard F (Fin n → F) d l

/-- Definitional unfolding of `PaperLib.InformationTheory.maxConstantDimCard`. -/
lemma maxConstantDimCard_def (F : Type*) [DivisionRing F] (n d l : ℕ) :
    maxConstantDimCard F n d l = maxConstantDimCodeCard F (Fin n → F) d l := by
  rfl

/-- A subspace code `C` in `V` is optimal for `(d, l)` if it is a constant-dimension-`l` code with
minimum distance at least `d` achieving `maxConstantDimCodeCard F V d l`. -/
@[expose]
def IsOptimalConstantDimCode {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (d l : ℕ) (C : Set (Submodule F V)) : Prop :=
  IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = maxConstantDimCodeCard F V d l

/-- Definitional unfolding of `PaperLib.InformationTheory.IsOptimalConstantDimCode`. -/
lemma isOptimalConstantDimCode_def {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (d l : ℕ) (C : Set (Submodule F V)) :
    IsOptimalConstantDimCode d l C ↔
      IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧
        C.ncard = maxConstantDimCodeCard F V d l := by
  rfl

/-- Linear equivalence of ambient spaces preserves `maxConstantDimCodeCard`. -/
theorem maxConstantDimCodeCard_congr {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) (d l : ℕ) :
    maxConstantDimCodeCard F V d l = maxConstantDimCodeCard F W d l := by
  rw [maxConstantDimCodeCard_def, maxConstantDimCodeCard_def]
  congr 1
  ext k
  refine ⟨fun ⟨C, hdim, hd, hk⟩ ↦ ?_, fun ⟨C, hdim, hd, hk⟩ ↦ ?_⟩
  · refine ⟨(Submodule.map (e : V →ₗ[F] W)) '' C, hdim.map e, hd.map e, ?_⟩
    rw [Set.ncard_image_of_injective C (Submodule.map_injective_of_injective e.injective), hk]
  · refine ⟨(Submodule.map (e.symm : W →ₗ[F] V)) '' C, hdim.map e.symm, hd.map e.symm, ?_⟩
    have hinj := Submodule.map_injective_of_injective e.symm.injective
    rw [Set.ncard_image_of_injective C hinj, hk]

/-- When `Module.finrank F V = n`, `maxConstantDimCodeCard F V d l = maxConstantDimCard F n d l`. -/
theorem maxConstantDimCodeCard_eq_maxConstantDimCard {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ}
    (hn : Module.finrank F V = n) (d l : ℕ) :
    maxConstantDimCodeCard F V d l = maxConstantDimCard F n d l := by
  subst hn
  exact maxConstantDimCodeCard_congr (Module.finBasis F V).equivFun d l

private lemma bddAbove_constantDimCode_sizes {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (d l : ℕ) :
    BddAbove { k : ℕ | ∃ C : Set (Submodule F V),
      IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = k } := by
  have : Finite V := Module.finite_of_finite F
  refine ⟨(Set.univ : Set (Submodule F V)).ncard, ?_⟩
  rintro k ⟨C, _, _, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ C)

private lemma zero_mem_constantDimCode_sizes {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (d l : ℕ) :
    0 ∈ { k : ℕ | ∃ C : Set (Submodule F V),
      IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = k } :=
  ⟨∅, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, Set.ncard_empty _⟩

/-- `maxConstantDimCodeCard` is antitone in the minimum distance parameter `d`. -/
@[gcongr]
theorem maxConstantDimCodeCard_anti_dist {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {d₁ d₂ l : ℕ}
    (hd : d₁ ≤ d₂) :
    maxConstantDimCodeCard F V d₂ l ≤ maxConstantDimCodeCard F V d₁ l := by
  rw [maxConstantDimCodeCard_def, maxConstantDimCodeCard_def]
  refine csSup_le_csSup (bddAbove_constantDimCode_sizes d₁ l)
    ⟨0, zero_mem_constantDimCode_sizes d₂ l⟩ ?_
  rintro k ⟨C, hdim, hdist, hk⟩
  exact ⟨C, hdim, hdist.mono hd Set.Subset.rfl, hk⟩

/-- `maxConstantDimCard` is antitone in the minimum distance parameter `d`. -/
@[gcongr]
theorem maxConstantDimCard_anti_dist {F : Type*} [DivisionRing F] [Finite F]
    {n d₁ d₂ l : ℕ} (hd : d₁ ≤ d₂) :
    maxConstantDimCard F n d₂ l ≤ maxConstantDimCard F n d₁ l :=
  maxConstantDimCodeCard_anti_dist hd

/-- Over a finite division ring `F` and finite-dimensional space `V`, every `(d, l)` constant
dimension code has cardinality at most `maxConstantDimCodeCard F V d l`. -/
theorem ncard_le_maxConstantDimCodeCard {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {d l : ℕ}
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C) (hd : IsMinDistSubspaceCode d C) :
    C.ncard ≤ maxConstantDimCodeCard F V d l :=
  le_csSup (bddAbove_constantDimCode_sizes d l) ⟨C, hdim, hd, rfl⟩

/-- Over a finite division ring `F`, every `(n, M, ≥ d, l)_q` constant-dimension code in a
vector space `V` of dimension `n` has `C.ncard ≤ maxConstantDimCard F n d l`. -/
theorem ncard_le_maxConstantDimCard {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n d l : ℕ}
    (hn : Module.finrank F V = n) {C : Set (Submodule F V)}
    (hdim : IsConstantDimCode l C) (hd : IsMinDistSubspaceCode d C) :
    C.ncard ≤ maxConstantDimCard F n d l := by
  rw [← maxConstantDimCodeCard_eq_maxConstantDimCard hn]
  exact ncard_le_maxConstantDimCodeCard hdim hd

/-- Over a finite division ring `F` and finite-dimensional space `V`, an optimal `(d, l)` constant
dimension code always exists. -/
theorem exists_isOptimalConstantDimCode (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (d l : ℕ) :
    ∃ C : Set (Submodule F V), IsOptimalConstantDimCode d l C := by
  have hmem := Nat.sSup_mem (⟨0, zero_mem_constantDimCode_sizes d l⟩ :
    { k : ℕ | ∃ C : Set (Submodule F V),
      IsConstantDimCode l C ∧ IsMinDistSubspaceCode d C ∧ C.ncard = k }.Nonempty)
    (bddAbove_constantDimCode_sizes d l)
  rcases hmem with ⟨C, hdim, hd, hk⟩
  exact ⟨C, hdim, hd, hk⟩

/-- Whenever `l ≤ n`, at least one `l`-dimensional subspace of `Fin n → F` exists, so
`1 ≤ maxConstantDimCard F n d l` over a finite division ring `F`. -/
theorem one_le_maxConstantDimCard {F : Type*} [DivisionRing F] [Finite F] {n d l : ℕ}
    (hln : l ≤ n) : 1 ≤ maxConstantDimCard F n d l := by
  have htop : l ≤ Module.finrank F (⊤ : Submodule F (Fin n → F)) := by
    rwa [finrank_top, Module.finrank_pi, Fintype.card_fin]
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin n → F)) htop with ⟨U, _, hU⟩
  have hcard : ({U} : Set (Submodule F (Fin n → F))).ncard = 1 := Set.ncard_singleton U
  rw [← hcard]
  exact ncard_le_maxConstantDimCard (by rw [Module.finrank_pi, Fintype.card_fin])
    (fun X hX ↦ (Set.mem_singleton_iff.mp hX) ▸ hU)
    (isMinDistSubspaceCode_of_subsingleton Set.subsingleton_singleton)

/-- Whenever `l ≤ n` and `2 * l < d`, every constant-dimension-`l` code of minimum distance at
least `d` is a subsingleton while a singleton `l`-subspace exists, so
`maxConstantDimCard F n d l = 1`. -/
theorem maxConstantDimCard_eq_one_of_two_mul_lt {F : Type*} [DivisionRing F] [Finite F]
    {n d l : ℕ} (hln : l ≤ n) (hlt : 2 * l < d) :
    maxConstantDimCard F n d l = 1 := by
  have : Finite (Fin n → F) := Module.finite_of_finite F
  apply le_antisymm _ (one_le_maxConstantDimCard hln)
  rcases exists_isOptimalConstantDimCode F (Fin n → F) d l with ⟨C, hdim, hd, hcard⟩
  rw [maxConstantDimCard_def, ← hcard, Set.ncard_le_one_iff_subsingleton]
  exact subsingleton_of_isConstantDimCode_of_two_mul_lt hlt hdim hd

end ExtremalCard

/-! ### Dual-Annihilator and Dot-Product Orthogonal Distance Symmetry -/

section OrthogonalDuality

/-- Over any field `F` and finite-dimensional space `V`, passing to dual annihilators in
`Module.Dual F V` preserves the Grassmann subspace distance:
`subspaceDist U.dualAnnihilator W.dualAnnihilator = subspaceDist U W`. -/
theorem subspaceDist_dualAnnihilator_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U W : Submodule F V) :
    subspaceDist U.dualAnnihilator W.dualAnnihilator = subspaceDist U W := by
  rw [subspaceDist_def, subspaceDist_def, ← Subspace.dualAnnihilator_inf_eq,
    ← Submodule.dualAnnihilator_sup_eq]
  have hinf := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊓ W)
  have hsup := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ W)
  have hle : Module.finrank F ↥(U ⊓ W) ≤ Module.finrank F ↥(U ⊔ W) :=
    Submodule.finrank_mono inf_le_sup
  omega

/-- Over any field `F` and finite index type `ι`, passing to the coordinate dot-product orthogonal
complement `PaperLib.Matrix.dotOrthogonal` preserves the Grassmann subspace distance:
$d_S(U^\perp, W^\perp) = d_S(U, W)$. -/
theorem subspaceDist_dotOrthogonal {F ι : Type*} [Field F] [Fintype ι]
    (U W : Submodule F (ι → F)) :
    subspaceDist (PaperLib.Matrix.dotOrthogonal U) (PaperLib.Matrix.dotOrthogonal W) =
      subspaceDist U W := by
  rw [subspaceDist_def, subspaceDist_def, ← dotOrthogonal_inf, ← dotOrthogonal_sup]
  have hinf := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal (U ⊓ W)
  have hsup := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal (U ⊔ W)
  have hle : Module.finrank F ↥(U ⊓ W) ≤ Module.finrank F ↥(U ⊔ W) :=
    Submodule.finrank_mono inf_le_sup
  omega

/-- Over any field `F`, `PaperLib.Matrix.dotOrthogonal` maps constant-dimension-`l` codes in
`Fin n → F` to constant-dimension-`(n - l)` codes. -/
lemma isConstantDimCode_dotOrthogonal {F : Type*} [Field F] {n l : ℕ}
    {C : Set (Submodule F (Fin n → F))} (hC : IsConstantDimCode l C) :
    IsConstantDimCode (n - l) (PaperLib.Matrix.dotOrthogonal '' C) := by
  rintro _ ⟨U, hU, rfl⟩
  have h := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal U
  rw [Fintype.card_fin, hC U hU] at h
  omega

/-- Over any field `F`, `PaperLib.Matrix.dotOrthogonal` preserves `IsMinDistSubspaceCode d`. -/
lemma IsMinDistSubspaceCode.dotOrthogonal {F : Type*} [Field F] {n d : ℕ}
    {C : Set (Submodule F (Fin n → F))} (hC : IsMinDistSubspaceCode d C) :
    IsMinDistSubspaceCode d (PaperLib.Matrix.dotOrthogonal '' C) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨W, hW, rfl⟩ hne
  have hUW : U ≠ W := fun h ↦ hne (congrArg _ h)
  rw [subspaceDist_dotOrthogonal]
  exact hC U hU W hW hUW

/-- Orthogonal duality symmetry of extremal constant-dimension code sizes: for every field `F` and
all `d, l, n : ℕ` with `l ≤ n`,
$A_q[n, d, l] = A_q[n, d, n - l]$. -/
theorem maxConstantDimCard_symm (F : Type*) [Field F] {n : ℕ} (d : ℕ) {l : ℕ} (hln : l ≤ n) :
    maxConstantDimCard F n d l = maxConstantDimCard F n d (n - l) := by
  rw [maxConstantDimCard_def, maxConstantDimCard_def, maxConstantDimCodeCard_def,
    maxConstantDimCodeCard_def]
  congr 1
  ext k
  refine ⟨fun ⟨C, hdim, hd, hk⟩ ↦ ?_, fun ⟨C, hdim, hd, hk⟩ ↦ ?_⟩
  · refine ⟨PaperLib.Matrix.dotOrthogonal '' C, isConstantDimCode_dotOrthogonal hdim,
      hd.dotOrthogonal, ?_⟩
    rw [Set.ncard_image_of_injective C dotOrthogonal_injective, hk]
  · refine ⟨PaperLib.Matrix.dotOrthogonal '' C, ?_, hd.dotOrthogonal, ?_⟩
    · have hsub : n - (n - l) = l := by omega
      exact hsub ▸ isConstantDimCode_dotOrthogonal hdim
    · rw [Set.ncard_image_of_injective C dotOrthogonal_injective, hk]

end OrthogonalDuality

/-! ### Kötter–Kschischang Singleton-Type Bound -/

section SingletonBound

section

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Singleton-type upper bound on the cardinality of any constant-dimension-`l` subspace code `C`
in `V` (`dim_F V = n`) with minimum subspace distance at least `2 * δ` (`1 ≤ δ ≤ l ≤ n`):
$|C| \le \binom{n - \delta + 1}{l - \delta + 1}_q$ where $q = |F|$. -/
theorem ncard_le_singletonBound {n δ l : ℕ} (hn : Module.finrank F V = n)
    (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) (hln : l ≤ n) {C : Set (Submodule F V)}
    (hdim : IsConstantDimCode l C) (hd : IsMinDistSubspaceCode (2 * δ) C) :
    C.ncard ≤ qBinom (Nat.card F) (n - δ + 1) (l - δ + 1) := by
  have : Finite V := Module.finite_of_finite F
  have hH_le : n - δ + 1 ≤ Module.finrank F (⊤ : Submodule F V) := by
    rw [finrank_top, hn]; omega
  rcases Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hH_le with ⟨H, _, hH_dim⟩
  have hex_sub : ∀ X : C,
      ∃ U : Submodule F V, (U ≤ H ∧ Module.finrank F U = l - δ + 1) ∧ U ≤ X.1 := by
    intro ⟨X, hX⟩
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X H
    have hsup_le : Module.finrank F ↥(X ⊔ H) ≤ n := hn ▸ Submodule.finrank_le (X ⊔ H)
    have hinf_ge : l - δ + 1 ≤ Module.finrank F ↥(X ⊓ H) := by
      have hX_dim := hdim X hX
      omega
    rcases Submodule.exists_le_and_finrank_eq (X ⊓ H) hinf_ge with ⟨U, hU_inf, hU_dim⟩
    exact ⟨U, ⟨hU_inf.trans inf_le_right, hU_dim⟩, hU_inf.trans inf_le_left⟩
  classical
  choose f hf_H hf_X using hex_sub
  let S_H : Set (Submodule F V) := { U : Submodule F V | U ≤ H ∧ Module.finrank F U = l - δ + 1 }
  let g : Submodule F V → Submodule F V := fun X ↦ if hX : X ∈ C then f ⟨X, hX⟩ else ⊥
  have hg_maps : ∀ X ∈ C, g X ∈ S_H := by
    intro X hX
    simp only [g, hX, ↓reduceDIte]
    exact hf_H ⟨X, hX⟩
  have hg_inj : Set.InjOn g C := by
    intro X hX Y hY hXY
    by_contra hne
    have hXY' : f ⟨X, hX⟩ = f ⟨Y, hY⟩ := by
      simpa only [g, hX, hY, ↓reduceDIte] using hXY
    have hle_inf : f ⟨X, hX⟩ ≤ X ⊓ Y := le_inf (hf_X ⟨X, hX⟩) (hXY' ▸ hf_X ⟨Y, hY⟩)
    have hdim_inf : l - δ + 1 ≤ Module.finrank F ↥(X ⊓ Y) :=
      (hf_H ⟨X, hX⟩).2 ▸ Submodule.finrank_mono hle_inf
    have hinf_ub :=
      (isMinDistSubspaceCode_two_mul_iff_finrank_inf_le hδl hdim).mp hd X hX Y hY hne
    omega
  have hSH_card : Nat.card S_H = qBinom (Nat.card F) (n - δ + 1) (l - δ + 1) := by
    change Nat.card { U : Submodule F V // U ≤ H ∧ Module.finrank F U = l - δ + 1 } = _
    rw [Submodule.natCard_le_and_finrank_eq H (l - δ + 1), hH_dim]
  calc C.ncard
      ≤ S_H.ncard := Set.ncard_le_ncard_of_injOn g hg_maps hg_inj
    _ = Nat.card S_H := Set.ncard_def S_H
    _ = qBinom (Nat.card F) (n - δ + 1) (l - δ + 1) := hSH_card

end

/-- Kötter–Kschischang Singleton-type upper bound on $A_q[n, 2\delta, l]$: for every finite
division ring `F` of cardinality $q = |F|$ and parameters `1 ≤ δ ≤ l ≤ n`,
$A_q[n, 2\delta, l] \le \binom{n - \delta + 1}{l - \delta + 1}_q$. -/
theorem maxConstantDimCard_le_singletonBound (F : Type*) [DivisionRing F] [Finite F]
    {n δ l : ℕ} (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) (hln : l ≤ n) :
    maxConstantDimCard F n (2 * δ) l ≤ qBinom (Nat.card F) (n - δ + 1) (l - δ + 1) := by
  rcases exists_isOptimalConstantDimCode F (Fin n → F) (2 * δ) l with ⟨C, hdim, hd, hcard⟩
  rw [maxConstantDimCard_def, ← hcard]
  exact ncard_le_singletonBound (by rw [Module.finrank_pi, Fintype.card_fin]) hδ1 hδl hln hdim hd

end SingletonBound

/-! ### Wang–Xing–Safavi-Naini Subspace Packing Bound -/

section WxsBound

section

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Subspace-packing inequality for constant-dimension codes: if `C` is a constant-dimension-`l`
code in `V` (`dim_F V = n`) with minimum subspace distance at least `2 * δ` (`δ ≤ l`), then the
disjoint `(l - δ + 1)`-subspace shadows of codewords in `C` satisfy
$|C| \binom{l}{l - \delta + 1}_q \le \binom{n}{l - \delta + 1}_q$. -/
theorem ncard_mul_qBinom_le_of_isMinDistSubspaceCode {n δ l : ℕ}
    (hn : Module.finrank F V = n) (hδl : δ ≤ l)
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C)
    (hd : IsMinDistSubspaceCode (2 * δ) C) :
    C.ncard * qBinom (Nat.card F) l (l - δ + 1) ≤ qBinom (Nat.card F) n (l - δ + 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  let t : ℕ := l - δ + 1
  let FC : Finset (Submodule F V) := C.toFinset
  let T : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ Module.finrank F U = t
  let shadow (X : Submodule F V) : Finset (Submodule F V) :=
    Finset.univ.filter fun U : Submodule F V ↦ U ≤ X ∧ Module.finrank F U = t
  have hdisj : (FC : Set (Submodule F V)).PairwiseDisjoint shadow := by
    intro X hX Y hY hne
    refine Finset.disjoint_left.mpr fun U hUX hUY ↦ ?_
    simp only [shadow, Finset.mem_filter, Finset.mem_univ, true_and] at hUX hUY
    have hle_inf : U ≤ X ⊓ Y := le_inf hUX.1 hUY.1
    have hdim_inf : t ≤ Module.finrank F ↥(X ⊓ Y) := hUX.2 ▸ Submodule.finrank_mono hle_inf
    have hinf_ub := (isMinDistSubspaceCode_two_mul_iff_finrank_inf_le hδl hdim).mp hd
      X (Set.mem_toFinset.mp hX) Y (Set.mem_toFinset.mp hY) hne
    omega
  have hsub : FC.biUnion shadow ⊆ T := by
    intro U hU
    rcases Finset.mem_biUnion.mp hU with ⟨X, _, hUX⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, (Finset.mem_filter.mp hUX).2.2⟩
  have hshadow_card : ∀ X ∈ FC, #(shadow X) = qBinom (Nat.card F) l t := by
    intro X hX
    rw [Submodule.card_le_and_finrank_eq X t, hdim X (Set.mem_toFinset.mp hX),
      Nat.card_eq_fintype_card]
  have hT_card : #T = qBinom (Nat.card F) n t := by
    rw [Submodule.card_finrank_eq t, hn, Nat.card_eq_fintype_card]
  have hFC_card : #FC = C.ncard := (Set.ncard_eq_toFinset_card' C).symm
  calc C.ncard * qBinom (Nat.card F) l t
      = #FC * qBinom (Nat.card F) l t := by rw [hFC_card]
    _ = ∑ X ∈ FC, #(shadow X) := by
        rw [Finset.sum_congr rfl hshadow_card, Finset.sum_const, smul_eq_mul]
    _ = #(FC.biUnion shadow) := (Finset.card_biUnion hdisj).symm
    _ ≤ #T := Finset.card_le_card hsub
    _ = qBinom (Nat.card F) n t := hT_card

end

/-- Cleared-denominator Wang–Xing–Safavi-Naini bound on $A_q[n, 2\delta, l]$:
$A_q[n, 2\delta, l] \cdot \binom{l}{l - \delta + 1}_q \le \binom{n}{l - \delta + 1}_q$. -/
theorem maxConstantDimCard_mul_qBinom_le (F : Type*) [DivisionRing F] [Finite F]
    {n δ l : ℕ} (hδl : δ ≤ l) :
    maxConstantDimCard F n (2 * δ) l * qBinom (Nat.card F) l (l - δ + 1) ≤
      qBinom (Nat.card F) n (l - δ + 1) := by
  rcases exists_isOptimalConstantDimCode F (Fin n → F) (2 * δ) l with ⟨C, hdim, hd, hcard⟩
  rw [maxConstantDimCard_def, ← hcard]
  exact ncard_mul_qBinom_le_of_isMinDistSubspaceCode
    (by rw [Module.finrank_pi, Fintype.card_fin]) hδl hdim hd

/-- Real-ratio Wang–Xing–Safavi-Naini upper bound on $A_q[n, 2\delta, l]$: for every finite
division ring `F` of cardinality $q = |F|$ and parameters `1 ≤ δ ≤ l`,
$A_q[n, 2\delta, l] \le \binom{n}{l - \delta + 1}_q / \binom{l}{l - \delta + 1}_q$. -/
theorem maxConstantDimCard_le_wxsBound (F : Type*) [DivisionRing F] [Finite F]
    {n δ l : ℕ} (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) :
    (maxConstantDimCard F n (2 * δ) l : ℝ) ≤
      ((qBinom (Nat.card F) n (l - δ + 1) : ℕ) : ℝ) /
        ((qBinom (Nat.card F) l (l - δ + 1) : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((qBinom (Nat.card F) l (l - δ + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos (Nat.card F) (by omega : l - δ + 1 ≤ l)
  rw [le_div_iff₀ hden_pos]
  exact_mod_cast maxConstantDimCard_mul_qBinom_le F hδl

end WxsBound

/-! ### Quotient Projection Puncturing and Johnson-Type Bound II -/

section JohnsonBoundII

/-- Over any division ring `F` and finite-dimensional space `V`, projecting two subspaces
`X, Y ≥ P` to the quotient `V ⧸ P` preserves their Grassmann subspace distance identically:
$d_S(X / P, Y / P) = d_S(X, Y)$. -/
theorem subspaceDist_map_mkQ_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P X Y : Submodule F V} (hPX : P ≤ X) (hPY : P ≤ Y) :
    subspaceDist (X.map P.mkQ) (Y.map P.mkQ) = subspaceDist X Y := by
  have hsup_eq : X.map P.mkQ ⊔ Y.map P.mkQ = (X ⊔ Y).map P.mkQ := (Submodule.map_sup X Y P.mkQ).symm
  have hinf_eq : X.map P.mkQ ⊓ Y.map P.mkQ = (X ⊓ Y).map P.mkQ := by
    apply le_antisymm _ (le_inf (Submodule.map_mono inf_le_left)
      (Submodule.map_mono inf_le_right))
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have hdiff : x - y ∈ P := by
      rw [← Submodule.ker_mkQ P, LinearMap.mem_ker, map_sub, hyx, sub_self]
    have hxY : x ∈ Y := by
      have h1 : x - y + y ∈ Y := add_mem (hPY hdiff) hy
      simpa using h1
    exact ⟨x, ⟨hx, hxY⟩, rfl⟩
  rw [subspaceDist_def, subspaceDist_def, hsup_eq, hinf_eq,
    Submodule.finrank_map_mkQ_eq (hPX.trans le_sup_left),
    Submodule.finrank_map_mkQ_eq (le_inf hPX hPY)]
  have hle : Module.finrank F ↥(X ⊓ Y) ≤ Module.finrank F ↥(X ⊔ Y) :=
    Submodule.finrank_mono inf_le_sup
  have hP_le : Module.finrank F P ≤ Module.finrank F ↥(X ⊓ Y) :=
    Submodule.finrank_mono (le_inf hPX hPY)
  omega

/-- Point-fiber puncturing bound over a finite division ring `F`: for any nonzero vector `v ≠ 0`
in `V` (`dim_F V = n`) and any constant-dimension-`l` code `C` of minimum distance at least `d`,
the number of codewords in `C` containing `v` is at most
`maxConstantDimCard F (n - 1) d (l - 1)`. -/
theorem ncard_containing_vec_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n d l : ℕ}
    (hn : Module.finrank F V = n)
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode l C) (hd : IsMinDistSubspaceCode d C)
    {v : V} (hv : v ≠ 0) :
    { X ∈ C | v ∈ X }.ncard ≤ maxConstantDimCard F (n - 1) d (l - 1) := by
  let P : Submodule F V := F ∙ v
  have hP_dim : Module.finrank F P = 1 := finrank_span_singleton hv
  have hquot_dim : Module.finrank F (V ⧸ P) = n - 1 := by
    rw [Submodule.finrank_quot_eq_of_finrank_one hP_dim, hn]
  let S : Set (Submodule F V) := { X ∈ C | v ∈ X }
  let proj : Submodule F V → Submodule F (V ⧸ P) := Submodule.map P.mkQ
  have hP_le : ∀ X ∈ S, P ≤ X := fun _ hX ↦ (Submodule.span_singleton_le_iff_mem v _).mpr hX.2
  have hinj : Set.InjOn proj S := by
    intro X hX Y hY heq
    have hX' : Submodule.quotPointEquiv P ⟨X, hP_le X hX⟩ =
        Submodule.quotPointEquiv P ⟨Y, hP_le Y hY⟩ := heq
    exact congrArg Subtype.val ((Submodule.quotPointEquiv P).injective hX')
  have hproj_dim : IsConstantDimCode (l - 1) (proj '' S) := by
    rintro _ ⟨X, hX, rfl⟩
    rw [Submodule.finrank_map_mkQ_eq (hP_le X hX), hdim X hX.1, hP_dim]
  have hproj_dist : IsMinDistSubspaceCode d (proj '' S) := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    have hXY : X ≠ Y := fun h ↦ hne (congrArg proj h)
    rw [subspaceDist_map_mkQ_eq (hP_le X hX) (hP_le Y hY)]
    exact hd X hX.1 Y hY.1 hXY
  have hcard_eq : (proj '' S).ncard = S.ncard := hinj.ncard_image
  rw [← hcard_eq]
  exact ncard_le_maxConstantDimCard hquot_dim hproj_dim hproj_dist

/-- Cleared-denominator one-step Johnson Bound II recurrence for constant-dimension codes over any
finite division ring `F` of cardinality $q = |F|$:
$(q^l - 1) A_q[n, d, l] \le (q^n - 1) A_q[n - 1, d, l - 1]$. -/
theorem mul_maxConstantDimCard_le_step (F : Type*) [DivisionRing F] [Finite F]
    (n d l : ℕ) :
    (Nat.card F ^ l - 1) * maxConstantDimCard F n d l ≤
      (Nat.card F ^ n - 1) * maxConstantDimCard F (n - 1) d (l - 1) := by
  classical
  cases nonempty_fintype F
  rcases exists_isOptimalConstantDimCode F (Fin n → F) d l with ⟨C, hdim, hd, hcard⟩
  let FC : Finset (Submodule F (Fin n → F)) := C.toFinset
  let Vnz : Finset (Fin n → F) := Finset.univ.filter fun v : Fin n → F ↦ v ≠ 0
  have hFC_card : #FC = maxConstantDimCard F n d l := by
    rw [maxConstantDimCard_def, ← hcard, Set.ncard_eq_toFinset_card' C]
  have hVnz_card : #Vnz = Nat.card F ^ n - 1 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → F))) (p := fun v : Fin n → F ↦ v ≠ 0)
    have hzero : #(Finset.univ.filter fun v : Fin n → F ↦ ¬ v ≠ 0) = 1 := by
      have heq : (Finset.univ.filter fun v : Fin n → F ↦ ¬ v ≠ 0) = {0} := by ext v; simp
      rw [heq, Finset.card_singleton]
    have huniv : Fintype.card (Fin n → F) = Nat.card F ^ n := by
      rw [Module.card_eq_pow_finrank (K := F) (V := Fin n → F), Module.finrank_pi,
        Fintype.card_fin, Nat.card_eq_fintype_card]
    rw [hzero, Finset.card_univ, huniv] at htot
    exact Nat.eq_sub_of_add_eq htot
  have hX_nz : ∀ X ∈ FC, #(Vnz.filter fun v ↦ v ∈ X) = Nat.card F ^ l - 1 := by
    intro X hX
    have hmem_card : #(Finset.univ.filter fun v : Fin n → F ↦ v ∈ X) = Nat.card F ^ l := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := X),
        hdim X (Set.mem_toFinset.mp hX), Nat.card_eq_fintype_card]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun v : Fin n → F ↦ v ∈ X) (p := fun v ↦ v ≠ 0)
    have h1 : ((Finset.univ.filter fun v : Fin n → F ↦ v ∈ X).filter fun v ↦ v ≠ 0) =
        Vnz.filter fun v ↦ v ∈ X := by
      ext v; simp [Vnz, and_comm]
    have h0 : ((Finset.univ.filter fun v : Fin n → F ↦ v ∈ X).filter fun v ↦ ¬ v ≠ 0) = {0} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ X.zero_mem, h⟩⟩
    rw [h1, h0, Finset.card_singleton, hmem_card] at hsplit
    omega
  have hcol_le : ∀ v ∈ Vnz, #(FC.filter fun X ↦ v ∈ X) ≤
      maxConstantDimCard F (n - 1) d (l - 1) := by
    intro v hv
    have hv_ne : v ≠ 0 := (Finset.mem_filter.mp hv).2
    have heq : ((FC.filter fun X ↦ v ∈ X) : Set (Submodule F (Fin n → F))) =
        { X ∈ C | v ∈ X } := by
      ext X; simp [FC]
    rw [← Set.ncard_coe_finset, heq]
    exact ncard_containing_vec_le (by rw [Module.finrank_pi, Fintype.card_fin])
      hdim hd hv_ne
  have hdouble : (∑ X ∈ FC, #(Vnz.filter fun v ↦ v ∈ X)) =
      ∑ v ∈ Vnz, #(FC.filter fun X ↦ v ∈ X) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc (Nat.card F ^ l - 1) * maxConstantDimCard F n d l
      = #FC * (Nat.card F ^ l - 1) := by rw [hFC_card, mul_comm]
    _ = ∑ X ∈ FC, #(Vnz.filter fun v ↦ v ∈ X) := by
        rw [Finset.sum_congr rfl hX_nz, Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ Vnz, #(FC.filter fun X ↦ v ∈ X) := hdouble
    _ ≤ ∑ _v ∈ Vnz, maxConstantDimCard F (n - 1) d (l - 1) := Finset.sum_le_sum hcol_le
    _ = (Nat.card F ^ n - 1) * maxConstantDimCard F (n - 1) d (l - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hVnz_card]

/-- Real-floor one-step Johnson Bound II recurrence: for every finite division ring `F` of
cardinality $q = |F|$ and `1 ≤ l`,
$A_q[n, d, l] \le \lfloor \frac{q^n - 1}{q^l - 1} A_q[n - 1, d, l - 1] \rfloor$. -/
theorem maxConstantDimCard_le_floor_step (F : Type*) [DivisionRing F] [Finite F]
    (n d : ℕ) {l : ℕ} (hl1 : 1 ≤ l) :
    (maxConstantDimCard F n d l : ℤ) ≤
      ⌊((Nat.card F : ℝ) ^ n - 1) / ((Nat.card F : ℝ) ^ l - 1) *
        (maxConstantDimCard F (n - 1) d (l - 1) : ℝ)⌋ := by
  have hq : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hql_gt : 1 < Nat.card F ^ l :=
    one_lt_pow₀ (by omega : 1 < Nat.card F) (by omega : l ≠ 0)
  have hqn_ge : 1 ≤ Nat.card F ^ n :=
    Nat.one_le_pow n (Nat.card F) (by omega)
  have hden_pos : (0 : ℝ) < (Nat.card F : ℝ) ^ l - 1 := by
    have : (1 : ℝ) < (Nat.card F : ℝ) ^ l := by exact_mod_cast hql_gt
    linarith
  rw [Int.le_floor, Int.cast_natCast, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  have hstep := mul_maxConstantDimCard_le_step F n d l
  have hcast : (((Nat.card F ^ l - 1) * maxConstantDimCard F n d l : ℕ) : ℝ) ≤
      (((Nat.card F ^ n - 1) * maxConstantDimCard F (n - 1) d (l - 1) : ℕ) : ℝ) := by
    exact_mod_cast hstep
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hql_gt.le, Nat.cast_sub hqn_ge,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hcast
  linarith

/-- Iterated Johnson-type Bound II $B_J(q, n, \delta, l)$ for constant-dimension codes:
for `l < δ` this equals `1`, and for `δ ≤ l` it unfolds via
$B_J(q, n, \delta, l) = \lfloor \frac{q^n - 1}{q^l - 1} B_J(q, n - 1, \delta, l - 1) \rfloor$. -/
def johnsonBoundII (q n δ l : ℕ) : ℕ :=
  if l < δ then 1
  else
    if hl0 : l = 0 then (q ^ n - 1) / (q ^ 0 - 1)
    else ((q ^ n - 1) * johnsonBoundII q (n - 1) δ (l - 1)) / (q ^ l - 1)
termination_by l
decreasing_by omega

/-- Base-below-threshold unfolding of `PaperLib.InformationTheory.johnsonBoundII`. -/
@[simp]
lemma johnsonBoundII_of_lt {q n δ l : ℕ} (h : l < δ) : johnsonBoundII q n δ l = 1 := by
  rw [johnsonBoundII]
  simp [h]

/-- Recursive step unfolding of `PaperLib.InformationTheory.johnsonBoundII` for `1 ≤ δ ≤ l`. -/
lemma johnsonBoundII_of_le {q n δ l : ℕ} (hδ1 : 1 ≤ δ) (h : δ ≤ l) :
    johnsonBoundII q n δ l =
      ((q ^ n - 1) * johnsonBoundII q (n - 1) δ (l - 1)) / (q ^ l - 1) := by
  have hnot_lt : ¬ l < δ := not_lt.mpr h
  have hl_ne : l ≠ 0 := by omega
  rw [johnsonBoundII]
  simp [hnot_lt, hl_ne]

/-- Base case `l = δ` (`1 ≤ δ`) of `PaperLib.InformationTheory.johnsonBoundII`:
$B_J(q, n, \delta, \delta) = \lfloor (q^n - 1) / (q^\delta - 1) \rfloor$. -/
lemma johnsonBoundII_self {q n δ : ℕ} (hδ1 : 1 ≤ δ) :
    johnsonBoundII q n δ δ = (q ^ n - 1) / (q ^ δ - 1) := by
  rw [johnsonBoundII_of_le hδ1 le_rfl, johnsonBoundII_of_lt (by omega : δ - 1 < δ), mul_one]

/-- Real-floor characterization of each recursive step of
`PaperLib.InformationTheory.johnsonBoundII` for `2 ≤ q`, `1 ≤ δ`, and `δ ≤ l`. -/
theorem johnsonBoundII_coe_int_eq_floor {q n δ l : ℕ} (hq : 2 ≤ q) (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) :
    (johnsonBoundII q n δ l : ℤ) =
      ⌊((q : ℝ) ^ n - 1) / ((q : ℝ) ^ l - 1) *
        (johnsonBoundII q (n - 1) δ (l - 1) : ℝ)⌋ := by
  rw [johnsonBoundII_of_le hδ1 hδl]
  have hql_gt : 1 < q ^ l := one_lt_pow₀ (by omega : 1 < q) (by omega : l ≠ 0)
  have hqn_ge : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  set A : ℕ := (q ^ n - 1) * johnsonBoundII q (n - 1) δ (l - 1)
  set B : ℕ := q ^ l - 1
  have hB_pos : 0 < B := Nat.sub_pos_of_lt hql_gt
  have hreal : ((q : ℝ) ^ n - 1) / ((q : ℝ) ^ l - 1) *
      (johnsonBoundII q (n - 1) δ (l - 1) : ℝ) = (A : ℝ) / (B : ℝ) := by
    simp only [A, B]
    rw [Nat.cast_mul, Nat.cast_sub hqn_ge, Nat.cast_sub hql_gt.le,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_one, div_mul_eq_mul_div]
  rw [hreal]
  symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hB_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hle1 : A / B * B ≤ A := Nat.div_mul_le_self A B
  have hlt2 : A < (A / B + 1) * B := by
    have hdm := Nat.div_add_mod A B
    have hmod := Nat.mod_lt A hB_pos
    calc A = B * (A / B) + A % B := hdm.symm
      _ < B * (A / B) + B := Nat.add_lt_add_left hmod _
      _ = (A / B + 1) * B := by ring
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hB_real]
    exact_mod_cast hle1
  · rw [div_lt_iff₀ hB_real]
    exact_mod_cast hlt2

/-- Iterated Johnson-type Bound II: for every finite division ring `F`
of cardinality $q = |F|$ and parameters `1 ≤ δ ≤ l ≤ n`,
$A_q[n, 2\delta, l] \le B_J(q, n, \delta, l)$. -/
theorem maxConstantDimCard_le_johnsonBoundII (F : Type*) [DivisionRing F] [Finite F]
    {n δ l : ℕ} (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) (hln : l ≤ n) :
    maxConstantDimCard F n (2 * δ) l ≤ johnsonBoundII (Nat.card F) n δ l := by
  have hq : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hδl
  clear hδl
  induction k generalizing n with
  | zero =>
    rw [add_zero] at hln ⊢
    rw [johnsonBoundII_self hδ1]
    have hstep := mul_maxConstantDimCard_le_step F n (2 * δ) δ
    have hbase : maxConstantDimCard F (n - 1) (2 * δ) (δ - 1) = 1 :=
      maxConstantDimCard_eq_one_of_two_mul_lt (by omega) (by omega)
    rw [hbase, mul_one, mul_comm] at hstep
    have hpos : 0 < Nat.card F ^ δ - 1 := by
      have : 1 < Nat.card F ^ δ := one_lt_pow₀ (by omega) (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hpos).mpr hstep
  | succ k ih =>
    have hstep := mul_maxConstantDimCard_le_step F n (2 * δ) (δ + (k + 1))
    have hih : maxConstantDimCard F (n - 1) (2 * δ) (δ + k) ≤
        johnsonBoundII (Nat.card F) (n - 1) δ (δ + k) :=
      ih (by omega)
    rw [johnsonBoundII_of_le hδ1 (by omega : δ ≤ δ + (k + 1))]
    have hsub : δ + (k + 1) - 1 = δ + k := by omega
    rw [hsub] at hstep ⊢
    have hpos : 0 < Nat.card F ^ (δ + (k + 1)) - 1 := by
      have : 1 < Nat.card F ^ (δ + (k + 1)) := one_lt_pow₀ (by omega) (by omega)
      omega
    rw [Nat.le_div_iff_mul_le hpos, mul_comm]
    exact hstep.trans (Nat.mul_le_mul_left _ hih)

/-- Universal domination of the Wang–Xing–Safavi-Naini bound by Johnson-type Bound II:
for all `2 ≤ q` and `1 ≤ δ ≤ l ≤ n`,
$B_J(q, n, \delta, l) \le \binom{n}{l - \delta + 1}_q / \binom{l}{l - \delta + 1}_q$. -/
theorem johnsonBoundII_le_wxsBound {q n δ l : ℕ} (hq : 2 ≤ q)
    (hδ1 : 1 ≤ δ) (hδl : δ ≤ l) (hln : l ≤ n) :
    (johnsonBoundII q n δ l : ℝ) ≤
      ((qBinom q n (l - δ + 1) : ℕ) : ℝ) / ((qBinom q l (l - δ + 1) : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hδl
  clear hδl
  induction k generalizing n with
  | zero =>
    rw [add_zero] at hln ⊢
    rw [Nat.sub_self, zero_add, johnsonBoundII_self hδ1]
    have hq_pos : 0 < q - 1 := by omega
    have hqd_gt : 1 < q ^ δ := one_lt_pow₀ (by omega) (by omega)
    have h1 := qBinom_one_right_mul_sub_one q n
    have h2 := qBinom_one_right_mul_sub_one q δ
    have hden_pos : (0 : ℝ) < ((qBinom q δ 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.qBinom_pos q hδ1
    have hqd_real : (0 : ℝ) < ((q ^ δ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q ^ δ - 1)
    have hdiv_le : (((q ^ n - 1) / (q ^ δ - 1) : ℕ) : ℝ) ≤
        ((q ^ n - 1 : ℕ) : ℝ) / ((q ^ δ - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hqd_real]
      exact_mod_cast Nat.div_mul_le_self (q ^ n - 1) (q ^ δ - 1)
    refine hdiv_le.trans_eq ?_
    rw [div_eq_div_iff hqd_real.ne' hden_pos.ne']
    have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    apply mul_right_cancel₀ hq1_ne
    have h1r : ((qBinom q n 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) = ((q ^ n - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((qBinom q δ 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) = ((q ^ δ - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    calc ((q ^ n - 1 : ℕ) : ℝ) * ((qBinom q δ 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)
        = ((q ^ n - 1 : ℕ) : ℝ) * (((qBinom q δ 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by ring
      _ = ((q ^ n - 1 : ℕ) : ℝ) * ((q ^ δ - 1 : ℕ) : ℝ) := by rw [h2r]
      _ = (((qBinom q n 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ)) * ((q ^ δ - 1 : ℕ) : ℝ) := by rw [h1r]
      _ = ((qBinom q n 1 : ℕ) : ℝ) * ((q ^ δ - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by ring
  | succ k ih =>
    have hsub1 : δ + (k + 1) - δ + 1 = k + 2 := by omega
    have hsub2 : δ + k - δ + 1 = k + 1 := by omega
    have hsub_l : δ + (k + 1) - 1 = δ + k := by omega
    rw [hsub1, johnsonBoundII_of_le hδ1 (by omega : δ ≤ δ + (k + 1)), hsub_l]
    have hih := ih (n := n - 1) (by omega)
    rw [hsub2] at hih
    have hql_pos : 0 < q ^ (δ + (k + 1)) - 1 := by
      have : 1 < q ^ (δ + (k + 1)) := one_lt_pow₀ (by omega) (by omega)
      omega
    have hql_real : (0 : ℝ) < ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) := by exact_mod_cast hql_pos
    have hdiv_le :
        ((((q ^ n - 1) * johnsonBoundII q (n - 1) δ (δ + k)) /
          (q ^ (δ + (k + 1)) - 1) : ℕ) : ℝ) ≤
          ((q ^ n - 1 : ℕ) : ℝ) * (johnsonBoundII q (n - 1) δ (δ + k) : ℝ) /
            ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hql_real]
      exact_mod_cast Nat.div_mul_le_self
        ((q ^ n - 1) * johnsonBoundII q (n - 1) δ (δ + k)) (q ^ (δ + (k + 1)) - 1)
    refine hdiv_le.trans ?_
    have hmul_le : ((q ^ n - 1 : ℕ) : ℝ) * (johnsonBoundII q (n - 1) δ (δ + k) : ℝ) /
          ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) ≤
        ((q ^ n - 1 : ℕ) : ℝ) *
          (((qBinom q (n - 1) (k + 1) : ℕ) : ℝ) / ((qBinom q (δ + k) (k + 1) : ℕ) : ℝ)) /
          ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hql_real.le
      exact mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg _)
    refine hmul_le.trans_eq ?_
    have hn_eq : n - 1 + 1 = n := by omega
    have hl_eq : (δ + k) + 1 = δ + (k + 1) := by omega
    have hId_n : ((qBinom q n (k + 2) : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ) =
        ((q ^ n - 1 : ℕ) : ℝ) * ((qBinom q (n - 1) (k + 1) : ℕ) : ℝ) := by
      have h := qBinom_succ_succ_mul_pow_sub_one q (n - 1) (k + 1)
      rw [hn_eq, (by omega : k + 1 + 1 = k + 2)] at h
      exact_mod_cast h
    have hId_l : ((qBinom q (δ + (k + 1)) (k + 2) : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ) =
        ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) * ((qBinom q (δ + k) (k + 1) : ℕ) : ℝ) := by
      have h := qBinom_succ_succ_mul_pow_sub_one q (δ + k) (k + 1)
      rw [hl_eq, (by omega : k + 1 + 1 = k + 2)] at h
      exact_mod_cast h
    have hden1 : ((qBinom q (δ + k) (k + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.qBinom_pos q (by omega : k + 1 ≤ δ + k)).ne'
    have hden2 : ((qBinom q (δ + (k + 1)) (k + 2) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.qBinom_pos q (by omega : k + 2 ≤ δ + (k + 1))).ne'
    have htk_pos : ((q ^ (k + 2) - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 1 < q ^ (k + 2) := one_lt_pow₀ (by omega) (by omega)
      exact_mod_cast (by omega : q ^ (k + 2) - 1 ≠ 0)
    rw [← mul_div_assoc, div_div, div_eq_div_iff (mul_ne_zero hden1 hql_real.ne') hden2]
    apply mul_right_cancel₀ htk_pos
    calc ((q ^ n - 1 : ℕ) : ℝ) * ((qBinom q (n - 1) (k + 1) : ℕ) : ℝ) *
          ((qBinom q (δ + (k + 1)) (k + 2) : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ)
        = (((q ^ n - 1 : ℕ) : ℝ) * ((qBinom q (n - 1) (k + 1) : ℕ) : ℝ)) *
            (((qBinom q (δ + (k + 1)) (k + 2) : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ)) := by ring
      _ = (((qBinom q n (k + 2) : ℕ) : ℝ) * ((q ^ (k + 2) - 1 : ℕ) : ℝ)) *
            (((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ) * ((qBinom q (δ + k) (k + 1) : ℕ) : ℝ)) := by
          rw [hId_n, hId_l]
      _ = ((qBinom q n (k + 2) : ℕ) : ℝ) *
            (((qBinom q (δ + k) (k + 1) : ℕ) : ℝ) * ((q ^ (δ + (k + 1)) - 1 : ℕ) : ℝ)) *
            ((q ^ (k + 2) - 1 : ℕ) : ℝ) := by ring

end JohnsonBoundII

section ConcreteWitnesses

private lemma finrank_span_pair_of_basis_subset {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {ι : Type*} (b : Module.Basis ι F V) {i j : ι} (hij : i ≠ j) :
    Module.finrank F (Submodule.span F ({b i, b j} : Set V)) = 2 := by
  let f : Bool → ι := fun c ↦ if c then i else j
  have hf : Function.Injective f := by
    intro a c h
    cases a <;> cases c <;> simp_all [f, hij.symm]
  have hrange : Set.range (b ∘ f) = ({b i, b j} : Set V) := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
    · cases c <;> simp [f] at hc <;> [exact Or.inr hc.symm; exact Or.inl hc.symm]
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [← hrange, finrank_span_eq_card (b.linearIndependent.comp f hf), Fintype.card_bool]

example :
    (∃ C : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      IsConstantDimCode 2 C ∧ IsMinDistSubspaceCode 4 C ∧ HasExactMinSubspaceDist 4 C ∧
        2 ≤ C.ncard ∧ 2 ≤ maxConstantDimCard (ZMod 2) 4 4 2) ∧
      (johnsonBoundII 2 6 2 3 = 90 ∧
        qBinom 2 6 2 / qBinom 2 3 2 = 93 ∧
        johnsonBoundII 2 6 2 3 < qBinom 2 6 2 / qBinom 2 3 2) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_⟩
  · let b := Pi.basisFun (ZMod 2) (Fin 4)
    let U : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {b 0, b 1}
    let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {b 2, b 3}
    let C : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {U, W}
    have hU_dim : Module.finrank (ZMod 2) U = 2 :=
      finrank_span_pair_of_basis_subset b (by decide : (0 : Fin 4) ≠ 1)
    have hW_dim : Module.finrank (ZMod 2) W = 2 :=
      finrank_span_pair_of_basis_subset b (by decide : (2 : Fin 4) ≠ 3)
    have hdisj : U ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      have hxU : x 2 = 0 ∧ x 3 = 0 := by
        rcases Submodule.mem_span_pair.mp hx.1 with ⟨a, c, rfl⟩
        simp [b]
      have hxW : x 0 = 0 ∧ x 1 = 0 := by
        rcases Submodule.mem_span_pair.mp hx.2 with ⟨a, c, rfl⟩
        simp [b]
      have hx0 : x = 0 := by
        ext i
        fin_cases i <;> [exact hxW.1; exact hxW.2; exact hxU.1; exact hxU.2]
      simp [hx0]
    have hdist_UW : subspaceDist U W = 4 := by
      rw [subspaceDist_eq_two_mul_sub_of_finrank_eq hU_dim hW_dim, hdisj, finrank_bot,
        Nat.sub_zero]
    have hne : U ≠ W := by
      intro heq
      have hb0 : b 0 ∈ W := heq ▸ Submodule.subset_span (by simp)
      rcases Submodule.mem_span_pair.mp hb0 with ⟨a, c, hac⟩
      have h0 : (a • b 2 + c • b 3) 0 = b 0 0 := congrArg (fun f : Fin 4 → ZMod 2 ↦ f 0) hac
      simp [b] at h0
    have hdim : IsConstantDimCode 2 C := by
      rintro X (rfl | rfl) <;> assumption
    have hmin : IsMinDistSubspaceCode 4 C := by
      rintro X (rfl | rfl) Y (rfl | rfl) hXY
      · exact (hXY rfl).elim
      · exact hdist_UW.ge
      · rw [subspaceDist_comm, hdist_UW]
      · exact (hXY rfl).elim
    have hexact : HasExactMinSubspaceDist 4 C :=
      ⟨hmin, U, by simp [C], W, by simp [C], hne, hdist_UW⟩
    have hcard : C.ncard = 2 := Set.ncard_pair hne
    have hmax : 2 ≤ maxConstantDimCard (ZMod 2) 4 4 2 :=
      hcard.symm.trans_le
        (ncard_le_maxConstantDimCard (by rw [Module.finrank_pi, Fintype.card_fin]) hdim hmin)
    exact ⟨C, hdim, hmin, hexact, hcard.ge, hmax⟩
  · have hJ : johnsonBoundII 2 6 2 3 = 90 := by
      rw [johnsonBoundII_of_le (by decide) (by decide),
        johnsonBoundII_self (by decide)]
      decide
    have hW : qBinom 2 6 2 / qBinom 2 3 2 = 93 := by decide
    refine ⟨hJ, hW, ?_⟩
    omega

end ConcreteWitnesses

end

end PaperLib.InformationTheory
