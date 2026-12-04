module

public import PaperLib.Combinatorics.AssociationScheme.TranslationFourier
public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import PaperLib.InformationTheory.Coding.SpherePacking

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.InformationTheory.Coding.SingletonBound
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianInversion
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Association Schemes, Krawtchouk MacWilliams Theory, and Delsarte LP Bounds

Packages bundled symmetric association schemes (`SymmetricAssociationScheme`) with Delsarte's LP
code bound, Hamming schemes $H(n, q)$ (MacWilliams dual distribution and LP Plotkin, Singleton,
and sphere-packing bounds), and bilinear-forms rank schemes $\mathrm{Bil}(m, n, F)$ with
`delsarteMatrixP` eigenmatrices and the rank-metric Singleton bound.

Main declarations: `SymmetricAssociationScheme`, `delsarte_linearProgramming_codeBound`,
`hammingScheme`, `krawtchouk_macWilliams_dualDistribution`, `delsarteLP_plotkinBound`,
`delsarteLP_singletonBound`, `delsarteLP_hammingSpherePackingBound`, `bilinearFormsScheme`,
`bilinearFormsScheme_singletonBound`. All results use standard Lean axioms (`0` `sorry`s, `0`
custom axioms).
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

namespace InformationTheory.LindbladGabidulinDelsarte

/-! ### 1. Bundled Symmetric Association Schemes and MacWilliams Spectral Positivity -/

/-- A bundled finite symmetric association scheme on vertex type `X` and relation index type `I`,
with diagonal class `identityClass : I` and adjacency matrices `adj : I → Matrix X X ℂ`. -/
@[ext]
structure SymmetricAssociationScheme (X I : Type*) [Fintype X] [DecidableEq X] [Fintype I]
    [DecidableEq I] where
  /-- The distinguished diagonal relation index $i_0 \in I$ with $A_{i_0} = I_X$. -/
  identityClass : I
  /-- The relation adjacency matrices $(A_i)_{i \in I}$ over $\mathbb{C}$. -/
  adj : I → Matrix X X ℂ
  /-- Proof that `(identityClass, adj)` satisfies `IsSymmAssociationScheme`. -/
  isSymmScheme : IsSymmAssociationScheme identityClass adj

namespace SymmetricAssociationScheme

section

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

/-- Underlying `IsAssociationScheme` proof for a `SymmetricAssociationScheme`. -/
theorem isAssociationScheme (S : SymmetricAssociationScheme X I) :
    IsAssociationScheme S.identityClass S.adj := S.isSymmScheme.isAssociationScheme

/-- Underlying `IsCommAssociationScheme` proof for a `SymmetricAssociationScheme`. -/
theorem isCommAssociationScheme (S : SymmetricAssociationScheme X I) :
    IsCommAssociationScheme S.identityClass S.adj := S.isSymmScheme.isCommAssociationScheme

/-- The valency $k_i$ of relation $i$ in a `SymmetricAssociationScheme`. -/
@[expose] noncomputable def valency (S : SymmetricAssociationScheme X I) (i : I) : ℕ :=
  AssociationScheme.valency S.adj i

/-- Definitional expansion of `SymmetricAssociationScheme.valency`. -/
theorem valency_def (S : SymmetricAssociationScheme X I) (i : I) :
    S.valency i = AssociationScheme.valency S.adj i := rfl

/-- The intersection number $p_{ij}^k$ of a `SymmetricAssociationScheme`. -/
@[expose] noncomputable def intersectionNumber (S : SymmetricAssociationScheme X I)
    (i j k : I) : ℕ := AssociationScheme.intersectionNumber S.adj i j k

/-- Definitional expansion of `SymmetricAssociationScheme.intersectionNumber`. -/
theorem intersectionNumber_def (S : SymmetricAssociationScheme X I) (i j k : I) :
    S.intersectionNumber i j k = AssociationScheme.intersectionNumber S.adj i j k := rfl

/-- The Bose–Mesner $\mathbb{C}$-subalgebra of a `SymmetricAssociationScheme`. -/
@[expose] def boseMesnerSubalgebra (S : SymmetricAssociationScheme X I) :
    Subalgebra ℂ (Matrix X X ℂ) :=
  S.isAssociationScheme.boseMesnerSubalgebra

/-- Definitional expansion of `SymmetricAssociationScheme.boseMesnerSubalgebra`. -/
theorem boseMesnerSubalgebra_def (S : SymmetricAssociationScheme X I) :
    S.boseMesnerSubalgebra = S.isAssociationScheme.boseMesnerSubalgebra := rfl

/-- The canonical basis $(A_i)_{i \in I}$ of the Bose–Mesner submodule of `S`. -/
noncomputable def boseMesnerBasis (S : SymmetricAssociationScheme X I) :
    Module.Basis I ℂ S.isAssociationScheme.boseMesnerSubmodule :=
  S.isAssociationScheme.boseMesnerBasis

/-- Underlying matrix of the `i`-th canonical basis element `S.boseMesnerBasis i`. -/
@[simp, grind =]
theorem coe_boseMesnerBasis (S : SymmetricAssociationScheme X I) (i : I) :
    (S.boseMesnerBasis i : Matrix X X ℂ) = S.adj i := S.isAssociationScheme.coe_boseMesnerBasis i

/-- Every `SymmetricAssociationScheme` admits a primitive idempotent basis $(E_i)_{i \in I}$. -/
theorem exists_primitiveIdempotentBasis (S : SymmetricAssociationScheme X I) :
    ∃ E : I → Matrix X X ℂ, S.isAssociationScheme.IsPrimitiveIdempotentBasis S.identityClass E :=
  S.isCommAssociationScheme.exists_primitiveIdempotentBasis

/-- Eigenmatrix inversion $P Q = |X| I_J$ for any primitive idempotent basis of `S`. -/
theorem firstEigenmatrix_mul_secondEigenmatrix (S : SymmetricAssociationScheme X I)
    {J : Type*} [Fintype J] [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) :
    AssociationScheme.firstEigenmatrix S.adj E * AssociationScheme.secondEigenmatrix S.adj E =
      (Fintype.card X : ℂ) • (1 : Matrix J J ℂ) := hE.firstEigenmatrix_mul_secondEigenmatrix

/-- Eigenmatrix inversion $Q P = |X| I_I$ for any primitive idempotent basis of `S`. -/
theorem secondEigenmatrix_mul_firstEigenmatrix (S : SymmetricAssociationScheme X I)
    {J : Type*} [Fintype J] [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) :
    AssociationScheme.secondEigenmatrix S.adj E * AssociationScheme.firstEigenmatrix S.adj E =
      (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := hE.secondEigenmatrix_mul_firstEigenmatrix

/-- The inner distribution $a_i(Y)$ of a subset $Y \subseteq X$ in `S`. -/
@[expose] noncomputable def innerDist (S : SymmetricAssociationScheme X I) (Y : Set X) (i : I) :
    ℝ := AssociationScheme.innerDist S.adj Y i

/-- Definitional expansion of `SymmetricAssociationScheme.innerDist`. -/
theorem innerDist_def (S : SymmetricAssociationScheme X I) (Y : Set X) (i : I) :
    S.innerDist Y i = AssociationScheme.innerDist S.adj Y i := rfl

/-- The inner distribution of the empty set in `S` vanishes. -/
@[simp, grind =]
theorem innerDist_empty (S : SymmetricAssociationScheme X I) (i : I) :
    S.innerDist ∅ i = 0 := AssociationScheme.innerDist_empty S.adj i

/-- Every inner distribution entry in `S` is nonnegative. -/
theorem innerDist_nonneg (S : SymmetricAssociationScheme X I) (Y : Set X) (i : I) :
    0 ≤ S.innerDist Y i := AssociationScheme.innerDist_nonneg S.adj Y i

/-- The MacWilliams transform $(a(Y) Q)_j$ of a subset $Y \subseteq X$ in `S`. -/
@[expose] noncomputable def macWilliamsTransform (S : SymmetricAssociationScheme X I)
    {J : Type*} (E : J → Matrix X X ℂ) (Y : Set X) (j : J) : ℂ :=
  AssociationScheme.macWilliamsTransform S.adj E Y j

/-- Definitional expansion of `SymmetricAssociationScheme.macWilliamsTransform`. -/
theorem macWilliamsTransform_def (S : SymmetricAssociationScheme X I)
    {J : Type*} (E : J → Matrix X X ℂ) (Y : Set X) (j : J) :
    S.macWilliamsTransform E Y j = AssociationScheme.macWilliamsTransform S.adj E Y j := rfl

/-- The MacWilliams transform of the empty set vanishes. -/
@[simp, grind =]
theorem macWilliamsTransform_empty (S : SymmetricAssociationScheme X I)
    {J : Type*} (E : J → Matrix X X ℂ) (j : J) :
    S.macWilliamsTransform E ∅ j = 0 := AssociationScheme.macWilliamsTransform_empty S.adj E j

/-- **MacWilliams quadratic-form identity**: $\mathrm{Re}((a(C) Q)_j) = \frac{|X|}{|C|}
\mathrm{Re}(\mathbf{1}_C^{\mathsf{T}} E_j \mathbf{1}_C)$ for every $C \subseteq X$. -/
theorem re_macWilliamsTransform_eq_indicator_dotProduct (S : SymmetricAssociationScheme X I)
    {J : Type*} [Fintype J] [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    (C : Set X) [DecidablePred (· ∈ C)] (j : J) :
    (AssociationScheme.macWilliamsTransform S.adj E C j).re =
      ((Fintype.card X : ℝ) / (C.ncard : ℝ)) *
        ((fun x ↦ if x ∈ C then (1 : ℂ) else 0) ⬝ᵥ
          (E j *ᵥ fun x ↦ if x ∈ C then (1 : ℂ) else 0)).re := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · let v : X → ℂ := fun x ↦ if x ∈ C then 1 else 0
    have hv : v = fun x ↦ @ite ℂ (x ∈ C) (Classical.propDecidable _) 1 0 :=
      funext fun x ↦ by by_cases hx : x ∈ C <;> simp [v, hx]
    have hre := congr_arg Complex.re (show v ⬝ᵥ (E j *ᵥ v) = (((Fintype.card X : ℝ)⁻¹ *
        (C.ncard : ℝ) : ℝ) : ℂ) * AssociationScheme.macWilliamsTransform S.adj E C j by
      rw [hE.idempotent_eq_sum_secondEigenmatrix j, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.sum_mulVec, dotProduct_sum, AssociationScheme.macWilliamsTransform_def]
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hv, S.isAssociationScheme.indicator_dotProduct_mulVec C i]; push_cast; ring)
    simp only [Complex.re_ofReal_mul, mul_assoc] at hre; rw [hre]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr
      S.isAssociationScheme.nonempty_vertex).ne',
      Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite C)).mpr hC).ne']

/-- **MacWilliams positivity**: $\mathrm{Re}((a(C) Q)_j) \ge 0$ for every subset $C \subseteq X$. -/
theorem re_macWilliamsTransform_nonneg (S : SymmetricAssociationScheme X I)
    {J : Type*} [Fintype J] [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (C : Set X) (j : J) :
    0 ≤ (AssociationScheme.macWilliamsTransform S.adj E C j).re :=
  hE.re_macWilliamsTransform_nonneg C j

end

/-- The $1$-class complete-graph symmetric association scheme on any finite nontrivial type `X`. -/
@[expose] noncomputable def completeScheme (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    SymmetricAssociationScheme X (Fin 2) :=
  ⟨0, AssociationScheme.completeSchemeAdj X,
    AssociationScheme.isSymmAssociationScheme_completeSchemeAdj X⟩

/-- The diagonal class of `SymmetricAssociationScheme.completeScheme X` is `0`. -/
@[simp, grind =] theorem completeScheme_identityClass (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] : (completeScheme X).identityClass = 0 := rfl

/-- Adjacency matrices of `SymmetricAssociationScheme.completeScheme X`. -/
@[simp, grind =] theorem completeScheme_adj (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    (completeScheme X).adj = AssociationScheme.completeSchemeAdj X := rfl

/-- The $2$-class symmetric Hamming association scheme $H(2, 2)$ on `Bool × Bool`. -/
@[expose] noncomputable def cycleFourScheme : SymmetricAssociationScheme (Bool × Bool) (Fin 3) :=
  ⟨0, AssociationScheme.cycleFourSchemeAdj,
    AssociationScheme.isSymmAssociationScheme_cycleFourSchemeAdj⟩

/-- The diagonal class of `SymmetricAssociationScheme.cycleFourScheme` is `0`. -/
@[simp, grind =] theorem cycleFourScheme_identityClass : cycleFourScheme.identityClass = 0 := rfl

/-- Adjacency matrices of `SymmetricAssociationScheme.cycleFourScheme`. -/
@[simp, grind =] theorem cycleFourScheme_adj :
    cycleFourScheme.adj = AssociationScheme.cycleFourSchemeAdj := rfl

end SymmetricAssociationScheme

/-! ### 2. Delsarte's Linear Programming Code Bound -/

/-- Evaluation of a real linear combination of columns of the second eigenmatrix at $i_0$. -/
theorem re_sum_mul_secondEigenmatrix_identityClass
    {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (S : SymmetricAssociationScheme X I) {j₀ : J}
    {E : J → Matrix X X ℂ} (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    (fCoeff : J → ℝ) :
    (∑ j, (fCoeff j : ℂ) * AssociationScheme.secondEigenmatrix S.adj E S.identityClass j).re =
      ∑ j, fCoeff j * (AssociationScheme.multiplicity (E j) : ℝ) := by
  rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hE.secondEigenmatrix_i₀ j]; simp

/-- **Delsarte linear programming bound** for an $M$-code $C \subseteq X$ in a symmetric
association scheme `S`. -/
theorem delsarte_linearProgramming_codeBound
    {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (S : SymmetricAssociationScheme X I) {j₀ : J}
    {E : J → Matrix X X ℂ} (hE : S.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C : Set X} (hC : IsSchemeCode S.identityClass S.adj M C)
    {fCoeff : J → ℝ} (hf_nonneg : ∀ j, 0 ≤ fCoeff j) (hf₀ : 0 < fCoeff j₀)
    (hf_le : ∀ i ∈ M,
      (∑ j, (fCoeff j : ℂ) * AssociationScheme.secondEigenmatrix S.adj E i j).re ≤ 0) :
    (C.ncard : ℝ) ≤ (∑ j, (fCoeff j : ℂ) *
        AssociationScheme.secondEigenmatrix S.adj E S.identityClass j).re / fCoeff j₀ := by
  have hlp := hE.delsarte_lp_bound hC (fun j ↦ div_nonneg (hf_nonneg j) hf₀.le) (div_self hf₀.ne')
    fun i hi ↦ by
      rw [show (∑ j, ((fCoeff j / fCoeff j₀ : ℝ) : ℂ) * AssociationScheme.secondEigenmatrix S.adj
          E i j) = (((fCoeff j₀)⁻¹ : ℝ) : ℂ) * ∑ j, (fCoeff j : ℂ) *
          AssociationScheme.secondEigenmatrix S.adj E i j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Complex.ofReal_div, Complex.ofReal_inv]; ring, Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hf₀.le) (hf_le i hi)
  rw [re_sum_mul_secondEigenmatrix_identityClass S hE fCoeff, Finset.sum_div]
  exact hlp.trans_eq (Finset.sum_congr rfl fun j _ ↦ by ring)

/-! ### 3. The Hamming Scheme $H(n, q)$, MacWilliams Identity, and LP Coding Bounds -/

/-- Hamming-weight class map $\mathrm{Fin}\,n \to \mathbb{Z}/q\mathbb{Z} \to \mathrm{Fin}(n+1)$. -/
@[expose] def hammingClass (n q : ℕ) (g : Fin n → ZMod q) : Fin (n + 1) :=
  ⟨hammingNorm g, Nat.lt_succ_of_le (by simpa using hammingNorm_le_card_fintype (x := g))⟩

/-- Definitional expansion of `hammingClass`. -/
theorem hammingClass_val (n q : ℕ) (g : Fin n → ZMod q) :
    (hammingClass n q g).val = hammingNorm g := rfl

/-- The Hamming-weight class vanishes iff the word is zero. -/
theorem hammingClass_eq_zero_iff (n q : ℕ) (g : Fin n → ZMod q) :
    hammingClass n q g = 0 ↔ g = 0 := by simp [Fin.ext_iff, hammingClass_val, hammingNorm_eq_zero]

/-- Negation preserves the Hamming-weight class. -/
theorem hammingClass_neg (n q : ℕ) (g : Fin n → ZMod q) :
    hammingClass n q (-g) = hammingClass n q g := by
  ext; simp [hammingClass_val, TauCeti.hammingNorm_neg]

/-- When $2 \le q$, `hammingClass n q` is surjective onto $\mathrm{Fin}\,(n + 1)$. -/
theorem hammingClass_surjective (n q : ℕ) (hq : 2 ≤ q) :
    Function.Surjective (hammingClass n q) := fun i ↦ by
  have : Fact (1 < q) := ⟨hq⟩; let g : Fin n → ZMod q := fun k ↦ if k.val < i.val then 1 else 0
  have hflt : (Finset.univ.filter fun k : Fin n ↦ g k ≠ 0) =
      Finset.univ.filter fun k : Fin n ↦ k.val < i.val := by
    ext k; by_cases hk : k.val < i.val <;> simp [g, hk]
  refine ⟨g, Fin.ext ?_⟩; rw [hammingClass_val, hammingNorm, hflt]
  conv_rhs => rw [← Fintype.card_fin i.val, ← Finset.card_univ]
  exact Finset.card_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩

/-- Canonical symmetric additive bicharacter on $(\mathbb{Z}/q\mathbb{Z})^n$. -/
noncomputable def hammingBichar (n q : ℕ) [NeZero q] (g h : Fin n → ZMod q) : ℂ :=
  ∏ k : Fin n, ZMod.stdAddChar (g k * h k)

private theorem hammingBichar_apply (n q : ℕ) [NeZero q] (g h : Fin n → ZMod q) :
    hammingBichar n q g h = ∏ k : Fin n, ZMod.stdAddChar (g k * h k) := rfl

/-- Left zero property of `hammingBichar`. -/
theorem hammingBichar_zero_left (n q : ℕ) [NeZero q] (y : Fin n → ZMod q) :
    hammingBichar n q 0 y = 1 := by simp [hammingBichar_apply]

/-- Left additivity of `hammingBichar`. -/
theorem hammingBichar_add_left (n q : ℕ) [NeZero q] (a b y : Fin n → ZMod q) :
    hammingBichar n q (a + b) y = hammingBichar n q a y * hammingBichar n q b y := by
  simp only [hammingBichar_apply, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

/-- Symmetry of `hammingBichar`. -/
theorem hammingBichar_symm (n q : ℕ) [NeZero q] (a b : Fin n → ZMod q) :
    hammingBichar n q a b = hammingBichar n q b a :=
  Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm]

/-- Nondegeneracy of `hammingBichar` whenever $q \ne 0$. -/
theorem hammingBichar_nondeg (n q : ℕ) [NeZero q] (a : Fin n → ZMod q)
    (ha : ∀ y, hammingBichar n q a y = 1) : a = 0 := by
  funext k; have hk := ha (Pi.single k 1)
  rw [hammingBichar_apply, Finset.prod_eq_single k
    (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk]) (by simp)] at hk
  simp only [Pi.single_eq_same, mul_one] at hk
  rw [← (AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod q) ℂ))] at hk
  exact ZMod.injective_stdAddChar hk

private lemma X_pow_hammingNorm_eq_prod {n q : ℕ} (h : Fin n → ZMod q) :
    (Polynomial.X : Polynomial ℂ) ^ hammingNorm h =
      ∏ k : Fin n, if h k = 0 then (1 : Polynomial ℂ) else Polynomial.X := by
  classical
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hammingNorm]

private lemma hammingBichar_coord_poly (q : ℕ) [NeZero q] (b : ZMod q) :
    (∑ a : ZMod q, Polynomial.C (ZMod.stdAddChar (b * a)) *
      if a = 0 then (1 : Polynomial ℂ) else Polynomial.X) =
    if b = 0 then 1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X else 1 - Polynomial.X := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), mul_zero,
    AddChar.map_zero_eq_one, map_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
    show (∑ a ∈ Finset.univ.erase (0 : ZMod q), Polynomial.C (ZMod.stdAddChar (b * a)) *
      if a = 0 then (1 : Polynomial ℂ) else Polynomial.X) = Polynomial.C
      (∑ a ∈ Finset.univ.erase (0 : ZMod q), ZMod.stdAddChar (b * a)) * Polynomial.X from by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [(Finset.mem_erase.mp ha).1]]
  by_cases hb : b = 0
  · subst hb; simp [Finset.card_erase_of_mem, ZMod.card, Nat.cast_sub (NeZero.pos q)]
  · rw [show (∑ a ∈ Finset.univ.erase (0 : ZMod q), ZMod.stdAddChar (b * a)) = -1 by
      simpa [mul_comm b] using
        AddChar.sum_mulShift_erase_zero_of_ne_zero (ZMod.isPrimitive_stdAddChar q) hb]
    simp only [hb, ↓reduceIte, map_neg, map_one]; ring

private lemma hammingBichar_poly_eq (n q : ℕ) [NeZero q] (g : Fin n → ZMod q) :
    (∑ h : Fin n → ZMod q,
      Polynomial.C (hammingBichar n q g h) * (Polynomial.X : Polynomial ℂ) ^ hammingNorm h) =
    (1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (n - hammingNorm g) *
      (1 - Polynomial.X) ^ hammingNorm g := by
  classical
  let F : Fin n → ZMod q → Polynomial ℂ := fun k a ↦
    Polynomial.C (ZMod.stdAddChar (g k * a)) * if a = 0 then 1 else Polynomial.X
  rw [show (∑ h : Fin n → ZMod q, Polynomial.C (hammingBichar n q g h) * (Polynomial.X :
        Polynomial ℂ) ^ hammingNorm h) = ∑ h, ∏ k : Fin n, F k (h k) from Finset.sum_congr rfl
      fun h _ ↦ by rw [hammingBichar_apply, X_pow_hammingNorm_eq_prod, map_prod,
        Finset.prod_mul_distrib], ← Fintype.prod_sum F, Finset.prod_congr rfl fun k _ ↦
      hammingBichar_coord_poly q (g k), Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun k : Fin n ↦ g k = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hcomp
  rw [show (Finset.univ.filter fun k : Fin n ↦ g k = 0).card =
    n - (Finset.univ.filter fun k : Fin n ↦ ¬ g k = 0).card by omega]; rfl

/-- **Hamming bicharacter class-sum identity**: $\sum_{\mathrm{wt}(h) = i} \chi(g, h) =
K_i(\mathrm{wt}(g))$ for $g \in (\mathbb{Z}/q\mathbb{Z})^n$ and $i \in \mathrm{Fin}(n + 1)$. -/
theorem sum_hammingBichar_filter_eq_krawtchouk (n q : ℕ) [NeZero q]
    (g : Fin n → ZMod q) (i : Fin (n + 1)) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin n → ZMod q ↦ hammingClass n q h = i),
      hammingBichar n q g h = (TauCeti.krawtchouk q n i.val (hammingNorm g) : ℂ) := by
  classical
  have hcoeff := congr_arg (fun p : Polynomial ℂ ↦ p.coeff i.val) (hammingBichar_poly_eq n q g)
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [show (∑ h : Fin n → ZMod q, hammingBichar n q g h *
        if i.val = hammingNorm h then 1 else 0) = ∑ h ∈ Finset.univ.filter (fun h :
          Fin n → ZMod q ↦ hammingClass n q h = i), hammingBichar n q g h by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases heq : hammingNorm h = i.val <;> simp [heq, Ne.symm, Fin.ext_iff, hammingClass_val],
    show (1 + Polynomial.C ((q : ℂ) - 1) * Polynomial.X) ^ (n - hammingNorm g) *
        (1 - Polynomial.X) ^ hammingNorm g = Polynomial.map (Int.castRingHom ℂ) ((1 + (q - 1 :
          Polynomial ℤ) * Polynomial.X) ^ (n - hammingNorm g) * (1 - Polynomial.X) ^ hammingNorm g)
        by simp, Polynomial.coeff_map, TauCeti.coeff_krawtchouk_generating] at hcoeff
  exact_mod_cast hcoeff

/-- The Hamming association scheme $H(n, q)$ on $(\mathbb{Z}/q\mathbb{Z})^n$ for $2 \le q$. -/
@[expose] noncomputable def hammingScheme (n q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    SymmetricAssociationScheme (Fin n → ZMod q) (Fin (n + 1)) where
  identityClass := 0
  adj := translationSchemeAdj (hammingClass n q)
  isSymmScheme :=
    isSymmAssociationScheme_translationScheme_of_bichar
      (hammingClass_eq_zero_iff n q) (hammingClass_neg n q) (hammingClass_surjective n q hq)
      (hammingBichar_zero_left n q) (hammingBichar_add_left n q) (hammingBichar_symm n q)
      (hammingBichar_nondeg n q) (fun j i ↦ (TauCeti.krawtchouk q n i.val j.val : ℂ))
      (fun g i ↦ by rw [sum_hammingBichar_filter_eq_krawtchouk, hammingClass_val])

/-- The diagonal class of `hammingScheme n q hq` is `0`. -/
@[simp, grind =]
theorem hammingScheme_identityClass (n q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (hammingScheme n q hq).identityClass = 0 := rfl

/-- Definitional expansion of `(hammingScheme n q hq).adj`. -/
theorem hammingScheme_adj_def (n q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (hammingScheme n q hq).adj = AssociationScheme.translationSchemeAdj (hammingClass n q) := rfl

/-- Entrywise evaluation of `(hammingScheme n q hq).adj`: $(A_i)_{x, y} = 1$ iff
$d_{\mathrm{H}}(x, y) = i$. -/
@[simp, grind =]
theorem hammingScheme_adj_apply (n q : ℕ) [NeZero q] (hq : 2 ≤ q) (i : Fin (n + 1))
    (x y : Fin n → ZMod q) :
    (hammingScheme n q hq).adj i x y = if hammingDist x y = i.val then 1 else 0 := by
  rw [hammingScheme_adj_def, translationSchemeAdj_apply]
  have hiff : hammingClass n q (y - x) = i ↔ hammingDist x y = i.val := by
    rw [Fin.ext_iff, hammingClass_val, hammingDist_comm, TauCeti.hammingDist_eq_hammingNorm_sub]
  by_cases h : hammingClass n q (y - x) = i <;> [simp [h, hiff.mp h]; simp [h, mt hiff.mpr h]]

/-- The primitive idempotent basis $(E_j)_{j = 0}^n$ of the Hamming scheme $H(n, q)$. -/
@[expose] noncomputable def hammingIdempotent (n q : ℕ) [NeZero q] (j : Fin (n + 1)) :
    Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ :=
  AssociationScheme.translationSchemeIdempotent (hammingClass n q) (hammingBichar n q) j

/-- Definitional expansion of `hammingIdempotent`. -/
theorem hammingIdempotent_def (n q : ℕ) [NeZero q] (j : Fin (n + 1)) :
    hammingIdempotent n q j = AssociationScheme.translationSchemeIdempotent
      (hammingClass n q) (hammingBichar n q) j := rfl

/-- Formal self-duality and eigenmatrix identification ($P_{j, i} = K_i(j)$, $Q_{i, j} = K_j(i)$,
and $P Q = q^n I_{n+1}$) for the Hamming scheme `hammingScheme n q hq`. -/
theorem isFormallySelfDual_hammingScheme (n q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ hBasis : (hammingScheme n q hq).isAssociationScheme.IsPrimitiveIdempotentBasis
        (hammingScheme n q hq).identityClass (hammingIdempotent n q),
      hBasis.IsFormallySelfDual ∧
      (∀ j i : Fin (n + 1),
        AssociationScheme.firstEigenmatrix (hammingScheme n q hq).adj
          (hammingIdempotent n q) j i = (TauCeti.krawtchouk q n i.val j.val : ℂ)) ∧
      (∀ i j : Fin (n + 1),
        AssociationScheme.secondEigenmatrix (hammingScheme n q hq).adj
          (hammingIdempotent n q) i j = (TauCeti.krawtchouk q n j.val i.val : ℂ)) ∧
      AssociationScheme.firstEigenmatrix (hammingScheme n q hq).adj (hammingIdempotent n q) *
        AssociationScheme.secondEigenmatrix (hammingScheme n q hq).adj (hammingIdempotent n q) =
        ((q ^ n : ℕ) : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  obtain ⟨_, hBasis, hFSD, hP, hQ⟩ :=
    isFormallySelfDual_translationScheme_of_bichar
      (hammingClass_eq_zero_iff n q) (hammingClass_neg n q) (hammingClass_surjective n q hq)
      (hammingBichar_zero_left n q) (hammingBichar_add_left n q) (hammingBichar_symm n q)
      (hammingBichar_nondeg n q) (fun j i ↦ (TauCeti.krawtchouk q n i.val j.val : ℂ))
      (fun g i ↦ by rw [sum_hammingBichar_filter_eq_krawtchouk, hammingClass_val])
  refine ⟨hBasis, hFSD,
    fun j i ↦ by simpa [hammingScheme_adj_def, hammingIdempotent_def] using congrArg (· j i) hP,
    fun i j ↦ by simpa [hammingScheme_adj_def, hammingIdempotent_def] using congrArg (· i j) hQ,
    by unfold hammingIdempotent; simpa [hammingScheme_adj_def, Fintype.card_fun,
      Fintype.card_fin, ZMod.card] using hBasis.firstEigenmatrix_mul_secondEigenmatrix⟩

/-- Evaluation of the Hamming MacWilliams transform: $(a(C) Q)_j = \sum_{i = 0}^n a_i(C) K_j(i)$.
-/
theorem macWilliamsTransform_hammingScheme_eq_sum_krawtchouk {n q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (C : Set (Fin n → ZMod q)) (j : Fin (n + 1)) :
    (hammingScheme n q hq).macWilliamsTransform (hammingIdempotent n q) C j =
      ∑ i : Fin (n + 1), ((hammingScheme n q hq).innerDist C i : ℂ) *
        (TauCeti.krawtchouk q n j.val i.val : ℂ) := by
  obtain ⟨_, _, _, hQ, _⟩ := isFormallySelfDual_hammingScheme n q hq
  rw [SymmetricAssociationScheme.macWilliamsTransform_def,
    AssociationScheme.macWilliamsTransform_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ i j, SymmetricAssociationScheme.innerDist_def]

/-- Nonnegativity of the Hamming Krawtchouk transform for arbitrary $C \subseteq
(\mathbb{Z}/q\mathbb{Z})^n$: $0 \le \sum_{i = 0}^n a_i(C) K_j(i)$. -/
theorem sum_innerDist_hammingScheme_mul_krawtchouk_nonneg {n q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (C : Set (Fin n → ZMod q)) (j : Fin (n + 1)) :
    0 ≤ ∑ i : Fin (n + 1),
      (hammingScheme n q hq).innerDist C i * (TauCeti.krawtchouk q n j.val i.val : ℝ) := by
  obtain ⟨hBasis, _, _, hQ, _⟩ := isFormallySelfDual_hammingScheme n q hq
  have hnonneg := (hammingScheme n q hq).re_macWilliamsTransform_nonneg hBasis C j
  rw [AssociationScheme.macWilliamsTransform_def, Complex.re_sum] at hnonneg
  refine hnonneg.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hQ i j, SymmetricAssociationScheme.innerDist_def]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, sub_zero]

/-- For any additive code $C \le (\mathbb{Z}/q\mathbb{Z})^n$, the Hamming-scheme inner
distribution agrees identically with the Hamming weight distribution: $a_i(C) = A_i(C)$. -/
theorem innerDist_hammingScheme_of_addSubgroup {n q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (C : AddSubgroup (Fin n → ZMod q)) (i : Fin (n + 1)) :
    (hammingScheme n q hq).innerDist (C : Set (Fin n → ZMod q)) i =
      ((C : Set (Fin n → ZMod q)).weightDistribution i.val : ℝ) := by
  classical
  have hC : (C : Set (Fin n → ZMod q)).Nonempty := ⟨0, C.zero_mem⟩
  rw [SymmetricAssociationScheme.innerDist_def,
    AssociationScheme.innerDist_of_nonempty (hammingScheme n q hq).adj hC i]
  have hfilt : (Finset.univ.filter fun p : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ p.1 ∈ (C : Set
      (Fin n → ZMod q)) ∧ p.2 ∈ (C : Set (Fin n → ZMod q)) ∧ (hammingScheme n q hq).adj i p.1 p.2
        = 1).card = (C : Set (Fin n → ZMod q)).ncard *
      (C : Set (Fin n → ZMod q)).weightDistribution i.val := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite (C : Set (Fin n → ZMod q))) i.val,
      Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Finset.card_product]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - p.1)) (fun ⟨x, y⟩ hp ↦ ?_) (fun ⟨_, _⟩ _ ⟨_, _⟩
        _ heq ↦ by simp only [Prod.mk.injEq] at heq ⊢
                   exact ⟨heq.1, by linear_combination heq.2 + heq.1⟩) fun ⟨x, z⟩ hxz ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe,
        hammingScheme_adj_apply] at hp
      have hdist : hammingDist x y = i.val := by by_contra hne; simp [hne] at hp
      exact Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hp.1, Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (C.sub_mem hp.2.1 hp.1),
          by rwa [← TauCeti.hammingDist_eq_hammingNorm_sub, hammingDist_comm]⟩⟩
    · obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz; obtain ⟨hzC, hzw⟩ := Finset.mem_filter.mp hz
      have hxC : x ∈ C := (Set.Finite.mem_toFinset _).mp hx
      have hdist : hammingDist x (x + z) = i.val := by
        rw [hammingDist_comm, TauCeti.hammingDist_eq_hammingNorm_sub, add_sub_cancel_left, hzw]
      exact ⟨(x, x + z), by simpa [SetLike.mem_coe, hammingScheme_adj_apply, hdist] using
        ⟨hxC, C.add_mem hxC ((Set.Finite.mem_toFinset _).mp hzC)⟩, by simp⟩
  rw [hfilt, Nat.cast_mul, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hC).ne')]

/-- **Krawtchouk–MacWilliams dual weight distribution identity and nonnegativity**:
$|C| \cdot A_w(C^\perp) = \sum_{j = 0}^{|\iota|} A_j(C) K_w(j) \ge 0$ for $C \le \iota \to F$. -/
theorem krawtchouk_macWilliams_dualDistribution {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : Submodule F (ι → F)) (w : ℕ) :
    (Nat.card C : ℤ) * (C.euclideanDual : Set (ι → F)).weightDistribution w =
      ∑ j ∈ Finset.range (Fintype.card ι + 1), (C : Set (ι → F)).weightDistribution j *
        TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) w j ∧
    (0 : ℤ) ≤ ∑ j ∈ Finset.range (Fintype.card ι + 1),
      (C : Set (ι → F)).weightDistribution j *
        TauCeti.krawtchouk (Fintype.card F) (Fintype.card ι) w j := by
  have hid := TauCeti.natCard_mul_weightDistribution_euclideanDual w C
  rw [Nat.card_eq_fintype_card (α := F)] at hid; exact ⟨hid, by rw [← hid]; positivity⟩

/-- Over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), the Hamming-scheme MacWilliams transform of a
linear code $C \le (\mathbb{Z}/p\mathbb{Z})^n$ equals $|C| \cdot A_j(C^\perp)$. -/
theorem re_macWilliamsTransform_hammingScheme_linearCode {n p : ℕ} [Fact p.Prime]
    (C : Submodule (ZMod p) (Fin n → ZMod p)) (j : Fin (n + 1)) :
    ((hammingScheme n p (Fact.out : p.Prime).two_le).macWilliamsTransform
        (hammingIdempotent n p) (C : Set (Fin n → ZMod p)) j).re =
      (Nat.card C : ℝ) * ((C.euclideanDual : Set (Fin n →
        ZMod p)).weightDistribution j.val : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hre := congr_arg Complex.re
    (macWilliamsTransform_hammingScheme_eq_sum_krawtchouk hp2 (C : Set (Fin n → ZMod p)) j)
  have hi : ∀ i, (hammingScheme n p hp2).innerDist (C : Set (Fin n → ZMod p)) i =
      ((C : Set (Fin n → ZMod p)).weightDistribution i.val : ℝ) :=
    innerDist_hammingScheme_of_addSubgroup hp2 C.toAddSubgroup
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, hi] at hre
  have hid := (krawtchouk_macWilliams_dualDistribution C j.val).1
  simp only [Fintype.card_fin, ZMod.card] at hid
  rw [hre, Fin.sum_univ_eq_sum_range (fun i ↦
    ((C : Set (Fin n → ZMod p)).weightDistribution i : ℝ) * (TauCeti.krawtchouk p n j.val i : ℝ))]
  exact_mod_cast hid.symm

private lemma krawtchouk_one_cast (q n i : ℕ) (hi : i ≤ n) :
    (TauCeti.krawtchouk q n 1 i : ℝ) = ((q : ℝ) - 1) * n - (q : ℝ) * i := by
  rw [TauCeti.krawtchouk_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, pow_one, one_mul, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.sub_self, mul_one, Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_sub,
    Int.cast_natCast, neg_mul]; rw [Nat.cast_sub hi]; ring

private lemma isSchemeCode_hamming_of_le_dist {n q d : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Set (Fin n → ZMod q)} (hC : C.Nonempty)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    IsSchemeCode (0 : Fin (n + 1)) (hammingScheme n q hq).adj {i : Fin (n + 1) | d ≤ i.val} C :=
  ⟨hC, fun i hi0 hiM x hx y hy hA ↦ by
    have hi_lt : i.val < d := Nat.lt_of_not_le fun h ↦ hiM h; rw [hammingScheme_adj_apply] at hA
    have hxy_eq : hammingDist x y = i.val := by by_contra hne; simp [hne] at hA
    have := hdist x hx y hy fun hxy ↦ by
      subst hxy; rw [hammingDist_self] at hxy_eq; exact hi0 (Fin.ext hxy_eq.symm)
    omega⟩

/-- **Delsarte LP Plotkin bound** on $H(n, q)$: if $(q - 1) n < q d$ and every distinct pair in
$C \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ has distance $\ge d$, then
$|C| \le \frac{q d}{q d - (q - 1) n}$. -/
theorem delsarteLP_plotkinBound {n q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hplot : (q - 1) * n < q * d)
    {C : Set (Fin n → ZMod q)} (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.ncard : ℝ) ≤ ((q : ℝ) * d) / ((q : ℝ) * d - ((q : ℝ) - 1) * n) := by
  have hden_pos : 0 < (q : ℝ) * d - ((q : ℝ) - 1) * n := by
    have hplotR : (((q - 1) * n : ℕ) : ℝ) < (q * d : ℕ) := by exact_mod_cast hplot
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_mul] at hplotR
    linarith
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Set.ncard_empty, Nat.cast_zero]; positivity
  · by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, mul_zero, sub_zero, div_self (by simpa using hden_pos.ne')]
      exact_mod_cast Set.ncard_le_one_of_subsingleton C
    · obtain ⟨hBasis, _, _, hQ, _⟩ := isFormallySelfDual_hammingScheme n q hq
      let f : Fin (n + 1) → ℝ := fun j ↦
        if j = 0 then (q : ℝ) * d - ((q : ℝ) - 1) * n else if j = 1 then 1 else 0
      have hid1 : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n + 1)
      have hne01 : (1 : Fin (n + 1)) ≠ 0 :=
        fun h ↦ absurd (hid1.symm.trans (congrArg Fin.val h)) Nat.one_ne_zero
      have hf_eval (i : Fin (n + 1)) : (∑ j, (f j : ℂ) * secondEigenmatrix
          (hammingScheme n q hq).adj (hammingIdempotent n q) i j).re =
          (q : ℝ) * ((d : ℝ) - i.val) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩),
          Finset.sum_eq_zero fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1],
          add_zero, hQ i 0, hQ i 1, Fin.val_zero, hid1, Complex.add_re]
        simp only [f, ↓reduceIte, hne01, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, TauCeti.krawtchouk_zero,
          krawtchouk_one_cast q n i.val (Nat.lt_succ_iff.mp i.isLt), Int.cast_one, mul_one]; ring
      have hbound := delsarte_linearProgramming_codeBound (hammingScheme n q hq) hBasis
        (isSchemeCode_hamming_of_le_dist hq hC hdist) (fCoeff := f)
        (fun j ↦ by dsimp [f]; split_ifs <;> linarith) (by simpa [f] using hden_pos)
        fun i hi ↦ by
          rw [hf_eval i]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q)
            (sub_nonpos.mpr (by exact_mod_cast hi))
      rw [hammingScheme_identityClass, hf_eval 0] at hbound; simpa [f] using hbound

/-- Integer generating-function identification of `TauCeti.krawtchouk` with
`AssociationScheme.delsarteMatrixP 1 q` for $k \le n$. -/
theorem krawtchouk_eq_delsarteMatrixP (q n k r : ℕ) (hk : k ≤ n) :
    TauCeti.krawtchouk q n r k = AssociationScheme.delsarteMatrixP (1 : ℤ) (q : ℤ) n k r := by
  have hpoly : (1 + ((q : Polynomial ℤ) - 1) * Polynomial.X) ^ (n - k) * (1 - Polynomial.X) ^ k =
      ∑ j ∈ Finset.range (n - k + 1), Polynomial.C (((n - k).choose j : ℤ) * (q : ℤ) ^ j) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j) := by
    rw [show (1 + ((q : Polynomial ℤ) - 1) * Polynomial.X : Polynomial ℤ) = Polynomial.C (q : ℤ) *
        Polynomial.X + (1 - Polynomial.X) by simp only [map_natCast]; ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (Polynomial.C (q : ℤ) * Polynomial.X) ^ j * (1 - Polynomial.X) ^ (n - k - j) *
          ↑((n - k).choose j) * (1 - Polynomial.X) ^ k = Polynomial.C (((n - k).choose j : ℤ) *
          (q : ℤ) ^ j) * Polynomial.X ^ j * ((1 - Polynomial.X) ^ (n - k - j) *
          (1 - Polynomial.X) ^ k) by simp only [map_natCast, map_mul, map_pow, mul_pow]; ring,
      ← pow_add, show n - k - j + k = n - j by omega]
  have hcoeff := congr_arg (fun p : Polynomial ℤ ↦ p.coeff r) hpoly
  rw [TauCeti.coeff_krawtchouk_generating, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff, delsarteMatrixP_def]
  simp_rw [fun j ↦ show (Polynomial.C (((n - k).choose j : ℤ) * (q : ℤ) ^ j) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (n - j)).coeff r =
      if j ≤ r then (-1 : ℤ) ^ (r - j) * 1 ^ ((r - j).choose 2) * _root_.qBinom (1 : ℤ)
        (n - j) (r - j) * _root_.qBinom (1 : ℤ) (n - k) j * (q : ℤ) ^ j else 0 from by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hjr
    · rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C 1 + Polynomial.C (-1) *
          Polynomial.X by simp [sub_eq_add_neg], TauCeti.coeff_C_add_C_mul_X_pow, one_pow,
        mul_one, qBinom_one_eq_choose, qBinom_one_eq_choose, one_pow, mul_one]; ring
    · rfl, ← Finset.sum_filter]
  refine Finset.sum_subset_zero_on_sdiff (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)) (fun j hj ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, not_and]
      at hj; rw [qBinom_eq_zero_of_lt (1 : ℤ) (by omega : n - k < j), mul_zero, zero_mul])
    fun _ _ ↦ rfl

private lemma sum_choose_mul_krawtchouk {q n l w : ℕ} (hl : l ≤ n) (hw : w ≤ n) :
    ∑ j ∈ Finset.range (n + 1), ((n - j).choose l : ℤ) * TauCeti.krawtchouk q n j w =
      ((n - w).choose (n - l) : ℤ) * (q : ℤ) ^ (n - l) := by
  have hsum := delsarteMatrixP_qBinom_sum (1 : ℤ) (q : ℤ) w hl
  simp only [qBinom_one_eq_choose] at hsum
  exact (Finset.sum_congr rfl fun j _ ↦ by rw [krawtchouk_eq_delsarteMatrixP q n w j hw]).trans hsum

/-- **Delsarte LP Singleton bound** on $H(n, q)$: for $1 \le d \le n + 1$, every code
$C \subseteq (\mathbb{Z}/q\mathbb{Z})^n$ of distance $\ge d$ satisfies $|C| \le q^{n + 1 - d}$. -/
theorem delsarteLP_singletonBound {n q d : ℕ} [NeZero q] (hq : 2 ≤ q) (hd1 : 1 ≤ d)
    (hdn : d ≤ n + 1) {C : Set (Fin n → ZMod q)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.ncard : ℝ) ≤ (q : ℝ) ^ (n + 1 - d) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [Set.ncard_empty, Nat.cast_zero]; positivity
  · obtain ⟨hBasis, _, _, hQ, _⟩ := isFormallySelfDual_hammingScheme n q hq
    let f : Fin (n + 1) → ℝ := fun j ↦ ((n - j.val).choose (d - 1) : ℝ)
    have hsub : d - 1 ≤ n := by omega
    have hf₀ : 0 < f 0 := by simpa [f] using Nat.choose_pos hsub
    have hf_eval (i : Fin (n + 1)) : (∑ j, (f j : ℂ) * secondEigenmatrix
        (hammingScheme n q hq).adj (hammingIdempotent n q) i j).re =
        (((n - i.val).choose (n - (d - 1)) : ℕ) : ℝ) * (q : ℝ) ^ (n - (d - 1)) := by
      rw [Complex.re_sum]; trans ∑ j : Fin (n + 1),
          ((n - j.val).choose (d - 1) : ℝ) * (TauCeti.krawtchouk q n j.val i.val : ℝ)
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ i j]; simp [f]
      · rw [Fin.sum_univ_eq_sum_range fun j ↦
            ((n - j).choose (d - 1) : ℝ) * (TauCeti.krawtchouk q n j i.val : ℝ)]
        exact_mod_cast sum_choose_mul_krawtchouk hsub (Nat.lt_succ_iff.mp i.isLt)
    have hbound := delsarte_linearProgramming_codeBound (hammingScheme n q hq) hBasis
      (isSchemeCode_hamming_of_le_dist hq hC hdist) (fCoeff := f) (fun _ ↦ by positivity) hf₀
      fun i hi ↦ by
        rw [hf_eval i]; have hi' : d ≤ i.val := hi
        simp [Nat.choose_eq_zero_of_lt (by omega : n - i.val < n - (d - 1))]
    rw [hammingScheme_identityClass, hf_eval 0, Fin.val_zero, Nat.sub_zero, Nat.choose_symm hsub]
      at hbound
    have hne : f 0 ≠ 0 := hf₀.ne'
    rw [show n - (d - 1) = n + 1 - d by omega] at hbound
    exact hbound.trans_eq (by dsimp [f] at hne ⊢; field_simp [hne])

/-- **Delsarte LP Hamming sphere-packing bound** on $H(n, q)$: if $C$ has minimum distance at
least $2t + 1$, then $|C| \cdot V_q(n, t) \le q^n$. -/
theorem delsarteLP_hammingSpherePackingBound {n q t : ℕ} [NeZero q] (hq : 2 ≤ q)
    {C : Set (Fin n → ZMod q)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ hammingDist x y) :
    C.ncard * TauCeti.hammingBallVolume q n t ≤ q ^ n := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · obtain ⟨hBasis, _, hP, _, _⟩ := isFormallySelfDual_hammingScheme n q hq
    let R := Finset.univ.filter fun r : Fin (n + 1) ↦ r.val ≤ t
    let T : Matrix (Fin n → ZMod q) (Fin n → ZMod q) ℂ := ∑ r ∈ R, (hammingScheme n q hq).adj r
    let α : Fin (n + 1) → ℝ := fun j ↦ ∑ r ∈ R, (TauCeti.krawtchouk q n r.val j.val : ℝ)
    have hT_E : T = ∑ j : Fin (n + 1), (α j : ℂ) • hammingIdempotent n q j := by
      simp_rw [T, hBasis.adj_eq_sum_firstEigenmatrix]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_smul]; simp only [α, Complex.ofReal_sum, Complex.ofReal_intCast, hP j]
    have hT2_E : T * T = ∑ j : Fin (n + 1), (((α j) ^ 2 : ℝ) : ℂ) • hammingIdempotent n q j := by
      rw [hT_E, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j (fun l _ hlj ↦ by
          rw [Matrix.smul_mul, Matrix.mul_smul, hBasis.mul_eq j l]; simp [hlj.symm]) (by simp),
        Matrix.smul_mul, Matrix.mul_smul, hBasis.mul_eq j j]
      simp only [↓reduceIte, smul_smul, Complex.ofReal_mul, sq]
    have hT2_A : T * T = ∑ i : Fin (n + 1), ((((q ^ n : ℕ) : ℂ)⁻¹) * ∑ j : Fin (n + 1),
        (((α j) ^ 2 : ℝ) : ℂ) * secondEigenmatrix (hammingScheme n q hq).adj
          (hammingIdempotent n q) i j) • (hammingScheme n q hq).adj i := by
      rw [hT2_E]; simp_rw [hBasis.idempotent_eq_sum_secondEigenmatrix, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_smul, Finset.mul_sum]
        exact congrArg (· • (hammingScheme n q hq).adj i) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hT_entry (x z : Fin n → ZMod q) : T x z = if hammingDist x z ≤ t then 1 else 0 := by
      let r₀ : Fin (n + 1) := ⟨hammingDist x z,
        Nat.lt_succ_of_le (by simpa using hammingDist_le_card_fintype (x := x) (y := z))⟩
      simp only [T, R, Matrix.sum_apply, Finset.sum_filter]
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by split_ifs <;>
        simp [hammingScheme_adj_apply, show hammingDist x z ≠ r.val from
          fun h ↦ hr (Fin.ext h.symm)]) (by simp)]
      split_ifs <;> simp [r₀, hammingScheme_adj_apply]
    have hT2_eq (y : Fin n → ZMod q) : (∑ j : Fin (n + 1), (((α j) ^ 2 : ℝ) : ℂ) *
        secondEigenmatrix (hammingScheme n q hq).adj (hammingIdempotent n q)
          (hammingClass n q y) j).re = ((q ^ n : ℕ) : ℝ) * ((Finset.univ.filter fun z ↦
          hammingDist (0 : Fin n → ZMod q) z ≤ t ∧ hammingDist z y ≤ t).card : ℝ) := by
      have h0y : hammingDist (0 : Fin n → ZMod q) y = (hammingClass n q y).val := by
        simp [hammingDist_zero_left, hammingClass_val]
      have hTT1 : (T * T) 0 y = (((q ^ n : ℕ) : ℂ)⁻¹) * ∑ j : Fin (n + 1), (((α j) ^ 2 : ℝ) : ℂ) *
          secondEigenmatrix (hammingScheme n q hq).adj (hammingIdempotent n q)
            (hammingClass n q y) j := by
        rw [hT2_A, Matrix.sum_apply, Finset.sum_eq_single (hammingClass n q y) (fun k _ hki ↦ by
          have hne : hammingDist (0 : Fin n → ZMod q) y ≠ k.val :=
            fun h ↦ hki (Fin.ext (h.symm.trans h0y))
          simp only [Matrix.smul_apply, smul_eq_mul, hammingScheme_adj_apply, hne, ↓reduceIte,
            mul_zero]) (by simp)]
        simp only [Matrix.smul_apply, smul_eq_mul, hammingScheme_adj_apply, h0y, ↓reduceIte,
          mul_one]
      have hTT2 : (T * T) 0 y = ((Finset.univ.filter fun z : Fin n → ZMod q ↦
          hammingDist 0 z ≤ t ∧ hammingDist z y ≤ t).card : ℂ) := by
        rw [Matrix.mul_apply, ← Finset.sum_boole]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hT_entry 0 z, hT_entry z y]
        by_cases h1 : hammingDist 0 z ≤ t <;> by_cases h2 : hammingDist z y ≤ t <;>
          simp only [h1, h2, ↓reduceIte, and_self, true_and, false_and, mul_one, mul_zero]
      have hm := congr_arg (fun c : ℂ ↦ (((q ^ n : ℕ) : ℂ) * c).re) (hTT1.symm.trans hTT2)
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero n (by omega))),
        one_mul] at hm
      simpa only [Complex.natCast_re, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero]
        using hm
    have hα₀_eq : α 0 = (TauCeti.hammingBallVolume q n t : ℝ) := by
      have hk0 (r : ℕ) : (TauCeti.krawtchouk q n r 0 : ℝ) = ((n.choose r * (q - 1) ^ r : ℕ) : ℝ) :=
        by have h := krawtchouk_eq_delsarteMatrixP q n 0 r (Nat.zero_le n)
           rw [delsarteMatrixP_zero_left, qBinom_one_eq_choose] at h
           simp only [one_pow, show ∏ _j ∈ Finset.range r, ((q : ℤ) - 1) = ((q - 1 : ℕ) : ℤ) ^ r by
             simp [Nat.cast_sub (by omega : 1 ≤ q)]] at h; exact_mod_cast h
      dsimp only [α]; simp_rw [Fin.val_zero, hk0]
      rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun r ↦ if r ≤ t then
          ((n.choose r * (q - 1) ^ r : ℕ) : ℝ) else 0), ← Finset.sum_filter,
        TauCeti.hammingBallVolume_def, Nat.cast_sum]
      exact Finset.sum_subset_zero_on_sdiff (fun r hr ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2)) (fun r hr ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hr
        simp [Nat.choose_eq_zero_of_lt (by omega : n < r)]) fun _ _ ↦ rfl
    have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume q n t : ℝ) :=
      Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q n t)
    have hbound := delsarte_linearProgramming_codeBound (hammingScheme n q hq) hBasis
      (isSchemeCode_hamming_of_le_dist hq hC hdist) (fCoeff := fun j ↦ α j ^ 2)
      (fun j ↦ sq_nonneg (α j)) (by rw [hammingScheme_identityClass, hα₀_eq]; positivity)
      fun i hi ↦ by
        obtain ⟨y, rfl⟩ := hammingClass_surjective n q hq i; have h := hT2_eq y
        rw [Finset.filter_eq_empty_iff.mpr fun z _ ⟨hz1, hz2⟩ ↦ by
          have := hammingDist_triangle (0 : Fin n → ZMod q) z y
          have h0y : hammingDist (0 : Fin n → ZMod q) y = (hammingClass n q y).val := by
            simp [hammingDist_zero_left, hammingClass_val]
          have hhy : 2 * t + 1 ≤ (hammingClass n q y).val := hi; omega,
          Finset.card_empty, Nat.cast_zero, mul_zero] at h; exact h.le
    have h0 := hT2_eq 0
    rw [(hammingClass_eq_zero_iff n q 0).mpr rfl, show (Finset.univ.filter fun z : Fin n → ZMod q ↦
        hammingDist 0 z ≤ t ∧ hammingDist z 0 ≤ t) = TauCeti.hammingBall (0 : Fin n → ZMod q) t by
      ext z; simp [TauCeti.mem_hammingBall, hammingDist_comm], TauCeti.card_hammingBall,
      Fintype.card_fin, ZMod.card, ← hα₀_eq] at h0
    rw [hammingScheme_identityClass, h0, hα₀_eq] at hbound
    exact_mod_cast (show (C.ncard : ℝ) * (TauCeti.hammingBallVolume q n t : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) from (mul_le_mul_of_nonneg_right hbound hvol_pos.le).trans_eq
        (by field_simp [hvol_pos.ne']))

/-! ### 4. The Bilinear-Forms Rank Scheme $\mathrm{Bil}(m, n, F)$ -/

/-- Rank class map `Matrix (Fin m) (Fin n) F → Fin (min m n + 1)` given by $\mathrm{rk}(M)$. -/
@[expose] noncomputable def bilinearFormsClass (m n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin m) (Fin n) F) : Fin (min m n + 1) :=
  ⟨M.rank, Nat.lt_succ_of_le (le_min
    (by simpa using M.rank_le_card_height) (by simpa using M.rank_le_card_width))⟩

/-- Definitional expansion of `bilinearFormsClass`. -/
theorem bilinearFormsClass_val (m n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin m) (Fin n) F) : (bilinearFormsClass m n F M).val = M.rank := rfl

/-- The rank class of a matrix vanishes iff the matrix is zero. -/
theorem bilinearFormsClass_eq_zero_iff (m n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin m) (Fin n) F) : bilinearFormsClass m n F M = 0 ↔ M = 0 := by
  rw [Fin.ext_iff, bilinearFormsClass_val, Fin.val_zero]
  refine ⟨fun h0 ↦ ?_, by rintro rfl; exact Matrix.rank_zero⟩
  have hsp : Submodule.span F (Set.range M.row) = ⊥ := by
    rw [← Submodule.finrank_eq_zero, ← M.rank_eq_finrank_span_row]; exact h0
  ext a b; have hmem : M.row a ∈ (⊥ : Submodule F (Fin n → F)) :=
    hsp ▸ Submodule.subset_span ⟨a, rfl⟩
  rw [Submodule.mem_bot] at hmem; exact congr_fun hmem b

/-- Negation preserves the rank class of a matrix. -/
theorem bilinearFormsClass_neg (m n : ℕ) (F : Type*) [Field F] (M : Matrix (Fin m) (Fin n) F) :
    bilinearFormsClass m n F (-M) = bilinearFormsClass m n F M := by
  ext; simp [bilinearFormsClass_val, Matrix.rank_neg]

/-- Surjectivity of `bilinearFormsClass` onto $\mathrm{Fin}(\min(m, n) + 1)$. -/
theorem bilinearFormsClass_surjective (m n : ℕ) (F : Type*) [Field F] :
    Function.Surjective (bilinearFormsClass m n F) := fun i ↦ by
  classical
  let M : Matrix (Fin m) (Fin n) F := Matrix.of fun a b ↦
    if a.val = b.val ∧ a.val < i.val then 1 else 0
  let L : Matrix (Fin m) (Fin i.val) F := Matrix.of fun a k ↦ if a.val = k.val then 1 else 0
  let R : Matrix (Fin i.val) (Fin n) F := Matrix.of fun k b ↦ if k.val = b.val then 1 else 0
  have hMLR : M = L * R := by
    ext a b; simp only [Matrix.mul_apply, M, L, R, Matrix.of_apply]
    by_cases hab : a.val = b.val ∧ a.val < i.val
    · rw [Finset.sum_eq_single ⟨a.val, hab.2⟩ (fun k _ hk ↦ by
        simp [show a.val ≠ k.val from fun h ↦ hk (Fin.ext h.symm)]) (by simp)]
      simp [hab.1, hab.1 ▸ hab.2]
    · simp only [hab, ↓reduceIte]; refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hak : a.val = k.val <;>
        [simp [hak, show k.val ≠ b.val from fun h ↦ hab ⟨hak.trans h, hak ▸ k.isLt⟩]; simp [hak]]
  have hle : M.rank ≤ i.val :=
    (hMLR ▸ L.rank_mul_le_right R).trans (by simpa using R.rank_le_card_height)
  have hge : i.val ≤ M.rank := by
    let emb (k : ℕ) (hk : i.val ≤ k) : Fin i.val ↪ Fin k :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨emb m (by omega), emb n (by omega),
      ?_⟩
    rw [show M.submatrix (emb m (by omega)) (emb n (by omega)) = 1 by
      ext a b; rw [Matrix.submatrix_apply, Matrix.one_apply]
      change (if a.val = b.val ∧ a.val < i.val then (1 : F) else 0) = if a = b then 1 else 0
      by_cases hab : a = b
      · subst hab; simp [a.isLt]
      · simp [hab, Fin.val_ne_of_ne hab], Matrix.det_one]
    exact one_ne_zero
  exact ⟨M, Fin.ext (by rw [bilinearFormsClass_val]; omega)⟩

private lemma range_mulVecLin_eq_span_col {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) := by
  classical
  refine le_antisymm (fun _ ⟨v, hv⟩ ↦ hv ▸ ?_) (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ ?_)
  · rw [show M.mulVecLin v = ∑ j : Fin n, v j • M.col j by
      ext a; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · exact ⟨Pi.single j 1, by ext a; simp [Matrix.mulVec]⟩

private lemma finrank_ker_mulVecLin {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : Module.finrank F (LinearMap.ker M.mulVecLin) = n - M.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [range_mulVecLin_eq_span_col, ← Matrix.rank_eq_finrank_span_cols, Module.finrank_fin_fun] at h
  omega

private noncomputable def equivRangeOfIsCompl {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {W : Submodule F (Fin n → F)}
    (hW : IsCompl (LinearMap.ker M.mulVecLin) W) : W ≃ₗ[F] LinearMap.range M.mulVecLin :=
  LinearEquiv.ofBijective ((M.mulVecLin.domRestrict W).codRestrict (LinearMap.range M.mulVecLin)
    fun w ↦ LinearMap.mem_range_self _ w.1)
    ⟨fun w₁ w₂ h ↦ Subtype.ext (by
        have hm : w₁.1 - w₂.1 ∈ LinearMap.ker M.mulVecLin ⊓ W :=
          ⟨LinearMap.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h),
            W.sub_mem w₁.2 w₂.2⟩
        rwa [hW.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hm),
      fun ⟨y, x, hx⟩ ↦ by
        obtain ⟨⟨k, w⟩, hkw⟩ := (Submodule.prodEquivOfIsCompl _ _ hW).surjective x
        exact ⟨w, Subtype.ext (by
          change M.mulVecLin w.1 = y; rw [← hx, ← hkw]; change _ = M.mulVecLin (k.1 + w.1)
          rw [map_add, LinearMap.mem_ker.mp k.2, zero_add])⟩⟩

private lemma exists_units_mul_eq_of_rank_eq {m n : ℕ} {F : Type*} [Field F]
    {X Y : Matrix (Fin m) (Fin n) F} (hrank : X.rank = Y.rank) :
    ∃ (U U' : Matrix (Fin m) (Fin m) F) (V V' : Matrix (Fin n) (Fin n) F),
      U' * U = 1 ∧ U * U' = 1 ∧ V' * V = 1 ∧ V * V' = 1 ∧ U * X * V = Y := by
  classical
  let f := X.mulVecLin; let g := Y.mulVecLin
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.range f)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (LinearMap.range g)
  have hfr (M : Matrix (Fin m) (Fin n) F) : Module.finrank F (LinearMap.range M.mulVecLin) =
      M.rank := by rw [range_mulVecLin_eq_span_col, ← Matrix.rank_eq_finrank_span_cols]
  let e_r := LinearEquiv.ofFinrankEq (LinearMap.range f) (LinearMap.range g)
    (((hfr X).trans hrank).trans (hfr Y).symm)
  have hC_eq : Module.finrank F C₁ = Module.finrank F C₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hC₂
    simp only [f, g, hfr, hrank] at h1 h2; omega
  let e_cod := (Submodule.prodEquivOfIsCompl _ _ hC₁).symm ≪≫ₗ
    (e_r.prodCongr (LinearEquiv.ofFinrankEq C₁ C₂ hC_eq)) ≪≫ₗ Submodule.prodEquivOfIsCompl _ _ hC₂
  let e_k := LinearEquiv.ofFinrankEq (LinearMap.ker f) (LinearMap.ker g)
    (((finrank_ker_mulVecLin X).trans (congrArg (n - ·) hrank)).trans
      (finrank_ker_mulVecLin Y).symm)
  let e_W := equivRangeOfIsCompl X hW₁ ≪≫ₗ e_r ≪≫ₗ (equivRangeOfIsCompl Y hW₂).symm
  let e_dom := (Submodule.prodEquivOfIsCompl _ _ hW₁).symm ≪≫ₗ (e_k.prodCongr e_W) ≪≫ₗ
    Submodule.prodEquivOfIsCompl _ _ hW₂
  have hcomm (x : Fin n → F) : e_cod (f x) = g (e_dom x) := by
    obtain ⟨⟨k, w⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hW₁).surjective x
    have hfkw : f ((Submodule.prodEquivOfIsCompl _ _ hW₁) (k, w)) =
        (equivRangeOfIsCompl X hW₁ w).1 := by
      change f (k.1 + w.1) = _; rw [map_add, LinearMap.mem_ker.mp k.2, zero_add]; rfl
    rw [hfkw, show ∀ z : LinearMap.range f, e_cod z.1 = (e_r z).1 from fun z ↦ by simp [e_cod],
      show e_dom ((Submodule.prodEquivOfIsCompl _ _ hW₁) (k, w)) = (e_k k).1 + (e_W w).1 from by
        simp [e_dom], map_add, LinearMap.mem_ker.mp (e_k k).2, zero_add]
    change (e_r (equivRangeOfIsCompl X hW₁ w)).1 = (equivRangeOfIsCompl Y hW₂ (e_W w)).1
    dsimp [e_W]; rw [LinearEquiv.apply_symm_apply]
  let U := LinearMap.toMatrix' e_cod.toLinearMap
  let U' := LinearMap.toMatrix' e_cod.symm.toLinearMap
  let V := LinearMap.toMatrix' e_dom.symm.toLinearMap
  let V' := LinearMap.toMatrix' e_dom.toLinearMap
  have hid {k : ℕ} {φ ψ : (Fin k → F) →ₗ[F] (Fin k → F)} (h : φ.comp ψ = LinearMap.id) :
      LinearMap.toMatrix' φ * LinearMap.toMatrix' ψ = 1 := by
    rw [← LinearMap.toMatrix'_comp, h]; ext a b
    simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  refine ⟨U, U', V, V', hid (by ext1; simp), hid (by ext1; simp), hid (by ext1; simp),
    hid (by ext1; simp), ?_⟩
  have hto := congrArg LinearMap.toMatrix' (show (U * X * V).mulVecLin = Y.mulVecLin by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]; refine LinearMap.ext fun z ↦ ?_
    change U.mulVecLin (X.mulVecLin (V.mulVecLin z)) = Y.mulVecLin z
    rw [← Matrix.toLin'_apply' U, ← Matrix.toLin'_apply' V, Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix']; exact (hcomm (e_dom.symm z)).trans (by simp [g]))
  rwa [← Matrix.toLin'_apply' (U * X * V), ← Matrix.toLin'_apply' Y,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at hto

/-- The bilinear-forms rank association scheme $\mathrm{Bil}(m, n, F)$ on $m \times n$ matrices
over a finite field $F$, indexed by matrix rank $0, 1, \dots, \min(m, n)$. -/
noncomputable def bilinearFormsScheme (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : SymmetricAssociationScheme (Matrix (Fin m) (Fin n) F) (Fin (min m n + 1))
    where
  identityClass := 0
  adj := translationSchemeAdj (bilinearFormsClass m n F)
  isSymmScheme :=
    isSymmAssociationScheme_translationScheme_of_equiv
      (bilinearFormsClass_eq_zero_iff m n F) (bilinearFormsClass_neg m n F)
      (bilinearFormsClass_surjective m n F) fun i X Y hX hY ↦ by
        obtain ⟨U, U', V, V', hUU', hUU'r, hVV', hVV'r, hUXV⟩ :=
          exists_units_mul_eq_of_rank_eq (X := X) (Y := Y) (by
            rw [← bilinearFormsClass_val m n F X, ← bilinearFormsClass_val m n F Y, hX, hY])
        refine ⟨{
          toFun := fun M ↦ U * M * V, invFun := fun M ↦ U' * M * V',
          left_inv := fun M ↦ by simp only [Matrix.mul_assoc, hVV'r, Matrix.mul_one]
                                 rw [← Matrix.mul_assoc, hUU', Matrix.one_mul],
          right_inv := fun M ↦ by simp only [Matrix.mul_assoc, hVV', Matrix.mul_one]
                                  rw [← Matrix.mul_assoc, hUU'r, Matrix.one_mul],
          map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul] }, fun M ↦ ?_, hUXV⟩
        ext; change (U * M * V).rank = M.rank
        rw [Matrix.rank_mul_eq_left_of_isUnit_det V (U * M)
            (Matrix.isUnit_det_of_left_inverse hVV'),
          Matrix.rank_mul_eq_right_of_isUnit_det U M (Matrix.isUnit_det_of_left_inverse hUU')]

/-- The diagonal class of `bilinearFormsScheme m n F` is `0`. -/
@[simp, grind =]
theorem bilinearFormsScheme_identityClass (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : (bilinearFormsScheme m n F).identityClass = 0 := by
  unfold bilinearFormsScheme; rfl

/-- Definitional expansion of `(bilinearFormsScheme m n F).adj`. -/
theorem bilinearFormsScheme_adj_def (m n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (bilinearFormsScheme m n F).adj =
      AssociationScheme.translationSchemeAdj (bilinearFormsClass m n F) := by
  unfold bilinearFormsScheme; rfl

/-- Entrywise evaluation of `(bilinearFormsScheme m n F).adj`: $(A_i)_{M, N} = 1$ iff
$\mathrm{rk}(N - M) = i$. -/
@[simp, grind =]
theorem bilinearFormsScheme_adj_apply (m n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : Fin (min m n + 1)) (M N : Matrix (Fin m) (Fin n) F) :
    (bilinearFormsScheme m n F).adj i M N = if (N - M).rank = i.val then 1 else 0 := by
  rw [bilinearFormsScheme_adj_def, translationSchemeAdj_apply]
  by_cases h : (N - M).rank = i.val <;> simp [h, Fin.ext_iff, bilinearFormsClass_val]

/-- Canonical trace bicharacter on $M_{m \times n}(F)$: $\psi_F(\mathrm{tr}(M^{\mathsf{T}} N))$. -/
noncomputable def bilinearBichar (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M N : Matrix (Fin m) (Fin n) F) : ℂ :=
  AddChar.FiniteField.stdAddChar F (Mᵀ * N).trace

private theorem bilinearBichar_apply (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M N : Matrix (Fin m) (Fin n) F) :
    bilinearBichar m n F M N = AddChar.FiniteField.stdAddChar F (Mᵀ * N).trace := rfl

/-- Left zero property of `bilinearBichar`. -/
theorem bilinearBichar_zero_left (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (N : Matrix (Fin m) (Fin n) F) : bilinearBichar m n F 0 N = 1 := by simp [bilinearBichar_apply]

/-- Left additivity of `bilinearBichar`. -/
theorem bilinearBichar_add_left (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (A B N : Matrix (Fin m) (Fin n) F) :
    bilinearBichar m n F (A + B) N = bilinearBichar m n F A N * bilinearBichar m n F B N := by
  simp only [bilinearBichar_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
    AddChar.map_add_eq_mul]

/-- Symmetry of `bilinearBichar`. -/
theorem bilinearBichar_symm (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M N : Matrix (Fin m) (Fin n) F) :
    bilinearBichar m n F M N = bilinearBichar m n F N M := by
  simp only [bilinearBichar_apply]; congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Nondegeneracy of `bilinearBichar`. -/
theorem bilinearBichar_nondeg (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M : Matrix (Fin m) (Fin n) F) (hM : ∀ N, bilinearBichar m n F M N = 1) : M = 0 := by
  classical
  ext a b; change M a b = 0; by_contra hab
  refine AddChar.FiniteField.stdAddChar_ne_one F (by
    ext c; have htr : (Mᵀ * Matrix.single a b ((M a b)⁻¹ * c)).trace = c := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single]
      rw [Finset.sum_eq_single b (fun j _ hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm hj])
          (by simp), Finset.sum_eq_single a (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
      simp [mul_inv_cancel_left₀ hab]
    simpa [bilinearBichar_apply, htr] using hM (Matrix.single a b ((M a b)⁻¹ * c)))

private noncomputable def bilinearKerSubgroup (m n : ℕ) (F : Type*) [Field F]
    (U : Submodule F (Fin n → F)) : AddSubgroup (Matrix (Fin m) (Fin n) F) where
  carrier := {H | U ≤ LinearMap.ker H.mulVecLin}
  zero_mem' := by simp
  add_mem' {A B} hA hB u hu := by simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.add_mulVec, show A *ᵥ u = 0 from hA hu, show B *ᵥ u = 0 from hB hu, add_zero]
  neg_mem' {A} hA u hu := by simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.neg_mulVec, show A *ᵥ u = 0 from hA hu, neg_zero]

private lemma mem_bilinearKerSubgroup_iff {m n : ℕ} {F : Type*} [Field F]
    (U : Submodule F (Fin n → F)) (H : Matrix (Fin m) (Fin n) F) :
    H ∈ bilinearKerSubgroup m n F U ↔ ∀ a : Fin m, H.row a ∈ U.euclideanDual := by
  simp only [bilinearKerSubgroup, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    IsConcreteLE.le_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_euclideanDual']
  exact ⟨fun h a u hu ↦ congr_fun (h hu) a, fun h u hu ↦ funext fun a ↦ h a u hu⟩

private lemma sum_bilinearBichar_kerSubgroup {m n : ℕ} (F : Type*) [Field F] [Fintype F]
    (M : Matrix (Fin m) (Fin n) F) (U : Submodule F (Fin n → F))
    [Fintype (bilinearKerSubgroup m n F U)] [Decidable (Submodule.span F (Set.range M.row) ≤ U)] :
    (∑ H : bilinearKerSubgroup m n F U, bilinearBichar m n F M H.1) =
    if Submodule.span F (Set.range M.row) ≤ U then
      (Fintype.card F : ℂ) ^ (m * (n - Module.finrank F U)) else 0 := by
  classical
  let χ : AddChar (Matrix (Fin m) (Fin n) F) ℂ :=
    { toFun := bilinearBichar m n F M
      map_zero_eq_one' := by rw [bilinearBichar_symm, bilinearBichar_zero_left]
      map_add_eq_mul' := fun a b ↦ by
        rw [bilinearBichar_symm, bilinearBichar_add_left, bilinearBichar_symm m n F a M,
          bilinearBichar_symm m n F b M] }
  have htr_row (A B : Matrix (Fin m) (Fin n) F) :
      (Aᵀ * B).trace = ∑ a : Fin m, A.row a ⬝ᵥ B.row a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.row]; exact Finset.sum_comm
  have horth : (∀ H ∈ bilinearKerSubgroup m n F U, χ H = 1) ↔
      Submodule.span F (Set.range M.row) ≤ U := by
    refine ⟨fun hH ↦ Submodule.span_le.mpr fun _ hx ↦ ?_, fun hle H hH ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hx
      suffices hmem : M.row a ∈ U.euclideanDual.euclideanDual by
        rwa [Submodule.euclideanDual_euclideanDual] at hmem
      rw [Submodule.mem_euclideanDual']; intro v hv; by_contra hne
      refine AddChar.FiniteField.stdAddChar_ne_one F (by
        ext c; let Hc : Matrix (Fin m) (Fin n) F :=
          Matrix.of fun i j ↦ if i = a then ((M.row a ⬝ᵥ v)⁻¹ * c) * v j else 0
        have hHc_row (i) : Hc.row i = if i = a then ((M.row a ⬝ᵥ v)⁻¹ * c) • v else 0 := by
          ext j; by_cases hi : i = a <;> simp [Hc, Matrix.row, hi]
        have hHc : Hc ∈ bilinearKerSubgroup m n F U := (mem_bilinearKerSubgroup_iff U Hc).mpr
          fun i ↦ by rw [hHc_row]; split_ifs <;>
            [exact U.euclideanDual.smul_mem _ hv; exact U.euclideanDual.zero_mem]
        have htrc : (Mᵀ * Hc).trace = c := by
          rw [htr_row, Finset.sum_eq_single a (fun i _ hi ↦ by simp [hHc_row, hi]) (by simp),
            hHc_row]; simp only [↓reduceIte, dotProduct_smul, smul_eq_mul]
          rw [mul_comm ((M.row a ⬝ᵥ v)⁻¹ * c), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        simpa [χ, bilinearBichar_apply, htrc] using hH Hc hHc)
    · have htr0 : (Mᵀ * H).trace = 0 := by
        rw [htr_row]; refine Finset.sum_eq_zero fun a _ ↦ ?_
        have ha : M.row a ∈ U.euclideanDual.euclideanDual := by
          rw [Submodule.euclideanDual_euclideanDual]; exact hle (Submodule.subset_span ⟨a, rfl⟩)
        exact Submodule.mem_euclideanDual'.mp ha (H.row a)
          ((mem_bilinearKerSubgroup_iff U H).mp hH a)
      simp [χ, bilinearBichar_apply, htr0]
  have hcard : Fintype.card (bilinearKerSubgroup m n F U) =
      Fintype.card F ^ (m * (n - Module.finrank F U)) := by
    let eD := LinearEquiv.ofFinrankEq U.euclideanDual (Fin (Module.finrank F U.euclideanDual) → F)
      (Module.finrank_fin_fun F).symm
    let eS : bilinearKerSubgroup m n F U ≃ (Fin m → (Fin (Module.finrank F U.euclideanDual) → F)) :=
      ⟨fun ⟨H, hH⟩ a ↦ eD ⟨H.row a, (mem_bilinearKerSubgroup_iff U H).mp hH a⟩,
       fun f ↦ ⟨Matrix.of fun a b ↦ (eD.symm (f a)).1 b,
         (mem_bilinearKerSubgroup_iff U _).mpr fun a ↦ by convert (eD.symm (f a)).2; ext b; rfl⟩,
       fun ⟨H, _⟩ ↦ by ext a b; simp [Matrix.row],
       fun f ↦ by ext a b; change (eD (eD.symm (f a))) b = f a b; rw [eD.apply_symm_apply]⟩
    have hdim := Submodule.finrank_add_finrank_euclideanDual U
    rw [Fintype.card_congr eS, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, show Module.finrank F U.euclideanDual = n - Module.finrank F U
        by rw [Fintype.card_fin] at hdim; omega, mul_comm]
  rw [show (∑ H : bilinearKerSubgroup m n F U, bilinearBichar m n F M H.1) =
    ∑ H : bilinearKerSubgroup m n F U, χ H from rfl, AddChar.sum_addSubgroup_eq_ite _ χ]
  by_cases hU : Submodule.span F (Set.range M.row) ≤ U <;> simp [hU, horth, hcard]

private lemma card_filter_finrank_eq {n s : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : Submodule F (Fin n → F) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun U : {U : Submodule F (Fin n → F) // Module.finrank F U = s} ↦
      P U.1).card = Nat.card {U : Submodule F (Fin n → F) // P U ∧ Module.finrank F U = s} := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_bij (fun U hU ↦ ⟨U.1, (Finset.mem_filter.mp hU).2, U.2⟩) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Subtype.ext (by simpa using h))
    fun ⟨U, h1, h2⟩ _ ↦ ⟨⟨U, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩

/-- **Bilinear-forms bicharacter class-sum identity**: when $n \le m$, for every matrix
$M \in M_{m \times n}(F)$ and rank class $r \in \mathrm{Fin}(\min(m, n) + 1)$,
$$\sum_{\mathrm{rk}(H) = r} \chi(M, H) = P_r(\mathrm{rk}(M))$$
where $P$ is `AssociationScheme.delsarteMatrixP |F| (|F|^m) n`. -/
theorem sum_bilinearBichar_filter_eq_delsarteMatrixP {m n : ℕ} (hnm : n ≤ m)
    (F : Type*) [Field F] [Fintype F] (M : Matrix (Fin m) (Fin n) F)
    (r : Fin (min m n + 1)) :
    ∑ H ∈ Finset.univ.filter (fun H : Matrix (Fin m) (Fin n) F ↦ bilinearFormsClass m n F H = r),
      bilinearBichar m n F M H =
      ((AssociationScheme.delsarteMatrixP (Fintype.card F : ℤ)
        ((Fintype.card F : ℤ) ^ m) n M.rank r.val : ℤ) : ℂ) := by
  classical
  let q : ℤ := (Fintype.card F : ℤ); let Q : ℂ := (Fintype.card F : ℂ)
  let f₁ : ℕ → ℂ := fun u ↦ ∑ H ∈ Finset.univ.filter (fun H : Matrix (Fin m) (Fin n) F ↦
    n - H.rank = u), bilinearBichar m n F M H
  let f₂ : ℕ → ℂ := fun u ↦ ((delsarteMatrixP q (q ^ m) n M.rank (n - u) : ℤ) : ℂ)
  have hcast_q (a b : ℕ) : ((_root_.qBinom (Fintype.card F) a b : ℕ) : ℂ) = _root_.qBinom Q a b :=
    by simpa [Q] using (Nat.castRingHom ℂ).map_qBinom (Fintype.card F) a b
  have hcast_qZ (a b : ℕ) : ((_root_.qBinom q a b : ℤ) : ℂ) = _root_.qBinom Q a b := by
    simpa [Q, q] using (Int.castRingHom ℂ).map_qBinom q a b
  have hg_f1 (s : ℕ) (hs : s ≤ n) : ∑ u ∈ Finset.Icc s n, f₁ u * _root_.qBinom Q u s =
      ((_root_.qBinom q (n - M.rank) (n - s) * (q ^ m) ^ (n - s) : ℤ) : ℂ) := by
    let UFin := {U : Submodule F (Fin n → F) // Module.finrank F U = s}
    have hstep1 : ∑ u ∈ Finset.Icc s n, f₁ u * _root_.qBinom Q u s =
        ∑ H, bilinearBichar m n F M H * _root_.qBinom Q (n - H.rank) s := by
      simp_rw [f₁, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H _ ↦ ?_; simp only [Finset.sum_ite_eq, Finset.mem_Icc]
      by_cases hHs : s ≤ n - H.rank <;> [simp [hHs, Nat.sub_le n H.rank];
        simp [hHs, ← hcast_qZ, _root_.qBinom_eq_zero_of_lt q (by omega : n - H.rank < s)]]
    have hstep2 : ∑ U : UFin, ∑ H : bilinearKerSubgroup m n F U.1, bilinearBichar m n F M H.1 =
        ∑ H, bilinearBichar m n F M H * _root_.qBinom Q (n - H.rank) s := by
      simp_rw [fun U : UFin ↦ show (∑ H : bilinearKerSubgroup m n F U.1,
          bilinearBichar m n F M H.1) = ∑ H, if U.1 ≤ LinearMap.ker H.mulVecLin then
            bilinearBichar m n F M H else 0 by
          rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ bilinearKerSubgroup m n F U.1))
            (by simp) (bilinearBichar m n F M), Finset.sum_filter]
          exact Finset.sum_congr rfl fun H _ ↦ by simp [bilinearKerSubgroup]]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_filter_finrank_eq
        (· ≤ LinearMap.ker H.mulVecLin), Submodule.natCard_le_and_finrank_eq,
        finrank_ker_mulVecLin, Nat.card_eq_fintype_card (α := F), hcast_q]
    rw [hstep1, ← hstep2]
    simp_rw [fun U : UFin ↦ show (∑ H : bilinearKerSubgroup m n F U.1,
        bilinearBichar m n F M H.1) = if Submodule.span F (Set.range M.row) ≤ U.1 then
          (Fintype.card F : ℂ) ^ (m * (n - s)) else 0 by rw [sum_bilinearBichar_kerSubgroup, U.2],
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hdim_M : Module.finrank F (Submodule.span F (Set.range M.row)) = M.rank :=
      M.rank_eq_finrank_span_row.symm
    have hMr : M.rank ≤ n := by simpa using M.rank_le_card_width
    by_cases hMs : M.rank ≤ s
    · let heq : {U : Submodule F (Fin n → F) // Submodule.span F (Set.range M.row) ≤ U ∧
            Module.finrank F U = s} ≃ {U : Submodule F (Fin n → F) // Submodule.span F
            (Set.range M.row) ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F
              (Submodule.span F (Set.range M.row)) + (s - M.rank)} :=
        ⟨fun U ↦ ⟨U.1, U.2.1, le_top, by rw [U.2.2, hdim_M]; omega⟩,
         fun U ↦ ⟨U.1, U.2.1, by rw [U.2.2.2, hdim_M]; omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [card_filter_finrank_eq (Submodule.span F (Set.range M.row) ≤ ·), Nat.card_congr heq,
        Submodule.natCard_le_and_le_and_finrank_eq le_top (s - M.rank)]
      simp only [finrank_top, Module.finrank_fin_fun, hdim_M, Nat.card_eq_fintype_card (α := F)]
      rw [show s - M.rank = n - M.rank - (n - s) by omega,
        _root_.qBinom_symm (Fintype.card F) (by omega : n - s ≤ n - M.rank)]
      push_cast [q, pow_mul]; rw [hcast_q, ← hcast_qZ]
    · rw [Finset.filter_eq_empty_iff.mpr fun U _ hle ↦ by
          have := Submodule.finrank_mono hle; rw [hdim_M, U.2] at this; omega,
        Finset.card_empty, Nat.cast_zero, zero_mul,
        _root_.qBinom_eq_zero_of_lt q (by omega : n - M.rank < n - s), zero_mul, Int.cast_zero]
  have hg_f2 (s : ℕ) (hs : s ≤ n) : ∑ u ∈ Finset.Icc s n, f₂ u * _root_.qBinom Q u s =
      ((_root_.qBinom q (n - M.rank) (n - s) * (q ^ m) ^ (n - s) : ℤ) : ℂ) := by
    have hsub : ∑ u ∈ Finset.Icc s n, f₂ u * _root_.qBinom Q u s =
        ∑ u ∈ Finset.Icc 0 n, f₂ u * _root_.qBinom Q u s := Finset.sum_subset
      (Finset.Icc_subset_Icc_left (Nat.zero_le s)) fun u hu hus ↦ by
        simp only [Finset.mem_Icc] at hu hus
        rw [← hcast_qZ, _root_.qBinom_eq_zero_of_lt q (by omega), Int.cast_zero, mul_zero]
    have hsum_C : ∑ r' ∈ Finset.range (n + 1), ((_root_.qBinom q (n - r') s : ℤ) : ℂ) *
        ((delsarteMatrixP q (q ^ m) n M.rank r' : ℤ) : ℂ) =
        ((_root_.qBinom q (n - M.rank) (n - s) * (q ^ m) ^ (n - s) : ℤ) : ℂ) := by
      exact_mod_cast delsarteMatrixP_qBinom_sum q (q ^ m) M.rank hs
    rw [hsub, ← hsum_C]; exact Finset.sum_bij (fun u _ ↦ n - u)
      (fun _ hu ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hu; omega))
      (fun _ hu₁ _ hu₂ h ↦ by simp only [Finset.mem_Icc] at hu₁ hu₂; omega)
      (fun r' hr' ↦ ⟨n - r', Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩,
        by have := Finset.mem_range.mp hr'; omega⟩)
      fun u hu ↦ by simp only [f₂, ← hcast_qZ, Nat.sub_sub_self (Finset.mem_Icc.mp hu).2]; ring
  have heq := (qBinom_inversion Q n f₁ _ hg_f1 (n - r.val) (Nat.sub_le _ _)).trans
    (qBinom_inversion Q n f₂ _ hg_f2 (n - r.val) (Nat.sub_le _ _)).symm
  have hflt_eq : (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦
      bilinearFormsClass m n F H = r) = Finset.univ.filter (fun H : Matrix (Fin m) (Fin n) F ↦
        n - H.rank = n - r.val) := by
    ext H; have hH_le : H.rank ≤ n := by simpa using H.rank_le_card_width
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, bilinearFormsClass_val]
    omega
  dsimp only [f₁, f₂] at heq; rwa [Nat.sub_sub_self (by have := r.isLt; omega : r.val ≤ n),
    ← hflt_eq] at heq

/-- The primitive idempotent basis $(E_j)_{j = 0}^{\min(m, n)}$ of `bilinearFormsScheme m n F`. -/
@[expose] noncomputable def bilinearFormsIdempotent (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (j : Fin (min m n + 1)) :
    Matrix (Matrix (Fin m) (Fin n) F) (Matrix (Fin m) (Fin n) F) ℂ :=
  AssociationScheme.translationSchemeIdempotent (bilinearFormsClass m n F) (bilinearBichar m n F) j

/-- Definitional expansion of `bilinearFormsIdempotent`. -/
theorem bilinearFormsIdempotent_def (m n : ℕ) (F : Type*) [Field F] [Fintype F]
    (j : Fin (min m n + 1)) : bilinearFormsIdempotent m n F j =
    AssociationScheme.translationSchemeIdempotent (bilinearFormsClass m n F)
      (bilinearBichar m n F) j := rfl

/-- Formal self-duality and `delsarteMatrixP` eigenmatrix identification for
`bilinearFormsScheme m n F` when $n \le m$. -/
theorem isFormallySelfDual_bilinearFormsScheme {m n : ℕ} (hnm : n ≤ m) (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] :
    ∃ hBasis : (bilinearFormsScheme m n F).isAssociationScheme.IsPrimitiveIdempotentBasis
        (bilinearFormsScheme m n F).identityClass (bilinearFormsIdempotent m n F),
      hBasis.IsFormallySelfDual ∧
      (∀ k r : Fin (min m n + 1),
        AssociationScheme.firstEigenmatrix (bilinearFormsScheme m n F).adj
          (bilinearFormsIdempotent m n F) k r =
          ((AssociationScheme.delsarteMatrixP (Fintype.card F : ℤ)
            ((Fintype.card F : ℤ) ^ m) n k.val r.val : ℤ) : ℂ)) ∧
      (∀ r k : Fin (min m n + 1),
        AssociationScheme.secondEigenmatrix (bilinearFormsScheme m n F).adj
          (bilinearFormsIdempotent m n F) r k =
          ((AssociationScheme.delsarteMatrixP (Fintype.card F : ℤ)
            ((Fintype.card F : ℤ) ^ m) n r.val k.val : ℤ) : ℂ)) := by
  let P : Fin (min m n + 1) → Fin (min m n + 1) → ℂ := fun k r ↦
    ((delsarteMatrixP (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ m) n k.val r.val : ℤ) : ℂ)
  obtain ⟨_, hBasis, hFSD, hP, hQ⟩ :=
    isFormallySelfDual_translationScheme_of_bichar
      (bilinearFormsClass_eq_zero_iff m n F) (bilinearFormsClass_neg m n F)
      (bilinearFormsClass_surjective m n F) (bilinearBichar_zero_left m n F)
      (bilinearBichar_add_left m n F) (bilinearBichar_symm m n F) (bilinearBichar_nondeg m n F) P
      fun M r ↦ by
        simp [P, sum_bilinearBichar_filter_eq_delsarteMatrixP hnm F M r, bilinearFormsClass_val]
  unfold bilinearFormsScheme
  refine ⟨hBasis, hFSD, fun k r ↦ ?_, fun r k ↦ ?_⟩
  · simpa [bilinearFormsIdempotent_def, P] using congrFun (congrFun hP k) r
  · simpa [bilinearFormsIdempotent_def, P] using congrFun (congrFun hQ r) k

/-- **Delsarte–Gabidulin rank-metric Singleton bound** on $\mathrm{Bil}(m, n, F)$ for $n \le m$ and
$1 \le d \le n + 1$: every subset $C \subseteq M_{m \times n}(F)$ with minimum rank distance at
least $d$ satisfies $|C| \le |F|^{m (n + 1 - d)}$. -/
theorem bilinearFormsScheme_singletonBound {m n d : ℕ} (hnm : n ≤ m) (hd1 : 1 ≤ d)
    (hdn : d ≤ n + 1) (F : Type*) [Field F] [Fintype F]
    {C : Set (Matrix (Fin m) (Fin n) F)}
    (hdist : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → d ≤ (X - Y).rank) :
    (C.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (m * (n + 1 - d)) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [Set.ncard_empty, Nat.cast_zero]; positivity
  · by_cases hdn_eq : d = n + 1
    · have hsub : C.Subsingleton := fun X hX Y hY ↦ by
        by_contra hne; have hr := hdist X hX Y hY hne
        have hle : (X - Y).rank ≤ n := by simpa using (X - Y).rank_le_card_width
        omega
      rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsub hy hx⟩, Set.ncard_singleton,
        Nat.cast_one, hdn_eq, Nat.sub_self, mul_zero, pow_zero]
    · have hdn' : d ≤ n := by omega
      obtain ⟨hBasis, _, _, hQ⟩ := isFormallySelfDual_bilinearFormsScheme hnm F
      let qR : ℝ := (Fintype.card F : ℝ)
      let f : Fin (min m n + 1) → ℝ := fun j ↦ _root_.qBinom qR (n - j.val) (d - 1)
      have hf₀ : 0 < f 0 := qBinom_pos_of_nonneg (by positivity : 0 ≤ qR) (by omega : d - 1 ≤ n)
      have hf_eval (i : Fin (min m n + 1)) : (∑ j, (f j : ℂ) * secondEigenmatrix
          (bilinearFormsScheme m n F).adj (bilinearFormsIdempotent m n F) i j).re =
          _root_.qBinom qR (n - i.val) (n - (d - 1)) * qR ^ (m * (n - (d - 1))) := by
        rw [Complex.re_sum]
        trans ∑ j : Fin (min m n + 1),
            _root_.qBinom qR (n - j.val) (d - 1) * delsarteMatrixP qR (qR ^ m) n i.val j.val
        · exact Finset.sum_congr rfl fun j _ ↦ by
            have hmap : ((delsarteMatrixP (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ m) n
                i.val j.val : ℤ) : ℝ) = delsarteMatrixP qR (qR ^ m) n i.val j.val := by
              simpa [qR] using (Int.castRingHom ℝ).map_delsarteMatrixP (Fintype.card F : ℤ)
                ((Fintype.card F : ℤ) ^ m) n i.val j.val
            simp only [f, hQ i j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, hmap]
        · have hsum := delsarteMatrixP_qBinom_sum qR (qR ^ m) i.val (by omega : d - 1 ≤ n)
          rw [← pow_mul] at hsum; exact (Finset.sum_bij (fun j _ ↦ j.val)
            (fun j _ ↦ Finset.mem_range.mpr (by omega)) (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl).trans hsum
      have hbound := delsarte_linearProgramming_codeBound (bilinearFormsScheme m n F) hBasis
        (M := {i : Fin (min m n + 1) | d ≤ i.val}) ⟨⟨x, hx⟩, fun i hi0 hiM X hX Y hY hA ↦ by
          have hi_lt : i.val < d := Nat.lt_of_not_le fun h ↦ hiM h
          rw [bilinearFormsScheme_adj_apply] at hA
          have hrk : (Y - X).rank = i.val := by by_contra hne; simp [hne] at hA
          have := hdist Y hY X hX fun h ↦ by subst h; simp at hrk; exact hi0 (Fin.ext hrk.symm)
          omega⟩ (fCoeff := f) (fun j ↦ qBinom_nonneg_of_nonneg (by positivity : 0 ≤ qR)
            (n - j.val) (d - 1)) hf₀ fun i hi ↦ by
          rw [hf_eval i]; have hi' : d ≤ i.val := hi
          rw [_root_.qBinom_eq_zero_of_lt qR (by omega : n - i.val < n - (d - 1)), zero_mul]
      rw [bilinearFormsScheme_identityClass, hf_eval 0, Fin.val_zero, Nat.sub_zero,
        _root_.qBinom_symm qR (by omega : d - 1 ≤ n), show n - (d - 1) = n + 1 - d by omega]
        at hbound
      have hne0 : f 0 ≠ 0 := hf₀.ne'
      exact hbound.trans_eq (by dsimp [f, qR] at hne0 ⊢; field_simp [hne0])

/-! ### 5. Concrete Positive and Negative Witnesses -/

/-- Positive tightness witness for both the Delsarte LP Plotkin bound and Singleton bound:
the binary single-parity-check code of length $3$ has $|C| = 4$ and minimum distance $2$. -/
theorem witness_singleParityCheck_plotkin_singleton_tight :
    let C : Set (Fin 3 → ZMod 2) :=
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
    C.ncard = 4 ∧ Set.hammingMinDist C = 2 ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y) ∧
      (C.ncard : ℝ) = ((2 : ℝ) * 2) / ((2 : ℝ) * 2 - ((2 : ℝ) - 1) * 3) ∧
      (C.ncard : ℝ) = (2 : ℝ) ^ (3 - 2 + 1) := by
  have hcard : (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).ncard = 4 :=
    by have hnat := Module.natCard_eq_pow_finrank (K := ZMod 2)
         (V := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3))
       rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
         TauCeti.finrank_singleParityCheckCode] at hnat
       rwa [← Nat.card_coe_set_eq]
  have hmin : Set.hammingMinDist (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :
      Set (Fin 3 → ZMod 2)) = 2 :=
    TauCeti.hammingMinDist_singleParityCheckCode (by decide : 2 ≤ Fintype.card (Fin 3))
  refine ⟨hcard, hmin, fun x hx y hy hxy ↦ hmin.ge.trans (Set.hammingMinDist_le hx hy hxy),
    ?_, ?_⟩ <;> · rw [hcard]; norm_num

/-- Positive tightness witness for the Delsarte LP Hamming sphere-packing bound: the binary
repetition code of length $3$ is a perfect $1$-error-correcting code attaining
$|C| \cdot V_2(3, 1) = 2^3$. -/
theorem witness_repetitionCode_hammingSpherePacking_tight :
    let C : Set (Fin 3 → ZMod 2) :=
      (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
    C.ncard * TauCeti.hammingBallVolume 2 3 1 = 2 ^ 3 ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) := by
  have hperf := TauCeti.isPerfectCode_repetitionCode_fin_three_zmod_two
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (TauCeti.isMDS_repetitionCode (F := ZMod 2) (ι := Fin 3)).ne_bot
  have hmin := hperf.hammingMinDist_eq ⟨0, Submodule.zero_mem _, x, hx, hx0.symm⟩ (by decide)
  have hpack := (TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hperf).2
  simp only [Fintype.card_fin, ZMod.card] at hpack
  exact ⟨by rw [Set.ncard_def]; exact hpack, fun x hx y hy hxy ↦
    le_trans (by omega : 3 ≤ 2 * 1 + 1) (hmin ▸ Set.hammingMinDist_le hx hy hxy)⟩

/-- Positive tightness witness for `bilinearFormsScheme_singletonBound` on
$\mathrm{Bil}(2, 2, \mathbb{Z}/2\mathbb{Z})$: $\mathbb{F}_4 \subseteq M_2(\mathbb{Z}/2\mathbb{Z})$
attains $|C| = 4$. -/
theorem witness_bilinearForms_two_two_singleton_tight :
    ∃ C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → 2 ≤ (X - Y).rank) ∧
      (C.ncard : ℝ) = (Fintype.card (ZMod 2) : ℝ) ^ (2 * (2 - 2 + 1)) := by
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]
  let C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) := {0, 1, J, 1 + J}
  have hne : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ J ∧
      (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 + J ∧ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ J ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1 + J ∧ J ≠ 1 + J := by decide
  refine ⟨C, fun X hX Y hY hXY ↦ Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨Function.Embedding.refl (Fin 2), Function.Embedding.refl (Fin 2), ?_⟩,
    by rw [show C.ncard = 4 by simp [C, Set.ncard_insert_of_notMem, hne], ZMod.card]; norm_num⟩
  simp only [C, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
  rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hXY | decide

/-- Negative `¬ IsSchemeCode` witness: $\{00, 10\}$ in $H(2, 2)$ has Hamming distance $1$. -/
theorem witness_hamming_not_isSchemeCode :
    ¬ IsSchemeCode (0 : Fin 3) (hammingScheme 2 2 (by omega)).adj ({2} : Set (Fin 3))
      ({0, Pi.single (0 : Fin 2) (1 : ZMod 2)} : Set (Fin 2 → ZMod 2)) := fun ⟨_, hbad⟩ ↦
  hbad 1 (by decide) (by simp) 0 (Set.mem_insert _ _) (Pi.single 0 1) (Set.mem_insert_of_mem _ rfl)
    (by rw [hammingScheme_adj_apply, show hammingDist (0 : Fin 2 → ZMod 2)
      (Pi.single (0 : Fin 2) (1 : ZMod 2)) = 1 by decide]; simp)

/-- Negative boundary witness: for $q = 1$, $n = 1$, the weight-$1$ matrix of `hammingClass 1 1`
is zero, so `IsAssociationScheme` fails (justifying `2 ≤ q` in `hammingScheme`). -/
theorem witness_hamming_one_one_not_associationScheme :
    ¬ IsAssociationScheme (0 : Fin 2)
        (AssociationScheme.translationSchemeAdj (hammingClass 1 1)) := fun hA ↦
  hA.ne_zero (1 : Fin 2) <| by ext x y; rw [AssociationScheme.translationSchemeAdj_apply,
    Subsingleton.elim (y - x) 0, (hammingClass_eq_zero_iff 1 1 0).mpr rfl]; simp

end InformationTheory.LindbladGabidulinDelsarte
