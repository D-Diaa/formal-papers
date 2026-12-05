module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import PaperLib.RepresentationTheory.PadicGL.AntiDiagSymplectic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Tensor.External

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Primitives for Smooth Representations of $p$-adic $\mathrm{GL}_n$

Under standard Lean axioms, this module provides the core group-theoretic, analytic, topological,
and representation-theoretic primitives for $\mathrm{GL}_n(F)$ over a non-Archimedean local field
$F$, building directly on `Mathlib`, `TauCeti`, and `PaperLib`:

* Elementary $\mathrm{GL}_n$ isomorphisms, block-diagonal and upper-left embeddings
  (`embedBlockDiag`, `embedUpperLeft`), and the odd-dimensional symplectic embedding
  (`antiDiagSymplecticOdd`).
* Local-field topological group instances on $\mathrm{GL}_n(F)$, normalized determinant
  characters $\nu$ and $\nu^s$ (`nuChar`, `nuComplexChar`), and the symplectic affine group
  $\mathcal{A}(W_r) = \mathrm{Sp}_{2r}(F) \ltimes F^{2r}$ (`symplecticAffineGroup`).
* Two-block parabolic subgroups $P_{a,b}(R)$ (`twoBlockPartition`, `twoBlockParabolic`), their
  Levi projections (`twoBlockLeviProj`), unipotent radicals $U_{a,b}(R)$ (`twoBlockUnipotent`),
  subspace-stabilizer characterization, closedness, and square-root modular characters.
* Character representations, external tensor products, normalized smooth parabolic induction,
  $\nu^s$-twists, supercuspidality, generic and split unipotent characters (`genericUnipotentChar`,
  `splitSuperdiagSum`, `splitGenericChar`), Whittaker spaces, and $\mathrm{GL}_r(\mathcal{O}_F)$.

## Main definitions

* `PaperLib.ZelevinskyLanglands.gl1MulEquivUnits`, `glCastEquiv`, `diagUnit`, `embedBlockDiag`,
  `embedUpperLeft`, `antiDiagSymplecticOdd`.
* `PaperLib.ZelevinskyLanglands.nuChar`, `nuComplexChar`, `twoBlockPartition`,
  `twoBlockParabolic`, `twoBlockLeviProj`, `twoBlockUnipotent`, `twoBlockModularSqrtUnit`.
* `PaperLib.ZelevinskyLanglands.charRep`, `extTensor`, `parabolicInd`, `nuTwist`,
  `nuTwistEquivOfEquiv`, `IsSupercuspidal`, `genericUnipotentChar`, `splitSuperdiagSum`,
  `splitGenericChar`, `WhittakerSpace`, `IsGeneric`, `glIntCompactSubgroup`,
  `symplecticAffineGroup`.

## Main results

* `PaperLib.ZelevinskyLanglands.isLocallyConstant_nuChar`, `continuous_nuChar`,
  `isOpen_ker_nuComplexChar`, `mem_twoBlockParabolic_iff`, `mem_twoBlockParabolic_iff_of_field`,
  `isClosed_twoBlockParabolic`, `twoBlockLeviProj_surjective`,
  `twoBlockParabolic_eq_stabilizer_span`.
* `PaperLib.ZelevinskyLanglands.splitSuperdiagSum_mul`,
  `splitGenericChar_eq_one_of_mem_twoBlockUnipotent`, `embedBlockDiag_mem_maxUnipotent`,
  `splitGenericChar_embedBlockDiag`.
* `PaperLib.ZelevinskyLanglands.isIrreducible_charRep`, `isSmooth_parabolicInd`,
  `IsSmooth.nuTwist`, `IsIrreducible.nuTwist`, `isSupercuspidal_iff_jacquet_eq_zero`,
  `isOpen_glIntCompactSubgroup`, `isCompact_glIntCompactSubgroup`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive $p$-adic groups. I*,
  Ann. Sci. Éc. Norm. Supér. **10** (1977), 441–472, `doi:10.24033/asens.1333`.
* A. V. Zelevinsky, *Induced representations of reductive $p$-adic groups. II. On irreducible
  representations of $\mathrm{GL}(n)$*, Ann. Sci. Éc. Norm. Supér. **13** (1980), 165–210,
  `doi:10.24033/asens.1379`.
* M. J. Heumos and S. Rallis, *Symplectic-Whittaker models for $\mathrm{Gl}_n$*, Pacific J. Math.
  **146** (1990), 247–279, `doi:10.2140/pjm.1990.146.247`.
* D. Bump, *Automorphic Forms and Representations*, Cambridge Univ. Press, 1997,
  `doi:10.1017/cbo9780511609572`.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Springer-Verlag, 2006, `doi:10.1007/3-540-31511-x`.
-/

public section

open Matrix ValuativeRel TauCeti
open scoped NNReal Topology TensorProduct

namespace PaperLib.ZelevinskyLanglands

universe u

/-! ### Section 1: Elementary $\mathrm{GL}_n$ Equivalences, Diagonal Units, and Embeddings -/

section ElementaryGL

/-- Canonical isomorphism $\mathrm{GL}_1(R) \simeq R^\times$ reading off the $(0, 0)$ entry. -/
@[expose] def gl1MulEquivUnits (R : Type*) [CommRing R] : GL (Fin 1) R ≃* Rˣ where
  toFun g :=
    { val := g.val 0 0, inv := g.inv 0 0
      val_inv := by simpa [Matrix.mul_apply] using congrFun (congrFun g.val_inv 0) 0
      inv_val := by simpa [Matrix.mul_apply] using congrFun (congrFun g.inv_val 0) 0 }
  invFun a :=
    { val := Matrix.of fun _ _ ↦ (a : R), inv := Matrix.of fun _ _ ↦ ((a⁻¹ : Rˣ) : R)
      val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
  left_inv g := Units.ext <| by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext <| by
    change (g₁.val * g₂.val) 0 0 = g₁.val 0 0 * g₂.val 0 0; simp [Matrix.mul_apply]

variable {R : Type*} [CommRing R]

/-- Value of `gl1MulEquivUnits` on a matrix in $\mathrm{GL}_1(R)$. -/
@[simp, grind =] theorem gl1MulEquivUnits_apply (g : GL (Fin 1) R) :
    (gl1MulEquivUnits R g : R) = g.val 0 0 := rfl

/-- Underlying matrix of `(gl1MulEquivUnits R).symm a`. -/
@[simp, grind =] theorem gl1MulEquivUnits_symm_val (a : Rˣ) :
    ((gl1MulEquivUnits R).symm a).val = Matrix.of fun _ _ ↦ (a : R) := rfl

/-- Reindexing isomorphism $\mathrm{GL}_m(R) \simeq \mathrm{GL}_n(R)$ along $m = n$. -/
@[expose] def glCastEquiv {m n : ℕ} (h : m = n) : GL (Fin m) R ≃* GL (Fin n) R :=
  Units.mapEquiv (Matrix.reindexRingEquiv R (finCongr h)).toMulEquiv

/-- Underlying matrix of `glCastEquiv h g`. -/
@[simp, grind =] theorem glCastEquiv_val {m n : ℕ} (h : m = n) (g : GL (Fin m) R) :
    (glCastEquiv h g).val = g.val.submatrix (finCongr h).symm (finCongr h).symm := rfl

/-- Reindexing along a reflexive equality $n = n$ is the identity on $\mathrm{GL}_n(R)$. -/
@[simp, grind =] theorem glCastEquiv_rfl {n : ℕ} (h : n = n) (g : GL (Fin n) R) :
    glCastEquiv h g = g := Units.ext <| by ext i j; rfl

/-- Diagonal matrix in $\mathrm{GL}_n(R)$ with unit diagonal entries `d : Fin n → Rˣ`. -/
@[expose] def diagUnit {n : ℕ} (d : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i ↦ (d i : R)
  inv := Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

/-- Underlying matrix of `diagUnit d`. -/
@[simp, grind =] theorem diagUnit_val {n : ℕ} (d : Fin n → Rˣ) :
    (diagUnit d).val = Matrix.diagonal fun i ↦ (d i : R) := rfl

/-- Determinant of `diagUnit d` as a product of its diagonal units. -/
@[simp, grind =] theorem det_diagUnit {n : ℕ} (d : Fin n → Rˣ) :
    (diagUnit d).det = ∏ i : Fin n, d i := Units.ext <| by
  change (Matrix.diagonal fun i ↦ (d i : R)).det = Units.coeHom R (∏ i : Fin n, d i)
  rw [Matrix.det_diagonal, map_prod]; rfl

/-- Block-diagonal embedding $\mathrm{GL}_a(R) \times \mathrm{GL}_b(R) \to \mathrm{GL}_{a+b}(R)$
sending $(A, B) \mapsto \mathrm{diag}(A, B)$. -/
@[expose] def embedBlockDiag (a b : ℕ) :
    GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R where
  toFun p :=
    { val := (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      inv := (Matrix.fromBlocks p.1.inv 0 0 p.2.inv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      val_inv := by
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  map_one' := Units.ext <| by
    change (Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) R) 0 0
      (1 : Matrix (Fin b) (Fin b) R)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' p q := Units.ext <| by
    change (Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm =
      (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (Matrix.fromBlocks q.1.val 0 0 q.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp

/-- Defining matrix formula for `embedBlockDiag`. -/
lemma embedBlockDiag_def (a b : ℕ) (p : GL (Fin a) R × GL (Fin b) R) :
    (embedBlockDiag a b p).val =
      (Matrix.fromBlocks p.1.val 0 0 p.2.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Entrywise evaluation of `embedBlockDiag a b p`. -/
@[simp, grind =] lemma embedBlockDiag_apply {a b : ℕ} (p : GL (Fin a) R × GL (Fin b) R)
    (i j : Fin (a + b)) :
    (embedBlockDiag a b p).val i j =
      if hi : i.1 < a then
        if hj : j.1 < a then p.1.val ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if _hj : j.1 < a then 0
        else p.2.val ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩ := by
  have hsymm : ∀ k : Fin (a + b),
      (∀ hk : k.1 < a, finSumFinEquiv.symm k = Sum.inl ⟨k.1, hk⟩) ∧
      (∀ hk : ¬ k.1 < a, finSumFinEquiv.symm k = Sum.inr ⟨k.1 - a, by omega⟩) :=
    fun k ↦ ⟨fun _ ↦ finSumFinEquiv.injective (by simp),
      fun _ ↦ finSumFinEquiv.injective (by simp [Fin.ext_iff]; omega)⟩
  rw [embedBlockDiag_def, Matrix.submatrix_apply]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · rw [(hsymm i).1 hi, (hsymm j).1 hj]; simp [hi, hj]
  · rw [(hsymm i).1 hi, (hsymm j).2 hj]; simp [hi, hj]
  · rw [(hsymm i).2 hi, (hsymm j).1 hj]; simp [hi, hj]
  · rw [(hsymm i).2 hi, (hsymm j).2 hj]; simp [hi, hj]

/-- Upper-left block embedding $\mathrm{GL}_r(R) \to \mathrm{GL}_{r+1}(R)$ sending
$g \mapsto \mathrm{diag}(g, 1)$. -/
@[expose] def embedUpperLeft (r : ℕ) : GL (Fin r) R →* GL (Fin (r + 1)) R :=
  (embedBlockDiag r 1).comp (MonoidHom.inl (GL (Fin r) R) (GL (Fin 1) R))

/-- Defining formula for `embedUpperLeft`. -/
lemma embedUpperLeft_def (r : ℕ) (g : GL (Fin r) R) :
    embedUpperLeft r g = embedBlockDiag r 1 (g, 1) := rfl

/-- Evaluation of `embedUpperLeft r g`. -/
@[simp, grind =] lemma embedUpperLeft_apply {r : ℕ} (g : GL (Fin r) R) :
    embedUpperLeft r g = embedBlockDiag r 1 (g, 1) := rfl

/-- The odd-model symplectic subgroup $\mathrm{Sp}_{2n}(R) \le \mathrm{GL}_{2n+1}(R)$ obtained
as the image of `PadicGL.antiDiagSymplectic R n` under $g \mapsto \mathrm{diag}(g, 1)$. -/
@[expose] def antiDiagSymplecticOdd (R : Type*) [CommRing R] (n : ℕ) :
    Subgroup (GL (Fin (2 * n + 1)) R) :=
  (PadicGL.antiDiagSymplectic R n).map (embedUpperLeft (R := R) (2 * n))

/-- Defining formula for `antiDiagSymplecticOdd`. -/
lemma antiDiagSymplecticOdd_def (R : Type*) [CommRing R] (n : ℕ) :
    antiDiagSymplecticOdd R n =
      (PadicGL.antiDiagSymplectic R n).map (embedUpperLeft (2 * n)) := rfl

/-- Membership characterization for `antiDiagSymplecticOdd R n`. -/
@[grind =] lemma mem_antiDiagSymplecticOdd_iff (R : Type*) [CommRing R] {n : ℕ}
    {g : GL (Fin (2 * n + 1)) R} :
    g ∈ antiDiagSymplecticOdd R n ↔
      ∃ h ∈ PadicGL.antiDiagSymplectic R n, embedUpperLeft (2 * n) h = g := Iff.rfl

end ElementaryGL

/-! ### Section 2: Local-Field Topology and Normalized Determinant Characters -/

section NormalizedDetChars

section GLTopology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Over a non-Archimedean local field $F$, $\mathrm{GL}_n(F)$ is Hausdorff. -/
scoped instance instT2SpaceGL (n : ℕ) : T2Space (GL (Fin n) F) := inferInstance

/-- Over a non-Archimedean local field $F$, $\mathrm{GL}_n(F)$ is locally compact. -/
scoped instance instLocallyCompactSpaceGL (n : ℕ) : LocallyCompactSpace (GL (Fin n) F) := by
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

/-- Over a non-Archimedean local field $F$, $\mathrm{GL}_n(F)$ is second countable. -/
scoped instance instSecondCountableTopologyGL (n : ℕ) :
    SecondCountableTopology (GL (Fin n) F) := by
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
end GLTopology

private lemma mem_integer_iff_valuation_le_one {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : F) :
    x ∈ 𝒪[F] ↔ valuation F x ≤ 1 := by
  rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one,
    show (1 : ℚ≥0) = TauCeti.normalizedAbsoluteValue F 1 from (map_one _).symm,
    TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff, map_one]

private lemma isOpen_valuation_eq_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : IsOpen {x : F | valuation F x = 1} := by
  have hO : IsOpen (𝒪[F] : Set F) := Valuation.isOpen_integer
  have hM : IsOpen {x : F | valuation F x < 1} := by
    obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
    have hmul : IsOpen ((fun x : F ↦ (π : F)⁻¹ * x) ⁻¹' (𝒪[F] : Set F)) :=
      hO.preimage (continuous_const.mul continuous_id)
    convert hmul using 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe]
    by_cases hx : x = 0
    · subst hx; simp
    · have hmul0 : (π : F)⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero π)) hx
      rw [show (π : F)⁻¹ * x = (Units.mk0 ((π : F)⁻¹ * x) hmul0 : F) from rfl,
        TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        show Units.mk0 ((π : F)⁻¹ * x) hmul0 = π⁻¹ * Units.mk0 x hx from Units.ext (by simp),
        map_mul, map_inv, toAdd_mul, toAdd_inv, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]
      have hq : (1 : ℚ≥0) < (Nat.card 𝓀[F] : ℚ≥0) := by
        exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
      have hval : valuation F x < 1 ↔
          0 < (TauCeti.normalizedValuation F (Units.mk0 x hx)).toAdd := by
        rw [← TauCeti.normalizedAbsoluteValue_lt_one_iff,
          TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx,
          ← zpow_zero (Nat.card 𝓀[F] : ℚ≥0), zpow_lt_zpow_iff_right₀ hq]; omega
      rw [hval]; omega
  have hU : {x : F | valuation F x = 1} = (𝒪[F] : Set F) \ {x : F | valuation F x < 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe,
      mem_integer_iff_valuation_le_one]
    exact ⟨fun hx ↦ ⟨le_of_eq hx, not_lt_of_ge (le_of_eq hx.symm)⟩,
      fun ⟨hle, hlt⟩ ↦ le_antisymm hle (le_of_not_gt hlt)⟩
  rw [hU]
  let H : AddSubgroup F :=
    { carrier := {x : F | valuation F x < 1}, zero_mem' := by simp, neg_mem' := by simp
      add_mem' := fun hx hy ↦
        lt_of_le_of_lt (Valuation.map_add_le_max' (valuation F) _ _) (max_lt hx hy) }
  exact hO.sdiff (H.isClosed_of_isOpen hM)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Normalized determinant character $\nu(g) = |\det g|_F \in \mathbb{R}_{\ge 0}$ on
$\mathrm{GL}_n(F)$. -/
@[expose] noncomputable def nuChar (n : ℕ) : GL (Fin n) F →* ℝ≥0 where
  toFun g := ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change ((TauCeti.normalizedAbsoluteValue F ((g₁ * g₂).det : F) : ℚ≥0) : ℝ≥0) = _
    rw [map_mul, Units.val_mul, map_mul, NNRat.cast_mul]

/-- Unapplied formula for `nuChar F n`. -/
theorem nuChar_def (n : ℕ) : (nuChar F n : GL (Fin n) F → ℝ≥0) =
    fun g ↦ ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0) := rfl

variable {F} in
/-- Evaluation of `nuChar F n` at `g : GL (Fin n) F`. -/
@[simp, grind =] theorem nuChar_apply {n : ℕ} (g : GL (Fin n) F) :
    nuChar F n g = ((TauCeti.normalizedAbsoluteValue F (g.det : F) : ℚ≥0) : ℝ≥0) := rfl

variable {F} in
/-- `nuChar F n g` is strictly positive for every `g : GL (Fin n) F`. -/
theorem nuChar_pos {n : ℕ} (g : GL (Fin n) F) : 0 < nuChar F n g := by
  rw [nuChar_apply]; exact_mod_cast (TauCeti.normalizedAbsoluteValue F).pos (Units.ne_zero g.det)

private lemma isOpen_ker_nuChar (n : ℕ) : IsOpen ((nuChar F n).ker : Set (GL (Fin n) F)) := by
  have heq : ((nuChar F n).ker : Set (GL (Fin n) F)) =
      (fun g : GL (Fin n) F ↦ (g.det : F)) ⁻¹' {x : F | valuation F x = 1} := by
    ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, nuChar_apply, Set.mem_preimage,
      Set.mem_ofPred_eq, ← TauCeti.normalizedAbsoluteValue_eq_one_iff]
    exact_mod_cast Iff.rfl
  rw [heq]; exact (isOpen_valuation_eq_one F).preimage
    (Units.continuous_val (M := Matrix (Fin n) (Fin n) F)).matrix_det

/-- `nuChar F n` is locally constant on $\mathrm{GL}_n(F)$. -/
theorem isLocallyConstant_nuChar (n : ℕ) : IsLocallyConstant (nuChar F n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen := (isOpen_ker_nuChar F n).preimage
    (continuous_const.mul continuous_id : Continuous fun x : GL (Fin n) F ↦ g⁻¹ * x)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun x hx ↦ ?_
  have hker : nuChar F n (g⁻¹ * x) = 1 := hx
  calc nuChar F n x = nuChar F n (g * (g⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = nuChar F n g * nuChar F n (g⁻¹ * x) := map_mul _ _ _
    _ = nuChar F n g := by rw [hker, mul_one]

/-- `nuChar F n` is continuous on $\mathrm{GL}_n(F)$. -/
@[fun_prop] theorem continuous_nuChar (n : ℕ) : Continuous (nuChar F n) :=
  (isLocallyConstant_nuChar F n).continuous

/-- Complex power $\nu^s(g) = |\det g|_F^s \in \mathbb{C}^\times$. -/
@[expose] noncomputable def nuComplexChar (n : ℕ) (s : ℂ) : GL (Fin n) F →* ℂˣ where
  toFun g := Units.mk0 (((nuChar F n g : ℝ) : ℂ) ^ s) <| by
    rw [Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (NNReal.coe_pos.mpr (nuChar_pos g))))]
    exact Complex.exp_ne_zero _
  map_one' := Units.ext <| by simp
  map_mul' g₁ g₂ := Units.ext <| by
    change (((nuChar F n (g₁ * g₂) : ℝ) : ℂ) ^ s) =
      (((nuChar F n g₁ : ℝ) : ℂ) ^ s) * (((nuChar F n g₂ : ℝ) : ℂ) ^ s)
    rw [map_mul, NNReal.coe_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) s

variable {F} in
/-- Coercion of `nuComplexChar F n s g` to $\mathbb{C}$. -/
@[simp, grind =] theorem coe_nuComplexChar {n : ℕ} (s : ℂ) (g : GL (Fin n) F) :
    (nuComplexChar F n s g : ℂ) = ((nuChar F n g : ℝ) : ℂ) ^ s := rfl

variable {F} in
/-- For real $r$, `nuComplexChar F n (r : ℂ) g` coincides with the real power $|\det g|_F^r$. -/
theorem coe_nuComplexChar_ofReal {n : ℕ} (r : ℝ) (g : GL (Fin n) F) :
    (nuComplexChar F n (r : ℂ) g : ℂ) = (((nuChar F n g : ℝ) ^ r : ℝ) : ℂ) := by
  rw [coe_nuComplexChar, Complex.ofReal_cpow (NNReal.coe_nonneg _)]

variable {F} in
/-- At exponent $0$, `nuComplexChar F n 0` is the trivial character. -/
@[simp, grind =] theorem nuComplexChar_zero {n : ℕ} : nuComplexChar F n 0 = 1 :=
  MonoidHom.ext fun g ↦ Units.ext <| by simp [coe_nuComplexChar]

variable {F} in
/-- Additivity of `nuComplexChar` in the complex exponent. -/
theorem nuComplexChar_add {n : ℕ} (s t : ℂ) :
    nuComplexChar F n (s + t) = nuComplexChar F n s * nuComplexChar F n t :=
  MonoidHom.ext fun g ↦ Units.ext <| by
    simp only [coe_nuComplexChar, MonoidHom.mul_apply, Units.val_mul]
    exact Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (NNReal.coe_pos.mpr (nuChar_pos g))))

variable {F} in
/-- Negating the complex exponent inverts `nuComplexChar`. -/
theorem nuComplexChar_neg {n : ℕ} (s : ℂ) :
    nuComplexChar F n (-s) = (nuComplexChar F n s)⁻¹ :=
  MonoidHom.ext fun g ↦ eq_inv_of_mul_eq_one_left <| by
    rw [← MonoidHom.mul_apply, ← nuComplexChar_add, neg_add_cancel, nuComplexChar_zero]; rfl

/-- The kernel of `nuComplexChar F n s` is open in $\mathrm{GL}_n(F)$. -/
theorem isOpen_ker_nuComplexChar (n : ℕ) (s : ℂ) :
    IsOpen ((nuComplexChar F n s).ker : Set (GL (Fin n) F)) := by
  let U : OpenSubgroup (GL (Fin n) F) := ⟨(nuChar F n).ker, isOpen_ker_nuChar F n⟩
  refine (nuComplexChar F n s).ker.isOpen_of_openSubgroup (U := U) fun g hg ↦ Units.ext ?_
  have h1 : nuChar F n g = 1 := hg; simp [coe_nuComplexChar, h1]
end NormalizedDetChars

/-! ### Section 3: Two-Block Parabolic Subgroups, Levi Projections, and Modular Character -/

section TwoBlockParabolic
/-- Two-block partition of `Fin (a + b)` sending indices $< a$ to $0$ and $\ge a$ to $1$. -/
@[expose] def twoBlockPartition (a b : ℕ) : AutomorphicForm.ParabolicBlockPartition (a + b) :=
  ⟨2, fun i ↦ if i.val < a then 0 else 1⟩

/-- Defining formula for `twoBlockPartition`. -/
lemma twoBlockPartition_def (a b : ℕ) :
    twoBlockPartition a b = ⟨2, fun i ↦ if i.val < a then 0 else 1⟩ := rfl

/-- Block index value of `twoBlockPartition a b` at `i : Fin (a + b)`. -/
@[simp, grind =] lemma twoBlockPartition_blockOf_val (a b : ℕ) (i : Fin (a + b)) :
    ((twoBlockPartition a b).blockOf i).val = if i.val < a then 0 else 1 := by
  change (if i.val < a then (0 : Fin 2) else 1).val = _; split_ifs <;> rfl

private lemma twoBlockPartition_lt_iff {a b : ℕ} (i j : Fin (a + b)) :
    (twoBlockPartition a b).blockOf j < (twoBlockPartition a b).blockOf i ↔
      a ≤ i.val ∧ j.val < a := by
  dsimp only [twoBlockPartition]; split_ifs with hj hi hi <;> omega

/-- Standard two-block upper parabolic subgroup $P_{a, b}(R) \le \mathrm{GL}_{a + b}(R)$. -/
@[expose] def twoBlockParabolic (R : Type*) [CommRing R] (a b : ℕ) :
    Subgroup (GL (Fin (a + b)) R) :=
  AutomorphicForm.blockParabolicSubgroup (twoBlockPartition a b) R

/-- Defining formula for `twoBlockParabolic`. -/
lemma twoBlockParabolic_def (R : Type*) [CommRing R] (a b : ℕ) :
    twoBlockParabolic R a b = AutomorphicForm.blockParabolicSubgroup (twoBlockPartition a b) R :=
  rfl

/-- Membership characterization for `twoBlockParabolic R a b` over a commutative ring. -/
theorem mem_twoBlockParabolic_iff {R : Type*} [CommRing R] {a b : ℕ}
    {g : GL (Fin (a + b)) R} :
    g ∈ twoBlockParabolic R a b ↔
      (∀ i j : Fin (a + b), a ≤ i.val → j.val < a → g.val i j = 0) ∧
      (∀ i j : Fin (a + b), a ≤ i.val → j.val < a → (g⁻¹).val i j = 0) := by
  rw [twoBlockParabolic, AutomorphicForm.mem_blockParabolicSubgroup_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun i j hi hj ↦ h1 i j ((twoBlockPartition_lt_iff i j).mpr ⟨hi, hj⟩),
       fun i j hi hj ↦ h2 i j ((twoBlockPartition_lt_iff i j).mpr ⟨hi, hj⟩)⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨fun i j hij ↦ let ⟨hi, hj⟩ := (twoBlockPartition_lt_iff i j).mp hij; h1 i j hi hj,
       fun i j hij ↦ let ⟨hi, hj⟩ := (twoBlockPartition_lt_iff i j).mp hij; h2 i j hi hj⟩⟩

/-- Over a field $F$, membership in `twoBlockParabolic F a b` depends only on vanishing of the
lower-left $b \times a$ block of $g$. -/
theorem mem_twoBlockParabolic_iff_of_field {F : Type*} [Field F] {a b : ℕ}
    {g : GL (Fin (a + b)) F} :
    g ∈ twoBlockParabolic F a b ↔
      ∀ i j : Fin (a + b), a ≤ i.val → j.val < a → g.val i j = 0 := by
  rw [mem_twoBlockParabolic_iff]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  let A : Matrix (Fin a) (Fin a) F := g.val.submatrix (Fin.castAdd b) (Fin.castAdd b)
  let B : Matrix (Fin a) (Fin b) F := g.val.submatrix (Fin.castAdd b) (Fin.natAdd a)
  let D : Matrix (Fin b) (Fin b) F := g.val.submatrix (Fin.natAdd a) (Fin.natAdd a)
  have hM : g.val.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B 0 D := by
    ext i j; rcases i with i | i <;> rcases j with j | j
    · simp [A, finSumFinEquiv_apply_left]
    · simp [B, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · simpa [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left] using
        h1 (Fin.natAdd a i) (Fin.castAdd b j) (by simp) (by simp)
    · simp [D, finSumFinEquiv_apply_right]
  have hdet : A.det * D.det ≠ 0 := by
    rw [← Matrix.det_fromBlocks_zero₂₁ A B D, ← hM, Matrix.det_submatrix_equiv_self]
    exact Units.ne_zero g.det
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet)
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)
  let M' : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) F :=
    Matrix.fromBlocks A⁻¹ (-A⁻¹ * B * D⁻¹) 0 D⁻¹
  have hmul : Matrix.fromBlocks A B 0 D * M' = 1 := by
    simp only [M', Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ hA, Matrix.mul_nonsing_inv _ hD, ← Matrix.fromBlocks_one]
    congr 1
    calc A * (-A⁻¹ * B * D⁻¹) + B * D⁻¹ = -(A * A⁻¹) * B * D⁻¹ + B * D⁻¹ := by
          simp [Matrix.mul_assoc]
      _ = -(1 : Matrix (Fin a) (Fin a) F) * B * D⁻¹ + B * D⁻¹ := by rw [Matrix.mul_nonsing_inv _ hA]
      _ = 0 := by simp [Matrix.neg_mul, Matrix.one_mul]
  have hinv_eq : (g⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv = M' := by
    have hlg : (g⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv *
        (g.val.submatrix finSumFinEquiv finSumFinEquiv) = 1 := by
      rw [Matrix.submatrix_mul_equiv (g⁻¹).val g.val finSumFinEquiv finSumFinEquiv
        finSumFinEquiv, show (g⁻¹).val * g.val = 1 from g.inv_val, Matrix.submatrix_one_equiv]
    calc (g⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv
        = ((g⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv *
            Matrix.fromBlocks A B 0 D) * M' := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
      _ = M' := by rw [← hM, hlg, Matrix.one_mul]
  intro i j hi hj
  let i' : Fin b := ⟨i.val - a, by omega⟩; let j' : Fin a := ⟨j.val, hj⟩
  have hi_eq : finSumFinEquiv (Sum.inr i') = i := by
    ext; simp [finSumFinEquiv_apply_right, i']; omega
  have hj_eq : finSumFinEquiv (Sum.inl j') = j := by ext; simp [finSumFinEquiv_apply_left, j']
  rw [← hi_eq, ← hj_eq]
  simpa [Matrix.submatrix_apply, M', Matrix.fromBlocks_apply₂₁] using
    congrFun (congrFun hinv_eq (Sum.inr i')) (Sum.inl j')

lemma twoBlock_mul_upperLeft {R : Type*} [CommRing R] {a b : ℕ}
    {M₁ M₂ : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h₂ : ∀ i j : Fin (a + b), a ≤ i.val → j.val < a → M₂ i j = 0) :
    (M₁ * M₂).submatrix (Fin.castAdd b) (Fin.castAdd b) =
      M₁.submatrix (Fin.castAdd b) (Fin.castAdd b) *
        M₂.submatrix (Fin.castAdd b) (Fin.castAdd b) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hzero : ∑ k : Fin b, M₁ (Fin.castAdd b i) (finSumFinEquiv (Sum.inr k)) *
      M₂ (finSumFinEquiv (Sum.inr k)) (Fin.castAdd b j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [h₂ _ _ (by simp [finSumFinEquiv_apply_right]) (by simp), mul_zero]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [finSumFinEquiv_apply_left]

lemma twoBlock_mul_lowerRight {R : Type*} [CommRing R] {a b : ℕ}
    {M₁ M₂ : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h₁ : ∀ i j : Fin (a + b), a ≤ i.val → j.val < a → M₁ i j = 0) :
    (M₁ * M₂).submatrix (Fin.natAdd a) (Fin.natAdd a) =
      M₁.submatrix (Fin.natAdd a) (Fin.natAdd a) *
        M₂.submatrix (Fin.natAdd a) (Fin.natAdd a) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hzero : ∑ k : Fin a, M₁ (Fin.natAdd a i) (finSumFinEquiv (Sum.inl k)) *
      M₂ (finSumFinEquiv (Sum.inl k)) (Fin.natAdd a j) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [h₁ _ _ (by simp) (by simp [finSumFinEquiv_apply_left]), zero_mul]
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [finSumFinEquiv_apply_right]

/-- Levi projection $P_{a, b}(R) \to \mathrm{GL}_a(R) \times \mathrm{GL}_b(R)$ extracting the
two diagonal blocks. -/
@[expose] def twoBlockLeviProj (R : Type*) [CommRing R] (a b : ℕ) :
    twoBlockParabolic R a b →* GL (Fin a) R × GL (Fin b) R where
  toFun p :=
    have hp := mem_twoBlockParabolic_iff.mp p.2
    ( { val := p.1.val.submatrix (Fin.castAdd b) (Fin.castAdd b)
        inv := (p.1⁻¹).val.submatrix (Fin.castAdd b) (Fin.castAdd b)
        val_inv := by
          rw [← twoBlock_mul_upperLeft hp.2, show p.1.val * (p.1⁻¹).val = 1 from p.1.val_inv]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff]
        inv_val := by
          rw [← twoBlock_mul_upperLeft hp.1, show (p.1⁻¹).val * p.1.val = 1 from p.1.inv_val]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff] },
      { val := p.1.val.submatrix (Fin.natAdd a) (Fin.natAdd a)
        inv := (p.1⁻¹).val.submatrix (Fin.natAdd a) (Fin.natAdd a)
        val_inv := by
          rw [← twoBlock_mul_lowerRight hp.1, show p.1.val * (p.1⁻¹).val = 1 from p.1.val_inv]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff]
        inv_val := by
          rw [← twoBlock_mul_lowerRight hp.2, show (p.1⁻¹).val * p.1.val = 1 from p.1.inv_val]
          ext i j; simp [Matrix.one_apply, Fin.ext_iff] } )
  map_one' := Prod.ext (Units.ext <| by ext i j; simp [Matrix.one_apply, Fin.ext_iff])
    (Units.ext <| by ext i j; simp [Matrix.one_apply, Fin.ext_iff])
  map_mul' p₁ p₂ := Prod.ext
    (Units.ext <| twoBlock_mul_upperLeft (mem_twoBlockParabolic_iff.mp p₂.2).1)
    (Units.ext <| twoBlock_mul_lowerRight (mem_twoBlockParabolic_iff.mp p₁.2).1)

/-- Defining block matrix formulas for `twoBlockLeviProj`. -/
lemma twoBlockLeviProj_def (R : Type*) [CommRing R] {a b : ℕ} (p : twoBlockParabolic R a b) :
    (twoBlockLeviProj R a b p).1.val = p.1.val.submatrix (Fin.castAdd b) (Fin.castAdd b) ∧
    (twoBlockLeviProj R a b p).2.val = p.1.val.submatrix (Fin.natAdd a) (Fin.natAdd a) :=
  ⟨rfl, rfl⟩

/-- Entries of the first ($\mathrm{GL}_a$) block of `twoBlockLeviProj`. -/
@[simp, grind =] theorem twoBlockLeviProj_fst_apply (R : Type*) [CommRing R] {a b : ℕ}
    (p : twoBlockParabolic R a b) (i j : Fin a) :
    (twoBlockLeviProj R a b p).1.val i j = p.1.val (Fin.castAdd b i) (Fin.castAdd b j) := by rfl

/-- Entries of the second ($\mathrm{GL}_b$) block of `twoBlockLeviProj`. -/
@[simp, grind =] theorem twoBlockLeviProj_snd_apply (R : Type*) [CommRing R] {a b : ℕ}
    (p : twoBlockParabolic R a b) (i j : Fin b) :
    (twoBlockLeviProj R a b p).2.val i j = p.1.val (Fin.natAdd a i) (Fin.natAdd a j) := by rfl

/-- The unipotent radical $U_{a,b}(R) = \ker(\mathrm{twoBlockLeviProj}) \le \mathrm{GL}_{a+b}(R)$
of the two-block parabolic $P_{a,b}(R)$. -/
@[expose] def twoBlockUnipotent (R : Type*) [CommRing R] (a b : ℕ) :
    Subgroup (GL (Fin (a + b)) R) :=
  (twoBlockLeviProj R a b).ker.map (twoBlockParabolic R a b).subtype

/-- Defining formula for `twoBlockUnipotent`. -/
lemma twoBlockUnipotent_def (R : Type*) [CommRing R] (a b : ℕ) :
    twoBlockUnipotent R a b = (twoBlockLeviProj R a b).ker.map (twoBlockParabolic R a b).subtype :=
  rfl

/-- Membership characterization for `twoBlockUnipotent R a b`. -/
@[grind =] lemma mem_twoBlockUnipotent_iff (R : Type*) [CommRing R] {a b : ℕ}
    {u : GL (Fin (a + b)) R} :
    u ∈ twoBlockUnipotent R a b ↔
      ∃ hu : u ∈ twoBlockParabolic R a b, twoBlockLeviProj R a b ⟨u, hu⟩ = 1 := by
  simp only [twoBlockUnipotent, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  exact ⟨fun ⟨⟨v, hv⟩, hker, hveq⟩ ↦ by subst hveq; exact ⟨hv, hker⟩,
    fun ⟨hu, hker⟩ ↦ ⟨⟨u, hu⟩, hker, rfl⟩⟩

/-- The two-block parabolic subgroup $P_{a,b}(R)$ is closed in $\mathrm{GL}_{a+b}(R)$. -/
theorem isClosed_twoBlockParabolic (R : Type*) [CommRing R] (a b : ℕ)
    [TopologicalSpace R] [T1Space R] :
    IsClosed ((twoBlockParabolic R a b : Subgroup (GL (Fin (a + b)) R)) :
      Set (GL (Fin (a + b)) R)) := by
  have hset : (twoBlockParabolic R a b : Set (GL (Fin (a + b)) R)) =
      (⋂ i : Fin (a + b), ⋂ j : Fin (a + b), ⋂ _ : a ≤ i.1, ⋂ _ : j.1 < a,
        (fun g : GL (Fin (a + b)) R ↦ g.val i j) ⁻¹' {0}) ∩
      (⋂ i : Fin (a + b), ⋂ j : Fin (a + b), ⋂ _ : a ≤ i.1, ⋂ _ : j.1 < a,
        (fun g : GL (Fin (a + b)) R ↦ g.inv i j) ⁻¹' {0}) := by
    ext g; simp only [SetLike.mem_coe, mem_twoBlockParabolic_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]; rfl
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val : Continuous fun g : GL (Fin (a + b)) R ↦ g.val))
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_coe_inv : Continuous fun g : GL (Fin (a + b)) R ↦ g.inv))

/-- The Levi projection $P_{a, b}(R) \to \mathrm{GL}_a(R) \times \mathrm{GL}_b(R)$ is
surjective. -/
theorem twoBlockLeviProj_surjective (R : Type*) [CommRing R] (a b : ℕ) :
    Function.Surjective (twoBlockLeviProj R a b) := by
  rintro ⟨g₁, g₂⟩
  let g : GL (Fin (a + b)) R :=
    { val := (Matrix.fromBlocks g₁.val 0 0 g₂.val).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      inv := (Matrix.fromBlocks g₁.inv 0 0 g₂.inv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm
      val_inv := by
        rw [Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm
          finSumFinEquiv.symm, Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.submatrix_mul_equiv _ _ finSumFinEquiv.symm finSumFinEquiv.symm
          finSumFinEquiv.symm, Matrix.fromBlocks_multiply]; simp [← Matrix.fromBlocks_one] }
  have hsymm_r (i : Fin (a + b)) (hi : a ≤ i.val) :
      finSumFinEquiv.symm i = Sum.inr ⟨i.val - a, by omega⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv_apply_right]; omega)
  have hsymm_l (j : Fin (a + b)) (hj : j.val < a) :
      finSumFinEquiv.symm j = Sum.inl ⟨j.val, hj⟩ :=
    finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv_apply_left])
  have hg : g ∈ twoBlockParabolic R a b := mem_twoBlockParabolic_iff.mpr
    ⟨fun i j hi hj ↦ by
      change Matrix.fromBlocks g₁.val 0 0 g₂.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
      rw [hsymm_r i hi, hsymm_l j hj]; rfl,
     fun i j hi hj ↦ by
      change Matrix.fromBlocks g₁.inv 0 0 g₂.inv (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = 0
      rw [hsymm_r i hi, hsymm_l j hj]; rfl⟩
  refine ⟨⟨g, hg⟩, Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    (Units.ext (Matrix.ext fun i j ↦ ?_))⟩
  · rw [twoBlockLeviProj_fst_apply]
    change Matrix.fromBlocks g₁.val 0 0 g₂.val
      (finSumFinEquiv.symm (Fin.castAdd b i)) (finSumFinEquiv.symm (Fin.castAdd b j)) = g₁.val i j
    rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]; rfl
  · rw [twoBlockLeviProj_snd_apply]
    change Matrix.fromBlocks g₁.val 0 0 g₂.val
      (finSumFinEquiv.symm (Fin.natAdd a i)) (finSumFinEquiv.symm (Fin.natAdd a j)) = g₂.val i j
    rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]; rfl

private lemma mem_stdSpan_iff {F : Type*} [Field F] {a b : ℕ} (v : Fin (a + b) → F) :
    v ∈ Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F)) ↔
      ∀ i : Fin (a + b), a ≤ i.1 → v i = 0 := by
  constructor
  · intro hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩ i hi
      have hne : i ≠ Fin.castAdd b j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · intro _ _; rfl
    · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
    · intro c x _ hx i hi; simp [hx i hi]
  · intro hv
    have hdecomp : v = ∑ j : Fin a, v (Fin.castAdd b j) • Pi.single (Fin.castAdd b j) (1 : F) := by
      ext i; rw [Finset.sum_apply]
      by_cases hi : i.1 < a
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [show Fin.castAdd b (⟨i.1, hi⟩ : Fin a) = i from Fin.ext rfl]
        · intro j _ hj
          have hne : i ≠ Fin.castAdd b j := fun h ↦ hj (Fin.ext (by
            have := congrArg Fin.val h; simp at this; exact this.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hv i (not_lt.mp hi)]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : i ≠ Fin.castAdd b j := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma map_stdSpan_eq_of_blockUpper {F : Type*} [Field F] {a b : ℕ}
    (g : GL (Fin (a + b)) F) (hg : ∀ i j : Fin (a + b), a ≤ i.1 → j.1 < a → g.val i j = 0) :
    (Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F))).map
      (Matrix.toLin' g.val) =
    Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F)) := by
  let E : Submodule F (Fin (a + b) → F) :=
    Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F))
  let f : (Fin (a + b) → F) ≃ₗ[F] (Fin (a + b) → F) :=
    { toLinearMap := Matrix.toLin' g.val
      invFun := Matrix.toLin' g.inv
      left_inv := fun v ↦ by
        change g.inv *ᵥ (g.val *ᵥ v) = v; rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change g.val *ᵥ (g.inv *ᵥ v) = v; rw [Matrix.mulVec_mulVec, g.val_inv, Matrix.one_mulVec] }
  have hle : E.map f.toLinearMap ≤ E := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ∀ i : Fin (a + b), a ≤ i.1 → v i = 0 := (mem_stdSpan_iff v).mp hv
    rw [mem_stdSpan_iff]; intro i hi
    change (g.val.mulVec v) i = 0; rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < a
    · rw [hg i k hi hk, zero_mul]
    · rw [hv' k (not_lt.mp hk), mul_zero]
  exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq f E)

/-- Over a field $F$, $g \in P_{a,b}(F)$ if and only if $g$ stabilizes the standard coordinate
subspace $E_a = \mathrm{span}\{e_1, \dots, e_a\} \subseteq F^{a+b}$. -/
theorem twoBlockParabolic_eq_stabilizer_span (F : Type*) [Field F] (a b : ℕ)
    (g : GL (Fin (a + b)) F) :
    g ∈ twoBlockParabolic F a b ↔
      (Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F))).map
        (Matrix.toLin' g.val) =
      Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F)) := by
  let E : Submodule F (Fin (a + b) → F) :=
    Submodule.span F (Set.range fun j : Fin a ↦ Pi.single (Fin.castAdd b j) (1 : F))
  change g ∈ twoBlockParabolic F a b ↔ E.map (Matrix.toLin' g.val) = E
  rw [mem_twoBlockParabolic_iff_of_field]
  refine ⟨map_stdSpan_eq_of_blockUpper g, fun heq i j hi hj ↦ ?_⟩
  have hej : Pi.single j (1 : F) ∈ E := by
    rw [mem_stdSpan_iff]; intro k hk; have hne : k ≠ j := fun h ↦ by omega
    rw [Pi.single_eq_of_ne hne]
  have himg : Matrix.toLin' g.val (Pi.single j 1) ∈ E := by
    rw [← heq]; exact Submodule.mem_map_of_mem hej
  have h0 := (mem_stdSpan_iff _).mp himg i hi
  simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one] using h0

/-- Square-root modular character
$\delta_{P_{a, b}}^{1/2}(g_1, g_2) = |\det g_1|_F^{b/2} |\det g_2|_F^{-a/2}$. -/
@[expose] noncomputable def twoBlockModularSqrtUnit (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a b : ℕ) :
    GL (Fin a) F × GL (Fin b) F →* ℂˣ where
  toFun m := nuComplexChar F a ((b : ℂ) / 2) m.1 * nuComplexChar F b (-(a : ℂ) / 2) m.2
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; exact mul_mul_mul_comm _ _ _ _

/-- Evaluation formula for `twoBlockModularSqrtUnit`. -/
@[simp, grind =] theorem twoBlockModularSqrtUnit_apply {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {a b : ℕ}
    (m : GL (Fin a) F × GL (Fin b) F) : twoBlockModularSqrtUnit F a b m =
      nuComplexChar F a ((b : ℂ) / 2) m.1 * nuComplexChar F b (-(a : ℂ) / 2) m.2 := rfl

/-- The kernel of `twoBlockModularSqrtUnit F a b` is open in
$\mathrm{GL}_a(F) \times \mathrm{GL}_b(F)$. -/
theorem isOpen_ker_twoBlockModularSqrtUnit (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (a b : ℕ) :
    IsOpen ((twoBlockModularSqrtUnit F a b).ker : Set (GL (Fin a) F × GL (Fin b) F)) := by
  let U : OpenSubgroup (GL (Fin a) F × GL (Fin b) F) :=
    ⟨(nuComplexChar F a ((b : ℂ) / 2)).ker.prod (nuComplexChar F b (-(a : ℂ) / 2)).ker,
      (isOpen_ker_nuComplexChar F a ((b : ℂ) / 2)).prod
        (isOpen_ker_nuComplexChar F b (-(a : ℂ) / 2))⟩
  refine (twoBlockModularSqrtUnit F a b).ker.isOpen_of_openSubgroup (U := U) fun m hm ↦ ?_
  change nuComplexChar F a ((b : ℂ) / 2) m.1 * nuComplexChar F b (-(a : ℂ) / 2) m.2 = 1
  rw [show nuComplexChar F a ((b : ℂ) / 2) m.1 = 1 from hm.1,
    show nuComplexChar F b (-(a : ℂ) / 2) m.2 = 1 from hm.2, mul_one]
end TwoBlockParabolic

/-! ### Section 4: Representations, Parabolic Induction, Twists, and Supercuspidality -/
section Representations
/-- One-dimensional complex representation associated to $\chi : G \to \mathbb{C}$. -/
@[expose] def charRep {G : Type*} [Group G] (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun g := LinearMap.mulLeft ℂ (χ g)
  map_one' := LinearMap.ext fun z ↦ by simp
  map_mul' g₁ g₂ := LinearMap.ext fun z ↦ by simp

/-- Unapplied formula for `charRep χ`. -/
theorem charRep_def {G : Type*} [Group G] (χ : G →* ℂ) :
    (charRep χ : G → ℂ →ₗ[ℂ] ℂ) = fun g ↦ LinearMap.mulLeft ℂ (χ g) := rfl

/-- Action of `charRep χ` on scalars $z \in \mathbb{C}$. -/
@[simp, grind =] theorem charRep_apply {G : Type*} [Group G] (χ : G →* ℂ) (g : G) (z : ℂ) :
    charRep χ g z = χ g * z := rfl

/-- Every one-dimensional character representation `charRep χ` is irreducible. -/
theorem isIrreducible_charRep {G : Type*} [Group G] (χ : G →* ℂ) :
    (charRep χ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (charRep χ)) := ⟨⊥, ⊤, fun h ↦ by
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (charRep χ)).toSubmodule := trivial
    rw [← h] at h1; exact one_ne_zero (show (1 : ℂ) = 0 from h1)⟩
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective hbot
  · right
    obtain ⟨z, hzW, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ ↦ ?_)
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0] using W.toSubmodule.smul_mem (w * z⁻¹) hzW

/-- External tensor product $\sigma_1 \boxtimes \sigma_2$ of representations of $G_1$ and $G_2$,
reusing canonical `TauCeti` `Representation.externalTensor`. -/
noncomputable abbrev extTensor {G₁ G₂ V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ G₁ V₁) (σ₂ : Representation ℂ G₂ V₂) :
    Representation ℂ (G₁ × G₂) (V₁ ⊗[ℂ] V₂) :=
  Representation.externalTensor σ₁ σ₂

/-- Action of `extTensor σ₁ σ₂` on pure tensors. -/
theorem extTensor_tmul {G₁ G₂ V₁ V₂ : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (σ₁ : Representation ℂ G₁ V₁) (σ₂ : Representation ℂ G₂ V₂)
    (m : G₁ × G₂) (v₁ : V₁) (v₂ : V₂) :
    extTensor σ₁ σ₂ m (v₁ ⊗ₜ[ℂ] v₂) = σ₁ m.1 v₁ ⊗ₜ[ℂ] σ₂ m.2 v₂ := by
  simp [extTensor]

section LocalFieldReps
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
/-- Normalized smooth parabolic induction $\sigma_1 \times \sigma_2$ from $P_{a, b}(F)$ to
$\mathrm{GL}_{a + b}(F)$. -/
@[expose] noncomputable def parabolicInd {a b : ℕ} (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) :
    Representation ℂ (GL (Fin (a + b)) F)
      (Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
        (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)) :=
  Representation.smoothParabolicInd (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
    (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)

/-- Defining formula for `parabolicInd`. -/
theorem parabolicInd_def {a b : ℕ} (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) : parabolicInd σ₁ σ₂ =
      Representation.smoothParabolicInd (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
        (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂) := rfl

/-- Normalized parabolic induction `parabolicInd σ₁ σ₂` is always smooth. -/
theorem isSmooth_parabolicInd {a b : ℕ} (σ₁ : Representation ℂ (GL (Fin a) F) V₁)
    (σ₂ : Representation ℂ (GL (Fin b) F) V₂) : (parabolicInd σ₁ σ₂).IsSmooth :=
  Representation.isSmooth_smoothParabolicInd (twoBlockParabolic F a b)
    (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁ σ₂)

/-- Twist of a representation $\pi$ of $\mathrm{GL}_r(F)$ by the character $\nu^s$,
reusing canonical `TauCeti` `Representation.charTwist`. -/
@[expose] noncomputable def nuTwist {r : ℕ} (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    Representation ℂ (GL (Fin r) F) V :=
  π.charTwist (nuComplexChar F r s)

/-- Action of `nuTwist s π` on elements of $\mathrm{GL}_r(F)$. -/
@[simp, grind =] theorem nuTwist_apply {r : ℕ} (s : ℂ) (π : Representation ℂ (GL (Fin r) F) V)
    (g : GL (Fin r) F) : nuTwist s π g = (nuComplexChar F r s g : ℂ) • π g :=
  Representation.charTwist_apply (nuComplexChar F r s) π g

/-- Twisting by $\nu^0$ is the identity on representations. -/
@[simp, grind =] theorem nuTwist_zero {r : ℕ} (π : Representation ℂ (GL (Fin r) F) V) :
    nuTwist (0 : ℂ) π = π := by
  rw [nuTwist, nuComplexChar_zero, Representation.charTwist_one]

/-- Iterated $\nu$-twists add their complex exponents. -/
theorem nuTwist_nuTwist {r : ℕ} (s t : ℂ) (π : Representation ℂ (GL (Fin r) F) V) :
    nuTwist s (nuTwist t π) = nuTwist (s + t) π := by
  rw [nuTwist, nuTwist, nuTwist, Representation.charTwist_charTwist, nuComplexChar_add]

/-- An equivalence of $\mathrm{GL}_r(F)$-representations induces one on $\nu^s$-twists. -/
noncomputable def nuTwistEquivOfEquiv {r : ℕ} (s : ℂ)
    {π₁ : Representation ℂ (GL (Fin r) F) V₁} {π₂ : Representation ℂ (GL (Fin r) F) V₂}
    (e : π₁.Equiv π₂) : (nuTwist s π₁).Equiv (nuTwist s π₂) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' g := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, nuTwist_apply, LinearMap.smul_apply, map_smul]
    congr 1; exact LinearMap.congr_fun (e.isIntertwining' g) v

/-- Underlying linear equivalence of `nuTwistEquivOfEquiv`. -/
@[simp, grind =] theorem nuTwistEquivOfEquiv_toLinearEquiv {r : ℕ} (s : ℂ)
    {π₁ : Representation ℂ (GL (Fin r) F) V₁} {π₂ : Representation ℂ (GL (Fin r) F) V₂}
    (e : π₁.Equiv π₂) :
    (nuTwistEquivOfEquiv s e).toLinearEquiv = e.toLinearEquiv := by rfl

/-- Forward action of `nuTwistEquivOfEquiv`. -/
@[simp, grind =] theorem nuTwistEquivOfEquiv_apply {r : ℕ} (s : ℂ)
    {π₁ : Representation ℂ (GL (Fin r) F) V₁} {π₂ : Representation ℂ (GL (Fin r) F) V₂}
    (e : π₁.Equiv π₂) (v : V₁) : nuTwistEquivOfEquiv s e v = e v := by rfl

/-- Inverse action of `nuTwistEquivOfEquiv`. -/
@[simp, grind =] theorem nuTwistEquivOfEquiv_symm_apply {r : ℕ} (s : ℂ)
    {π₁ : Representation ℂ (GL (Fin r) F) V₁} {π₂ : Representation ℂ (GL (Fin r) F) V₂}
    (e : π₁.Equiv π₂) (w : V₂) : (nuTwistEquivOfEquiv s e).symm w = e.symm w := by rfl

/-- Twisting a smooth representation by $\nu^s$ preserves smoothness. -/
theorem IsSmooth.nuTwist {r : ℕ} {π : Representation ℂ (GL (Fin r) F) V}
    (hπ : π.IsSmooth) (s : ℂ) : (PaperLib.ZelevinskyLanglands.nuTwist s π).IsSmooth := by
  rw [Representation.isSmooth_iff] at hπ ⊢
  intro v; obtain ⟨U, hU⟩ := hπ v
  refine ⟨U ⊓ ⟨(nuComplexChar F r s).ker, isOpen_ker_nuComplexChar F r s⟩, fun g hg ↦ ?_⟩
  rw [nuTwist_apply, LinearMap.smul_apply, show (nuComplexChar F r s g : ℂ) = 1 from
    congrArg Units.val hg.2, one_smul, hU g hg.1]

/-- Twisting an irreducible representation by $\nu^s$ preserves irreducibility. -/
theorem IsIrreducible.nuTwist {r : ℕ} {π : Representation ℂ (GL (Fin r) F) V}
    (hπ : π.IsIrreducible) (s : ℂ) :
    (PaperLib.ZelevinskyLanglands.nuTwist s π).IsIrreducible := by
  have hinv (W : Submodule ℂ V) :
      (∀ g : GL (Fin r) F, ∀ v ∈ W, PaperLib.ZelevinskyLanglands.nuTwist s π g v ∈ W) ↔
      (∀ g : GL (Fin r) F, ∀ v ∈ W, π g v ∈ W) :=
    ⟨fun h g v hv ↦ by
      have h2 := W.smul_mem ((nuComplexChar F r s g)⁻¹ : ℂ) (h g v hv)
      rw [nuTwist_apply, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (Units.ne_zero _),
        one_smul] at h2; exact h2,
     fun h g v hv ↦ by rw [nuTwist_apply, LinearMap.smul_apply]; exact W.smul_mem _ (h g v hv)⟩
  have : Nontrivial (Subrepresentation (PaperLib.ZelevinskyLanglands.nuTwist s π)) := by
    obtain ⟨W₁, W₂, hne⟩ := hπ.toNontrivial
    let T₁ : Subrepresentation (PaperLib.ZelevinskyLanglands.nuTwist s π) :=
      ⟨W₁.toSubmodule, (hinv W₁.toSubmodule).mpr W₁.apply_mem_toSubmodule⟩
    let T₂ : Subrepresentation (PaperLib.ZelevinskyLanglands.nuTwist s π) :=
      ⟨W₂.toSubmodule, (hinv W₂.toSubmodule).mpr W₂.apply_mem_toSubmodule⟩
    exact ⟨T₁, T₂, fun h ↦ hne (Subrepresentation.toSubmodule_injective
      (congrArg Subrepresentation.toSubmodule h : T₁.toSubmodule = T₂.toSubmodule))⟩
  refine ⟨fun W ↦ ?_⟩
  let W' : Subrepresentation π := ⟨W.toSubmodule, (hinv W.toSubmodule).mp W.apply_mem_toSubmodule⟩
  rcases hπ.eq_bot_or_eq_top W' with hbot | htop
  · left; exact Subrepresentation.toSubmodule_injective
      (congrArg Subrepresentation.toSubmodule hbot : W'.toSubmodule = _)
  · right; exact Subrepresentation.toSubmodule_injective
      (congrArg Subrepresentation.toSubmodule htop : W'.toSubmodule = _)
end LocalFieldReps

section SupercuspidalDefs
variable {F : Type u} [Field F] [TopologicalSpace F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
/-- A representation $\pi$ of $\mathrm{GL}_r(F)$ is supercuspidal if it is smooth and its Jacquet
module vanishes along every proper two-block parabolic $P_{a, b}(F)$ ($a, b > 0$, $a + b = r$). -/
def IsSupercuspidal {r : ℕ} (π : Representation ℂ (GL (Fin r) F) V) : Prop :=
  π.IsSmooth ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ h : a + b = r,
    Representation.IsSupercuspidalAlong (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
      (π.comp (glCastEquiv h).toMonoidHom)

/-- Characterization of `IsSupercuspidal` via vanishing unipotent coinvariants. -/
theorem isSupercuspidal_iff_jacquet_eq_zero {r : ℕ} (π : Representation ℂ (GL (Fin r) F) V) :
    IsSupercuspidal π ↔
      π.IsSmooth ∧ ∀ a b : ℕ, 0 < a → 0 < b → ∀ h : a + b = r,
        Subsingleton (Representation.Coinvariants
          ((π.comp (glCastEquiv h).toMonoidHom).comp
            (Representation.unipotentRad (twoBlockParabolic F a b)
              (twoBlockLeviProj F a b)).subtype)) := by
  simp only [IsSupercuspidal, Representation.isSupercuspidalAlong_iff]

/-- Every smooth representation of $\mathrm{GL}_1(F)$ is supercuspidal. -/
theorem isSupercuspidal_gl1_of_isSmooth {π : Representation ℂ (GL (Fin 1) F) V}
    (hπ : π.IsSmooth) : IsSupercuspidal π := ⟨hπ, fun a b ha hb hab ↦ by omega⟩
end SupercuspidalDefs
end Representations

/-! ### Section 5: Generic Unipotent Character, Whittaker Space, and Integral Compact Subgroup -/

section WhittakerAndCompact
/-- Generic character $\psi_N(u) = \psi(\sum_i u_{i, i+1})$ on $N_r(R) \le \mathrm{GL}_r(R)$. -/
@[expose] def genericUnipotentChar (R : Type*) [CommRing R] (r : ℕ) (ψ : AddChar R ℂ) :
    AutomorphicForm.maxUnipotentSubgroup R r →* ℂ where
  toFun u := ψ (AutomorphicForm.superdiagSum u.1.val)
  map_one' := by
    change ψ (AutomorphicForm.superdiagSum (1 : Matrix (Fin r) (Fin r) R)) = 1
    rw [AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by rw [AutomorphicForm.superdiagSum_mul, AddChar.map_add_eq_mul]

/-- Evaluation formula for `genericUnipotentChar`. -/
@[simp, grind =] theorem genericUnipotentChar_apply {R : Type*} [CommRing R] {r : ℕ}
    (ψ : AddChar R ℂ) (u : AutomorphicForm.maxUnipotentSubgroup R r) :
    genericUnipotentChar R r ψ u = ψ (AutomorphicForm.superdiagSum u.1.val) := rfl

/-- Space of $\psi$-Whittaker functionals on a representation $\pi$ of $\mathrm{GL}_r(R)$. -/
abbrev WhittakerSpace {R : Type*} [CommRing R] {r : ℕ} (ψ : AddChar R ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin r) R) V) :=
  Representation.IntertwiningMap
    (π.comp (AutomorphicForm.maxUnipotentSubgroup R r).subtype)
    (charRep (genericUnipotentChar R r ψ))

/-- A representation $\pi$ of $\mathrm{GL}_r(R)$ is $\psi$-generic if it admits a nonzero
$\psi$-Whittaker functional. -/
def IsGeneric {R : Type*} [CommRing R] {r : ℕ} (ψ : AddChar R ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin r) R) V) : Prop :=
  Nontrivial (WhittakerSpace ψ π)

/-- Equivalence characterization of `IsGeneric`. -/
@[simp, grind =] theorem isGeneric_iff {R : Type*} [CommRing R] {r : ℕ} {ψ : AddChar R ℂ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin r) R) V} :
    IsGeneric ψ π ↔ Nontrivial (WhittakerSpace ψ π) := Iff.rfl

variable (F : Type u) [Field F] [ValuativeRel F]
/-- Maximal compact open subgroup $K_r = \mathrm{GL}_r(\mathcal{O}_F) \le \mathrm{GL}_r(F)$. -/
@[expose] def glIntCompactSubgroup (r : ℕ) : Subgroup (GL (Fin r) F) where
  carrier := {k | (∀ i j, k.val i j ∈ 𝒪[F]) ∧ ∀ i j, k.inv i j ∈ 𝒪[F]}
  mul_mem' {a b} ha hb :=
    ⟨fun i j ↦ by
      change (a.val * b.val) i j ∈ 𝒪[F]; rw [Matrix.mul_apply]
      exact sum_mem fun l _ ↦ mul_mem (ha.1 i l) (hb.1 l j),
     fun i j ↦ by
      change (b.inv * a.inv) i j ∈ 𝒪[F]; rw [Matrix.mul_apply]
      exact sum_mem fun l _ ↦ mul_mem (hb.2 i l) (ha.2 l j)⟩
  one_mem' := ⟨fun i j ↦ by by_cases h : i = j <;> simp [h, zero_mem, one_mem],
    fun i j ↦ by by_cases h : i = j <;> simp [h, zero_mem, one_mem]⟩
  inv_mem' ha := ⟨ha.2, ha.1⟩

variable {F} in
/-- Membership characterization for `glIntCompactSubgroup F r`. -/
@[grind =] theorem mem_glIntCompactSubgroup_iff {r : ℕ} {k : GL (Fin r) F} :
    k ∈ glIntCompactSubgroup F r ↔
      (∀ i j, k.val i j ∈ 𝒪[F]) ∧ ∀ i j, k.inv i j ∈ 𝒪[F] := Iff.rfl
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
/-- The integral subgroup $\mathrm{GL}_r(\mathcal{O}_F)$ is open in $\mathrm{GL}_r(F)$. -/
theorem isOpen_glIntCompactSubgroup (r : ℕ) :
    IsOpen (glIntCompactSubgroup F r : Set (GL (Fin r) F)) := by
  have hO : IsOpen (𝒪[F] : Set F) := Valuation.isOpen_integer
  have hset : (glIntCompactSubgroup F r : Set (GL (Fin r) F)) =
      (⋂ i : Fin r, ⋂ j : Fin r, (fun k : GL (Fin r) F ↦ k.val i j) ⁻¹' (𝒪[F] : Set F)) ∩
      (⋂ i : Fin r, ⋂ j : Fin r, (fun k : GL (Fin r) F ↦ k.inv i j) ⁻¹' (𝒪[F] : Set F)) := by
    ext k; simp [mem_glIntCompactSubgroup_iff]
  rw [hset]
  have hval : Continuous (fun k : GL (Fin r) F ↦ (k.val : Matrix (Fin r) (Fin r) F)) :=
    Units.continuous_val
  have hinv : Continuous (fun k : GL (Fin r) F ↦ (k.inv : Matrix (Fin r) (Fin r) F)) :=
    Units.continuous_coe_inv
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hO.preimage ((continuous_apply j).comp ((continuous_apply i).comp hval))).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      hO.preimage ((continuous_apply j).comp ((continuous_apply i).comp hinv)))

/-- The integral subgroup $\mathrm{GL}_r(\mathcal{O}_F)$ is compact in $\mathrm{GL}_r(F)$. -/
theorem isCompact_glIntCompactSubgroup (r : ℕ) :
    IsCompact (glIntCompactSubgroup F r : Set (GL (Fin r) F)) := by
  have hOcomp : IsCompact (𝒪[F] : Set F) := by
    convert IsNonarchimedeanLocalField.isCompact_closedBall (K := F) 1 using 1
    ext x; exact mem_integer_iff_valuation_le_one x
  let box : Set (Matrix (Fin r) (Fin r) F) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ (𝒪[F] : Set F)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hOcomp
  let rel : Set (Matrix (Fin r) (Fin r) F × (Matrix (Fin r) (Fin r) F)ᵐᵒᵖ) :=
    {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1}
  have hrel : IsClosed rel :=
    (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
        continuous_const).inter
      (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst)
        continuous_const)
  have himg_eq : Units.embedProduct (Matrix (Fin r) (Fin r) F) ''
      (glIntCompactSubgroup F r : Set (GL (Fin r) F)) = (box ×ˢ (MulOpposite.op '' box)) ∩ rel := by
    ext ⟨A, Bop⟩; rcases MulOpposite.op_surjective Bop with ⟨B, rfl⟩
    constructor
    · rintro ⟨k, hk, hEq⟩
      have hA : k.val = A := congrArg Prod.fst hEq
      have hB : k.inv = B := MulOpposite.op_injective (congrArg Prod.snd hEq)
      have hk' := mem_glIntCompactSubgroup_iff.mp hk; subst hA; subst hB
      exact ⟨⟨fun i _ j _ ↦ hk'.1 i j, ⟨k.inv, fun i _ j _ ↦ hk'.2 i j, rfl⟩⟩,
        k.val_inv, k.inv_val⟩
    · rintro ⟨⟨h1, ⟨B', h2, hB'⟩⟩, hAB, hBA⟩
      have hBeq : B' = B := MulOpposite.op_injective hB'; subst hBeq
      exact ⟨⟨A, B', hAB, hBA⟩, mem_glIntCompactSubgroup_iff.mpr
        ⟨fun i j ↦ h1 i trivial j trivial, fun i j ↦ h2 i trivial j trivial⟩, rfl⟩
  rw [(Units.isInducing_embedProduct (M := Matrix (Fin r) (Fin r) F)).isCompact_iff, himg_eq]
  exact (hbox.prod (hbox.image MulOpposite.continuous_op)).inter_right hrel
end WhittakerAndCompact

/-! ### Section 6: Split Generic Unipotent Character -/

section SplitGenericChar
open Finset

/-- Split superdiagonal sum $\sum_{i+1 < a} u_{i,i+1} + \sum_{a \le i,\ i+1 < a+b} u_{i,i+1}$,
omitting the boundary entry $(a - 1, a)$. -/
@[expose] def splitSuperdiagSum {R : Type*} [AddCommMonoid R] (a b : ℕ)
    (u : Matrix (Fin (a + b)) (Fin (a + b)) R) : R :=
  ∑ i : Fin (a + b), ∑ j ∈ Finset.univ.filter (fun j : Fin (a + b) ↦
    j.1 = i.1 + 1 ∧ (j.1 < a ∨ a ≤ i.1)), u i j

/-- Defining sum formula for `splitSuperdiagSum`. -/
lemma splitSuperdiagSum_def {R : Type*} [AddCommMonoid R] (a b : ℕ)
    (u : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    splitSuperdiagSum a b u =
      ∑ i : Fin (a + b), ∑ j ∈ Finset.univ.filter (fun j : Fin (a + b) ↦
        j.1 = i.1 + 1 ∧ (j.1 < a ∨ a ≤ i.1)), u i j := rfl

/-- The split superdiagonal sum of the zero matrix vanishes. -/
@[simp, grind =] lemma splitSuperdiagSum_zero {R : Type*} [AddCommMonoid R] (a b : ℕ) :
    splitSuperdiagSum a b (0 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 0 := by
  simp [splitSuperdiagSum]

/-- The split superdiagonal sum of the identity matrix vanishes. -/
@[simp, grind =] theorem splitSuperdiagSum_one (R : Type*) [Semiring R] (a b : ℕ) :
    splitSuperdiagSum a b (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
    Matrix.one_apply_ne fun h ↦ by
      have := congrArg Fin.val h; have hj' := (Finset.mem_filter.mp hj).2.1; omega

/-- On $N_{a+b}(R)$, `splitSuperdiagSum` converts matrix multiplication into addition. -/
theorem splitSuperdiagSum_mul {R : Type*} [CommRing R] (a b : ℕ)
    (u v : AutomorphicForm.maxUnipotentSubgroup R (a + b)) :
    splitSuperdiagSum a b (u * v).1.val =
      splitSuperdiagSum a b u.1.val + splitSuperdiagSum a b v.1.val := by
  rcases u.2 with ⟨hu_d, hu_l, -, -⟩; rcases v.2 with ⟨hv_d, hv_l, -, -⟩
  rw [splitSuperdiagSum_def, splitSuperdiagSum_def, splitSuperdiagSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j.1 = i.1 + 1 := (Finset.mem_filter.mp hj).2.1
  change (u.1.val * v.1.val) i j = u.1.val i j + v.1.val i j; rw [Matrix.mul_apply]
  have hsub : ∑ k, u.1.val i k * v.1.val k j =
      ∑ k ∈ ({i, j} : Finset (Fin (a + b))), u.1.val i k * v.1.val k j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    by_cases hik : k < i
    · rw [hu_l i k hik, zero_mul]
    · have _ := not_lt.mp hik
      have _ : k.1 ≠ i.1 := fun h ↦ hk.1 (Fin.ext h)
      have _ : k.1 ≠ j.1 := fun h ↦ hk.2 (Fin.ext h)
      have hjk : j < k := Fin.lt_def.mpr (by omega)
      rw [hv_l k j hjk, mul_zero]
  rw [hsub, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; omega), hu_d i i rfl,
    hv_d j j rfl, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one, add_comm]

/-- The split generic character $\psi_{a,b} \colon N_{a+b}(R) \to \mathbb{C}$ given by
$u \mapsto \psi(\mathrm{splitSuperdiagSum}_{a,b}(u))$. -/
@[expose] def splitGenericChar {R : Type*} [CommRing R] (a b : ℕ) (ψ : AddChar R ℂ) :
    AutomorphicForm.maxUnipotentSubgroup R (a + b) →* ℂ where
  toFun u := ψ (splitSuperdiagSum a b u.1.val)
  map_one' := by
    change ψ (splitSuperdiagSum a b (1 : Matrix (Fin (a + b)) (Fin (a + b)) R)) = 1
    rw [splitSuperdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by
    change ψ (splitSuperdiagSum a b (u * v).1.val) =
      ψ (splitSuperdiagSum a b u.1.val) * ψ (splitSuperdiagSum a b v.1.val)
    rw [splitSuperdiagSum_mul, AddChar.map_add_eq_mul]

/-- Defining formula for `splitGenericChar`. -/
lemma splitGenericChar_def {R : Type*} [CommRing R] (a b : ℕ) (ψ : AddChar R ℂ)
    (u : AutomorphicForm.maxUnipotentSubgroup R (a + b)) :
    splitGenericChar a b ψ u = ψ (splitSuperdiagSum a b u.1.val) := rfl

/-- Evaluation of `splitGenericChar`. -/
@[simp, grind =] lemma splitGenericChar_apply {R : Type*} [CommRing R] (a b : ℕ)
    (ψ : AddChar R ℂ) (u : AutomorphicForm.maxUnipotentSubgroup R (a + b)) :
    splitGenericChar a b ψ u = ψ (splitSuperdiagSum a b u.1.val) := rfl

/-- The split generic character $\psi_{a,b}$ is trivial on $N_{a+b} \cap U_{a,b}$. -/
theorem splitGenericChar_eq_one_of_mem_twoBlockUnipotent {R : Type*} [CommRing R] (a b : ℕ)
    (ψ : AddChar R ℂ) (u : AutomorphicForm.maxUnipotentSubgroup R (a + b))
    (hu : u.1 ∈ twoBlockUnipotent R a b) : splitGenericChar a b ψ u = 1 := by
  rw [splitGenericChar_apply]
  rcases (mem_twoBlockUnipotent_iff R).mp hu with ⟨hpar, hker⟩
  have h1 : (twoBlockLeviProj R a b ⟨u.1, hpar⟩).1 = 1 := congrArg Prod.fst hker
  have h2 : (twoBlockLeviProj R a b ⟨u.1, hpar⟩).2 = 1 := congrArg Prod.snd hker
  have hsum : splitSuperdiagSum a b u.1.val = 0 := by
    rw [splitSuperdiagSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rcases (Finset.mem_filter.mp hj).2 with ⟨hji, hlt | hge⟩
    · have hi : i.1 < a := by omega
      have hmat := congrArg (fun g : GL (Fin a) R ↦ g.val ⟨i.1, hi⟩ ⟨j.1, hlt⟩) h1
      rw [twoBlockLeviProj_fst_apply] at hmat
      have hne : (⟨i.1, hi⟩ : Fin a) ≠ ⟨j.1, hlt⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simpa [Matrix.one_apply_ne hne] using hmat
    · have hmat := congrArg (fun g : GL (Fin b) R ↦
        g.val ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩) h2
      rw [twoBlockLeviProj_snd_apply] at hmat
      have hi' : Fin.natAdd a (⟨i.1 - a, by omega⟩ : Fin b) = i := by ext; simp; omega
      have hj' : Fin.natAdd a (⟨j.1 - a, by omega⟩ : Fin b) = j := by ext; simp; omega
      rw [hi', hj'] at hmat
      have hne : (⟨i.1 - a, by omega⟩ : Fin b) ≠ ⟨j.1 - a, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simpa [Matrix.one_apply_ne hne] using hmat
  rw [hsum, AddChar.map_zero_eq_one]

/-- Block-diagonal embedding preserves maximal unipotent subgroups: $N_a \times N_b \hookrightarrow
N_{a+b}$. -/
theorem embedBlockDiag_mem_maxUnipotent {R : Type*} [CommRing R] {a b : ℕ}
    (u₁ : AutomorphicForm.maxUnipotentSubgroup R a)
    (u₂ : AutomorphicForm.maxUnipotentSubgroup R b) :
    embedBlockDiag a b (u₁.1, u₂.1) ∈ AutomorphicForm.maxUnipotentSubgroup R (a + b) := by
  have hmem : ∀ (x : AutomorphicForm.maxUnipotentSubgroup R a)
      (y : AutomorphicForm.maxUnipotentSubgroup R b),
      (∀ i j : Fin (a + b), i = j →
        (embedBlockDiag a b (x.1, y.1)).val i j =
          (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) i j) ∧
      (∀ i j : Fin (a + b), j < i → (embedBlockDiag a b (x.1, y.1)).val i j = 0) := by
    intro x y; rcases x.2 with ⟨hxd, hxl, -, -⟩; rcases y.2 with ⟨hyd, hyl, -, -⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · subst hij; rw [embedBlockDiag_apply, Matrix.one_apply_eq]
      by_cases hi : i.1 < a
      · simp [hi, hxd ⟨i.1, hi⟩ ⟨i.1, hi⟩ rfl]
      · simp [hi, hyd ⟨i.1 - a, by omega⟩ ⟨i.1 - a, by omega⟩ rfl]
    · rw [embedBlockDiag_apply]
      by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
      · simp only [hi, hj, ↓reduceDIte]; exact hxl ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hij)
      · omega
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : (⟨j.1 - a, by omega⟩ : Fin b) < ⟨i.1 - a, by omega⟩ := by
          rw [Fin.lt_def]; dsimp; have _ : j.1 < i.1 := hij; omega
        exact hyl ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩ hlt
  rw [AutomorphicForm.maxUnipotentSubgroup_def, AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  have h1 := hmem u₁ u₂; have h2 := hmem u₁⁻¹ u₂⁻¹
  refine ⟨h1.1, h1.2, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [show (embedBlockDiag a b (u₁.1, u₂.1))⁻¹ = embedBlockDiag a b (u₁⁻¹.1, u₂⁻¹.1) from
      (map_inv _ _).symm]; exact h2.1 i j hij
  · rw [show (embedBlockDiag a b (u₁.1, u₂.1))⁻¹ = embedBlockDiag a b (u₁⁻¹.1, u₂⁻¹.1) from
      (map_inv _ _).symm]; exact h2.2 i j hij

/-- On block-diagonal unipotent elements $\mathrm{diag}(u_1, u_2) \in N_a \times N_b$, the split
generic character equals $\psi_a(u_1) \psi_b(u_2)$. -/
theorem splitGenericChar_embedBlockDiag {R : Type*} [CommRing R] {a b : ℕ} (ψ : AddChar R ℂ)
    (u₁ : AutomorphicForm.maxUnipotentSubgroup R a)
    (u₂ : AutomorphicForm.maxUnipotentSubgroup R b) :
    splitGenericChar a b ψ ⟨embedBlockDiag a b (u₁.1, u₂.1),
      embedBlockDiag_mem_maxUnipotent u₁ u₂⟩ =
      ψ (AutomorphicForm.superdiagSum u₁.1.val) * ψ (AutomorphicForm.superdiagSum u₂.1.val) := by
  rw [splitGenericChar_apply, ← AddChar.map_add_eq_mul]; congr 1
  simp only [splitSuperdiagSum_def, AutomorphicForm.superdiagSum_def, Finset.sum_filter,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : ∑ j : Fin b,
        (if (Fin.natAdd a j).1 = (Fin.castAdd b i).1 + 1 ∧
            ((Fin.natAdd a j).1 < a ∨ a ≤ (Fin.castAdd b i).1) then
          (embedBlockDiag a b (u₁.1, u₂.1)).val (Fin.castAdd b i) (Fin.natAdd a j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [Fin.val_natAdd, Fin.val_castAdd]; split_ifs with h
        · omega
        · rfl
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [embedBlockDiag_apply, i.2, j.2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : ∑ j : Fin a,
        (if (Fin.castAdd b j).1 = (Fin.natAdd a i).1 + 1 ∧
            ((Fin.castAdd b j).1 < a ∨ a ≤ (Fin.natAdd a i).1) then
          (embedBlockDiag a b (u₁.1, u₂.1)).val (Fin.natAdd a i) (Fin.castAdd b j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp only [Fin.val_natAdd, Fin.val_castAdd]; split_ifs with h
        · omega
        · rfl
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : a + j.1 = a + i.1 + 1 ↔ j.1 = i.1 + 1 := by omega
    simp [embedBlockDiag_apply, hiff]
end SplitGenericChar

/-! ### Section 7: Symplectic Affine Group -/

section SymplecticAffine

/-- The symplectic affine group $\mathcal{A}(W_r) = \mathrm{Sp}_{2r}(F) \ltimes (F^{2r})^\vee$
with multiplication $(h, \delta)(h', \delta') = (h h', \delta h' + \delta')$. -/
@[ext] structure symplecticAffineGroup (F : Type*) [Field F] (r : ℕ) where
  /-- The symplectic matrix component $h \in \mathrm{Sp}_{2r}(F)$. -/
  symp : PadicGL.antiDiagSymplectic F r
  /-- The dual vector component $\delta \in F^{2r}$. -/
  vec : Fin (2 * r) → F

namespace symplecticAffineGroup
variable {F : Type*} [Field F] {r : ℕ}

/-- Defining equivalence between `symplecticAffineGroup F r` and the product
`PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F)`. -/
@[expose] def toProdEquiv :
    symplecticAffineGroup F r ≃ PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F) where
  toFun x := (x.symp, x.vec)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward map of `symplecticAffineGroup.toProdEquiv`. -/
@[simp, grind =] lemma toProdEquiv_apply (x : symplecticAffineGroup F r) :
    toProdEquiv x = (x.symp, x.vec) := rfl

/-- Inverse map of `symplecticAffineGroup.toProdEquiv`. -/
@[simp, grind =] lemma toProdEquiv_symm_apply
    (p : PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F)) :
    toProdEquiv.symm p = ⟨p.1, p.2⟩ := rfl

/-- Group structure on `symplecticAffineGroup F r` with multiplication
$(h, \delta)(h', \delta') = (h h', \delta h' + \delta')$. -/
instance instGroup : Group (symplecticAffineGroup F r) where
  mul x y := ⟨x.symp * y.symp, Matrix.vecMul x.vec y.symp.1.val + y.vec⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.symp⁻¹, -Matrix.vecMul x.vec (x.symp⁻¹ : PadicGL.antiDiagSymplectic F r).1.val⟩
  mul_assoc x y z := by
    ext : 1
    · exact mul_assoc x.symp y.symp z.symp
    · change Matrix.vecMul (Matrix.vecMul x.vec y.symp.1.val + y.vec) z.symp.1.val + z.vec =
        Matrix.vecMul x.vec (y.symp * z.symp).1.val + (Matrix.vecMul y.vec z.symp.1.val + z.vec)
      rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Subgroup.coe_mul, Units.val_mul, add_assoc]
  one_mul x := by
    ext : 1
    · exact one_mul x.symp
    · change Matrix.vecMul 0 x.symp.1.val + x.vec = x.vec; rw [Matrix.zero_vecMul, zero_add]
  mul_one x := by
    ext : 1
    · exact mul_one x.symp
    · change Matrix.vecMul x.vec (1 : Matrix _ _ F) + 0 = x.vec; rw [Matrix.vecMul_one, add_zero]
  inv_mul_cancel x := by
    ext : 1
    · exact inv_mul_cancel x.symp
    · change Matrix.vecMul (-Matrix.vecMul x.vec (x.symp⁻¹ : PadicGL.antiDiagSymplectic F r).1.val)
        x.symp.1.val + x.vec = 0
      rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul]
      have hmul : (x.symp⁻¹ : PadicGL.antiDiagSymplectic F r).1.val * x.symp.1.val = 1 :=
        x.symp.1.inv_val
      rw [hmul, Matrix.vecMul_one, neg_add_cancel]

/-- Defining multiplication formula for `symplecticAffineGroup`. -/
lemma mul_def (x y : symplecticAffineGroup F r) :
    x * y = ⟨x.symp * y.symp, Matrix.vecMul x.vec y.symp.1.val + y.vec⟩ := rfl

/-- Symplectic component of a product in `symplecticAffineGroup`. -/
@[simp, grind =] lemma mul_symp (x y : symplecticAffineGroup F r) :
    (x * y).symp = x.symp * y.symp := rfl

/-- Dual vector component of a product in `symplecticAffineGroup`. -/
@[simp, grind =] lemma mul_vec (x y : symplecticAffineGroup F r) :
    (x * y).vec = Matrix.vecMul x.vec y.symp.1.val + y.vec := rfl

/-- Symplectic component of `1` in `symplecticAffineGroup`. -/
@[simp, grind =] lemma one_symp : (1 : symplecticAffineGroup F r).symp = 1 := rfl

/-- Dual vector component of `1` in `symplecticAffineGroup`. -/
@[simp, grind =] lemma one_vec : (1 : symplecticAffineGroup F r).vec = 0 := rfl

/-- Symplectic component of `x⁻¹` in `symplecticAffineGroup`. -/
@[simp, grind =] lemma inv_symp (x : symplecticAffineGroup F r) : x⁻¹.symp = x.symp⁻¹ := rfl

/-- Dual vector component of `x⁻¹` in `symplecticAffineGroup`. -/
@[simp, grind =] lemma inv_vec (x : symplecticAffineGroup F r) :
    x⁻¹.vec = -Matrix.vecMul x.vec (x.symp⁻¹ : PadicGL.antiDiagSymplectic F r).1.val := rfl

section Topology
variable [TopologicalSpace F]

/-- Product topology on `symplecticAffineGroup F r` induced from
`PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F)`. -/
instance instTopologicalSpace : TopologicalSpace (symplecticAffineGroup F r) :=
  TopologicalSpace.induced toProdEquiv inferInstance

/-- Homeomorphism identifying `symplecticAffineGroup F r` with the product space
`PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F)`. -/
@[expose] def toProdHomeomorph :
    symplecticAffineGroup F r ≃ₜ PadicGL.antiDiagSymplectic F r × (Fin (2 * r) → F) where
  toEquiv := toProdEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Continuity of the symplectic component projection. -/
@[fun_prop] lemma continuous_symp :
    Continuous (symp : symplecticAffineGroup F r → PadicGL.antiDiagSymplectic F r) :=
  continuous_fst.comp toProdHomeomorph.continuous

/-- Continuity of the dual vector component projection. -/
@[fun_prop] lemma continuous_vec :
    Continuous (vec : symplecticAffineGroup F r → Fin (2 * r) → F) :=
  continuous_snd.comp toProdHomeomorph.continuous

/-- `symplecticAffineGroup F r` is a topological group over any topological field $F$. -/
instance instIsTopologicalGroup [IsTopologicalRing F] :
    IsTopologicalGroup (symplecticAffineGroup F r) where
  continuous_mul := by
    refine toProdHomeomorph.isEmbedding.continuous_iff.mpr (Continuous.prodMk ?_ ?_)
    · exact (continuous_symp.comp continuous_fst).mul (continuous_symp.comp continuous_snd)
    · have hmat : Continuous fun p : symplecticAffineGroup F r × symplecticAffineGroup F r ↦
          p.2.symp.1.val :=
        Units.continuous_val.comp (continuous_subtype_val.comp
          (continuous_symp.comp continuous_snd))
      exact ((continuous_vec.comp continuous_fst).matrix_vecMul hmat).add
        (continuous_vec.comp continuous_snd)
  continuous_inv := by
    refine toProdHomeomorph.isEmbedding.continuous_iff.mpr (Continuous.prodMk ?_ ?_)
    · exact continuous_symp.inv
    · have hmat : Continuous fun x : symplecticAffineGroup F r ↦
          (x.symp⁻¹ : PadicGL.antiDiagSymplectic F r).1.val :=
        Units.continuous_val.comp (continuous_subtype_val.comp continuous_symp.inv)
      exact (continuous_vec.matrix_vecMul hmat).neg

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]

/-- Over a non-Archimedean local field $F$, `symplecticAffineGroup F r` is Hausdorff. -/
instance instT2Space : T2Space (symplecticAffineGroup F r) :=
  toProdHomeomorph.isEmbedding.t2Space

/-- Over a non-Archimedean local field $F$, `symplecticAffineGroup F r` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (symplecticAffineGroup F r) := by
  have hclosed : IsClosed ((PadicGL.antiDiagSymplectic F r : Subgroup (GL (Fin (2 * r)) F)) :
      Set (GL (Fin (2 * r)) F)) := PadicGL.isClosed_antiDiagSymplectic F r
  have _ : LocallyCompactSpace (PadicGL.antiDiagSymplectic F r) :=
    hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact toProdHomeomorph.locallyCompactSpace_iff.mpr inferInstance

/-- Over a non-Archimedean local field $F$, `symplecticAffineGroup F r` is second countable. -/
instance instSecondCountableTopology : SecondCountableTopology (symplecticAffineGroup F r) := by
  have _ : SecondCountableTopology (PadicGL.antiDiagSymplectic F r) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact toProdHomeomorph.isEmbedding.secondCountableTopology
end Topology
end symplecticAffineGroup
end SymplecticAffine

/-! ### Section 8: Non-Vacuity Witnesses -/

section NonVacuity
/-- Non-vacuity witness: $P_{1, 1}(\mathbb{Q}) \le \mathrm{GL}_2(\mathbb{Q})$ contains a
non-identity element. -/
theorem exists_twoBlockParabolic_nontrivial :
    ∃ g : GL (Fin 2) ℚ, g ∈ twoBlockParabolic ℚ 1 1 ∧ g ≠ 1 := by
  let g : GL (Fin 2) ℚ :=
    diagUnit (fun i : Fin 2 ↦ if i = 0 then (1 : ℚˣ) else Units.mk0 2 two_ne_zero)
  refine ⟨g, (mem_twoBlockParabolic_iff_of_field).mpr fun i j hi hj ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [g], fun h ↦ ?_⟩
  have hval : g.val = (1 : Matrix (Fin 2) (Fin 2) ℚ) := congrArg Units.val h
  have h11 : g.val 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := congrFun (congrFun hval 1) 1
  norm_num [g] at h11

/-- Concrete `[Nontrivial]` witness: over `ℚ`, `twoBlockParabolic ℚ 1 1` contains a non-identity
element and excludes the anti-diagonal swap `PadicGL.antiDiagUnit ℚ 2`. -/
theorem exists_twoBlockParabolic_and_not_mem :
    (∃ p : GL (Fin (1 + 1)) ℚ, p ∈ twoBlockParabolic ℚ 1 1 ∧ p ≠ 1) ∧
    (∃ g : GL (Fin (1 + 1)) ℚ, g ∉ twoBlockParabolic ℚ 1 1) := by
  let a1 : GL (Fin 1) ℚ :=
    { val := Matrix.of fun _ _ ↦ (2 : ℚ), inv := Matrix.of fun _ _ ↦ (2⁻¹ : ℚ)
      val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
  let d : GL (Fin (1 + 1)) ℚ := embedBlockDiag 1 1 (a1, 1)
  refine ⟨⟨d, ?_, ?_⟩, ⟨PadicGL.antiDiagUnit ℚ (1 + 1), ?_⟩⟩
  · rw [mem_twoBlockParabolic_iff]
    refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · dsimp only [d]; rw [embedBlockDiag_apply]; simp [not_lt.mpr hi, hj]
    · change d⁻¹.val i j = 0
      rw [show d⁻¹ = embedBlockDiag 1 1 (a1, 1)⁻¹ from (map_inv _ _).symm, embedBlockDiag_apply]
      simp [not_lt.mpr hi, hj]
  · intro h; have h00 := congrArg (fun g : GL (Fin (1 + 1)) ℚ ↦ g.val 0 0) h
    dsimp only [d] at h00; rw [embedBlockDiag_apply] at h00; norm_num [a1] at h00
  · intro hw
    have h10 := (mem_twoBlockParabolic_iff.mp hw).1 1 0 (by decide) (by decide)
    simp [PadicGL.coe_antiDiagUnit, PadicGL.antiDiagMat_apply] at h10

/-- Concrete `[Nontrivial]` witness: over `ℚ`, `symplecticAffineGroup ℚ 1` contains a non-identity
element `(1, e_1)`. -/
theorem exists_symplecticAffineGroup_nontrivial :
    ∃ x : symplecticAffineGroup ℚ 1, x ≠ 1 := by
  refine ⟨⟨1, Pi.single 0 1⟩, fun h ↦ ?_⟩
  have hv := congrFun (congrArg symplecticAffineGroup.vec h) 0
  simp at hv

/-- Non-vacuity witness: every character representation of $\mathrm{GL}_1(R)$ is $\psi$-generic
for every additive character $\psi : R \to \mathbb{C}$. -/
theorem isGeneric_charRep_gl1 {R : Type*} [CommRing R] (ψ : AddChar R ℂ)
    (χ : GL (Fin 1) R →* ℂ) : IsGeneric ψ (charRep χ) := by
  rw [isGeneric_iff]
  let W : WhittakerSpace ψ (charRep χ) :=
    { toLinearMap := LinearMap.id
      isIntertwining' := fun u ↦ LinearMap.ext fun z ↦ by
        have hu1 : u.1 = 1 := Units.ext <| by
          ext i j; fin_cases i; fin_cases j
          have hu : u.1 ∈ AutomorphicForm.blockUnipotentSubgroup ⟨1, id⟩ R := by
            simpa [AutomorphicForm.maxUnipotentSubgroup_def] using u.2
          simpa using ((AutomorphicForm.mem_blockUnipotentSubgroup_iff ⟨1, id⟩).mp hu).1 0 0 rfl
        simp only [LinearMap.comp_apply, LinearMap.id_apply, MonoidHom.comp_apply,
          Subgroup.coe_subtype, charRep_apply, genericUnipotentChar_apply, hu1, map_one,
          Units.val_one, AutomorphicForm.superdiagSum_one, AddChar.map_zero_eq_one, one_mul]; rfl }
  refine ⟨⟨W, 0, fun h ↦ one_ne_zero (congrArg (fun f ↦ f 1) h)⟩⟩
end NonVacuity
end PaperLib.ZelevinskyLanglands
