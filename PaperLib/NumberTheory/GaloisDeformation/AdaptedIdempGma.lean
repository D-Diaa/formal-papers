module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Adapted Idempotent Generalized Matrix Algebras and Partition Reducibility Ideals

This module develops generalized matrix algebras (GMAs) of arbitrary finite block rank equipped
with complete orthogonal adapted idempotents, pairwise off-diagonal trace ideals, partition
reducibility ideals, nilpotent Newton idempotent lifting, and multiplicity-free residual character
separation, following Bellaïche-Chenevier (Astérisque 324, Ch. 1) and Rouquier (1996).

1. **Peirce Frames & Abstract GMAs**: `IsPeirceFrame`, `stdMatrixIdemp`, `GmaMulAlgebra`, and
   `IsTraceGma` with formal matrix multiplication, adapted idempotents, and central trace symmetry.
2. **Ideal-Weighted Sub-GMAs**: `IdealGmaAlgebra`, `IsIdealGma`, `toGmaMul`, `idealSubalgebra`,
   `adaptedIdemp`, `idealGmaTrace`, Cayley-Hamilton annihilation, and `iwahoriGma`.
3. **Partition Reducibility Ideals (Prop. 1.5.1)**: `pairTraceIdeal`, `partRedIdeal`,
   `cutRedIdeal`, `totalRedIdeal`, universal trace-splitting equivalences, `diagCoordHom`, and
   local residual character splitting `resCharHom` modulo `IsLocalRing.maximalIdeal R`.
4. **Idempotent Lifting & Multiplicity-Free Splitting**: `newtonIdemp`, `iterNewton`, `liftPeirce`,
   inner conjugation uniqueness `peirceConjUnit`, and Lagrange projectors `lagrangeProj`.
5. **Higher-Rank Ground Producers & Obstructions**: Closed non-diagonal GMAs over `ZMod 9`,
   `ZMod 27`, and `ZMod 8` (`r = 2, 3`), plus diagonal-trace and unipotent splitting obstructions.
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.GaloisDeformation.AdaptedIdempGma

/-! ### 1. Complete Orthogonal Peirce Idempotent Frames and Standard Matrix Idempotents -/

section PeirceRing
variable {E : Type*} [Ring E] {r : ℕ}

/-- Complete orthogonal Peirce idempotent frame `e : Fin r → E` in a unital ring `E`. -/
def IsPeirceFrame (e : Fin r → E) : Prop :=
  (∀ i : Fin r, IsIdempotentElem (e i)) ∧
    (∀ i j : Fin r, i ≠ j → e i * e j = 0) ∧ ∑ i : Fin r, e i = 1

/-- Two-sided Peirce corner decomposition `∑ i, ∑ j, e i * x * e j = x`. -/
theorem peirce_sum_corners {e : Fin r → E} (he : IsPeirceFrame e) (x : E) :
    (∑ i : Fin r, ∑ j : Fin r, e i * x * e j) = x := by
  have hinner : ∀ i : Fin r, (∑ j : Fin r, e i * x * e j) = e i * x := fun i => by
    rw [← Finset.mul_sum, he.2.2, mul_one]
  simp_rw [hinner]
  rw [← Finset.sum_mul, he.2.2, one_mul]

/-- Mismatched Peirce corners `(e i * x * e j)` and `(e k * y * e l)` (`j ≠ k`) multiply to `0`. -/
theorem peirce_corner_mul_of_ne {e : Fin r → E} (he : IsPeirceFrame e) (x y : E)
    {i j k l : Fin r} (hjk : j ≠ k) : (e i * x * e j) * (e k * y * e l) = 0 := by
  have hmid : (e i * x * e j) * (e k * y * e l) = e i * x * (e j * e k) * y * e l := by
    noncomm_ring
  rw [hmid, he.2.1 j k hjk]
  noncomm_ring

private theorem peirce_corner_mul_same {e : Fin r → E} (he : IsPeirceFrame e)
    (x y : E) (i j k : Fin r) : (e i * x * e j) * (e j * y * e k) = e i * (x * e j * y) * e k := by
  have hmid : (e i * x * e j) * (e j * y * e k) = e i * (x * (e j * e j) * y) * e k := by
    noncomm_ring
  rw [hmid, (he.1 j).eq]

/-- Block-matrix multiplication identity for Peirce corners. -/
theorem peirce_corner_mul_sum {e : Fin r → E} (he : IsPeirceFrame e) (x y : E) (i k : Fin r) :
    e i * (x * y) * e k = ∑ j : Fin r, (e i * x * e j) * (e j * y * e k) := by
  simp_rw [peirce_corner_mul_same he]
  have hsum : (∑ j : Fin r, e i * (x * e j * y) * e k) =
      e i * (x * (∑ j : Fin r, e j) * y) * e k := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hsum, he.2.2]
  noncomm_ring

end PeirceRing

/-- Ring homomorphisms preserve complete orthogonal Peirce frames. -/
theorem isPeirceFrame_comp_ringHom {E B : Type*} [Ring E] [Ring B] {r : ℕ}
    {e : Fin r → E} (he : IsPeirceFrame e) (φ : E →+* B) : IsPeirceFrame (fun i => φ (e i)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, (he.1 i).eq]
  · rw [← map_mul, he.2.1 i j hij, map_zero]
  · rw [← map_sum, he.2.2, map_one]

/-- Standard diagonal matrix idempotent `E_{i,i} = Matrix.single i i 1`. -/
def stdMatrixIdemp (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) : Matrix (Fin r) (Fin r) R :=
  Matrix.single i i 1

/-- Idempotence of `stdMatrixIdemp R r i`. -/
@[scoped simp]
theorem stdMatrixIdemp_mul_same (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    stdMatrixIdemp R r i * stdMatrixIdemp R r i = stdMatrixIdemp R r i := by
  simp [stdMatrixIdemp, Matrix.single_mul_single_same]

/-- `stdMatrixIdemp R r` forms a complete orthogonal Peirce frame in `Matrix (Fin r) (Fin r) R`. -/
theorem isPeirceFrame_stdMatrixIdemp (R : Type*) [CommRing R] (r : ℕ) :
    IsPeirceFrame (stdMatrixIdemp R r) := by
  refine ⟨fun i => stdMatrixIdemp_mul_same R r i,
    fun i j hij => Matrix.single_mul_single_of_ne 1 i i j hij 1, ?_⟩
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [stdMatrixIdemp, Matrix.single_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp only [hpq, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ => by
      simp [show ¬ (i = p ∧ i = q) from fun h => hpq (h.1.symm.trans h.2)]

/-- Unit trace normalization `(stdMatrixIdemp R r i).trace = 1`. -/
@[scoped simp]
theorem trace_stdMatrixIdemp (R : Type*) [CommRing R] (r : ℕ) (i : Fin r) :
    (stdMatrixIdemp R r i).trace = 1 := by
  simp [Matrix.trace, Matrix.diag, stdMatrixIdemp, Matrix.single_apply]

/-- Two-sided projection of `M` by `stdMatrixIdemp` isolates `Matrix.single i j (M i j)`. -/
theorem stdMatrixIdemp_corner_eq_single {R : Type*} [CommRing R] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    stdMatrixIdemp R r i * M * stdMatrixIdemp R r j = Matrix.single i j (M i j) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.single_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [stdMatrixIdemp, Matrix.single_apply]
      by_cases hip : i = p
      · subst hip
        by_cases hjq : j = q
        · subst hjq
          simp
        · simp [hjq]
      · simp [hip]
    · exact fun k _ hki => by
        simp [stdMatrixIdemp, show ¬ (i = p ∧ i = k) from fun h => hki h.2.symm]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  · exact fun x _ hxj => by
      simp [stdMatrixIdemp, show ¬ (j = x ∧ j = q) from fun h => hxj h.1.symm]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-! ### 2. Abstract GMA Bilinear Multiplication and Trace Data (Bellaïche-Chenevier Def. 1.3.1) -/

/-- Bilinear corner multiplication maps, diagonal units, and diagonal traces of a rank-`r` GMA. -/
@[scoped ext]
structure GmaMulAlgebra (R : Type*) [CommRing R] (r : ℕ)
    (M : Fin r → Fin r → Type*) [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)] where
  /-- Bilinear corner multiplication map `φ_{i,j,k} : M i j →ₗ[R] M j k →ₗ[R] M i k`. -/
  mulMap : ∀ i j k : Fin r, M i j →ₗ[R] M j k →ₗ[R] M i k
  /-- Diagonal unit element `1_i ∈ M i i`. -/
  unitDiag : ∀ i : Fin r, M i i
  /-- Diagonal `R`-linear trace form `tr_i : M i i →ₗ[R] R`. -/
  diagTr : ∀ i : Fin r, M i i →ₗ[R] R

section AbstractGmaOps

variable {R : Type*} [CommRing R] {r : ℕ}
  {M : Fin r → Fin r → Type*} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module R (M i j)]

/-- Bellaïche-Chenevier GMA axioms (Def. 1.3.1): unit laws, associativity, unit trace, symmetry. -/
def IsTraceGma (G : GmaMulAlgebra R r M) : Prop :=
  (∀ (i j : Fin r) (x : M i j),
      G.mulMap i i j (G.unitDiag i) x = x ∧ G.mulMap i j j x (G.unitDiag j) = x) ∧
    (∀ (i j k l : Fin r) (a : M i j) (b : M j k) (c : M k l),
      G.mulMap i j l a (G.mulMap j k l b c) = G.mulMap i k l (G.mulMap i j k a b) c) ∧
    (∀ i : Fin r, G.diagTr i (G.unitDiag i) = 1) ∧
    ∀ (i j : Fin r) (a : M i j) (b : M j i),
      G.diagTr i (G.mulMap i j i a b) = G.diagTr j (G.mulMap j i j b a)

/-- Formal GMA matrix multiplication `(x * y)_{i,k} = ∑ j, φ_{i,j,k}(x_{i,j}, y_{j,k})`. -/
def gmaMatMul (G : GmaMulAlgebra R r M) (x y : ∀ i j : Fin r, M i j) : ∀ i j : Fin r, M i j :=
  fun i k => ∑ j : Fin r, G.mulMap i j k (x i j) (y j k)

/-- Formal GMA multiplicative identity placing `G.unitDiag i` on `(i, i)` and `0` off-diagonal. -/
def gmaMatOne (G : GmaMulAlgebra R r M) : ∀ i j : Fin r, M i j :=
  fun i j => if h : i = j then h ▸ G.unitDiag i else 0

/-- Adapted `p`-th diagonal GMA idempotent supported at `(p, p)` with value `G.unitDiag p`. -/
def gmaMatIdemp (G : GmaMulAlgebra R r M) (p : Fin r) : ∀ i j : Fin r, M i j :=
  fun i j => if h : i = p ∧ j = p then h.2 ▸ (h.1.symm ▸ G.unitDiag p) else 0

/-- Total `R`-linear GMA trace form `T(x) = ∑ i : Fin r, diagTr_i(x_{i,i})`. -/
def gmaMatTrace (G : GmaMulAlgebra R r M) : (∀ i j : Fin r, M i j) →ₗ[R] R where
  toFun x := ∑ i : Fin r, G.diagTr i (x i i)
  map_add' x y := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [map_smul, Finset.mul_sum]

/-- Associativity of `gmaMatMul` under `IsTraceGma`. -/
theorem gmaMatMul_assoc {G : GmaMulAlgebra R r M} (hG : IsTraceGma G)
    (x y z : ∀ i j : Fin r, M i j) :
    gmaMatMul G (gmaMatMul G x y) z = gmaMatMul G x (gmaMatMul G y z) := by
  funext i l
  simp only [gmaMatMul, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    (hG.2.1 i j k l (x i j) (y j k) (z k l)).symm

/-- Two-sided multiplicative identity laws for `gmaMatOne` under `IsTraceGma`. -/
theorem gmaMatOne_mul_and_mul {G : GmaMulAlgebra R r M} (hG : IsTraceGma G)
    (x : ∀ i j : Fin r, M i j) :
    gmaMatMul G (gmaMatOne G) x = x ∧ gmaMatMul G x (gmaMatOne G) = x := by
  refine ⟨?_, ?_⟩
  · funext i k
    rw [gmaMatMul, Finset.sum_eq_single i]
    · simpa [gmaMatOne] using (hG.1 i k (x i k)).1
    · exact fun j _ hji => by simp [gmaMatOne, Ne.symm hji]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  · funext i k
    rw [gmaMatMul, Finset.sum_eq_single k]
    · simpa [gmaMatOne] using (hG.1 i k (x i k)).2
    · exact fun j _ hjk => by simp [gmaMatOne, hjk]
    · exact fun hk => absurd (Finset.mem_univ k) hk

/-- Kronecker-delta Peirce multiplication `e_p * e_q = δ_{p,q} e_p` for `gmaMatIdemp`. -/
theorem gmaMatIdemp_mul_eq_ite {G : GmaMulAlgebra R r M} (hG : IsTraceGma G) (p q : Fin r) :
    gmaMatMul G (gmaMatIdemp G p) (gmaMatIdemp G q) = if p = q then gmaMatIdemp G p else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    funext i k
    rw [gmaMatMul, Finset.sum_eq_single p]
    · rcases eq_or_ne p i with rfl | hpi
      · rcases eq_or_ne p k with rfl | hpk
        · simpa [gmaMatIdemp] using (hG.1 p p (G.unitDiag p)).1
        · simp [gmaMatIdemp, hpk.symm]
      · simp [gmaMatIdemp, hpi.symm]
    · exact fun j _ hjp => by simp [gmaMatIdemp, hjp]
    · exact fun hp => absurd (Finset.mem_univ p) hp
  · simp only [hpq, ↓reduceIte]
    funext i k
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjp : j = p
    · subst hjp
      simp [gmaMatIdemp, hpq]
    · simp [gmaMatIdemp, hjp]

/-- Completeness `∑ p : Fin r, gmaMatIdemp G p = gmaMatOne G` of adapted GMA idempotents. -/
theorem sum_gmaMatIdemp (G : GmaMulAlgebra R r M) :
    (∑ p : Fin r, gmaMatIdemp G p) = gmaMatOne G := by
  funext i j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp [gmaMatIdemp, gmaMatOne]
    · simp [gmaMatIdemp, gmaMatOne, hij, Ne.symm hij]
  · exact fun p _ hpi => by simp [gmaMatIdemp, Ne.symm hpi]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- Unit trace normalization `gmaMatTrace G (gmaMatIdemp G p) = 1` under `IsTraceGma`. -/
theorem gmaMatTrace_gmaMatIdemp {G : GmaMulAlgebra R r M} (hG : IsTraceGma G) (p : Fin r) :
    gmaMatTrace G (gmaMatIdemp G p) = 1 := by
  change (∑ i : Fin r, G.diagTr i (gmaMatIdemp G p i i)) = 1
  rw [Finset.sum_eq_single p]
  · simpa [gmaMatIdemp] using hG.2.2.1 p
  · exact fun i _ hip => by simp [gmaMatIdemp, hip]
  · exact fun hp => absurd (Finset.mem_univ p) hp

/-- Central symmetry `T(x * y) = T(y * x)` of `gmaMatTrace` under `IsTraceGma`. -/
theorem gmaMatTrace_mul_comm {G : GmaMulAlgebra R r M} (hG : IsTraceGma G)
    (x y : ∀ i j : Fin r, M i j) :
    gmaMatTrace G (gmaMatMul G x y) = gmaMatTrace G (gmaMatMul G y x) := by
  simp only [gmaMatTrace, LinearMap.coe_mk, AddHom.coe_mk, gmaMatMul, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hG.2.2.2 i j (x i j) (y j i)

end AbstractGmaOps

/-! ### 3. Ideal-Weighted Matrix Sub-GMAs, Adapted Idempotents, and Cayley-Hamilton -/

/-- Matrix of ideals `(I_{i,j})_{i,j ∈ Fin r}` defining an ideal-weighted GMA over `R`. -/
@[scoped ext]
structure IdealGmaAlgebra (R : Type*) [CommRing R] (r : ℕ) where
  /-- Ideal `I_{i,j} ≤ R` governing the `(i, j)` matrix entry. -/
  entryIdeal : Fin r → Fin r → Ideal R

section IdealGmaOps
variable {R : Type*} [CommRing R] {r : ℕ}

/-- Structural predicate `I_{i,i} = ⊤` and `I_{i,j} * I_{j,k} ≤ I_{i,k}` for `IdealGmaAlgebra`. -/
def IsIdealGma (A : IdealGmaAlgebra R r) : Prop :=
  (∀ i : Fin r, A.entryIdeal i i = ⊤) ∧
    ∀ i j k : Fin r, A.entryIdeal i j * A.entryIdeal j k ≤ A.entryIdeal i k

/-- Canonical `GmaMulAlgebra` attached to an ideal-weighted GMA `(A, hA)`. -/
def toGmaMul (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) :
    GmaMulAlgebra R r (fun i j => ↥(A.entryIdeal i j)) where
  mulMap i j k :=
    { toFun := fun a =>
        { toFun := fun b => ⟨a.1 * b.1, hA.2 i j k (Ideal.mul_mem_mul a.2 b.2)⟩
          map_add' := fun b₁ b₂ => Subtype.ext (mul_add a.1 b₁.1 b₂.1)
          map_smul' := fun c b => Subtype.ext (by simp [smul_eq_mul, mul_left_comm]) }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => Subtype.ext (add_mul a₁.1 a₂.1 b.1)
      map_smul' := fun c a =>
        LinearMap.ext fun b => Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  unitDiag i := ⟨1, (hA.1 i).symm ▸ Submodule.mem_top⟩
  diagTr _ := Submodule.subtype _

/-- Every ideal-weighted GMA `(A, hA)` induces a lawful `IsTraceGma` via `toGmaMul`. -/
theorem isTraceGma_toGmaMul (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) :
    IsTraceGma (toGmaMul A hA) :=
  ⟨fun _ _ x => ⟨Subtype.ext (one_mul x.1), Subtype.ext (mul_one x.1)⟩,
    fun _ _ _ _ a b c => Subtype.ext (mul_assoc a.1 b.1 c.1).symm,
    fun _ => rfl, fun _ _ a b => mul_comm a.1 b.1⟩

/-- Concrete `R`-subalgebra `E(I_{i,j}) ≤ Matrix (Fin r) (Fin r) R` cut out by `A.entryIdeal`. -/
def idealSubalgebra (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) :
    Subalgebra R (Matrix (Fin r) (Fin r) R) :=
  ⟨⟨⟨⟨{M | ∀ i j : Fin r, M i j ∈ A.entryIdeal i j},
      fun {M N} hM hN i k => by
        rw [Matrix.mul_apply]
        exact (A.entryIdeal i k).sum_mem fun j _ =>
          hA.2 i j k (Ideal.mul_mem_mul (hM i j) (hN j k))⟩,
      fun i j => by
        by_cases hij : i = j
        · subst hij
          simp [hA.1 i]
        · simp [Matrix.one_apply_ne hij, (A.entryIdeal i j).zero_mem]⟩,
    fun hM hN i j => (A.entryIdeal i j).add_mem (hM i j) (hN i j),
    fun i j => (A.entryIdeal i j).zero_mem⟩,
    fun c i j => by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp [hA.1 i]
      · simp [Matrix.one_apply_ne hij, (A.entryIdeal i j).zero_mem]⟩

/-- Membership criterion for `idealSubalgebra A hA`. -/
@[scoped simp]
theorem mem_idealSubalgebra_iff {A : IdealGmaAlgebra R r} {hA : IsIdealGma A}
    {M : Matrix (Fin r) (Fin r) R} :
    M ∈ idealSubalgebra A hA ↔ ∀ i j : Fin r, M i j ∈ A.entryIdeal i j := Iff.rfl

/-- Elementary `(i, j)` corner element `a · E_{i,j}` inside `idealSubalgebra A hA`. -/
def elemIdealMat (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) (i j : Fin r) (a : R)
    (ha : a ∈ A.entryIdeal i j) : idealSubalgebra A hA :=
  ⟨Matrix.single i j a, fun p q => by
    rw [Matrix.single_apply]
    by_cases hpq : i = p ∧ j = q
    · rcases hpq with ⟨rfl, rfl⟩
      simpa using ha
    · simp [hpq, (A.entryIdeal p q).zero_mem]⟩

/-- Adapted `i`-th diagonal idempotent `E_{i,i} = Matrix.single i i 1` in `idealSubalgebra A hA`. -/
def adaptedIdemp (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) (i : Fin r) :
    idealSubalgebra A hA := elemIdealMat A hA i i 1 ((hA.1 i).symm ▸ Submodule.mem_top)

/-- `adaptedIdemp A hA` forms a complete orthogonal Peirce frame in `idealSubalgebra A hA`. -/
theorem isPeirceFrame_adaptedIdemp (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) :
    IsPeirceFrame (adaptedIdemp A hA) := by
  have hstd := isPeirceFrame_stdMatrixIdemp R r
  refine ⟨fun i => Subtype.ext (stdMatrixIdemp_mul_same R r i),
    fun i j hij => Subtype.ext (hstd.2.1 i j hij), Subtype.ext ?_⟩
  change (idealSubalgebra A hA).val (∑ i : Fin r, adaptedIdemp A hA i) = 1
  rw [map_sum]
  exact hstd.2.2

/-- Canonical `R`-linear GMA trace `idealGmaTrace A hA : idealSubalgebra A hA →ₗ[R] R`. -/
def idealGmaTrace (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) : idealSubalgebra A hA →ₗ[R] R :=
  (Matrix.traceLinearMap (Fin r) R R).comp (idealSubalgebra A hA).val.toLinearMap

/-- Each adapted idempotent `adaptedIdemp A hA i` has GMA trace `1`. -/
@[scoped simp]
theorem idealGmaTrace_adaptedIdemp (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) (i : Fin r) :
    idealGmaTrace A hA (adaptedIdemp A hA i) = 1 := trace_stdMatrixIdemp R r i

/-- Central symmetry `T(x * y) = T(y * x)` of `idealGmaTrace`. -/
theorem idealGmaTrace_mul_comm (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (x y : idealSubalgebra A hA) :
    idealGmaTrace A hA (x * y) = idealGmaTrace A hA (y * x) := Matrix.trace_mul_comm x.1 y.1

/-- Trace of `elemIdealMat i j a * elemIdealMat j i c` equals `a * c`. -/
theorem idealGmaTrace_elemIdealMat_mul (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) (i j : Fin r)
    (a : R) (ha : a ∈ A.entryIdeal i j) (c : R) (hc : c ∈ A.entryIdeal j i) :
    idealGmaTrace A hA (elemIdealMat A hA i j a ha * elemIdealMat A hA j i c hc) = a * c := by
  change (Matrix.single i j a * Matrix.single j i c).trace = a * c
  rw [Matrix.single_mul_single_same]
  simp [Matrix.trace, Matrix.diag, Matrix.single_apply]

/-- Cayley-Hamilton annihilation inside `idealSubalgebra A hA`. -/
theorem aeval_charpoly_idealSubalgebra (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (x : idealSubalgebra A hA) : Polynomial.aeval x x.1.charpoly = 0 := by
  apply Subtype.ext
  change (idealSubalgebra A hA).val (Polynomial.aeval x x.1.charpoly) = 0
  rw [← Polynomial.aeval_algHom_apply]
  exact Matrix.aeval_self_charpoly x.1

end IdealGmaOps

/-- Iwahori parahoric GMA `iwahoriGma R r I` (`⊤` on/above diagonal, `I` strictly below). -/
def iwahoriGma (R : Type*) [CommRing R] (r : ℕ) (I : Ideal R) : IdealGmaAlgebra R r where
  entryIdeal i j := if i ≤ j then ⊤ else I

/-- `iwahoriGma R r I` satisfies `IsIdealGma` for every ideal `I : Ideal R` and rank `r`. -/
theorem isIdealGma_iwahoriGma (R : Type*) [CommRing R] (r : ℕ) (I : Ideal R) :
    IsIdealGma (iwahoriGma R r I) := by
  refine ⟨fun i => by simp [iwahoriGma], fun i j k => ?_⟩
  simp only [iwahoriGma]
  by_cases hik : i ≤ k
  · simp [hik]
  · by_cases hij : i ≤ j
    · simp only [hik, hij, show ¬ j ≤ k from fun hjk => hik (le_trans hij hjk), ↓reduceIte]
      exact Ideal.mul_le_right
    · simp only [hik, hij, ↓reduceIte]
      exact Ideal.mul_le_left

/-- Modulo `I`, every element of `iwahoriGma R r I` has split characteristic polynomial. -/
theorem charpoly_iwahoriGma_mod {R : Type*} [CommRing R] {r : ℕ} (I : Ideal R)
    (x : idealSubalgebra (iwahoriGma R r I) (isIdealGma_iwahoriGma R r I)) :
    (x.1.map (Ideal.Quotient.mk I)).charpoly =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (Ideal.Quotient.mk I (x.1 i i))) := by
  have htri : (x.1.map (Ideal.Quotient.mk I)).IsUpperTriangular := fun i j hij => by
    have hnotle : ¬ i ≤ j := not_le.mpr (show j < i from hij)
    have hId : (iwahoriGma R r I).entryIdeal i j = I := by simp [iwahoriGma, hnotle]
    have hmem : x.1 i j ∈ (iwahoriGma R r I).entryIdeal i j := (mem_idealSubalgebra_iff.mp x.2) i j
    rw [hId] at hmem
    simp [Matrix.map_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  simpa [Matrix.map_apply] using Matrix.charpoly_of_isUpperTriangular _ htri

/-! ### 4. Off-Diagonal Trace Ideals and Bellaïche-Chenevier Proposition 1.5.1 -/
private theorem ideal_finset_sum_le_iff {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Ideal R) (J : Ideal R) :
    (∑ i ∈ s, f i) ≤ J ↔ ∀ i ∈ s, f i ≤ J := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Submodule.add_eq_sup, sup_le_iff, ih]
    exact ⟨fun ⟨ha, ht⟩ i hi => (Finset.mem_cons.mp hi).elim (fun h => h ▸ ha) (ht i),
      fun h => ⟨h a (Finset.mem_cons_self a t), fun i hi => h i (Finset.mem_cons_of_mem hi)⟩⟩

/-- Two-block indicator coloration `cutColor S : Fin r → Fin 2` (`0` on `S`, `1` on `Sᶜ`). -/
def cutColor {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : Fin 2 := if i ∈ S then 0 else 1

/-- Block-diagonal matrix projection `blockProjMat π b M` onto `π⁻¹(b) × π⁻¹(b)`. -/
def blockProjMat {R : Type*} [CommRing R] {r s : ℕ} (π : Fin r → Fin s) (b : Fin s)
    (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if π i = b ∧ π j = b then M i j else 0

section ReducibilityOps
variable {R : Type*} [CommRing R] {r : ℕ}

/-- Symmetrized pairwise off-diagonal trace ideal `J_{i,j} = I_{i,j} * I_{j,i} ≤ R`. -/
def pairTraceIdeal (A : IdealGmaAlgebra R r) (i j : Fin r) : Ideal R :=
  A.entryIdeal i j * A.entryIdeal j i

/-- Symmetry `pairTraceIdeal A i j = pairTraceIdeal A j i`. -/
@[scoped simp]
theorem pairTraceIdeal_comm (A : IdealGmaAlgebra R r) (i j : Fin r) :
    pairTraceIdeal A i j = pairTraceIdeal A j i := mul_comm (A.entryIdeal i j) (A.entryIdeal j i)

/-- Diagonal normalization `pairTraceIdeal A i i = ⊤` under `IsIdealGma`. -/
@[scoped simp]
theorem pairTraceIdeal_self {A : IdealGmaAlgebra R r} (hA : IsIdealGma A) (i : Fin r) :
    pairTraceIdeal A i i = ⊤ := by rw [pairTraceIdeal, hA.1 i, Ideal.top_mul]

/-- Triangle multiplicativity `J_{i,j} * J_{j,k} ≤ J_{i,k}` for pairwise GMA trace ideals. -/
theorem pairTraceIdeal_mul_le {A : IdealGmaAlgebra R r} (hA : IsIdealGma A) (i j k : Fin r) :
    pairTraceIdeal A i j * pairTraceIdeal A j k ≤ pairTraceIdeal A i k := by
  have h : pairTraceIdeal A i j * pairTraceIdeal A j k =
      (A.entryIdeal i j * A.entryIdeal j k) * (A.entryIdeal k j * A.entryIdeal j i) := by
    simp only [pairTraceIdeal]
    ring
  exact h.trans_le (Ideal.mul_mono (hA.2 i j k) (hA.2 k j i))

/-- Partition reducibility ideal `partRedIdeal A π = ∑_{π i ≠ π j} pairTraceIdeal A i j`. -/
def partRedIdeal {s : ℕ} (A : IdealGmaAlgebra R r) (π : Fin r → Fin s) : Ideal R :=
  ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => π i ≠ π j), pairTraceIdeal A i j

/-- Two-block cut reducibility ideal summing `pairTraceIdeal A i j` across `S × Sᶜ`. -/
def cutRedIdeal (A : IdealGmaAlgebra R r) (S : Finset (Fin r)) : Ideal R :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, pairTraceIdeal A i j

/-- Total complete-reducibility ideal `totalRedIdeal A = ∑_{i ≠ j} pairTraceIdeal A i j`. -/
def totalRedIdeal (A : IdealGmaAlgebra R r) : Ideal R :=
  ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i ≠ j), pairTraceIdeal A i j

private theorem partRedIdeal_le_iff_forall {s : ℕ} (A : IdealGmaAlgebra R r)
    (π : Fin r → Fin s) (J : Ideal R) :
    partRedIdeal A π ≤ J ↔ ∀ i j : Fin r, π i ≠ π j → pairTraceIdeal A i j ≤ J := by
  rw [partRedIdeal, ideal_finset_sum_le_iff]
  refine ⟨fun h i j hij => (ideal_finset_sum_le_iff _ _ _).mp (h i (Finset.mem_univ i)) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩), fun h i _ => ?_⟩
  rw [ideal_finset_sum_le_iff]
  exact fun j hj => h i j (Finset.mem_filter.mp hj).2

private theorem cutRedIdeal_le_iff_forall (A : IdealGmaAlgebra R r)
    (S : Finset (Fin r)) (J : Ideal R) :
    cutRedIdeal A S ≤ J ↔ ∀ i ∈ S, ∀ j ∉ S, pairTraceIdeal A i j ≤ J := by
  rw [cutRedIdeal, ideal_finset_sum_le_iff]
  refine ⟨fun h i hi j hj => (ideal_finset_sum_le_iff _ _ _).mp (h i hi) j
    (Finset.mem_compl.mpr hj), fun h i hi => ?_⟩
  rw [ideal_finset_sum_le_iff]
  exact fun j hj => h i hi j (Finset.mem_compl.mp hj)

private theorem totalRedIdeal_le_iff_forall (A : IdealGmaAlgebra R r) (J : Ideal R) :
    totalRedIdeal A ≤ J ↔ ∀ i j : Fin r, i ≠ j → pairTraceIdeal A i j ≤ J :=
  partRedIdeal_le_iff_forall A (id : Fin r → Fin r) J

private theorem pairTraceIdeal_le_totalRedIdeal (A : IdealGmaAlgebra R r)
    {i j : Fin r} (hij : i ≠ j) : pairTraceIdeal A i j ≤ totalRedIdeal A :=
  (totalRedIdeal_le_iff_forall A (totalRedIdeal A)).mp le_rfl i j hij

/-- Every partition reducibility ideal `partRedIdeal A π` is contained in `totalRedIdeal A`. -/
theorem partRedIdeal_le_totalRedIdeal {s : ℕ} (A : IdealGmaAlgebra R r) (π : Fin r → Fin s) :
    partRedIdeal A π ≤ totalRedIdeal A := by
  rw [partRedIdeal_le_iff_forall]
  exact fun _ _ hij => pairTraceIdeal_le_totalRedIdeal A (hij ∘ congrArg π)

/-- Equivalence `partRedIdeal A (cutColor S) = cutRedIdeal A S` for two-block cuts. -/
theorem partRedIdeal_cutColor_eq (A : IdealGmaAlgebra R r) (S : Finset (Fin r)) :
    partRedIdeal A (cutColor S) = cutRedIdeal A S := by
  apply le_antisymm
  · rw [partRedIdeal_le_iff_forall]
    intro i j hij
    by_cases hi : i ∈ S
    · exact ((cutRedIdeal_le_iff_forall A S _).mp le_rfl) i hi j
        (fun hjS => hij (by simp [cutColor, hi, hjS]))
    · have hj : j ∈ S := by
        by_contra hjS
        exact hij (by simp [cutColor, hi, hjS])
      rw [pairTraceIdeal_comm]
      exact ((cutRedIdeal_le_iff_forall A S _).mp le_rfl) j hj i hi
  · rw [cutRedIdeal_le_iff_forall]
    exact fun i hi j hj =>
      ((partRedIdeal_le_iff_forall A (cutColor S) _).mp le_rfl) i j (by simp [cutColor, hi, hj])

private theorem blockProjMat_elemIdealMat_eq_zero {s : ℕ} (A : IdealGmaAlgebra R r)
    (hA : IsIdealGma A) (π : Fin r → Fin s) (b : Fin s) {i j : Fin r} (hij : π i ≠ π j)
    (a : R) (ha : a ∈ A.entryIdeal i j) : blockProjMat π b (elemIdealMat A hA i j a ha).1 = 0 := by
  ext p q
  change (if π p = b ∧ π q = b then Matrix.single i j a p q else 0) = 0
  rw [Matrix.single_apply]
  by_cases hpq : π p = b ∧ π q = b
  · simp [hpq, show ¬ (i = p ∧ j = q) from
      fun ⟨hp, hq⟩ => hij ((hp ▸ hpq.1).trans (hq ▸ hpq.2).symm)]
  · simp [hpq]

private theorem sum_blockProjMat_trace_mul {s : ℕ} (π : Fin r → Fin s)
    (M N : Matrix (Fin r) (Fin r) R) :
    (∑ b : Fin s, (blockProjMat π b M * blockProjMat π b N).trace) =
      ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => π i = π j), M i j * N j i := by
  have hsingle : ∀ i j : Fin r,
      (∑ b : Fin s, (if π i = b ∧ π j = b then M i j else 0) *
          (if π j = b ∧ π i = b then N j i else 0)) =
        if π i = π j then M i j * N j i else 0 := fun i j => by
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : π i = π j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    · exact fun b _ hbi => by simp [show ¬ (π i = b ∧ π j = b) from fun h => hbi h.1.symm]
    · exact fun hi => absurd (Finset.mem_univ (π i)) hi
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockProjMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => hsingle i j

/-- Discrepancy `T(x * y) - ∑_b tr(x_b * y_b)` belongs to `partRedIdeal A π`. -/
theorem trace_mul_sub_sum_blockProjMat_mem {s : ℕ} (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (π : Fin r → Fin s) (x y : idealSubalgebra A hA) :
    idealGmaTrace A hA (x * y) -
        (∑ b : Fin s, (blockProjMat π b x.1 * blockProjMat π b y.1).trace) ∈
      partRedIdeal A π := by
  rw [sum_blockProjMat_trace_mul]
  change (x.1 * y.1).trace - _ ∈ partRedIdeal A π
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine (partRedIdeal A π).sum_mem fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  have hrow : ∀ j : Fin r, x.1 i j * y.1 j i - (if π i = π j then x.1 i j * y.1 j i else 0) =
      if π i ≠ π j then x.1 i j * y.1 j i else 0 := fun j => by
    by_cases hij : π i = π j
    · simp [hij]
    · simp [hij]
  simp_rw [hrow, ← Finset.sum_filter]
  exact (partRedIdeal A π).sum_mem fun j hj =>
    (partRedIdeal_le_iff_forall A π (partRedIdeal A π)).mp le_rfl i j (Finset.mem_filter.mp hj).2
      (Ideal.mul_mem_mul ((mem_idealSubalgebra_iff.mp x.2) i j)
        ((mem_idealSubalgebra_iff.mp y.2) j i))

/-- **Bellaïche-Chenevier Prop. 1.5.1**: `partRedIdeal A π ≤ J` iff `T(x * y)` splits modulo `J`
as the sum of block-projected product traces `∑_b tr(x_b * y_b)`. -/
theorem partRedIdeal_le_iff_trace_split {s : ℕ} (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (π : Fin r → Fin s) (J : Ideal R) :
    partRedIdeal A π ≤ J ↔ ∀ x y : idealSubalgebra A hA,
      Ideal.Quotient.mk J (idealGmaTrace A hA (x * y)) =
        ∑ b : Fin s, Ideal.Quotient.mk J (blockProjMat π b x.1 * blockProjMat π b y.1).trace := by
  refine ⟨fun hJ x y => ?_, fun hsplit => ?_⟩
  · rw [← map_sum, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hJ (trace_mul_sub_sum_blockProjMat_mem A hA π x y)
  · rw [partRedIdeal_le_iff_forall]
    intro i j hij
    rw [pairTraceIdeal, Ideal.mul_le]
    intro a ha c hc
    have hxy := hsplit (elemIdealMat A hA i j a ha) (elemIdealMat A hA j i c hc)
    have hrhs : (∑ b : Fin s, Ideal.Quotient.mk J
        (blockProjMat π b (elemIdealMat A hA i j a ha).1 *
          blockProjMat π b (elemIdealMat A hA j i c hc).1).trace) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [blockProjMat_elemIdealMat_eq_zero A hA π b hij a ha, zero_mul, Matrix.trace_zero,
          map_zero]
    rwa [hrhs, idealGmaTrace_elemIdealMat_mul, Ideal.Quotient.eq_zero_iff_mem] at hxy

/-- Universal cross-block elementary trace characterization of `partRedIdeal A π ≤ J`. -/
theorem partRedIdeal_le_iff_elem_trace_mem {s : ℕ} (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (π : Fin r → Fin s) (J : Ideal R) :
    partRedIdeal A π ≤ J ↔ ∀ (i j : Fin r), π i ≠ π j →
      ∀ (a : R) (ha : a ∈ A.entryIdeal i j) (c : R) (hc : c ∈ A.entryIdeal j i),
        idealGmaTrace A hA (elemIdealMat A hA i j a ha * elemIdealMat A hA j i c hc) ∈ J := by
  rw [partRedIdeal_le_iff_forall]
  refine ⟨fun h i j hij a ha c hc => ?_, fun h i j hij => ?_⟩
  · rw [idealGmaTrace_elemIdealMat_mul]
    exact h i j hij (Ideal.mul_mem_mul ha hc)
  · rw [pairTraceIdeal, Ideal.mul_le]
    exact fun a ha c hc => by simpa [idealGmaTrace_elemIdealMat_mul] using h i j hij a ha c hc

/-- **Two-Block Cut Specialization of Prop. 1.5.1**: `cutRedIdeal A S ≤ J` iff `T(x * y)` splits
modulo `J` across `blockProjMat (cutColor S) 0` and `blockProjMat (cutColor S) 1`. -/
theorem cutRedIdeal_le_iff_trace_add (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (S : Finset (Fin r)) (J : Ideal R) :
    cutRedIdeal A S ≤ J ↔ ∀ x y : idealSubalgebra A hA,
      Ideal.Quotient.mk J (idealGmaTrace A hA (x * y)) =
        Ideal.Quotient.mk J
            (blockProjMat (cutColor S) 0 x.1 * blockProjMat (cutColor S) 0 y.1).trace +
          Ideal.Quotient.mk J
            (blockProjMat (cutColor S) 1 x.1 * blockProjMat (cutColor S) 1 y.1).trace := by
  rw [← partRedIdeal_cutColor_eq, partRedIdeal_le_iff_trace_split A hA (cutColor S) J]
  simp [Fin.sum_univ_two]

/-- Diagonal coordinate `R`-algebra homomorphism `diagCoordHom A hA hJ i : E →ₐ[R] R ⧸ J`
when `totalRedIdeal A ≤ J`. -/
def diagCoordHom (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    {J : Ideal R} (hJ : totalRedIdeal A ≤ J) (i : Fin r) : idealSubalgebra A hA →ₐ[R] R ⧸ J where
  toFun x := Ideal.Quotient.mk J (x.1 i i)
  map_one' := by simp
  map_mul' x y := by
    have hexp : (x * y).1 i i - x.1 i i * y.1 i i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => i ≠ j), x.1 i j * y.1 j i := by
      rw [Subalgebra.coe_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        add_sub_cancel_left]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp [ne_comm]
    rw [← sub_eq_zero, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hexp]
    exact J.sum_mem fun j hj =>
      (((totalRedIdeal_le_iff_forall A J).mp hJ) i j (Finset.mem_filter.mp hj).2)
        (Ideal.mul_mem_mul ((mem_idealSubalgebra_iff.mp x.2) i j)
          ((mem_idealSubalgebra_iff.mp y.2) j i))
  map_zero' := by simp
  map_add' x y := by simp
  commutes' c := by
    change Ideal.Quotient.mk J ((algebraMap R (Matrix (Fin r) (Fin r) R) c) i i) =
      algebraMap R (R ⧸ J) c
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    rfl

/-- Modulo `J ≥ totalRedIdeal A`, `idealGmaTrace` equals `∑ i, diagCoordHom A hA hJ i`. -/
theorem sum_diagCoordHom_eq_trace (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    {J : Ideal R} (hJ : totalRedIdeal A ≤ J) (x : idealSubalgebra A hA) :
    Ideal.Quotient.mk J (idealGmaTrace A hA x) = ∑ i : Fin r, diagCoordHom A hA hJ i x := by
  change Ideal.Quotient.mk J x.1.trace = ∑ i : Fin r, Ideal.Quotient.mk J (x.1 i i)
  simp [Matrix.trace, Matrix.diag, map_sum]

/-- **Complete Reducibility Equivalence**: `T(x * y) ≡ ∑_i x_{i,i} y_{i,i} mod J` iff
`totalRedIdeal A ≤ J`. -/
theorem totalRedIdeal_le_iff_diag_mul (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) (J : Ideal R) :
    totalRedIdeal A ≤ J ↔ ∀ x y : idealSubalgebra A hA,
      Ideal.Quotient.mk J (idealGmaTrace A hA (x * y)) =
        ∑ i : Fin r, Ideal.Quotient.mk J (x.1 i i * y.1 i i) := by
  change partRedIdeal A (id : Fin r → Fin r) ≤ J ↔ _
  rw [partRedIdeal_le_iff_trace_split A hA id J]
  refine forall₂_congr fun x y => ?_
  have hrhs :
      (∑ i : Fin r, Ideal.Quotient.mk J (blockProjMat id i x.1 * blockProjMat id i y.1).trace) =
        ∑ i : Fin r, Ideal.Quotient.mk J (x.1 i i * y.1 i i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockProjMat, Matrix.of_apply, id_eq]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · exact fun k _ hki => by simp [hki]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    · exact fun p _ hpi => Finset.sum_eq_zero fun _ _ => by simp [hpi]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [hrhs]

end ReducibilityOps

/-- Total reducibility ideal of `iwahoriGma R r I` equals `I` whenever `2 ≤ r`. -/
theorem totalRedIdeal_iwahoriGma (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r) (I : Ideal R) :
    totalRedIdeal (iwahoriGma R r I) = I := by
  apply le_antisymm
  · rw [totalRedIdeal_le_iff_forall]
    intro i j hij
    simp only [pairTraceIdeal, iwahoriGma]
    by_cases hij_le : i ≤ j
    · simp only [hij_le, show ¬ j ≤ i from fun h => hij (le_antisymm hij_le h), ↓reduceIte]
      exact Ideal.mul_le_right
    · simp only [hij_le, ↓reduceIte]
      exact Ideal.mul_le_left
  · let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    have hle01 : i₀ ≤ i₁ := Fin.mk_le_mk.mpr (by omega)
    have hnle10 : ¬ i₁ ≤ i₀ := fun h => by
      have hv := Fin.mk_le_mk.mp h
      omega
    have hne : i₀ ≠ i₁ := fun h => by
      have hv := congrArg Fin.val h
      omega
    intro x hx
    apply pairTraceIdeal_le_totalRedIdeal (iwahoriGma R r I) hne
    simp only [pairTraceIdeal, iwahoriGma, hle01, hnle10, ↓reduceIte]
    simpa using Ideal.mul_mem_mul (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)) hx

/-- Residual character `resCharHom A hA hI ρ i : G →* R ⧸ I` induced by `ρ` when
`totalRedIdeal A ≤ I`. -/
def resCharHom {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (A : IdealGmaAlgebra R r) (hA : IsIdealGma A) {I : Ideal R} (hI : totalRedIdeal A ≤ I)
    (ρ : G →* idealSubalgebra A hA) (i : Fin r) : G →* R ⧸ I :=
  (diagCoordHom A hA hI i).toRingHom.toMonoidHom.comp ρ

/-- Over a commutative local ring `(R, m_R)`, proper off-diagonal trace ideals force
`totalRedIdeal A ≤ IsLocalRing.maximalIdeal R` and split `T ∘ ρ mod m_R` into `∑_i χ_i`. -/
theorem local_res_trace_split {R G : Type*} [CommRing R] [IsLocalRing R] [Monoid G] {r : ℕ}
    (A : IdealGmaAlgebra R r) (hA : IsIdealGma A)
    (hproper : ∀ i j : Fin r, i ≠ j → pairTraceIdeal A i j ≠ ⊤)
    (ρ : G →* idealSubalgebra A hA) (g : G) :
    ∃ hmax : totalRedIdeal A ≤ IsLocalRing.maximalIdeal R,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (idealGmaTrace A hA (ρ g)) =
        ∑ i : Fin r, resCharHom A hA hmax ρ i g := by
  have hmax : totalRedIdeal A ≤ IsLocalRing.maximalIdeal R :=
    (totalRedIdeal_le_iff_forall A _).mpr fun i j hij =>
      IsLocalRing.le_maximalIdeal (hproper i j hij)
  exact ⟨hmax, sum_diagCoordHom_eq_trace A hA hmax (ρ g)⟩

/-! ### 5. Adapted Idempotent Lifting & Multiplicity-Free Residual Splitting -/

section NewtonPoly
variable {E : Type*} [Ring E]

/-- Characteristic-free Newton idempotent-lifting polynomial `3 e^2 - 2 e^3`. -/
def newtonIdemp (e : E) : E := 3 * e ^ 2 - 2 * e ^ 3

private theorem newtonIdemp_sub_self (e : E) : newtonIdemp e - e = (e ^ 2 - e) * (1 - 2 * e) := by
  rw [newtonIdemp]
  noncomm_ring

/-- Quadratic convergence `(newtonIdemp e)^2 - newtonIdemp e = (e^2 - e)^2 * (4 e^2 - 4 e - 3)`. -/
theorem newtonIdemp_sq_sub_self (e : E) :
    newtonIdemp e ^ 2 - newtonIdemp e = (e ^ 2 - e) ^ 2 * (4 * e ^ 2 - 4 * e - 3) := by
  rw [newtonIdemp]
  noncomm_ring

/-- Square-zero defect `(e^2 - e)^2 = 0` makes `newtonIdemp e` an exact idempotent. -/
theorem isIdempotentElem_newtonIdemp {e : E} (hsq : (e ^ 2 - e) ^ 2 = 0) :
    IsIdempotentElem (newtonIdemp e) := by
  rw [IsIdempotentElem, ← sq, ← sub_eq_zero, newtonIdemp_sq_sub_self, hsq, zero_mul]

/-- Iterated Newton polynomial `iterNewton k e` for nilpotent ideals of exponent `2^k`. -/
def iterNewton (k : ℕ) (e : E) : E :=
  match k with
  | 0 => e
  | k + 1 => iterNewton k (newtonIdemp e)

/-- Nilpotent idempotent lifting: `(e^2 - e)^(2^k) = 0` implies `iterNewton k e` is idempotent. -/
theorem isIdempotentElem_iterNewton (k : ℕ) :
    ∀ {e : E}, (e ^ 2 - e) ^ (2 ^ k) = 0 → IsIdempotentElem (iterNewton k e) := by
  induction k with
  | zero =>
    intro e h0
    rw [pow_zero, pow_one, sub_eq_zero, sq] at h0
    exact h0
  | succ k ih =>
    intro e hnil
    apply ih
    have hc : Commute ((e ^ 2 - e) ^ 2) (4 * e ^ 2 - 4 * e - 3) := by
      rw [Commute, SemiconjBy]
      noncomm_ring
    rw [newtonIdemp_sq_sub_self, hc.mul_pow, ← pow_mul, (by ring : 2 * 2 ^ k = 2 ^ (k + 1)), hnil,
      zero_mul]

/-- Orthogonalized Newton step `orthIdempStep p f = newtonIdemp ((1 - p) * f * (1 - p))`. -/
def orthIdempStep (p f : E) : E := newtonIdemp ((1 - p) * f * (1 - p))

private theorem mul_orthIdempStep_eq_zero {d p f : E} (hdp : d * (1 - p) = 0) :
    d * orthIdempStep p f = 0 := by
  let g := (1 - p) * f * (1 - p)
  have hdg : d * g = 0 := by
    have ha : d * ((1 - p) * f * (1 - p)) = (d * (1 - p)) * f * (1 - p) := by noncomm_ring
    rw [ha, hdp, zero_mul, zero_mul]
  have hlin : d * (3 * g ^ 2 - 2 * g ^ 3) = 3 * ((d * g) * g) - 2 * ((d * g) * g ^ 2) := by
    noncomm_ring
  change d * (3 * g ^ 2 - 2 * g ^ 3) = 0
  rw [hlin, hdg]
  noncomm_ring

private theorem orthIdempStep_mul_eq_zero {d p f : E} (hpd : (1 - p) * d = 0) :
    orthIdempStep p f * d = 0 := by
  let g := (1 - p) * f * (1 - p)
  have hgd : g * d = 0 := by
    have ha : ((1 - p) * f * (1 - p)) * d = (1 - p) * f * ((1 - p) * d) := by noncomm_ring
    rw [ha, hpd, mul_zero]
  have hlin : (3 * g ^ 2 - 2 * g ^ 3) * d = 3 * (g * (g * d)) - 2 * (g ^ 2 * (g * d)) := by
    noncomm_ring
  change (3 * g ^ 2 - 2 * g ^ 3) * d = 0
  rw [hlin, hgd]
  noncomm_ring

/-- Recursive prefix orthogonal lift `liftPrefix e₀ m hm : Fin r → E` on `i < m`. -/
def liftPrefix {r : ℕ} (e₀ : Fin r → E) (m : ℕ) : m ≤ r → Fin r → E :=
  match m with
  | 0 => fun _ _ => 0
  | m + 1 => fun hm i =>
    let prev := liftPrefix e₀ m (Nat.le_of_succ_le hm)
    let psum := ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m), prev j
    if i.1 = m then orthIdempStep psum (e₀ ⟨m, hm⟩) else prev i

/-- Finite-rank orthogonal Peirce frame lift `liftPeirce e₀ : Fin r → E`. -/
def liftPeirce {r : ℕ} (e₀ : Fin r → E) : Fin r → E := liftPrefix e₀ r le_rfl

private theorem sum_idem_of_pairwise_orth {ι : Type*}
    (s : Finset ι) (f : ι → E) (hidem : ∀ i ∈ s, IsIdempotentElem (f i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) : IsIdempotentElem (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [IsIdempotentElem]
  | cons a t hat ih =>
    rw [Finset.sum_cons, IsIdempotentElem]
    have ha := (hidem a (Finset.mem_cons_self a t)).eq
    have ht := (ih (fun i hi => hidem i (Finset.mem_cons_of_mem hi)) fun i hi j hj =>
      horth i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj)).eq
    have hat0 : f a * (∑ i ∈ t, f i) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_cons_self a t) i (Finset.mem_cons_of_mem hi) (fun h => hat (h ▸ hi))
    have hta0 : (∑ i ∈ t, f i) * f a = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => horth i (Finset.mem_cons_of_mem hi) a
        (Finset.mem_cons_self a t) (fun h => hat (h.symm ▸ hi))
    have hexp : (f a + ∑ i ∈ t, f i) * (f a + ∑ i ∈ t, f i) =
        f a * f a + f a * (∑ i ∈ t, f i) + (∑ i ∈ t, f i) * f a +
          (∑ i ∈ t, f i) * (∑ i ∈ t, f i) := by noncomm_ring
    rw [hexp, ha, hat0, hta0, ht, add_zero, add_zero]

/-- Canonical intertwining sum `peirceIntertwine e e' = ∑ i : Fin r, e' i * e i`. -/
def peirceIntertwine {r : ℕ} (e e' : Fin r → E) : E := ∑ i : Fin r, e' i * e i

/-- Intertwining identity `peirceIntertwine e e' * e k = e' k * peirceIntertwine e e'`. -/
theorem peirceIntertwine_mul_right {r : ℕ} {e e' : Fin r → E}
    (he : IsPeirceFrame e) (he' : IsPeirceFrame e') (k : Fin r) :
    peirceIntertwine e e' * e k = e' k * peirceIntertwine e e' := by
  have hlhs : peirceIntertwine e e' * e k = e' k * e k := by
    rw [peirceIntertwine, Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_assoc, (he.1 k).eq]
    · exact fun i _ hik => by rw [mul_assoc, he.2.1 i k hik, mul_zero]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  have hrhs : e' k * peirceIntertwine e e' = e' k * e k := by
    rw [peirceIntertwine, Finset.mul_sum, Finset.sum_eq_single k]
    · rw [← mul_assoc, (he'.1 k).eq]
    · exact fun i _ hik => by rw [← mul_assoc, he'.2.1 k i hik.symm, zero_mul]
    · exact fun hk => absurd (Finset.mem_univ k) hk
  rw [hlhs, hrhs]

end NewtonPoly

section SquareZeroLift
variable {E B : Type*} [Ring E] [Ring B]

/-- `π (newtonIdemp e) = π e` whenever `π e` is idempotent in `B`. -/
theorem map_newtonIdemp_of_idem (π : E →+* B) {e : E} (he : IsIdempotentElem (π e)) :
    π (newtonIdemp e) = π e := by
  have hsub : π (newtonIdemp e - e) = 0 := by
    rw [newtonIdemp_sub_self, map_mul, map_sub, map_pow, sq, he.eq, sub_self, zero_mul]
  rwa [map_sub, sub_eq_zero] at hsub

/-- `iterNewton k e` maps to `π e` whenever `π e` is idempotent in `B`. -/
theorem map_iterNewton_of_idem (π : E →+* B) (k : ℕ) :
    ∀ (e : E), IsIdempotentElem (π e) → π (iterNewton k e) = π e := by
  induction k with
  | zero =>
    intro _ _
    rfl
  | succ k ih =>
    intro e he
    exact (ih (newtonIdemp e) ((map_newtonIdemp_of_idem π he).symm ▸ he)).trans
      (map_newtonIdemp_of_idem π he)

private theorem map_sandwich_eq_of_orth (π : E →+* B) {p f : E}
    (hpf : π p * π f = 0) (hfp : π f * π p = 0) : π ((1 - p) * f * (1 - p)) = π f := by
  simp only [map_mul, map_sub, map_one]
  rw [show (1 - π p) * π f * (1 - π p) = π f - π p * π f - π f * π p + (π p * π f) * π p by
    noncomm_ring, hpf, hfp, zero_mul, sub_zero, sub_zero, add_zero]

private theorem map_orthIdempStep_eq (π : E →+* B) {p f : E}
    (hf : IsIdempotentElem (π f)) (hpf : π p * π f = 0) (hfp : π f * π p = 0) :
    π (orthIdempStep p f) = π f :=
  have hg := map_sandwich_eq_of_orth π hpf hfp
  (map_newtonIdemp_of_idem π (hg.symm ▸ hf)).trans hg

/-- Across a square-zero kernel, `orthIdempStep p f` lifts an idempotent orthogonal to `π p`. -/
theorem isIdempotentElem_orthIdempStep {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0) {p f : E}
    (hf : IsIdempotentElem (π f)) (hpf : π p * π f = 0) (hfp : π f * π p = 0) :
    IsIdempotentElem (orthIdempStep p f) := by
  let g := (1 - p) * f * (1 - p)
  have hmem : g ^ 2 - g ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_pow, sq, map_sandwich_eq_of_orth π hpf hfp, hf.eq, sub_self]
  exact isIdempotentElem_newtonIdemp (sq (g ^ 2 - g) ▸ hker _ hmem _ hmem)

private theorem liftPrefix_props {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e₀ : Fin r → E} (hbar : IsPeirceFrame (fun i => π (e₀ i))) :
    ∀ (m : ℕ) (hm : m ≤ r),
      (∀ i : Fin r, i.1 < m → IsIdempotentElem (liftPrefix e₀ m hm i)) ∧
        (∀ i j : Fin r, i.1 < m → j.1 < m → i ≠ j →
          liftPrefix e₀ m hm i * liftPrefix e₀ m hm j = 0) ∧
        ∀ i : Fin r, i.1 < m → π (liftPrefix e₀ m hm i) = π (e₀ i)
  | 0, _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ hi _ _ => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    obtain ⟨hidem, horth, hmap⟩ := liftPrefix_props hker hbar m (Nat.le_of_succ_le hm)
    let prev := liftPrefix e₀ m (Nat.le_of_succ_le hm)
    let S := Finset.univ.filter (fun j : Fin r => j.1 < m)
    let psum := ∑ j ∈ S, prev j
    let idx : Fin r := ⟨m, hm⟩
    let cur := orthIdempStep psum (e₀ idx)
    have hmul_sub : ∀ j : Fin r, j.1 < m → prev j * (1 - psum) = 0 := fun j hj => by
      rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_single j
        (fun k hk hkj => horth j k hj (Finset.mem_filter.mp hk).2 hkj.symm)
        (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnot),
        (hidem j hj).eq, sub_self]
    have hsub_mul : ∀ j : Fin r, j.1 < m → (1 - psum) * prev j = 0 := fun j hj => by
      rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single j
        (fun k hk hkj => horth k j (Finset.mem_filter.mp hk).2 hj hkj)
        (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnot),
        (hidem j hj).eq, sub_self]
    have hpf : π psum * π (e₀ idx) = 0 := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hmap j (Finset.mem_filter.mp hj).2]
        exact hbar.2.1 j idx (fun h => ne_of_lt (Finset.mem_filter.mp hj).2 (congrArg Fin.val h))
    have hfp : π (e₀ idx) * π psum = 0 := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hmap j (Finset.mem_filter.mp hj).2]
        exact hbar.2.1 idx j
          (fun h => ne_of_lt (Finset.mem_filter.mp hj).2 (congrArg Fin.val h.symm))
    refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_, fun i hi => ?_⟩
    · change IsIdempotentElem (if i.1 = m then cur else prev i)
      by_cases him : i.1 = m
      · simpa [him] using isIdempotentElem_orthIdempStep hker (hbar.1 idx) hpf hfp
      · simpa [him] using hidem i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)
    · change (if i.1 = m then cur else prev i) * (if j.1 = m then cur else prev j) = 0
      by_cases him : i.1 = m
      · have hjm : j.1 ≠ m := fun h => hij (Fin.ext (him.trans h.symm))
        simpa [him, hjm] using
          orthIdempStep_mul_eq_zero (hsub_mul j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm))
      · have hilt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
        by_cases hjm : j.1 = m
        · simpa [him, hjm] using mul_orthIdempStep_eq_zero (hmul_sub i hilt)
        · simpa [him, hjm] using
            horth i j hilt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm) hij
    · change π (if i.1 = m then cur else prev i) = π (e₀ i)
      by_cases him : i.1 = m
      · have hcond : (if i.1 = m then cur else prev i) = cur := by simp [him]
        have hi_eq : i = idx := Fin.ext him
        rw [hcond, map_orthIdempStep_eq π (hbar.1 idx) hpf hfp, hi_eq]
      · simpa [him] using hmap i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)

/-- Every active entry `i < m` of `liftPrefix e₀ m hm` is an exact idempotent in `E`. -/
theorem isIdempotentElem_liftPrefix {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e₀ : Fin r → E} (hbar : IsPeirceFrame (fun i => π (e₀ i)))
    {m : ℕ} (hm : m ≤ r) {i : Fin r} (hi : i.1 < m) :
    IsIdempotentElem (liftPrefix e₀ m hm i) := (liftPrefix_props hker hbar m hm).1 i hi

/-- **Bellaïche-Chenevier Prop. 1.3.12 (Existence of Adapted Peirce Lifts)**: across a square-zero
kernel, `liftPeirce e₀` lifts any quotient Peirce frame `π ∘ e₀` to a Peirce frame in `E`. -/
theorem isPeirceFrame_liftPeirce {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e₀ : Fin r → E} (hbar : IsPeirceFrame (fun i => π (e₀ i))) :
    IsPeirceFrame (liftPeirce e₀) := by
  rw [liftPeirce]
  obtain ⟨hidem, horth, hmap⟩ := liftPrefix_props hker hbar r le_rfl
  refine ⟨fun i => hidem i i.2, fun i j hij => horth i j i.2 j.2 hij, ?_⟩
  let S := ∑ i : Fin r, liftPrefix e₀ r le_rfl i
  have hS_idem : IsIdempotentElem S := sum_idem_of_pairwise_orth Finset.univ
    (liftPrefix e₀ r le_rfl) (fun i _ => hidem i i.2) (fun i _ j _ hij => horth i j i.2 j.2 hij)
  have hmem : 1 - S ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, map_one, map_sum,
      Finset.sum_congr rfl (fun i _ => hmap i i.2), hbar.2.2, sub_self]
  exact (sub_eq_zero.mp (hS_idem.one_sub.eq ▸ hker _ hmem _ hmem)).symm

/-- Every lifted idempotent `liftPeirce e₀ i` maps under `π` to `π (e₀ i)`. -/
theorem map_liftPeirce_eq {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e₀ : Fin r → E} (hbar : IsPeirceFrame (fun i => π (e₀ i))) (i : Fin r) :
    π (liftPeirce e₀ i) = π (e₀ i) := (liftPrefix_props hker hbar r le_rfl).2.2 i i.2

private theorem map_peirceIntertwine_eq_one (π : E →+* B) {r : ℕ} {e e' : Fin r → E}
    (he : IsPeirceFrame e) (hmod : ∀ i : Fin r, π (e i) = π (e' i)) :
    π (peirceIntertwine e e') = 1 := by
  rw [peirceIntertwine, map_sum]
  simp_rw [fun i => show π (e' i * e i) = π (e i) by rw [map_mul, ← hmod i, ← map_mul, (he.1 i).eq]]
  rw [← map_sum, he.2.2, map_one]

/-- Explicit `(1 + ker π)`-inner conjugation unit `peirceConjUnit` intertwining `e` and `e'`. -/
def peirceConjUnit {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e e' : Fin r → E} (he : IsPeirceFrame e)
    (hmod : ∀ i : Fin r, π (e i) = π (e' i)) : Eˣ :=
  have hsq : (peirceIntertwine e e' - 1) * (peirceIntertwine e e' - 1) = 0 := by
    have hmem : peirceIntertwine e e' - 1 ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_one, map_peirceIntertwine_eq_one π he hmod, sub_self]
    exact hker _ hmem _ hmem
  { val := peirceIntertwine e e'
    inv := 2 - peirceIntertwine e e'
    val_inv := by
      rw [show peirceIntertwine e e' * (2 - peirceIntertwine e e') =
        1 - (peirceIntertwine e e' - 1) * (peirceIntertwine e e' - 1) by noncomm_ring, hsq,
        sub_zero]
    inv_val := by
      rw [show (2 - peirceIntertwine e e') * peirceIntertwine e e' =
        1 - (peirceIntertwine e e' - 1) * (peirceIntertwine e e' - 1) by noncomm_ring, hsq,
        sub_zero] }

/-- `peirceConjUnit` reduces to `1` under `π`. -/
@[scoped simp]
theorem map_peirceConjUnit_eq_one {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e e' : Fin r → E} (he : IsPeirceFrame e)
    (hmod : ∀ i : Fin r, π (e i) = π (e' i)) :
    π (peirceConjUnit hker he hmod : E) = 1 := map_peirceIntertwine_eq_one π he hmod

/-- **Bellaïche-Chenevier Prop. 1.3.12 (Uniqueness up to Inner Conjugation)**: conjugating `e k`
by `peirceConjUnit` yields `e' k` for every `k : Fin r`. -/
theorem peirceConjUnit_conj_eq {π : E →+* B}
    (hker : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    {r : ℕ} {e e' : Fin r → E} (he : IsPeirceFrame e) (he' : IsPeirceFrame e')
    (hmod : ∀ i : Fin r, π (e i) = π (e' i)) (k : Fin r) :
    (peirceConjUnit hker he hmod : E) * e k * (peirceConjUnit hker he hmod).inv = e' k := by
  let u := peirceConjUnit hker he hmod
  have hint : (u : E) * e k = e' k * (u : E) := peirceIntertwine_mul_right he he' k
  rw [hint, mul_assoc, u.val_inv, mul_one]

end SquareZeroLift

/-- Pairwise distinctness predicate `IsMultFree χ` for characters `χ : Fin r → G →* R`. -/
def IsMultFree {G R : Type*} [Monoid G] [CommRing R] {r : ℕ} (χ : Fin r → G →* R) : Prop :=
  ∀ i j : Fin r, i ≠ j → ∃ g : G, χ i g ≠ χ j g

/-- Canonical `R`-algebra evaluation `charEvalHom χ : MonoidAlgebra R G →ₐ[R] R`. -/
noncomputable def charEvalHom {R G : Type*} [CommRing R] [Monoid G] (χ : G →* R) :
    MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.liftNCAlgHom (Algebra.ofId R R) χ (fun _ _ => Commute.all _ _)

/-- Normalized noncommutative Lagrange group-algebra projector in `MonoidAlgebra R G`. -/
noncomputable def lagrangeProj {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (χ : Fin r → G →* R) (w : Fin r → Fin r → G) (s : Fin r → R) (i : Fin r) :
    MonoidAlgebra R G :=
  s i • (((List.finRange r).filter (fun j : Fin r => j ≠ i)).map
    (fun j => MonoidAlgebra.single (w i j) (1 : R) -
      MonoidAlgebra.single (1 : G) (χ j (w i j)))).prod

private theorem list_prod_eq_zero_of_mem {R : Type*} [CommRing R] {l : List R}
    (h0 : (0 : R) ∈ l) : l.prod = 0 := by
  induction l with
  | nil => cases h0
  | cons hd tl ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h0 with rfl | htl
    · exact zero_mul tl.prod
    · rw [ih htl, mul_zero]

/-- Kronecker-delta character separation `charEvalHom (χ m) (lagrangeProj χ w s i) = δ_{m,i}`. -/
theorem charEvalHom_lagrangeProj_eq {R G : Type*} [CommRing R] [Monoid G] {r : ℕ}
    (χ : Fin r → G →* R) (w : Fin r → Fin r → G) (s : Fin r → R) (i m : Fin r)
    (hs : s i * (((List.finRange r).filter (fun j : Fin r => j ≠ i)).map
      (fun j => χ i (w i j) - χ j (w i j))).prod = 1) :
    charEvalHom (χ m) (lagrangeProj χ w s i) = if m = i then 1 else 0 := by
  rw [lagrangeProj, AlgHom.map_smul_of_tower, smul_eq_mul, map_list_prod, List.map_map]
  by_cases hmi : m = i
  · subst hmi
    simp only [↓reduceIte]
    convert hs using 2
    congr 1
    ext j
    simp [Function.comp_apply, map_sub, charEvalHom]
  · simp only [hmi, ↓reduceIte]
    refine mul_eq_zero_of_right (s i) (list_prod_eq_zero_of_mem ?_)
    rw [List.mem_map]
    refine ⟨m, List.mem_filter.mpr ⟨List.mem_finRange m, by simp [hmi]⟩, ?_⟩
    simp [Function.comp_apply, map_sub, charEvalHom]

private theorem list_prod_ne_zero {k : Type*} [Field k] {l : List k} (h : ∀ x ∈ l, x ≠ 0) :
    l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h hd List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem hd hx))

/-- **Multiplicity-Free Residual Separation (Rouquier Thm. 4.2)**: over a field `k`, `IsMultFree χ`
yields group-algebra projectors whose character evaluations form a Peirce frame in `Fin r → k`. -/
theorem exists_lagrange_of_isMultFree {G k : Type*} [Monoid G] [Field k] {r : ℕ}
    {χ : Fin r → G →* k} (hχ : IsMultFree χ) :
    ∃ p : Fin r → MonoidAlgebra k G,
      (∀ i m : Fin r, charEvalHom (χ m) (p i) = if m = i then 1 else 0) ∧
        IsPeirceFrame (fun i m => charEvalHom (χ m) (p i)) := by
  classical
  have hw : ∀ i j : Fin r, ∃ g : G, i ≠ j → χ i g ≠ χ j g := fun i j => by
    by_cases hij : i = j
    · exact ⟨1, fun hne => absurd hij hne⟩
    · obtain ⟨g, hg⟩ := hχ i j hij
      exact ⟨g, fun _ => hg⟩
  choose w hw_spec using hw
  let d : Fin r → k := fun i =>
    (((List.finRange r).filter (fun j : Fin r => j ≠ i)).map
      (fun j => χ i (w i j) - χ j (w i j))).prod
  have hd_ne : ∀ i : Fin r, d i ≠ 0 := fun i =>
    list_prod_ne_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hji : j ≠ i := by simpa using (List.mem_filter.mp hj).2
      exact sub_ne_zero.mpr (hw_spec i j hji.symm)
  let s : Fin r → k := fun i => Ring.inverse (d i)
  have hval : ∀ i m : Fin r,
      charEvalHom (χ m) (lagrangeProj χ w s i) = if m = i then (1 : k) else 0 := fun i m =>
    charEvalHom_lagrangeProj_eq χ w s i m
      (Ring.inverse_mul_cancel (d i) (isUnit_iff_ne_zero.mpr (hd_ne i)))
  refine ⟨lagrangeProj χ w s, hval, fun i => ?_, fun i j hij => ?_, funext fun m => ?_⟩
  · rw [IsIdempotentElem]
    funext m
    by_cases hmi : m = i
    · simp [Pi.mul_apply, hval, hmi]
    · simp [Pi.mul_apply, hval, hmi]
  · funext m
    by_cases hmi : m = i
    · subst hmi
      simp [Pi.mul_apply, hval, hij]
    · simp [Pi.mul_apply, hval, hmi]
  · simp [Finset.sum_apply, hval]

/-! ### 6. Higher-Rank Closed Ground Producers (`r = 2`, `r = 3`) and Sharpness Obstructions -/

private theorem isIdealGma_uniform_offDiag {R : Type*} [CommRing R] {r : ℕ} (I : Ideal R) :
    IsIdealGma ({ entryIdeal := fun i j => if i = j then ⊤ else I } : IdealGmaAlgebra R r) := by
  refine ⟨fun i => by simp, fun i j k => ?_⟩
  dsimp only
  by_cases hik : i = k
  · simp [hik]
  · by_cases hij : i = j
    · subst hij
      simp only [hik, ↓reduceIte]
      exact Ideal.mul_le_right
    · simp only [hik, hij, ↓reduceIte]
      exact Ideal.mul_le_left

/-- Closed rank-`2` non-diagonal ideal GMA over `ZMod 9` with `I_{0,1} = I_{1,0} = (3)`. -/
def zmodNineGma : IdealGmaAlgebra (ZMod 9) 2 where
  entryIdeal i j := if i = j then ⊤ else Ideal.span {(3 : ZMod 9)}

/-- `zmodNineGma` satisfies `IsIdealGma` and has proper nonzero off-diagonal ideal `(3)`. -/
theorem isIdealGma_zmodNineGma :
    IsIdealGma zmodNineGma ∧
      (3 : ZMod 9) ∈ zmodNineGma.entryIdeal 0 1 ∧ (1 : ZMod 9) ∉ zmodNineGma.entryIdeal 0 1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨isIdealGma_uniform_offDiag _, by simp [zmodNineGma, hne], ?_⟩
  simp only [zmodNineGma, hne, ↓reduceIte, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h3 : (3 : ZMod 9) * 1 = (3 * 3) * c := by rw [hc, mul_assoc]
  rw [(by decide : (3 : ZMod 9) * 3 = 0), zero_mul, mul_one] at h3
  exact absurd h3 (by decide)

/-- Total reducibility ideal of `zmodNineGma` vanishes (`totalRedIdeal zmodNineGma = ⊥`). -/
theorem totalRedIdeal_zmodNineGma : totalRedIdeal zmodNineGma = ⊥ := by
  rw [eq_bot_iff, totalRedIdeal_le_iff_forall]
  intro i j hij
  simp only [pairTraceIdeal, zmodNineGma, hij, hij.symm, ↓reduceIte,
    Ideal.span_singleton_mul_span_singleton, (by decide : (3 : ZMod 9) * 3 = 0),
    Ideal.span_singleton_eq_bot.mpr rfl, le_rfl]

/-- First closed ground `GmaMulAlgebra` producer `zmodNineMul` over `ZMod 9` of rank `2`. -/
def zmodNineMul : GmaMulAlgebra (ZMod 9) 2 (fun i j => ↥(zmodNineGma.entryIdeal i j)) :=
  toGmaMul zmodNineGma isIdealGma_zmodNineGma.1

/-- `zmodNineMul` satisfies `IsTraceGma` and exercises `unitDiag`, `diagTr`, and `mulMap`. -/
theorem zmodNineMul_fields_eval :
    IsTraceGma zmodNineMul ∧ (zmodNineMul.unitDiag 0).1 = 1 ∧
      zmodNineMul.diagTr 0 (zmodNineMul.unitDiag 0) = 1 ∧
      (zmodNineMul.mulMap 0 1 0 ⟨3, isIdealGma_zmodNineGma.2.1⟩
        ⟨3, by simp [zmodNineGma, (by decide : (1 : Fin 2) ≠ 0)]⟩).1 = 0 :=
  ⟨isTraceGma_toGmaMul zmodNineGma isIdealGma_zmodNineGma.1, rfl, rfl, by decide⟩

/-- Closed rank-`2` non-diagonal ideal GMA over `ZMod 27` with `I_{0,1} = I_{1,0} = (3)`. -/
def zmodCubeGma : IdealGmaAlgebra (ZMod 27) 2 where
  entryIdeal i j := if i = j then ⊤ else Ideal.span {(3 : ZMod 27)}

/-- `zmodCubeGma` satisfies `IsIdealGma` with nonzero total reducibility ideal `(9) ≠ ⊥`. -/
theorem totalRedIdeal_zmodCubeGma :
    IsIdealGma zmodCubeGma ∧ totalRedIdeal zmodCubeGma = Ideal.span {(9 : ZMod 27)} ∧
      totalRedIdeal zmodCubeGma ≠ ⊥ := by
  have hmul : (3 : ZMod 27) * 3 = 9 := by decide
  have heq : totalRedIdeal zmodCubeGma = Ideal.span {(9 : ZMod 27)} := by
    apply le_antisymm
    · rw [totalRedIdeal_le_iff_forall]
      intro i j hij
      simp only [pairTraceIdeal, zmodCubeGma, hij, hij.symm, ↓reduceIte,
        Ideal.span_singleton_mul_span_singleton, hmul, le_rfl]
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      refine le_trans ?_ (pairTraceIdeal_le_totalRedIdeal zmodCubeGma hne)
      simp only [pairTraceIdeal, zmodCubeGma, hne, hne.symm, ↓reduceIte,
        Ideal.span_singleton_mul_span_singleton, hmul, le_rfl]
  refine ⟨isIdealGma_uniform_offDiag _, heq, ?_⟩
  rw [heq, ne_eq, Ideal.span_singleton_eq_bot]
  decide

/-- **Sharpness Obstruction (Rank 2)**: over `ZMod 27`, `totalRedIdeal zmodCubeGma ≠ ⊥` obstructs
unquotiented diagonal trace multiplicativity (`∃ A B, T(A * B) ≠ ∑_i A_{i,i} B_{i,i}`). -/
theorem zmodCube_diag_trace_obstruction :
    ∃ x y : idealSubalgebra zmodCubeGma totalRedIdeal_zmodCubeGma.1,
      idealGmaTrace zmodCubeGma totalRedIdeal_zmodCubeGma.1 (x * y) ≠
        ∑ i : Fin 2, x.1 i i * y.1 i i := by
  let hA := totalRedIdeal_zmodCubeGma.1
  have h01 : (3 : ZMod 27) ∈ zmodCubeGma.entryIdeal 0 1 := by
    simp [zmodCubeGma, (by decide : (0 : Fin 2) ≠ 1)]
  have h10 : (3 : ZMod 27) ∈ zmodCubeGma.entryIdeal 1 0 := by
    simp [zmodCubeGma, (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨elemIdealMat zmodCubeGma hA 0 1 3 h01, elemIdealMat zmodCubeGma hA 1 0 3 h10, ?_⟩
  rw [idealGmaTrace_elemIdealMat_mul]
  change (3 : ZMod 27) * 3 ≠ ∑ i : Fin 2,
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (3 : ZMod 27)) i i *
      (Matrix.single (1 : Fin 2) (0 : Fin 2) (3 : ZMod 27)) i i
  decide

/-- Two-block partition `twoBlockPart : Fin 3 → Fin 2` grouping `{0, 1}` vs `{2}`. -/
def twoBlockPart : Fin 3 → Fin 2 | 0 => 0 | 1 => 0 | 2 => 1

/-- Closed rank-`3` non-diagonal GMA over `ZMod 8` with `(2)` inside `{0, 1}` and `(4)` across
`{0, 1} | {2}`. -/
def rankThreeGma : IdealGmaAlgebra (ZMod 8) 3 where
  entryIdeal i j :=
    if i = j then ⊤
    else if twoBlockPart i = twoBlockPart j then Ideal.span {(2 : ZMod 8)}
    else Ideal.span {(4 : ZMod 8)}

/-- `rankThreeGma` satisfies `IsIdealGma` and has nonzero entry ideals in every position. -/
theorem isIdealGma_rankThreeGma :
    IsIdealGma rankThreeGma ∧ ∀ i j : Fin 3, rankThreeGma.entryIdeal i j ≠ ⊥ := by
  let I2 : Ideal (ZMod 8) := Ideal.span {(2 : ZMod 8)}
  let I4 : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)}
  have h4le2 : I4 ≤ I2 := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
    exact ⟨2, by decide⟩
  have h2mul2 : I2 * I2 = I4 := by
    change Ideal.span {(2 : ZMod 8)} * Ideal.span {(2 : ZMod 8)} = Ideal.span {(4 : ZMod 8)}
    rw [Ideal.span_singleton_mul_span_singleton, (by decide : (2 : ZMod 8) * 2 = 4)]
  have hoff_le : ∀ p q : Fin 3, p ≠ q → rankThreeGma.entryIdeal p q ≤ I2 := fun p q hpq => by
    simp only [rankThreeGma, hpq, ↓reduceIte]
    by_cases hb : twoBlockPart p = twoBlockPart q
    · simp [hb, I2]
    · simpa [hb, I4] using h4le2
  have hle_off : ∀ p q : Fin 3, p ≠ q → I4 ≤ rankThreeGma.entryIdeal p q := fun p q hpq => by
    simp only [rankThreeGma, hpq, ↓reduceIte]
    by_cases hb : twoBlockPart p = twoBlockPart q
    · simpa [hb, I2] using h4le2
    · simp [hb, I4]
  refine ⟨⟨fun i => by simp [rankThreeGma], fun i j k => ?_⟩, fun i j => ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp [rankThreeGma]
    · by_cases hij : i = j
      · subst hij
        rw [(by simp [rankThreeGma] : rankThreeGma.entryIdeal i i = ⊤), Ideal.top_mul]
      · by_cases hjk : j = k
        · subst hjk
          rw [(by simp [rankThreeGma] : rankThreeGma.entryIdeal j j = ⊤), Ideal.mul_top]
        · exact (Ideal.mul_mono (hoff_le i j hij) (hoff_le j k hjk)).trans
            (h2mul2.le.trans (hle_off i k hik))
  · simp only [rankThreeGma]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact fun hbot => absurd (Ideal.mem_bot.mp (hbot ▸ Submodule.mem_top : (1 : ZMod 8) ∈ ⊥))
        (by decide)
    · by_cases hblk : twoBlockPart i = twoBlockPart j
      · simp only [hij, hblk, ↓reduceIte, ne_eq, Ideal.span_singleton_eq_bot]
        decide
      · simp only [hij, hblk, ↓reduceIte, ne_eq, Ideal.span_singleton_eq_bot]
        decide

/-- Strict partition hierarchy on `rankThreeGma`:
`partRedIdeal rankThreeGma twoBlockPart = ⊥ < totalRedIdeal rankThreeGma = Ideal.span {4}`. -/
theorem partRedIdeal_lt_totalRedIdeal_rankThree :
    partRedIdeal rankThreeGma twoBlockPart = ⊥ ∧
      totalRedIdeal rankThreeGma = Ideal.span {(4 : ZMod 8)} ∧
      partRedIdeal rankThreeGma twoBlockPart < totalRedIdeal rankThreeGma := by
  have hm : (2 : ZMod 8) * 2 = 4 := by decide
  have hz : (4 : ZMod 8) * 4 = 0 := by decide
  have hpart : partRedIdeal rankThreeGma twoBlockPart = ⊥ := by
    rw [eq_bot_iff, partRedIdeal_le_iff_forall]
    intro i j hij
    have hij_ne : i ≠ j := hij ∘ congrArg twoBlockPart
    simp only [pairTraceIdeal, rankThreeGma, hij_ne, hij_ne.symm, hij, hij.symm, ↓reduceIte,
      Ideal.span_singleton_mul_span_singleton, hz, Ideal.span_singleton_eq_bot.mpr rfl, le_rfl]
  have htot : totalRedIdeal rankThreeGma = Ideal.span {(4 : ZMod 8)} := by
    apply le_antisymm
    · rw [totalRedIdeal_le_iff_forall]
      intro i j hij
      simp only [pairTraceIdeal, rankThreeGma, hij, hij.symm, ↓reduceIte]
      by_cases hblk : twoBlockPart i = twoBlockPart j
      · rw [hblk]
        simp only [↓reduceIte, Ideal.span_singleton_mul_span_singleton, hm, le_rfl]
      · simp only [hblk, Ne.symm hblk, ↓reduceIte, Ideal.span_singleton_mul_span_singleton, hz,
          Ideal.span_singleton_eq_bot.mpr rfl, bot_le]
    · have hne01 : (0 : Fin 3) ≠ 1 := by decide
      refine le_trans ?_ (pairTraceIdeal_le_totalRedIdeal rankThreeGma hne01)
      simp only [pairTraceIdeal, rankThreeGma, hne01, hne01.symm, twoBlockPart, ↓reduceIte,
        Ideal.span_singleton_mul_span_singleton, hm, le_rfl]
  refine ⟨hpart, htot, ?_⟩
  rw [hpart, htot, bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
  decide

/-- Second closed ground `GmaMulAlgebra` producer `rankThreeMul` over `ZMod 8` of rank `3`. -/
def rankThreeMul : GmaMulAlgebra (ZMod 8) 3 (fun i j => ↥(rankThreeGma.entryIdeal i j)) :=
  toGmaMul rankThreeGma isIdealGma_rankThreeGma.1

/-- `rankThreeMul` satisfies `IsTraceGma` and exercises `unitDiag`, `diagTr`, and `mulMap`. -/
theorem rankThreeMul_fields_eval :
    IsTraceGma rankThreeMul ∧ (rankThreeMul.unitDiag 2).1 = 1 ∧
      rankThreeMul.diagTr 2 (rankThreeMul.unitDiag 2) = 1 ∧
      (rankThreeMul.mulMap 0 1 0
        ⟨2, by simp [rankThreeGma, (by decide : (0 : Fin 3) ≠ 1), twoBlockPart]⟩
        ⟨2, by simp [rankThreeGma, (by decide : (1 : Fin 3) ≠ 0), twoBlockPart]⟩).1 = 4 :=
  ⟨isTraceGma_toGmaMul rankThreeGma isIdealGma_rankThreeGma.1, rfl, rfl, by decide⟩

/-- **Sharpness Obstruction (Rank 3)**: on `rankThreeGma`, `totalRedIdeal ≠ ⊥` obstructs
unquotiented diagonal trace multiplicativity (`∃ A B, T(A * B) ≠ ∑_{i=0}^2 A_{i,i} B_{i,i}`). -/
theorem rankThree_diag_trace_obstruction :
    ∃ x y : idealSubalgebra rankThreeGma isIdealGma_rankThreeGma.1,
      idealGmaTrace rankThreeGma isIdealGma_rankThreeGma.1 (x * y) ≠
        ∑ i : Fin 3, x.1 i i * y.1 i i := by
  let hA := isIdealGma_rankThreeGma.1
  have h01 : (2 : ZMod 8) ∈ rankThreeGma.entryIdeal 0 1 := by
    simp [rankThreeGma, (by decide : (0 : Fin 3) ≠ 1), twoBlockPart]
  have h10 : (2 : ZMod 8) ∈ rankThreeGma.entryIdeal 1 0 := by
    simp [rankThreeGma, (by decide : (1 : Fin 3) ≠ 0), twoBlockPart]
  refine ⟨elemIdealMat rankThreeGma hA 0 1 2 h01, elemIdealMat rankThreeGma hA 1 0 2 h10, ?_⟩
  rw [idealGmaTrace_elemIdealMat_mul]
  change (2 : ZMod 8) * 2 ≠ ∑ i : Fin 3,
    (Matrix.single (0 : Fin 3) (1 : Fin 3) (2 : ZMod 8)) i i *
      (Matrix.single (1 : Fin 3) (0 : Fin 3) (2 : ZMod 8)) i i
  decide

/-- Multiplicity-free pair `signCharPair` of characters of `Multiplicative (ZMod 2)` over
`ZMod 3`. -/
def signCharPair : Fin 2 → Multiplicative (ZMod 2) →* ZMod 3
  | 0 => { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
  | 1 => { toFun := fun g => if Multiplicative.toAdd g = 0 then 1 else -1,
           map_one' := rfl, map_mul' := by decide }

/-- `signCharPair` satisfies `IsMultFree` over `ZMod 3`. -/
theorem isMultFree_signCharPair : IsMultFree signCharPair := by
  intro i j hij
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · decide
  · fin_cases j
    · decide
    · exact absurd rfl hij

/-- Unipotent upper-triangular representation `unipRep` with coincident residual characters. -/
def unipRep : Multiplicative (ZMod 3) →* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun g := Matrix.of fun i j : Fin 2 =>
    if i = j then 1 else if i = 0 ∧ j = 1 then Multiplicative.toAdd g else 0
  map_one' := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
  map_mul' g h := by
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    refine ⟨Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply], ?_⟩,
      Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply], by simp [Matrix.mul_apply]⟩⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, toAdd_mul]
    ring

/-- Every element `unipRep g` has residual trace `2 = 1 + 1` in `ZMod 3`. -/
theorem trace_unipRep_eq_two (g : Multiplicative (ZMod 3)) : (unipRep g).trace = 2 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp [unipRep, Matrix.diag]
  norm_num

private theorem idemp_comm_unipRep_eq_zero_or_one {E : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hE : IsIdempotentElem E)
    (hcomm : ∀ g : Multiplicative (ZMod 3), E * unipRep g = unipRep g * E) : E = 0 ∨ E = 1 := by
  let U := unipRep (Multiplicative.ofAdd 1)
  have hU : U 0 0 = 1 ∧ U 0 1 = 1 ∧ U 1 0 = 0 ∧ U 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have h1 : E * U = U * E := hcomm (Multiplicative.ofAdd 1)
  have h00 : (E * U) 0 0 = (U * E) 0 0 := congrFun (congrFun h1 0) 0
  have h01 : (E * U) 0 1 = (U * E) 0 1 := congrFun (congrFun h1 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2] at h00 h01
  have hc0 : E 1 0 = 0 := by linear_combination -h00
  have had : E 1 1 = E 0 0 := by linear_combination -h01
  have hsq00 : (E * E) 0 0 = E 0 0 := congrFun (congrFun hE.eq 0) 0
  have hsq01 : (E * E) 0 1 = E 0 1 := congrFun (congrFun hE.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hc0, had, mul_zero, add_zero] at hsq00 hsq01
  rcases (by decide : ∀ v : ZMod 3, v * v = v → v = 0 ∨ v = 1) (E 0 0) hsq00 with ha0 | ha1
  · left
    have hb0 : E 0 1 = 0 := by
      rw [ha0] at hsq01
      simpa using hsq01.symm
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨ha0, hb0⟩, Fin.forall_fin_two.mpr ⟨hc0, had.trans ha0⟩⟩
  · right
    have hb0 : E 0 1 = 0 := by
      rw [ha1, one_mul, mul_one] at hsq01
      linear_combination hsq01
    apply Matrix.ext
    rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨ha1, hb0⟩, Fin.forall_fin_two.mpr ⟨hc0, had.trans ha1⟩⟩

/-- **Sharpness Obstruction (Multiplicity-Freeness)**: when residual characters coincide on
`unipRep`, no nontrivial adapted Peirce idempotent pair commutes with `unipRep`. -/
theorem no_adapted_peirce_unipRep :
    ¬ ∃ e : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 3),
      IsPeirceFrame e ∧ e 0 ≠ 0 ∧ e 1 ≠ 0 ∧
        ∀ (g : Multiplicative (ZMod 3)) (i : Fin 2), e i * unipRep g = unipRep g * e i := by
  rintro ⟨e, he, he0, he1, hcomm⟩
  rcases idemp_comm_unipRep_eq_zero_or_one (he.1 0) (fun g => hcomm g 0) with h0 | h1
  · exact he0 h0
  · have hsum : e 0 + e 1 = 1 := by simpa [Fin.sum_univ_two] using he.2.2
    rw [h1] at hsum
    have he1_zero : e 1 = 1 - 1 := by
      rw [← add_sub_cancel_left (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) (e 1), hsum]
    rw [sub_self] at he1_zero
    exact he1 he1_zero

end NumberTheory.GaloisDeformation.AdaptedIdempGma
end
