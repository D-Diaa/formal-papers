module

public import PaperLib.InformationTheory.Coding.RankDistance
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.LinearAlgebra.End.RankOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linearized Endomorphisms, Rank-One Trace Maps, and Trace Adjoints

Over a finite field extension $E / F$ of degree $n = [E : F]$ with $q = |F|$, every $F$-linear
endomorphism of $E$ is uniquely represented as a $q$-linearized polynomial of $q$-degree $< n$.
This module develops the linearized-endomorphism representation, rank-one trace endomorphisms,
the trace-adjoint involution and its matrix-transpose bridge for square rank-metric codes, and
concrete verification witnesses over $\mathbb{F}_4 / \mathbb{F}_2$, all proved under standard Lean
axioms.

## Main declarations

* `RankMetric.frobCoeffEval`, `RankMetric.frobCoeffEvalLinearMap`,
  `RankMetric.frobCoeffEval_injective`, `RankMetric.frobCoeffEquiv`,
  `RankMetric.rank_toMatrix_frobCoeffEquiv`: the $F$-linear isomorphism
  $(E^n) \xrightarrow{\sim} \mathrm{End}_F(E)$ sending $(c_0, \dots, c_{n-1})$ to
  $x \mapsto \sum_{i < n} c_i x^{q^i}$, together with matrix rank identification.
* `RankMetric.traceRankOneEnd`, `RankMetric.frobCoeffEquiv_symm_traceRankOneEnd`,
  `RankMetric.finrank_range_traceRankOneEnd_eq_one`,
  `RankMetric.rank_toMatrix_traceRankOneEnd_eq_one`,
  `RankMetric.exists_traceRankOneEnd_of_finrank_range_eq_one`,
  `RankMetric.exists_traceRankOneEnd_of_rank_toMatrix_eq_one`: rank-one trace endomorphisms
  $x \mapsto \alpha \, \mathrm{Tr}_{E/F}(\beta x)$, their Frobenius coefficients
  $(\alpha \beta^{q^i})_{i < n}$, and exact characterization of rank-one endomorphisms.
* `RankMetric.traceFormEquiv`, `RankMetric.traceAdj`, `RankMetric.trace_mul_traceAdj`,
  `RankMetric.frobCoeffEquiv_symm_traceAdj`, `RankMetric.toMatrix_traceAdj`,
  `RankMetric.areSquareLinearEquiv_map_traceAdj`: the trace-adjoint involution $f \mapsto f^\top$,
  its Frobenius-coefficient formula $c_i \mapsto c_{(-i) \bmod n}^{q^i}$, its matrix formula
  $M(f^\top) = G^{-1} M(f)^{\mathsf{T}} G$, and square linear equivalence under
  $f \mapsto f^\top$.
* Concrete non-vacuity and separation witnesses over `GaloisField 2 2` / `ZMod 2`.
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Frobenius Coefficient Isomorphism -/

section FrobeniusCoeff

variable (F E : Type*) [Field F] [Fintype F] [CommRing E] [Algebra F E]

private lemma frobPow_apply (k : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ k) x = x ^ (Fintype.card F ^ k) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

/-- Evaluation of a Frobenius coefficient tuple $c : \mathrm{Fin}\,n \to E$ (where
$n = [E : F]$ and $q = |F|$) as the $F$-linear endomorphism
$x \mapsto \sum_{i < n} c_i x^{q^i}$ on $E$. -/
noncomputable def frobCoeffEval (c : Fin (Module.finrank F E) → E) : E →ₗ[F] E where
  toFun x := ∑ i : Fin (Module.finrank F E), c i * x ^ (Fintype.card F ^ i.val)
  map_add' x y := by simp only [← frobPow_apply F E, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [← frobPow_apply F E, map_smul, Algebra.mul_smul_comm, Finset.smul_sum,
      RingHom.id_apply]

variable {F E}

/-- Pointwise function equality defining `RankMetric.frobCoeffEval`. -/
theorem frobCoeffEval_def (c : Fin (Module.finrank F E) → E) :
    ⇑(frobCoeffEval F E c) =
      fun x ↦ ∑ i : Fin (Module.finrank F E), c i * x ^ (Fintype.card F ^ i.val) := by rfl

/-- Evaluation formula for `RankMetric.frobCoeffEval`. -/
@[simp, grind =]
theorem frobCoeffEval_apply (c : Fin (Module.finrank F E) → E) (x : E) :
    frobCoeffEval F E c x =
      ∑ i : Fin (Module.finrank F E), c i * x ^ (Fintype.card F ^ i.val) := by rfl

variable (F E)

/-- The $F$-linear map sending a tuple of Frobenius coefficients $c : \mathrm{Fin}\,[E:F] \to E$
to the linearized endomorphism `RankMetric.frobCoeffEval F E c`. -/
noncomputable def frobCoeffEvalLinearMap :
    (Fin (Module.finrank F E) → E) →ₗ[F] (E →ₗ[F] E) where
  toFun := frobCoeffEval F E
  map_add' c₁ c₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext x; simp [Finset.smul_sum]

variable {F E}

/-- Evaluation formula for `RankMetric.frobCoeffEvalLinearMap`. -/
@[simp, grind =]
theorem frobCoeffEvalLinearMap_apply (c : Fin (Module.finrank F E) → E) :
    frobCoeffEvalLinearMap F E c = frobCoeffEval F E c := by rfl

end FrobeniusCoeff

section FrobeniusEquiv

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

private lemma frobCoeffEval_eq_sum_algHom (c : Fin (Module.finrank F E) → E) :
    frobCoeffEval F E c =
      ∑ i : Fin (Module.finrank F E),
        (LinearMap.mul F E (c i)).comp (FiniteField.frobeniusAlgHom F E ^ i.val).toLinearMap := by
  ext x
  simp only [frobCoeffEval_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.mul_apply', frobPow_apply]

/-- The map sending a Frobenius coefficient tuple $c : \mathrm{Fin}\,[E : F] \to E$ to the
endomorphism $x \mapsto \sum_{i < [E:F]} c_i x^{q^i}$ is injective. -/
theorem frobCoeffEval_injective : Function.Injective (frobCoeffEval F E) := by
  change Function.Injective (frobCoeffEvalLinearMap F E)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc; rw [frobCoeffEvalLinearMap_apply] at hc
  by_cases hn : Module.finrank F E = 0
  · ext i; exact (hn ▸ i).elim0
  · have : FiniteDimensional F E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
    have : Finite F := Finite.of_fintype F
    have : Finite E := Module.finite_of_finite F
    have hli : LinearIndependent E (fun i : Fin (Module.finrank F E) ↦
        (FiniteField.frobeniusAlgHom F E ^ i.val).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap F E E).comp _
        (FiniteField.bijective_frobeniusAlgHom_pow (K := F) (L := E)).injective
    have hsum : ∑ i : Fin (Module.finrank F E),
        c i • (FiniteField.frobeniusAlgHom F E ^ i.val).toLinearMap = 0 := by
      rw [frobCoeffEval_eq_sum_algHom] at hc
      convert hc using 2 with i; ext x; simp
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)

/-- For a finite extension $E / F$ over a finite field $F$, the $F$-linear isomorphism
$(\mathrm{Fin}\,[E:F] \to E) \simeq_F (E \to_F E)$ identifying tuples of Frobenius coefficients
with $F$-linear endomorphisms of $E$. -/
noncomputable def frobCoeffEquiv [FiniteDimensional F E] :
    (Fin (Module.finrank F E) → E) ≃ₗ[F] (E →ₗ[F] E) :=
  LinearEquiv.ofInjectiveOfFinrankEq (frobCoeffEvalLinearMap F E) (frobCoeffEval_injective F E)
    (by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_linearMap, mul_comm])

variable {F E}

/-- Underlying linear map of `RankMetric.frobCoeffEquiv`. -/
theorem toLinearMap_frobCoeffEquiv [FiniteDimensional F E] :
    (frobCoeffEquiv F E).toLinearMap = frobCoeffEvalLinearMap F E := by rfl

/-- Forward evaluation of `RankMetric.frobCoeffEquiv`. -/
@[simp, grind =]
theorem frobCoeffEquiv_apply [FiniteDimensional F E] (c : Fin (Module.finrank F E) → E) :
    frobCoeffEquiv F E c = frobCoeffEval F E c := by rfl

/-- Evaluating `RankMetric.frobCoeffEval` on `(frobCoeffEquiv F E).symm f` recovers `f`. -/
@[simp]
theorem frobCoeffEval_frobCoeffEquiv_symm [FiniteDimensional F E] (f : E →ₗ[F] E) :
    frobCoeffEval F E ((frobCoeffEquiv F E).symm f) = f := by
  rw [← frobCoeffEquiv_apply, LinearEquiv.apply_symm_apply]

/-- An endomorphism has zero Frobenius-coefficient tuple iff it is the zero endomorphism. -/
theorem frobCoeffEquiv_symm_eq_zero_iff [FiniteDimensional F E] (f : E →ₗ[F] E) :
    (frobCoeffEquiv F E).symm f = 0 ↔ f = 0 :=
  (frobCoeffEquiv F E).symm.map_eq_zero_iff

/-- The matrix rank of `frobCoeffEquiv F E c` in any basis `b` equals the `F`-dimension of the
range of `frobCoeffEval F E c`. -/
theorem rank_toMatrix_frobCoeffEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional F E] (b : Module.Basis ι F E) (c : Fin (Module.finrank F E) → E) :
    (LinearMap.toMatrix b b (frobCoeffEquiv F E c)).rank =
      Module.finrank F (LinearMap.range (frobCoeffEval F E c)) := by
  rw [frobCoeffEquiv_apply, LinearMap.rank_toMatrix]

end FrobeniusEquiv

/-! ### 2. Rank-One Trace Endomorphisms -/

section TraceRankOne

/-- The rank-one trace endomorphism $x \mapsto \alpha \, \mathrm{Tr}_{E/F}(\beta x)$ on an
$F$-algebra $E$, realized via `((Algebra.trace F E).comp (LinearMap.mul F E β)).smulRight α`. -/
noncomputable def traceRankOneEnd (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    (α β : E) : E →ₗ[F] E :=
  ((Algebra.trace F E).comp (LinearMap.mul F E β)).smulRight α

/-- Unfolding characterization of `RankMetric.traceRankOneEnd`. -/
theorem traceRankOneEnd_def (F E : Type*) [CommRing F] [CommRing E] [Algebra F E] (α β : E) :
    traceRankOneEnd F E α β =
      ((Algebra.trace F E).comp (LinearMap.mul F E β)).smulRight α := by rfl

/-- Evaluation formula for `RankMetric.traceRankOneEnd`. -/
@[simp, grind =]
theorem traceRankOneEnd_apply {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (α β x : E) :
    traceRankOneEnd F E α β x = α * algebraMap F E (Algebra.trace F E (β * x)) := by
  change (Algebra.trace F E (β * x)) • α = α * algebraMap F E (Algebra.trace F E (β * x))
  rw [Algebra.smul_def, mul_comm]

/-- Left zero vanishes for `RankMetric.traceRankOneEnd`. -/
@[simp]
theorem traceRankOneEnd_zero_left (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    (β : E) : traceRankOneEnd F E 0 β = 0 := by ext x; simp

/-- Right zero vanishes for `RankMetric.traceRankOneEnd`. -/
@[simp]
theorem traceRankOneEnd_zero_right (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    (α : E) : traceRankOneEnd F E α 0 = 0 := by ext x; simp

/-- Left $F$-scalar linearity of `RankMetric.traceRankOneEnd`. -/
theorem traceRankOneEnd_smul_left {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (r : F) (α β : E) : traceRankOneEnd F E (r • α) β = r • traceRankOneEnd F E α β := by
  ext x; simp [Algebra.smul_def, mul_assoc, mul_left_comm]

/-- Right $F$-scalar linearity of `RankMetric.traceRankOneEnd`. -/
theorem traceRankOneEnd_smul_right {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (r : F) (α β : E) : traceRankOneEnd F E α (r • β) = r • traceRankOneEnd F E α β := by
  ext x; rw [LinearMap.smul_apply, traceRankOneEnd_apply, traceRankOneEnd_apply, smul_mul_assoc,
    map_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring

/-- Frobenius coefficients of the rank-one trace endomorphism `traceRankOneEnd F E α β`:
its $i$-th Frobenius coefficient is $\alpha \beta^{q^i}$. -/
theorem frobCoeffEquiv_symm_traceRankOneEnd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (α β : E) (i : Fin (Module.finrank F E)) :
    (frobCoeffEquiv F E).symm (traceRankOneEnd F E α β) i = α * β ^ (Fintype.card F ^ i.val) := by
  suffices h : (frobCoeffEquiv F E).symm (traceRankOneEnd F E α β) =
      fun j : Fin (Module.finrank F E) ↦ α * β ^ (Fintype.card F ^ j.val) from congrFun h i
  rw [LinearEquiv.symm_apply_eq, frobCoeffEquiv_apply]; ext x
  rw [traceRankOneEnd_apply, frobCoeffEval_apply]
  have : Finite F := Finite.of_fintype F; have : Finite E := Module.finite_of_finite F
  rw [FiniteField.algebraMap_trace_eq_sum_pow F E (β * x), Nat.card_eq_fintype_card,
    ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_assoc]

/-- Over a finite extension $E / F$ of finite fields, `traceRankOneEnd F E α β` has
$1$-dimensional range over $F$ if and only if $\alpha \neq 0$ and $\beta \neq 0$. -/
theorem finrank_range_traceRankOneEnd_eq_one {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (α β : E) :
    Module.finrank F (LinearMap.range (traceRankOneEnd F E α β)) = 1 ↔ α ≠ 0 ∧ β ≠ 0 := by
  constructor
  · intro h
    have hne : traceRankOneEnd F E α β ≠ 0 := fun h0 ↦ by
      rw [h0, LinearMap.range_zero, finrank_bot] at h; omega
    exact ⟨fun hα ↦ hne (by simp [hα]), fun hβ ↦ hne (by simp [hβ])⟩
  · rintro ⟨hα, hβ⟩
    have : Finite E := Module.finite_of_finite F
    have hsurj : Function.Surjective ((Algebra.trace F E).comp (LinearMap.mul F E β)) := by
      intro r; obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := F) (L := E) r
      exact ⟨β⁻¹ * y, by simp [mul_inv_cancel_left₀ hβ, hy]⟩
    rw [traceRankOneEnd_def, LinearMap.range_smulRight_of_surjective (v := α) hsurj,
      finrank_span_singleton hα]

/-- In any finite $F$-basis `b` of $E$, the matrix of `traceRankOneEnd F E α β` has rank $1$
if and only if $\alpha \neq 0$ and $\beta \neq 0$. -/
theorem rank_toMatrix_traceRankOneEnd_eq_one {F E ι : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (α β : E) :
    (LinearMap.toMatrix b b (traceRankOneEnd F E α β)).rank = 1 ↔ α ≠ 0 ∧ β ≠ 0 := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  rw [LinearMap.rank_toMatrix, finrank_range_traceRankOneEnd_eq_one]

section TraceFormBridge

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- The $F$-linear isomorphism $E \simeq_F \mathrm{Dual}_F(E)$ induced by the nondegenerate
trace bilinear form `Algebra.traceForm F E`. -/
noncomputable def traceFormEquiv : E ≃ₗ[F] Module.Dual F E :=
  have : Finite E := Module.finite_of_finite F
  LinearEquiv.ofInjectiveOfFinrankEq (Algebra.traceForm F E)
    (fun y₁ y₂ h ↦ by
      rw [← sub_eq_zero]
      exact (traceForm_nondegenerate F E).1 (y₁ - y₂) fun x ↦ by
        rw [map_sub, LinearMap.sub_apply, h, sub_self])
    (Module.finrank_linearMap_self F F E).symm

variable {F E}

/-- Evaluation formula for `RankMetric.traceFormEquiv`. -/
@[simp, grind =]
theorem traceFormEquiv_apply (y x : E) :
    traceFormEquiv F E y x = Algebra.trace F E (y * x) := by rfl

end TraceFormBridge

/-- Every $F$-linear endomorphism $f : E \to_F E$ of range dimension $1$ over a finite field $F$
has the form `traceRankOneEnd F E α β` for some nonzero $\alpha, \beta \in E$. -/
theorem exists_traceRankOneEnd_of_finrank_range_eq_one {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {f : E →ₗ[F] E}
    (hf : Module.finrank F (LinearMap.range f) = 1) :
    ∃ α β : E, α ≠ 0 ∧ β ≠ 0 ∧ f = traceRankOneEnd F E α β := by
  obtain ⟨⟨α, hαmem⟩, hαne0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank F (LinearMap.range f))
  have hα : α ≠ 0 := fun h ↦ hαne0 (Subtype.ext h)
  have hspan : F ∙ α = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hαmem))
      (by rw [finrank_span_singleton hα, hf])
  let g : F ≃ₗ[F] (F ∙ α) := LinearEquiv.toSpanNonzeroSingleton F E α hα
  let φ : E →ₗ[F] F :=
    g.symm.toLinearMap.comp (f.codRestrict (F ∙ α) fun x ↦ hspan ▸ LinearMap.mem_range_self f x)
  have hfx : ∀ x : E, f x = φ x • α := fun x ↦
    (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul (R := F) (M := E)
      (x := α) hα ⟨f x, hspan ▸ LinearMap.mem_range_self f x⟩).symm
  obtain ⟨β, hβ⟩ := (traceFormEquiv F E).surjective φ
  have hφx : ∀ x : E, φ x = Algebra.trace F E (β * x) := fun x ↦
    (LinearMap.congr_fun hβ x).symm
  have hβne : β ≠ 0 := fun h0 ↦ by
    have hf0 : f = 0 := by ext x; rw [hfx x, hφx x, h0, zero_mul, map_zero, zero_smul]; rfl
    rw [hf0, LinearMap.range_zero, finrank_bot] at hf; omega
  refine ⟨α, β, hα, hβne, ?_⟩
  ext x; rw [hfx x, hφx x, traceRankOneEnd_apply, Algebra.smul_def, mul_comm]

/-- Every $F$-linear endomorphism $f : E \to_F E$ whose matrix in a finite basis `b` has rank $1$
has the form `traceRankOneEnd F E α β` for some nonzero $\alpha, \beta \in E$. -/
theorem exists_traceRankOneEnd_of_rank_toMatrix_eq_one {F E ι : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {f : E →ₗ[F] E} (hf : (LinearMap.toMatrix b b f).rank = 1) :
    ∃ α β : E, α ≠ 0 ∧ β ≠ 0 ∧ f = traceRankOneEnd F E α β := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  rw [LinearMap.rank_toMatrix] at hf
  exact exists_traceRankOneEnd_of_finrank_range_eq_one hf

end TraceRankOne

/-! ### 3. Trace-Adjoint Formula and Matrix Transpose Bridge -/

section TraceAdjoint

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- The $F$-linear trace-adjoint operator $f \mapsto f^\top$ on $\mathrm{End}_F(E)$, characterized
uniquely by $\mathrm{Tr}_{E/F}(f(x) y) = \mathrm{Tr}_{E/F}(x f^\top(y))$ for all $x, y \in E$. -/
noncomputable def traceAdj : (E →ₗ[F] E) →ₗ[F] (E →ₗ[F] E) where
  toFun f :=
    { toFun := fun y ↦ (traceFormEquiv F E).symm ((Algebra.traceForm F E y).comp f)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_comp]
      map_smul' := fun _ _ ↦ by simp only [map_smul, LinearMap.smul_comp, RingHom.id_apply] }
  map_add' f₁ f₂ := by
    ext y; change (traceFormEquiv F E).symm ((Algebra.traceForm F E y).comp (f₁ + f₂)) = _
    rw [LinearMap.comp_add, map_add]; rfl
  map_smul' r f := by
    ext y; change (traceFormEquiv F E).symm ((Algebra.traceForm F E y).comp (r • f)) = _
    rw [LinearMap.comp_smul, map_smul]; rfl

variable {F E}

/-- Defining formula for `RankMetric.traceAdj`. -/
theorem traceAdj_def (f : E →ₗ[F] E) (y : E) :
    traceAdj F E f y = (traceFormEquiv F E).symm ((Algebra.traceForm F E y).comp f) := by rfl

/-- Adjointness identity for `RankMetric.traceAdj`:
$\mathrm{Tr}_{E/F}(f(x) y) = \mathrm{Tr}_{E/F}(x f^\top(y))$. -/
theorem trace_mul_traceAdj (f : E →ₗ[F] E) (x y : E) :
    Algebra.trace F E (f x * y) = Algebra.trace F E (x * traceAdj F E f y) := by
  have h := LinearMap.congr_fun
    ((traceFormEquiv F E).apply_symm_apply ((Algebra.traceForm F E y).comp f)) x
  rw [traceFormEquiv_apply, LinearMap.comp_apply, Algebra.traceForm_apply] at h
  rw [mul_comm (f x) y, ← h, traceAdj_def, mul_comm x]

/-- Uniqueness characterization of `RankMetric.traceAdj`: any $g : E \to_F E$ satisfying
$\mathrm{Tr}_{E/F}(f(x) y) = \mathrm{Tr}_{E/F}(x g(y))$ for all $x, y$ equals `traceAdj F E f`. -/
theorem eq_traceAdj_of_trace_mul_eq {f g : E →ₗ[F] E}
    (h : ∀ x y : E, Algebra.trace F E (f x * y) = Algebra.trace F E (x * g y)) :
    g = traceAdj F E f := by
  ext y; rw [← sub_eq_zero]
  have : Finite E := Module.finite_of_finite F
  exact (traceForm_nondegenerate F E).1 (g y - traceAdj F E f y) fun x ↦ by
    rw [Algebra.traceForm_apply, mul_sub_right_distrib, map_sub, mul_comm (g y) x,
      mul_comm (traceAdj F E f y) x, ← h x y, trace_mul_traceAdj, sub_self]

/-- `RankMetric.traceAdj` is an involution: `(traceAdj F E) (traceAdj F E f) = f`. -/
@[simp]
theorem traceAdj_traceAdj (f : E →ₗ[F] E) : traceAdj F E (traceAdj F E f) = f := by
  refine (eq_traceAdj_of_trace_mul_eq fun x y ↦ ?_).symm
  rw [mul_comm (traceAdj F E f x) y, ← trace_mul_traceAdj, mul_comm (f y) x]

/-- The trace adjoint of the identity endomorphism is the identity. -/
@[simp]
theorem traceAdj_id : traceAdj F E LinearMap.id = LinearMap.id :=
  (eq_traceAdj_of_trace_mul_eq fun _ _ ↦ rfl).symm

/-- Anti-multiplicativity of `RankMetric.traceAdj`: `(f ∘ g)ᵀ = gᵀ ∘ fᵀ`. -/
theorem traceAdj_comp (f g : E →ₗ[F] E) :
    traceAdj F E (f.comp g) = (traceAdj F E g).comp (traceAdj F E f) := by
  refine (eq_traceAdj_of_trace_mul_eq fun x y ↦ ?_).symm
  simp only [LinearMap.comp_apply, trace_mul_traceAdj]

/-- The trace adjoint swaps the parameters of a rank-one trace endomorphism:
`(traceRankOneEnd F E α β)ᵀ = traceRankOneEnd F E β α`. -/
@[simp]
theorem traceAdj_traceRankOneEnd (α β : E) :
    traceAdj F E (traceRankOneEnd F E α β) = traceRankOneEnd F E β α := by
  refine (eq_traceAdj_of_trace_mul_eq fun x y ↦ ?_).symm
  simp only [traceRankOneEnd_apply]
  have h1 : α * algebraMap F E (Algebra.trace F E (β * x)) * y =
      Algebra.trace F E (β * x) • (α * y) := by rw [Algebra.smul_def]; ring
  have h2 : x * (β * algebraMap F E (Algebra.trace F E (α * y))) =
      Algebra.trace F E (α * y) • (β * x) := by rw [Algebra.smul_def]; ring
  rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end TraceAdjoint

section TraceAdjointFrob

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [FiniteDimensional F E]

private lemma trace_frobenius_pow (z : E) (m : ℕ) :
    Algebra.trace F E (z ^ (Fintype.card F ^ m)) = Algebra.trace F E z := by
  have : Finite E := Module.finite_of_finite F
  apply (algebraMap F E).injective
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have hpow : z ^ (Fintype.card F ^ (m + 1)) =
        FiniteField.frobeniusAlgHom F E (z ^ (Fintype.card F ^ m)) := by
      rw [FiniteField.coe_frobeniusAlgHom, pow_succ, pow_mul]
    have hfix : (algebraMap F E (Algebra.trace F E (z ^ (Fintype.card F ^ m)))) ^
        Fintype.card F = algebraMap F E (Algebra.trace F E (z ^ (Fintype.card F ^ m))) := by
      rw [← map_pow, FiniteField.pow_card]
    rw [hpow, ← hfix, FiniteField.algebraMap_trace_eq_sum_pow F E _,
      FiniteField.algebraMap_trace_eq_sum_pow F E _]
    symm
    rw [show ∀ w : E, w ^ Fintype.card F = FiniteField.frobeniusAlgHom F E w from
      fun _ ↦ by rw [FiniteField.coe_frobeniusAlgHom], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_pow _ _ _

private lemma pow_card_pow_add_neg (i : Fin (Module.finrank F E)) (x : E) :
    x ^ (Fintype.card F ^ (i.val + (-i).val)) = x := by
  have : Finite E := Module.finite_of_finite F
  have hn : 0 < Module.finrank F E := Module.finrank_pos
  have hsum : i.val + (-i).val = if i.val = 0 then 0 else Module.finrank F E := by
    rw [Fin.val_neg']; split_ifs with h0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsum]; split_ifs
  · simp
  · rw [← Nat.card_eq_fintype_card, ← TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
    have hpow : (FiniteField.frobeniusAlgHom F E) ^ Module.finrank F E = 1 := by
      rw [← FiniteField.orderOf_frobeniusAlgHom (K := F) (L := E), pow_orderOf_eq_one]
    rw [hpow, AlgHom.one_apply]

/-- Frobenius coefficients of the trace adjoint of a linearized endomorphism:
the $i$-th Frobenius coefficient of `(frobCoeffEval F E c)ᵀ` is
`c ⟨(n - i.val) % n, _⟩ ^ (q ^ i.val)`, where $n = [E : F]$ and $q = |F|$. -/
theorem frobCoeffEquiv_symm_traceAdj (c : Fin (Module.finrank F E) → E)
    (i : Fin (Module.finrank F E)) :
    (frobCoeffEquiv F E).symm (traceAdj F E (frobCoeffEval F E c)) i =
      (c ⟨(Module.finrank F E - i.val) % Module.finrank F E,
        Nat.mod_lt _ Module.finrank_pos⟩) ^ (Fintype.card F ^ i.val) := by
  let n : ℕ := Module.finrank F E
  let c' : Fin n → E := fun j ↦ (c (-j)) ^ (Fintype.card F ^ j.val)
  have hadj : traceAdj F E (frobCoeffEval F E c) = frobCoeffEval F E c' := by
    refine (eq_traceAdj_of_trace_mul_eq fun x y ↦ ?_).symm
    rw [frobCoeffEval_apply, frobCoeffEval_apply, Finset.sum_mul, Finset.mul_sum,
      map_sum, map_sum, ← Equiv.sum_comp (Equiv.neg (Fin n))
        (fun j : Fin n ↦ Algebra.trace F E (c j * x ^ (Fintype.card F ^ j.val) * y))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Equiv.neg_apply, ← trace_frobenius_pow (F := F) (E := E) _ j.val,
      mul_pow, mul_pow, ← pow_mul, ← pow_add, add_comm ((-j).val) j.val,
      pow_card_pow_add_neg (F := F) (E := E) j x]
    congr 1; simp only [c']; ring
  have hneg : (-i : Fin (Module.finrank F E)) =
      ⟨(Module.finrank F E - i.val) % Module.finrank F E, Nat.mod_lt _ Module.finrank_pos⟩ :=
    Fin.ext (Fin.val_neg' i)
  have hsymm := congrFun ((frobCoeffEquiv F E).symm_apply_apply c') i
  rw [frobCoeffEquiv_apply, ← hadj] at hsymm
  simpa [c', hneg] using hsymm

end TraceAdjointFrob

section TraceAdjointMatrix

/-- Matrix equation relating the trace adjoint `traceAdj F E f` and the Gram matrix
$G = (\mathrm{Tr}_{E/F}(b_i b_j))_{i,j}$ of the trace form in a basis `b`:
$G \cdot M(f^\top) = M(f)^{\mathsf{T}} \cdot G$. -/
theorem traceForm_toMatrix_mul_toMatrix_traceAdj {F E ι : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] [FiniteDimensional F E]
    (b : Module.Basis ι F E) (f : E →ₗ[F] E) :
    (Algebra.traceForm F E).toMatrix b * LinearMap.toMatrix b b (traceAdj F E f) =
      (LinearMap.toMatrix b b f)ᵀ * (Algebra.traceForm F E).toMatrix b := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ k : ι, (Algebra.traceForm F E).toMatrix b i k *
      LinearMap.toMatrix b b (traceAdj F E f) k j =
      Algebra.trace F E (b i * traceAdj F E f (b j)) := by
    have hrep : traceAdj F E f (b j) =
        ∑ k : ι, LinearMap.toMatrix b b (traceAdj F E f) k j • b k := by
      simp_rw [LinearMap.toMatrix_apply]; exact (b.sum_repr _).symm
    rw [hrep, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, Algebra.traceForm_toMatrix, mul_comm]
  have h2 : ∑ k : ι, (LinearMap.toMatrix b b f)ᵀ i k * (Algebra.traceForm F E).toMatrix b k j =
      Algebra.trace F E (f (b i) * b j) := by
    have hrep : f (b i) = ∑ k : ι, LinearMap.toMatrix b b f k i • b k := by
      simp_rw [LinearMap.toMatrix_apply]; exact (b.sum_repr _).symm
    rw [hrep, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Algebra.traceForm_toMatrix,
        Matrix.transpose_apply]
  rw [h1, h2, trace_mul_traceAdj]

/-- The Gram matrix `(Algebra.traceForm F E).toMatrix b` induces a bijective linear endomorphism
on `ι → F`. -/
theorem bijective_mulVecLin_toMatrix_traceForm {F E ι : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    Function.Bijective ((Algebra.traceForm F E).toMatrix b).mulVecLin := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : Finite E := Module.finite_of_finite F
  have hinj : Function.Injective ((Algebra.traceForm F E).toMatrix b).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let y : E := ∑ j : ι, v j • b j
    have hy0 : y = 0 := (traceForm_nondegenerate F E).1 y fun x ↦ by
      rw [Algebra.traceForm_apply, ← b.sum_repr x, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
      have hrow : ∑ j : ι, Algebra.trace F E (b i * b j) * v j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Algebra.traceForm_toMatrix] using congrFun hv i
      have hytrace : Algebra.trace F E (y * b i) = 0 := by
        rw [mul_comm y (b i)]
        simpa [y, Finset.mul_sum, map_sum, Algebra.mul_smul_comm, map_smul, smul_eq_mul,
          mul_comm] using hrow
      rw [hytrace, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hy0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Explicit matrix formula for the trace adjoint in any finite basis `b` of `E / F`:
$M(f^\top) = G^{-1} M(f)^{\mathsf{T}} G$, where $G = (\mathrm{Tr}_{E/F}(b_i b_j))_{i,j}$. -/
theorem toMatrix_traceAdj {F E ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] [FiniteDimensional F E]
    (b : Module.Basis ι F E) (f : E →ₗ[F] E) :
    LinearMap.toMatrix b b (traceAdj F E f) =
      ((Algebra.traceForm F E).toMatrix b)⁻¹ * (LinearMap.toMatrix b b f)ᵀ *
        (Algebra.traceForm F E).toMatrix b := by
  let G : Matrix ι ι F := (Algebra.traceForm F E).toMatrix b
  have hGu : IsUnit G :=
    bijective_mulVecLin_toMatrix_traceForm b |> bijective_mulVecLin_iff_isUnit.mp
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hGu)
  rw [← Matrix.one_mul (LinearMap.toMatrix b b (traceAdj F E f)), ← hGinv, Matrix.mul_assoc,
    traceForm_toMatrix_mul_toMatrix_traceAdj, ← Matrix.mul_assoc]

/-- The trace-adjoint map `traceAdj F E` induces a square linear equivalence of matrix codes
in any basis `b`: `C.map toMatrix` and `(C.map traceAdj).map toMatrix` are square linearly
equivalent. -/
theorem areSquareLinearEquiv_map_traceAdj {F E ι : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] [FiniteDimensional F E]
    (b : Module.Basis ι F E) (C : Submodule F (E →ₗ[F] E)) :
    AreSquareLinearEquiv (C.map (LinearMap.toMatrix b b).toLinearMap)
      ((C.map (traceAdj F E)).map (LinearMap.toMatrix b b).toLinearMap) := by
  let G : Matrix ι ι F := (Algebra.traceForm F E).toMatrix b
  have hGbij : Function.Bijective G.mulVecLin := bijective_mulVecLin_toMatrix_traceForm b
  have hGdet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (bijective_mulVecLin_iff_isUnit.mp hGbij)
  have hGinv_bij : Function.Bijective (G⁻¹).mulVecLin := bijective_mulVecLin_iff_isUnit.mpr
    ⟨⟨G⁻¹, G, Matrix.nonsing_inv_mul G hGdet, Matrix.mul_nonsing_inv G hGdet⟩, rfl⟩
  refine areSquareLinearEquiv_iff.mpr (Or.inr ⟨G⁻¹, G, hGinv_bij, hGbij, ?_⟩)
  rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext f i j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    matrixTransposeBimulLinearMap_apply]
  exact congrFun (congrFun (toMatrix_traceAdj b f) i) j

end TraceAdjointMatrix

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses on `GaloisField 2 2` -/

section ConcreteWitnesses

/-- Concrete rank-one witness over `ZMod 2` and `GaloisField 2 2`: `traceRankOneEnd` at `(1, 1)`
has 1-dimensional range, matrix rank `1`, constant Frobenius coefficients `1`, and is fixed by
`traceAdj`. -/
theorem finrank_range_traceRankOneEnd_galoisField_two_two :
    let F := ZMod 2
    let E := GaloisField 2 2
    let f := traceRankOneEnd F E 1 1
    let b := Module.finBasis F E
    Module.finrank F (LinearMap.range f) = 1 ∧
      (LinearMap.toMatrix b b f).rank = 1 ∧
      (∀ i, (frobCoeffEquiv F E).symm f i = 1) ∧
      traceAdj F E f = f := by
  have h1 : (1 : GaloisField 2 2) ≠ 0 := one_ne_zero
  refine ⟨(finrank_range_traceRankOneEnd_eq_one 1 1).mpr ⟨h1, h1⟩,
    (rank_toMatrix_traceRankOneEnd_eq_one (Module.finBasis (ZMod 2) (GaloisField 2 2)) 1 1).mpr
      ⟨h1, h1⟩,
    fun i ↦ by rw [frobCoeffEquiv_symm_traceRankOneEnd, one_pow, mul_one],
    traceAdj_traceRankOneEnd 1 1⟩

/-- Concrete rank-two witness over `ZMod 2` and `GaloisField 2 2`: the identity endomorphism has
range dimension `2 ≠ 1`, Frobenius coefficient `(1, 0)`, and is fixed by `traceAdj`. -/
theorem finrank_range_id_galoisField_two_two_ne_one :
    let F := ZMod 2
    let E := GaloisField 2 2
    let f : E →ₗ[F] E := LinearMap.id
    let c : Fin (Module.finrank F E) → E := fun i ↦ if i.val = 0 then 1 else 0
    Module.finrank F (LinearMap.range f) = 2 ∧
      Module.finrank F (LinearMap.range f) ≠ 1 ∧
      (frobCoeffEquiv F E).symm f = c ∧
      traceAdj F E f = f := by
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  have hid : frobCoeffEval (ZMod 2) (GaloisField 2 2)
      (fun i ↦ if i.val = 0 then (1 : GaloisField 2 2) else 0) = LinearMap.id := by
    ext x; rw [frobCoeffEval_apply, LinearMap.id_apply]
    let i0 : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) := ⟨0, Module.finrank_pos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
      Finset.sum_eq_zero fun i hi ↦ by
        simp [show i.val ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)],
      add_zero]; simp [i0]
  refine ⟨?_, ?_, ?_, traceAdj_id⟩
  · rw [LinearMap.range_id, finrank_top, hdim]
  · rw [LinearMap.range_id, finrank_top, hdim]; decide
  · rw [LinearEquiv.symm_apply_eq, frobCoeffEquiv_apply, hid]

/-- Concrete non-self-adjoint witness on `GaloisField 2 2` over `ZMod 2`: there exists an
endomorphism $f$ (namely $x \mapsto a x^2$ for $a \in \mathbb{F}_4 \setminus \mathbb{F}_2$) such
that `traceAdj (ZMod 2) (GaloisField 2 2) f ≠ f`. -/
theorem exists_traceAdj_ne_self_galoisField_two_two :
    ∃ f : GaloisField 2 2 →ₗ[ZMod 2] GaloisField 2 2,
      traceAdj (ZMod 2) (GaloisField 2 2) f ≠ f := by
  have hex : ∃ a : GaloisField 2 2, a ^ 2 ≠ a := by
    by_contra! hall
    have hsub : (Set.univ : Set (GaloisField 2 2)) ⊆
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1 : Set _) := fun x _ ↦ by
      rw [SetLike.mem_coe, IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card,
        ZMod.card, pow_one]
      exact hall x
    have htop : IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 1 = ⊤ :=
      SetLike.coe_injective (Set.eq_univ_of_univ_subset hsub)
    have htwo : (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 2) 2) = ⊤ := by
      ext x; simp only [IntermediateField.mem_frobeniusPow, IntermediateField.mem_top, iff_true,
        Nat.card_eq_fintype_card, ZMod.card]
      let _ := Fintype.ofFinite (GaloisField 2 2)
      have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), GaloisField.finrank 2 two_ne_zero,
          ZMod.card]
      rw [← hcard, FiniteField.pow_card]
    exact IntermediateField.frobeniusPow_one_ne_frobeniusPow_two_galoisField
      (htop.trans htwo.symm)
  obtain ⟨a, ha⟩ := hex
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  let c : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) → GaloisField 2 2 :=
    fun i ↦ if i.val = 1 then a else 0
  refine ⟨frobCoeffEval (ZMod 2) (GaloisField 2 2) c, fun heq ↦ ha ?_⟩
  let i1 : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) := ⟨1, by omega⟩
  have hcoeff := congrArg (fun g ↦ (frobCoeffEquiv (ZMod 2) (GaloisField 2 2)).symm g i1) heq
  rw [frobCoeffEquiv_symm_traceAdj] at hcoeff
  have hright : (frobCoeffEquiv (ZMod 2) (GaloisField 2 2)).symm
      (frobCoeffEval (ZMod 2) (GaloisField 2 2) c) i1 = a := by
    rw [← frobCoeffEquiv_apply, LinearEquiv.symm_apply_apply]; simp [c, i1]
  have hmod : (Module.finrank (ZMod 2) (GaloisField 2 2) - 1) %
      Module.finrank (ZMod 2) (GaloisField 2 2) = 1 := by rw [hdim]
  simpa [c, i1, hmod, ZMod.card, hright] using hcoeff

end ConcreteWitnesses

end RankMetric
