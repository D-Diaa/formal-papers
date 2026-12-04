module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Algebra.TemperleyLieb.Positivity

/-!
# Temperley–Lieb–Jones Projections, Wenzl Polynomials, and Coxeter Path Algebras

This module introduces Temperley–Lieb–Jones projection families and the set of admissible Jones
index values $\mathcal{J} = \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, establishes the
universal $*$-algebra homomorphism bridge to `TauCeti.TemperleyLieb` together with coherent Markov
trace rescaling and normalized Wenzl polynomial identities, and constructs the finite-dimensional
Coxeter–Dynkin $A_{m-1}$ path-algebra $*$-representations realizing every discrete index
$\beta_m = 4\cos^2(\pi/m)$ ($m \ge 3$).

## Main declarations

* `TauCeti.TemperleyLieb.IsTLJProjectionFamily`, `TauCeti.TemperleyLieb.jonesIndexValues`,
  `TauCeti.TemperleyLieb.one_le_of_mem_jonesIndexValues`,
  `TauCeti.TemperleyLieb.sqrt_mem_jonesLoopParameters_iff`: Temperley–Lieb–Jones projection
  families, admissible Jones index values, non-vacuity witnesses, and loop-parameter equivalence.
* `TauCeti.TemperleyLieb.IsTLJProjectionFamily.liftStarAlgHomOfSq`,
  `TauCeti.TemperleyLieb.IsTLJProjectionFamily.liftStarAlgHom`,
  `TauCeti.TemperleyLieb.existsUnique_starAlgHom_iff_isTLJProjectionFamily`,
  `TauCeti.TemperleyLieb.isMarkovTrace_of_coherent_tlj`, `TauCeti.TemperleyLieb.wenzlPoly`,
  `TauCeti.TemperleyLieb.wenzlPoly_inv_sq`, `TauCeti.TemperleyLieb.map_jonesWenzl_eq_wenzlPoly`:
  universal $*$-algebra bridge, coherent Markov trace construction, and normalized Wenzl
  polynomials.
* `TauCeti.TemperleyLieb.IsPathAdj`, `TauCeti.TemperleyLieb.pathVertexWeight`,
  `TauCeti.TemperleyLieb.pathVertexWeight_pos`, `TauCeti.TemperleyLieb.sum_pathVertexWeight_adj`,
  `TauCeti.TemperleyLieb.CoxeterPath`, `TauCeti.TemperleyLieb.pathProj`,
  `TauCeti.TemperleyLieb.inner_single_pathProj_single`,
  `TauCeti.TemperleyLieb.isTLJProjectionFamily_pathProj`,
  `TauCeti.TemperleyLieb.pathRepCoxeterPathAlgebra`:
  $A_{m-1}$ Perron–Frobenius eigenvector, path Hilbert space projections, and $*$-representation.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator
open Function Matrix TauCeti

namespace TauCeti.TemperleyLieb

/-- Real scalars coerced to $\mathbb{C}$ are self-adjoint (`TemperleyLieb` `Fact` instance). -/
scoped instance instFactIsSelfAdjointComplexOfReal (x : ℝ) : Fact (IsSelfAdjoint (x : ℂ)) :=
  ⟨Complex.conj_ofReal x⟩

/-! ### Temperley–Lieb–Jones projection families and admissible index values -/

section ProjectionFamily

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A tuple $E = (E_i)_{0 \le i < n - 1}$ in a unital $*$-algebra $A$ over $\mathbb{C}$ is a
*Temperley–Lieb–Jones projection family of index parameter $\beta$* if $\beta > 0$, each $E_i$ is
a self-adjoint idempotent, $E_i E_j = E_j E_i$ for $|i - j| \ge 2$, and
$E_i E_j E_i = \beta^{-1} E_i$ for $|i - j| = 1$. -/
def IsTLJProjectionFamily (β : ℝ) {n : ℕ} (E : Fin (n - 1) → A) : Prop :=
  0 < β ∧ (∀ i, IsStarProjection (E i)) ∧
    (∀ i j : Fin (n - 1), ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) → E i * E j = E j * E i) ∧
    ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
      E i * E j * E i = (β : ℂ)⁻¹ • E i

/-- Definitional unfolding of `IsTLJProjectionFamily`. -/
lemma isTLJProjectionFamily_def (β : ℝ) {n : ℕ} (E : Fin (n - 1) → A) :
    IsTLJProjectionFamily β E = (0 < β ∧ (∀ i, IsStarProjection (E i)) ∧
      (∀ i j : Fin (n - 1), ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) → E i * E j = E j * E i) ∧
      ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
        E i * E j * E i = (β : ℂ)⁻¹ • E i) := (rfl)

/-- Equivalence characterizing `IsTLJProjectionFamily β E`. -/
@[simp, grind =] lemma isTLJProjectionFamily_iff {β : ℝ} {n : ℕ} {E : Fin (n - 1) → A} :
    IsTLJProjectionFamily β E ↔ 0 < β ∧ (∀ i, IsStarProjection (E i)) ∧
      (∀ i j : Fin (n - 1), ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) → E i * E j = E j * E i) ∧
      ∀ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
        E i * E j * E i = (β : ℂ)⁻¹ • E i := Iff.rfl

namespace IsTLJProjectionFamily

variable {β : ℝ} {n : ℕ} {E : Fin (n - 1) → A}

/-- The index parameter $\beta$ of a Temperley–Lieb–Jones projection family is positive. -/
lemma pos (h : IsTLJProjectionFamily β E) : 0 < β := h.1

/-- Each generator $E_i$ of a Temperley–Lieb–Jones projection family is a $*$-projection. -/
lemma isStarProjection (h : IsTLJProjectionFamily β E) (i : Fin (n - 1)) :
    IsStarProjection (E i) := h.2.1 i

/-- Each generator $E_i$ satisfies $E_i^2 = E_i$. -/
lemma mul_self (h : IsTLJProjectionFamily β E) (i : Fin (n - 1)) : E i * E i = E i :=
  (h.isStarProjection i).isIdempotentElem.eq

/-- Each generator $E_i$ is self-adjoint ($E_i^* = E_i$). -/
lemma star_eq (h : IsTLJProjectionFamily β E) (i : Fin (n - 1)) : star (E i) = E i :=
  (h.isStarProjection i).isSelfAdjoint.star_eq

/-- Distant generators ($|i - j| \ge 2$) of a Temperley–Lieb–Jones family commute. -/
lemma commute_of_distant (h : IsTLJProjectionFamily β E) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : E i * E j = E j * E i := h.2.2.1 i j hij

/-- Adjacent generators ($|i - j| = 1$) satisfy $E_i E_j E_i = \beta^{-1} E_i$. -/
lemma mul_adjacent (h : IsTLJProjectionFamily β E) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : E i * E j * E i = (β : ℂ)⁻¹ • E i :=
  h.2.2.2 i j hij

/-- Restricting a projection family on $n$ strands to $k \le n$ strands. -/
lemma prefix_le (h : IsTLJProjectionFamily β E) {k : ℕ} (hk : k ≤ n) :
    IsTLJProjectionFamily β (n := k) (fun j : Fin (k - 1) ↦ E ⟨j, by omega⟩) :=
  ⟨h.pos, fun _ ↦ h.isStarProjection _, fun _ _ hij ↦ h.commute_of_distant hij,
    fun _ _ hij ↦ h.mul_adjacent hij⟩

/-- Image of a Temperley–Lieb–Jones projection family under a unital $*$-algebra homomorphism. -/
lemma map {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] (h : IsTLJProjectionFamily β E)
    (φ : A →⋆ₐ[ℂ] B) : IsTLJProjectionFamily β (fun i ↦ φ (E i)) :=
  ⟨h.pos, fun i ↦ ⟨by simp [IsIdempotentElem, ← map_mul, h.mul_self],
      by simp [IsSelfAdjoint, ← map_star, h.star_eq]⟩,
    fun i j hij ↦ by simp [← map_mul, h.commute_of_distant hij],
    fun i j hij ↦ by rw [← map_mul, ← map_mul, h.mul_adjacent hij, map_smul]⟩

end IsTLJProjectionFamily

/-- Non-vacuity and non-tautology witness on any nontrivial unital $*$-algebra $A$ over
$\mathbb{C}$: $i \mapsto 1$ on $2$ strands satisfies `IsTLJProjectionFamily 1`, while $i \mapsto 1$
on $3$ strands fails `IsTLJProjectionFamily 2`. -/
theorem exists_isTLJProjectionFamily_and_not_isTLJProjectionFamily [Nontrivial A] :
    (∃ E : Fin (2 - 1) → A, IsTLJProjectionFamily 1 E) ∧
      ∃ F : Fin (3 - 1) → A, ¬ IsTLJProjectionFamily 2 F := by
  refine ⟨⟨fun _ ↦ 1, one_pos, fun _ ↦ ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩,
      fun _ _ hij ↦ by omega, fun _ _ hij ↦ by omega⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  have hadj := h.mul_adjacent (i := 0) (j := 1) (Or.inl rfl)
  simp only [mul_one, Algebra.smul_def] at hadj
  have hunit : IsUnit (1 - (2 : ℂ)⁻¹) := Ne.isUnit (sub_ne_zero.mpr (by norm_num))
  have hdiff : algebraMap ℂ A (1 - (2 : ℂ)⁻¹) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]; exact hadj
  exact zero_ne_one <| calc
    (0 : A) = algebraMap ℂ A (1 - (2 : ℂ)⁻¹) * algebraMap ℂ A (hunit.unit⁻¹ : ℂˣ) := by
      rw [hdiff, zero_mul]
    _ = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]

end ProjectionFamily

/-- The set $\mathcal{J} = \{4\cos^2(\pi/m) : m \in \mathbb{N},\; m \ge 3\} \cup [4, \infty)$ of
*admissible Jones index values*. -/
def jonesIndexValues : Set ℝ :=
  {β | (∃ m : ℕ, 3 ≤ m ∧ β = 4 * Real.cos (Real.pi / m) ^ 2) ∨ 4 ≤ β}

/-- Definitional unfolding of `jonesIndexValues`. -/
lemma jonesIndexValues_def :
    jonesIndexValues = {β | (∃ m : ℕ, 3 ≤ m ∧ β = 4 * Real.cos (Real.pi / m) ^ 2) ∨ 4 ≤ β} := (rfl)

/-- Membership characterization for `jonesIndexValues`. -/
@[simp, grind =] lemma mem_jonesIndexValues_iff {β : ℝ} :
    β ∈ jonesIndexValues ↔ (∃ m : ℕ, 3 ≤ m ∧ β = 4 * Real.cos (Real.pi / m) ^ 2) ∨ 4 ≤ β := Iff.rfl

/-- Every admissible Jones index value satisfies $1 \le \beta$. -/
theorem one_le_of_mem_jonesIndexValues {β : ℝ} (hβ : β ∈ jonesIndexValues) : 1 ≤ β := by
  rcases hβ with ⟨m, hm, rfl⟩ | h4
  · have hcos : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / m) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm))
    nlinarith
  · linarith

/-- Non-vacuity and non-tautology witness: $2 \in \mathcal{J}$ and $3/2 \notin \mathcal{J}$. -/
theorem two_mem_and_three_halves_notMem_jonesIndexValues :
    (2 : ℝ) ∈ jonesIndexValues ∧ (3 / 2 : ℝ) ∉ jonesIndexValues := by
  refine ⟨Or.inl ⟨4, by omega, ?_⟩, ?_⟩
  · rw [show (4 : ℕ) = (4 : ℝ) by norm_num, Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
  · rintro (⟨m, hm, hEq⟩ | h4)
    · rcases eq_or_lt_of_le hm with rfl | hm4
      · rw [show (3 : ℕ) = (3 : ℝ) by norm_num, Real.cos_pi_div_three] at hEq; norm_num at hEq
      · have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / m) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
            (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by exact_mod_cast (show 4 ≤ m from hm4)))
        rw [Real.cos_pi_div_four] at hcos
        nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hcos,
          Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
    · linarith

/-- For $\beta > 0$, $\sqrt{\beta} \in \text{`jonesLoopParameters`}$ iff $\beta \in \mathcal{J}$. -/
theorem sqrt_mem_jonesLoopParameters_iff {β : ℝ} (hβ : 0 < β) :
    Real.sqrt β ∈ jonesLoopParameters ↔ β ∈ jonesIndexValues := by
  rw [mem_jonesLoopParameters, mem_jonesIndexValues_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨m, hm, hEq⟩ | h2)
    · exact Or.inl ⟨m, hm, by rw [← Real.sq_sqrt hβ.le, hEq]; ring⟩
    · exact Or.inr (by nlinarith [sq_le_sq' (by linarith) h2, Real.sq_sqrt hβ.le])
  · rintro (⟨m, hm, rfl⟩ | h4)
    · refine Or.inl ⟨m, hm, ?_⟩
      have hlt : Real.pi / m < Real.pi / 2 :=
        (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)).mpr
          (by exact_mod_cast (show 2 < m by omega))
      have hgt : -(Real.pi / 2) < Real.pi / m := by
        linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / m by positivity]
      have hnn := mul_nonneg zero_le_two (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩).le
      rw [show 4 * Real.cos (Real.pi / m) ^ 2 = (2 * Real.cos (Real.pi / m)) ^ 2 by ring,
        Real.sqrt_sq hnn]
    · right; rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)

/-! ### Universal Temperley–Lieb $*$-bridge and normalized Wenzl polynomials -/

section Ext

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Extensionality of unital $*$-algebra homomorphisms out of `TemperleyLieb ℂ δ n`. -/
theorem starAlgHom_ext {δ : ℂ} [Fact (IsSelfAdjoint δ)] {n : ℕ}
    {φ ψ : TemperleyLieb ℂ δ n →⋆ₐ[ℂ] A} (h : ∀ i, φ (e δ i) = ψ (e δ i)) : φ = ψ := by
  have hAlg : φ.toAlgHom = ψ.toAlgHom := TemperleyLieb.hom_ext h
  ext x; exact DFunLike.congr_fun hAlg x

end Ext

section UniversalBridge

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

namespace IsTLJProjectionFamily

variable {β : ℝ} {n : ℕ} {E : Fin (n - 1) → A}

/-- Unital $*$-algebra homomorphism $\pi : \mathrm{TL}_n(\delta) \to A$ sending $d_i \mapsto
\delta E_i$ for any $\delta \in \mathbb{R}$ with $\delta^2 = \beta$. -/
noncomputable def liftStarAlgHomOfSq (h : IsTLJProjectionFamily β E) {δ : ℝ} (hδ : δ ^ 2 = β) :
    TemperleyLieb ℂ (δ : ℂ) n →⋆ₐ[ℂ] A :=
  let δc : ℂ := (δ : ℂ)
  have hδsq : δc * δc = (β : ℂ) := by dsimp [δc]; norm_cast; rw [← sq, hδ]
  let φ : TemperleyLieb ℂ δc n →ₐ[ℂ] A :=
    TemperleyLieb.lift (fun i ↦ δc • E i)
      (fun i ↦ by rw [smul_mul_smul, h.mul_self i, hδsq, ← hδsq, mul_smul])
      (fun {i j} hij ↦ by
        have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'
        rw [smul_mul_smul, mul_smul_comm, smul_mul_assoc, h.mul_adjacent hij,
          smul_smul, smul_smul, hδsq, mul_assoc, mul_inv_cancel₀ hβ0, mul_one])
      (fun {i j} hij ↦ by rw [smul_mul_smul, smul_mul_smul, h.commute_of_distant hij])
  { φ with
    map_star' := map_star_iff.mpr fun i ↦ by
      change star (φ (e δc i)) = φ (e δc i)
      rw [show φ (e δc i) = δc • E i from lift_e _ _ _ _ i, star_smul, h.star_eq]
      exact congrArg (· • E i) (Complex.conj_ofReal δ) }

/-- Evaluation of `liftStarAlgHomOfSq` on the Temperley–Lieb generator `e δ i`. -/
@[simp] lemma liftStarAlgHomOfSq_e (h : IsTLJProjectionFamily β E) {δ : ℝ} (hδ : δ ^ 2 = β)
    (i : Fin (n - 1)) : h.liftStarAlgHomOfSq hδ (e (δ : ℂ) i) = (δ : ℂ) • E i := by
  change lift _ _ _ _ (e (δ : ℂ) i) = _; exact lift_e _ _ _ _ i

/-- Universal unital $*$-algebra homomorphism $\pi : \mathrm{TL}_n(\sqrt{\beta}) \to A$ sending
$d_i \mapsto \sqrt{\beta}\,E_i$. -/
noncomputable def liftStarAlgHom (h : IsTLJProjectionFamily β E) :
    TemperleyLieb ℂ (Real.sqrt β : ℂ) n →⋆ₐ[ℂ] A := h.liftStarAlgHomOfSq (Real.sq_sqrt h.pos.le)

/-- Evaluation of `liftStarAlgHom` on the Temperley–Lieb generator `e (√β) i`. -/
@[simp] lemma liftStarAlgHom_e (h : IsTLJProjectionFamily β E) (i : Fin (n - 1)) :
    h.liftStarAlgHom (e (Real.sqrt β : ℂ) i) = (Real.sqrt β : ℂ) • E i :=
  h.liftStarAlgHomOfSq_e (Real.sq_sqrt h.pos.le) i

/-- Range of `liftStarAlgHom` equals the unital $*$-subalgebra generated by
$E_0, \dots, E_{n-2}$. -/
lemma range_liftStarAlgHom (h : IsTLJProjectionFamily β E) :
    h.liftStarAlgHom.range = StarAlgebra.adjoin ℂ (Set.range E) := by
  have hδ0 : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.pos).ne'
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; change h.liftStarAlgHom x ∈ _
    induction x using TemperleyLieb.induction with
    | e i =>
      rw [h.liftStarAlgHom_e]
      exact (StarAlgebra.adjoin ℂ (Set.range E)).toSubalgebra.smul_mem
        (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩) _
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact (StarAlgebra.adjoin ℂ (Set.range E)).toSubalgebra.smul_mem (one_mem _) r
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · rw [StarAlgebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    refine ⟨(Real.sqrt β : ℂ)⁻¹ • e (Real.sqrt β : ℂ) i, ?_⟩
    change h.liftStarAlgHom _ = E i
    rw [map_smul, h.liftStarAlgHom_e, smul_smul, inv_mul_cancel₀ hδ0, one_smul]

end IsTLJProjectionFamily

/-- Universal bridge: for $\beta > 0$ and $\delta = \sqrt{\beta}$, $(E_i)_{0 \le i < n-1}$ is a
Temperley–Lieb–Jones projection family of parameter $\beta$ iff there exists a unique unital
$*$-algebra homomorphism $\pi : \mathrm{TL}_n(\delta) \to A$ with $\pi(d_i) = \delta E_i$. -/
theorem existsUnique_starAlgHom_iff_isTLJProjectionFamily {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (E : Fin (n - 1) → A) :
    (∃! π : TemperleyLieb ℂ (Real.sqrt β : ℂ) n →⋆ₐ[ℂ] A,
      ∀ i, π (e (Real.sqrt β : ℂ) i) = (Real.sqrt β : ℂ) • E i) ↔
    IsTLJProjectionFamily β E := by
  have hδ0 : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  have hδsq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    norm_cast; rw [← sq, Real.sq_sqrt hβ.le]
  refine ⟨?_, fun h ↦ ⟨h.liftStarAlgHom, h.liftStarAlgHom_e,
    fun π hπ ↦ starAlgHom_ext fun i ↦ by rw [hπ i, h.liftStarAlgHom_e]⟩⟩
  rintro ⟨π, hπ, -⟩
  have hE (i : Fin (n - 1)) : E i = (Real.sqrt β : ℂ)⁻¹ • π (e (Real.sqrt β : ℂ) i) := by
    rw [hπ i, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  refine ⟨hβ, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [IsIdempotentElem, hE i, smul_mul_smul, ← map_mul, e_mul_self, map_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hδ0, mul_one]
  · change star (E i) = E i
    rw [hE i, star_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← map_star, star_e]
  · rw [hE i, hE j, smul_mul_smul, smul_mul_smul, ← map_mul, ← map_mul, (commute_e hij).eq]
  · rw [hE i, hE j, smul_mul_smul, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
      e_mul_e_mul_e hij, smul_smul, smul_smul,
      show (Real.sqrt β : ℂ)⁻¹ * ((Real.sqrt β : ℂ)⁻¹ * (Real.sqrt β : ℂ)⁻¹) =
        ((Real.sqrt β : ℂ) * (Real.sqrt β : ℂ))⁻¹ * (Real.sqrt β : ℂ)⁻¹ by ring, hδsq]

/-- Coherent Markov trace bridge: rescaling a coherent tracial functional $\tau_n$ by $\delta^n$
along $(\pi_n)_{n \ge 0}$ yields an unnormalized Markov trace on
$(\mathrm{TL}_n(\delta))_{n \ge 0}$. -/
theorem isMarkovTrace_of_coherent_tlj {β : ℝ} (hβ : 0 < β)
    {A : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, StarRing (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarModule ℂ (A n)]
    {E : ∀ n, Fin (n - 1) → A n} (hE : ∀ n, IsTLJProjectionFamily β (E n))
    (τ : ∀ n, A n →ₗ[ℂ] ℂ) (hτ_one : ∀ n, τ n 1 = 1)
    (hτ_comm : ∀ n (x y : TemperleyLieb ℂ (Real.sqrt β : ℂ) n),
      τ n ((hE n).liftStarAlgHom (x * y)) = τ n ((hE n).liftStarAlgHom (y * x)))
    (hτ_incl : ∀ n (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) (n + 1)),
      τ (n + 2) ((hE (n + 2)).liftStarAlgHom (strandIncl x)) =
        τ (n + 1) ((hE (n + 1)).liftStarAlgHom x))
    (hτ_markov : ∀ n (x : TemperleyLieb ℂ (Real.sqrt β : ℂ) (n + 1)),
      τ (n + 2) ((hE (n + 2)).liftStarAlgHom (strandIncl x) * E (n + 2) (Fin.last n)) =
        (β : ℂ)⁻¹ * τ (n + 1) ((hE (n + 1)).liftStarAlgHom x)) :
    IsMarkovTrace ℂ (Real.sqrt β : ℂ)
      (fun n ↦ (Real.sqrt β : ℂ) ^ n •
        ((τ n).comp (hE n).liftStarAlgHom.toAlgHom.toLinearMap)) := by
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hδsq : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    norm_cast; rw [← sq, Real.sq_sqrt hβ.le]
  refine ⟨fun n ↦ by simp [hτ_one n], fun n x y ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_⟩
  · change (Real.sqrt β : ℂ) ^ n * τ n ((hE n).liftStarAlgHom (x * y)) =
      (Real.sqrt β : ℂ) ^ n * τ n ((hE n).liftStarAlgHom (y * x))
    rw [hτ_comm n x y]
  · change (Real.sqrt β : ℂ) ^ (n + 2) *
        τ (n + 2) ((hE (n + 2)).liftStarAlgHom (strandIncl x)) =
      (Real.sqrt β : ℂ) * ((Real.sqrt β : ℂ) ^ (n + 1) * τ (n + 1) ((hE (n + 1)).liftStarAlgHom x))
    rw [hτ_incl n x, pow_succ']; ring
  · change (Real.sqrt β : ℂ) ^ (n + 2) *
        τ (n + 2) ((hE (n + 2)).liftStarAlgHom (strandIncl x * e _ (Fin.last n))) =
      (Real.sqrt β : ℂ) ^ (n + 1) * τ (n + 1) ((hE (n + 1)).liftStarAlgHom x)
    rw [map_mul, (hE (n + 2)).liftStarAlgHom_e, mul_smul_comm, map_smul, hτ_markov n x,
      smul_eq_mul, pow_succ]
    calc (Real.sqrt β : ℂ) ^ (n + 1) * (Real.sqrt β : ℂ) *
          ((Real.sqrt β : ℂ) * ((β : ℂ)⁻¹ * τ (n + 1) ((hE (n + 1)).liftStarAlgHom x)))
        = (Real.sqrt β : ℂ) ^ (n + 1) * (((Real.sqrt β : ℂ) * (Real.sqrt β : ℂ)) * (β : ℂ)⁻¹) *
            τ (n + 1) ((hE (n + 1)).liftStarAlgHom x) := by ring
      _ = _ := by rw [hδsq, mul_inv_cancel₀ hβ0, mul_one]

/-- Normalized Wenzl polynomials $P_k(t) \in \mathbb{R}$: $P_0 = P_1 = 1$ and
$P_{k+2}(t) = P_{k+1}(t) - t P_k(t)$. -/
def wenzlPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | k + 2, t => wenzlPoly (k + 1) t - t * wenzlPoly k t

/-- Definitional recurrence unfolding of `wenzlPoly`. -/
lemma wenzlPoly_def (k : ℕ) (t : ℝ) :
    wenzlPoly k t = match k with
      | 0 => 1 | 1 => 1 | m + 2 => wenzlPoly (m + 1) t - t * wenzlPoly m t := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Base value $P_0(t) = 1$ of the Wenzl polynomial. -/
@[simp, grind =] lemma wenzlPoly_zero (t : ℝ) : wenzlPoly 0 t = 1 := (rfl)

/-- Base value $P_1(t) = 1$ of the Wenzl polynomial. -/
@[simp, grind =] lemma wenzlPoly_one (t : ℝ) : wenzlPoly 1 t = 1 := (rfl)

/-- Recurrence $P_{k+2}(t) = P_{k+1}(t) - t P_k(t)$ of the Wenzl polynomials. -/
@[simp, grind =] lemma wenzlPoly_add_two (k : ℕ) (t : ℝ) :
    wenzlPoly (k + 2) t = wenzlPoly (k + 1) t - t * wenzlPoly k t := (rfl)

/-- Identity $P_k(\delta^{-2}) = \delta^{-k} [k + 1]_\delta$ for every $\delta \ne 0$. -/
theorem wenzlPoly_inv_sq {δ : ℝ} (hδ : δ ≠ 0) :
    ∀ k : ℕ, wenzlPoly k ((δ ^ 2)⁻¹) = δ⁻¹ ^ k * qInt ℝ δ (k + 1)
  | 0 => by simp
  | 1 => by simp [qInt_two, hδ]
  | k + 2 => by
    rw [wenzlPoly_add_two, wenzlPoly_inv_sq hδ (k + 1), wenzlPoly_inv_sq hδ k,
      qInt_add_two δ (k + 1), mul_sub, pow_succ' δ⁻¹ (k + 1), pow_succ' δ⁻¹ k,
      show (δ ^ 2)⁻¹ = δ⁻¹ * δ⁻¹ by rw [sq, mul_inv]]
    have hcancel : δ⁻¹ * (δ⁻¹ * δ⁻¹ ^ k) * (δ * qInt ℝ δ (k + 1 + 1)) =
        δ⁻¹ * δ⁻¹ ^ k * qInt ℝ δ (k + 1 + 1) := by
      calc δ⁻¹ * (δ⁻¹ * δ⁻¹ ^ k) * (δ * qInt ℝ δ (k + 1 + 1))
          = (δ⁻¹ * δ) * (δ⁻¹ * δ⁻¹ ^ k * qInt ℝ δ (k + 1 + 1)) := by ring
        _ = δ⁻¹ * δ⁻¹ ^ k * qInt ℝ δ (k + 1 + 1) := by rw [inv_mul_cancel₀ hδ, one_mul]
    rw [hcancel]; ring

/-- Rescaled Markov trace evaluation $\delta^{-n} \mathrm{tr}_n(f_n) = P_n(\delta^{-2})$ on the
$n$-strand Jones–Wenzl projection when $[1]_\delta, \dots, [n]_\delta \ne 0$. -/
theorem map_jonesWenzl_eq_wenzlPoly {β : ℝ} (hβ : 0 < β)
    {tr : ∀ k : ℕ, TemperleyLieb ℂ (Real.sqrt β : ℂ) k →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace ℂ (Real.sqrt β : ℂ) tr) {n : ℕ}
    (hq : ∀ k ∈ Finset.Icc 1 n, qInt ℝ (Real.sqrt β) k ≠ 0) :
    (Real.sqrt β : ℂ)⁻¹ ^ n * tr n (jonesWenzl (Real.sqrt β : ℂ) n) =
      (wenzlPoly n ((Real.sqrt β ^ 2)⁻¹) : ℂ) := by
  have hδ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hqc (k : ℕ) : qInt ℂ (Real.sqrt β : ℂ) k = (qInt ℝ (Real.sqrt β) k : ℂ) :=
    (Complex.ofRealHom.map_qInt (Real.sqrt β) k).symm
  have hunit : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt ℂ (Real.sqrt β : ℂ) k) := fun k hk ↦ by
    rw [hqc]; exact (Complex.ofReal_ne_zero.mpr (hq k hk)).isUnit
  rw [htr.map_jonesWenzl n hunit, hqc, wenzlPoly_inv_sq hδ n]; push_cast; rfl

end UniversalBridge

/-! ### Path-model realization of the discrete series $\beta_m = 4\cos^2(\pi/m)$ -/

/-- Loop parameter $\delta_m = 2\cos(\pi/m)$ of the Coxeter graph $A_{m-1}$. -/
noncomputable def pathLoopParam (m : ℕ) : ℝ := 2 * Real.cos (Real.pi / m)

/-- Definitional unfolding of `pathLoopParam`. -/
lemma pathLoopParam_def (m : ℕ) : pathLoopParam m = 2 * Real.cos (Real.pi / m) := (rfl)

/-- Index parameter $\beta_m = 4\cos^2(\pi/m) = \delta_m^2$ of the Coxeter graph $A_{m-1}$. -/
noncomputable def pathIndexParam (m : ℕ) : ℝ := 4 * Real.cos (Real.pi / m) ^ 2

/-- Definitional unfolding of `pathIndexParam`. -/
lemma pathIndexParam_def (m : ℕ) : pathIndexParam m = 4 * Real.cos (Real.pi / m) ^ 2 := (rfl)

/-- Quadratic relation $\delta_m^2 = \beta_m$ between `pathLoopParam` and `pathIndexParam`. -/
lemma pathLoopParam_sq (m : ℕ) : pathLoopParam m ^ 2 = pathIndexParam m := by
  rw [pathLoopParam_def, pathIndexParam_def]; ring

/-- For $m \ge 3$, $\delta_m = 2\cos(\pi/m) > 0$. -/
theorem pathLoopParam_pos {m : ℕ} (hm : 3 ≤ m) : 0 < pathLoopParam m := by
  rw [pathLoopParam_def]
  have hlt : Real.pi / m < Real.pi / 2 :=
    (div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show 2 < m by omega))
  have hgt : -(Real.pi / 2) < Real.pi / m := by
    linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / m by positivity]
  exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩)

/-- For $m \ge 3$, $\sqrt{\beta_m} = \delta_m$. -/
theorem sqrt_pathIndexParam {m : ℕ} (hm : 3 ≤ m) :
    Real.sqrt (pathIndexParam m) = pathLoopParam m := by
  rw [← pathLoopParam_sq, Real.sqrt_sq (pathLoopParam_pos hm).le]

/-- For $m \ge 3$, the path index parameter $\beta_m$ is strictly positive. -/
theorem pathIndexParam_pos {m : ℕ} (hm : 3 ≤ m) : 0 < pathIndexParam m := by
  rw [← pathLoopParam_sq]; exact sq_pos_of_pos (pathLoopParam_pos hm)

/-- Adjacency on `Fin (m - 1)` (representing $V_m = \{1, \dots, m - 1\}$ via $r \mapsto r + 1$)
in the Coxeter path graph $A_{m-1}$. -/
def IsPathAdj {m : ℕ} (r s : Fin (m - 1)) : Prop := (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r

/-- Definitional unfolding of `IsPathAdj`. -/
lemma isPathAdj_def {m : ℕ} (r s : Fin (m - 1)) :
    IsPathAdj r s = ((r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) := (rfl)

/-- Equivalence characterizing `IsPathAdj r s`. -/
@[simp, grind =] lemma isPathAdj_iff {m : ℕ} {r s : Fin (m - 1)} :
    IsPathAdj r s ↔ (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r := Iff.rfl

/-- Equivalence between `IsPathAdj r s` and $|(r + 1) - (s + 1)| = 1$ in $\mathbb{Z}$. -/
lemma isPathAdj_iff_abs_sub_eq_one {m : ℕ} (r s : Fin (m - 1)) :
    IsPathAdj r s ↔ |((r : ℕ) + 1 : ℤ) - ((s : ℕ) + 1 : ℤ)| = 1 := by
  rw [isPathAdj_iff, abs_eq (by positivity)]; omega

/-- Decidability of adjacency `IsPathAdj` on `Fin (m - 1)`. -/
instance instDecidableRelIsPathAdj (m : ℕ) : DecidableRel (@IsPathAdj m) :=
  fun r s ↦ inferInstanceAs (Decidable ((r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r))

/-- Symmetry of adjacency `IsPathAdj` in the Coxeter graph $A_{m-1}$. -/
lemma IsPathAdj.symm {m : ℕ} {r s : Fin (m - 1)} (h : IsPathAdj r s) : IsPathAdj s r := Or.symm h

/-- Perron–Frobenius vertex weight $\mu_r = \sin((r + 1)\pi/m)$ on $V_m = \mathrm{Fin}(m - 1)$. -/
noncomputable def pathVertexWeight (m : ℕ) (r : Fin (m - 1)) : ℝ :=
  Real.sin ((((r : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m)

/-- Definitional unfolding of `pathVertexWeight`. -/
lemma pathVertexWeight_def (m : ℕ) (r : Fin (m - 1)) :
    pathVertexWeight m r = Real.sin ((((r : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m) := (rfl)

/-- Every Perron–Frobenius vertex weight $\mu_r$ on $A_{m-1}$ is strictly positive. -/
theorem pathVertexWeight_pos {m : ℕ} (r : Fin (m - 1)) : 0 < pathVertexWeight m r := by
  rw [pathVertexWeight_def]; have hri := r.isLt
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr_lt : (((r : ℕ) + 1 : ℕ) : ℝ) < m := by exact_mod_cast (show (r : ℕ) + 1 < m by omega)
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    ((div_lt_iff₀ hm).mpr (by nlinarith [Real.pi_pos]))

/-- Perron–Frobenius eigenvector equation $\sum_{s \sim r} \mu_s = \delta_m \mu_r$ on $A_{m-1}$. -/
theorem sum_pathVertexWeight_adj {m : ℕ} (hm : 3 ≤ m) (r : Fin (m - 1)) :
    (∑ s : Fin (m - 1) with IsPathAdj r s, pathVertexWeight m s) =
      pathLoopParam m * pathVertexWeight m r := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hri := r.isLt
  have htrig : Real.sin (((r : ℕ) : ℝ) * Real.pi / m) +
      Real.sin ((((r : ℕ) + 2 : ℕ) : ℝ) * Real.pi / m) =
      pathLoopParam m * pathVertexWeight m r := by
    rw [pathLoopParam_def, pathVertexWeight_def,
      show (((r : ℕ) : ℝ) * Real.pi / m) =
        ((((r : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m) - Real.pi / m by push_cast; ring,
      show ((((r : ℕ) + 2 : ℕ) : ℝ) * Real.pi / m) =
        ((((r : ℕ) + 1 : ℕ) : ℝ) * Real.pi / m) + Real.pi / m by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring
  rw [← htrig]
  by_cases hr0 : (r : ℕ) = 0
  · have hf : Finset.univ.filter (IsPathAdj r) = {⟨1, by omega⟩} := by
      ext s; simp [IsPathAdj, Fin.ext_iff, hr0]; omega
    rw [hf, Finset.sum_singleton, hr0]; simp [pathVertexWeight_def]
  · by_cases hrl : (r : ℕ) + 1 = m - 1
    · have hf : Finset.univ.filter (IsPathAdj r) = {⟨(r : ℕ) - 1, by omega⟩} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          IsPathAdj, Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton, pathVertexWeight_def,
        show ((r : ℕ) - 1) + 1 = (r : ℕ) by omega, show (r : ℕ) + 2 = m by omega,
        mul_div_cancel_left₀ _ hm0, Real.sin_pi, add_zero]
    · set s₁ : Fin (m - 1) := ⟨(r : ℕ) - 1, by omega⟩
      set s₂ : Fin (m - 1) := ⟨(r : ℕ) + 1, by omega⟩
      have hf : Finset.univ.filter (IsPathAdj r) = {s₁, s₂} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, IsPathAdj, Fin.ext_iff, s₁, s₂]; omega
      have hne : s₁ ≠ s₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [s₁, s₂] at this; omega
      rw [hf, Finset.sum_pair hne, pathVertexWeight_def, pathVertexWeight_def,
        show (s₁ : ℕ) + 1 = (r : ℕ) by change (r : ℕ) - 1 + 1 = (r : ℕ); omega]

/-- Predicate that $\gamma : \mathrm{Fin}(n + 1) \to \mathrm{Fin}(m - 1)$ is an $n$-step path in
$A_{m-1}$ starting at vertex $0$ (representing $1 \in \{1, \dots, m - 1\}$). -/
def IsCoxeterPath (m n : ℕ) (γ : Fin (n + 1) → Fin (m - 1)) : Prop :=
  (γ 0 : ℕ) = 0 ∧ ∀ k : Fin n, IsPathAdj (γ k.castSucc) (γ k.succ)

/-- Definitional unfolding of `IsCoxeterPath`. -/
lemma isCoxeterPath_def (m n : ℕ) (γ : Fin (n + 1) → Fin (m - 1)) :
    IsCoxeterPath m n γ =
      ((γ 0 : ℕ) = 0 ∧ ∀ k : Fin n, IsPathAdj (γ k.castSucc) (γ k.succ)) := (rfl)

/-- Equivalence characterizing `IsCoxeterPath m n γ`. -/
@[simp, grind =] lemma isCoxeterPath_iff {m n : ℕ} {γ : Fin (n + 1) → Fin (m - 1)} :
    IsCoxeterPath m n γ ↔ (γ 0 : ℕ) = 0 ∧ ∀ k : Fin n, IsPathAdj (γ k.castSucc) (γ k.succ) :=
  Iff.rfl

/-- Decidability of the Coxeter path predicate `IsCoxeterPath m n`. -/
instance instDecidablePredIsCoxeterPath (m n : ℕ) : DecidablePred (IsCoxeterPath m n) :=
  fun γ ↦ inferInstanceAs (Decidable ((γ 0 : ℕ) = 0 ∧ _))

/-- Type $\Omega_n$ of $n$-step paths in $A_{m-1}$ starting at vertex $1$. -/
abbrev CoxeterPath (m n : ℕ) : Type := {γ : Fin (n + 1) → Fin (m - 1) // IsCoxeterPath m n γ}

private def coxeterPathUpdate {m n : ℕ} (γ : CoxeterPath m n) (i : Fin (n - 1))
    (hloop : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩)
    (w : Fin (m - 1)) (hw : IsPathAdj (γ.1 ⟨(i : ℕ), by omega⟩) w) : CoxeterPath m n :=
  ⟨Function.update γ.1 ⟨(i : ℕ) + 1, by omega⟩ w, by
    refine ⟨by rw [Function.update_of_ne (by simp [Fin.ext_iff])]; exact γ.2.1, fun k ↦ ?_⟩
    by_cases hk1 : (k : ℕ) = (i : ℕ)
    · rw [(Fin.ext hk1 : k.castSucc = ⟨(i : ℕ), by omega⟩),
        (by ext; simp [hk1] : k.succ = ⟨(i : ℕ) + 1, by omega⟩),
        Function.update_of_ne (by simp [Fin.ext_iff]), Function.update_self]; exact hw
    · by_cases hk2 : (k : ℕ) = (i : ℕ) + 1
      · rw [(Fin.ext hk2 : k.castSucc = ⟨(i : ℕ) + 1, by omega⟩),
          (by ext; simp [hk2] : k.succ = ⟨(i : ℕ) + 2, by omega⟩), Function.update_self,
          Function.update_of_ne (by simp [Fin.ext_iff]), ← hloop]; exact hw.symm
      · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega),
          Function.update_of_ne (by simp [Fin.ext_iff]; omega)]; exact γ.2.2 k⟩

@[simp] private lemma coxeterPathUpdate_self {m n : ℕ} (γ : CoxeterPath m n) (i : Fin (n - 1))
    (hloop : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩) (w : Fin (m - 1))
    (hw : IsPathAdj (γ.1 ⟨(i : ℕ), by omega⟩) w) :
    (coxeterPathUpdate γ i hloop w hw).1 ⟨(i : ℕ) + 1, by omega⟩ = w :=
  Function.update_self _ _ _

private lemma coxeterPathUpdate_of_ne {m n : ℕ} (γ : CoxeterPath m n) (i : Fin (n - 1))
    (hloop : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩) (w : Fin (m - 1))
    (hw : IsPathAdj (γ.1 ⟨(i : ℕ), by omega⟩) w) {k : Fin (n + 1)} (hk : (k : ℕ) ≠ (i : ℕ) + 1) :
    (coxeterPathUpdate γ i hloop w hw).1 k = γ.1 k :=
  Function.update_of_ne (Fin.ne_of_val_ne hk) _ _

private noncomputable def pathStepAmp (m : ℕ) (v w : Fin (m - 1)) : ℝ :=
  Real.sqrt (pathVertexWeight m w / (pathLoopParam m * pathVertexWeight m v))

private lemma sum_pathStepAmp_sq {m : ℕ} (hm : 3 ≤ m) (v : Fin (m - 1)) :
    (∑ w : Fin (m - 1),
      if IsPathAdj v w then (pathStepAmp m v w : ℂ) * (pathStepAmp m v w : ℂ) else 0) = 1 := by
  have hden := mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos v)
  have hterm (w : Fin (m - 1)) : (pathStepAmp m v w : ℂ) * (pathStepAmp m v w : ℂ) =
      ((pathVertexWeight m w / (pathLoopParam m * pathVertexWeight m v) : ℝ) : ℂ) := by
    norm_cast; rw [← sq, pathStepAmp, Real.sq_sqrt (div_nonneg (pathVertexWeight_pos w).le hden.le)]
  rw [← Finset.sum_filter]
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, sum_pathVertexWeight_adj hm v,
    div_self hden.ne', Complex.ofReal_one]

private lemma pathStepAmp_mul_swap {m : ℕ} (hm : 3 ≤ m) (v w : Fin (m - 1)) :
    (pathStepAmp m v w : ℂ) * (pathStepAmp m v w : ℂ) *
      ((pathStepAmp m w v : ℂ) * (pathStepAmp m w v : ℂ)) = (pathIndexParam m : ℂ)⁻¹ := by
  have hδ := pathLoopParam_pos hm; have hv := pathVertexWeight_pos v
  have hw := pathVertexWeight_pos w
  have h1 : (pathStepAmp m v w : ℂ) * (pathStepAmp m v w : ℂ) =
      ((pathVertexWeight m w / (pathLoopParam m * pathVertexWeight m v) : ℝ) : ℂ) := by
    norm_cast; rw [← sq, pathStepAmp, Real.sq_sqrt (div_nonneg hw.le (mul_pos hδ hv).le)]
  have h2 : (pathStepAmp m w v : ℂ) * (pathStepAmp m w v : ℂ) =
      ((pathVertexWeight m v / (pathLoopParam m * pathVertexWeight m w) : ℝ) : ℂ) := by
    norm_cast; rw [← sq, pathStepAmp, Real.sq_sqrt (div_nonneg hv.le (mul_pos hδ hw).le)]
  rw [h1, h2]; norm_cast; rw [← pathLoopParam_sq]
  have := hδ.ne'; have := hv.ne'; have := hw.ne'; field_simp

/-- Matrix of the $i$-th path-model Temperley–Lieb–Jones projection on $\Omega_n$. -/
noncomputable def pathProjMatrix (m n : ℕ) (i : Fin (n - 1)) :
    Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ :=
  Matrix.of fun γ' γ ↦
    if γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k then
      ((Real.sqrt (pathVertexWeight m (γ.1 ⟨(i : ℕ) + 1, by omega⟩) *
          pathVertexWeight m (γ'.1 ⟨(i : ℕ) + 1, by omega⟩)) /
        (pathLoopParam m * pathVertexWeight m (γ.1 ⟨(i : ℕ), by omega⟩)) : ℝ) : ℂ)
    else 0

/-- Entrywise formula for `pathProjMatrix m n i`. -/
lemma pathProjMatrix_apply (m n : ℕ) (i : Fin (n - 1)) (γ' γ : CoxeterPath m n) :
    pathProjMatrix m n i γ' γ =
      if γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k then
        ((Real.sqrt (pathVertexWeight m (γ.1 ⟨(i : ℕ) + 1, by omega⟩) *
            pathVertexWeight m (γ'.1 ⟨(i : ℕ) + 1, by omega⟩)) /
          (pathLoopParam m * pathVertexWeight m (γ.1 ⟨(i : ℕ), by omega⟩)) : ℝ) : ℂ)
      else 0 := (rfl)

private lemma pathProjMatrix_eq_amp {m n : ℕ} (hm : 3 ≤ m) (i : Fin (n - 1))
    (γ' γ : CoxeterPath m n) :
    pathProjMatrix m n i γ' γ =
      if γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k then
        (pathStepAmp m (γ.1 ⟨(i : ℕ), by omega⟩) (γ'.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
          (pathStepAmp m (γ.1 ⟨(i : ℕ), by omega⟩) (γ.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ)
      else 0 := by
  rw [pathProjMatrix_apply]; split_ifs with h
  · norm_cast
    have hden := mul_pos (pathLoopParam_pos hm) (pathVertexWeight_pos (γ.1 ⟨(i : ℕ), by omega⟩))
    have hw2 := (pathVertexWeight_pos (γ'.1 ⟨(i : ℕ) + 1, by omega⟩)).le
    rw [pathStepAmp, pathStepAmp, ← Real.sqrt_mul (div_nonneg hw2 hden.le),
      div_mul_div_comm, ← sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hden.le]
    congr 2; ring
  · rfl

private lemma pathProjMatrix_mul_apply {m n : ℕ} (hm : 3 ≤ m) (i : Fin (n - 1))
    (X : Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ) (γ' γ : CoxeterPath m n) :
    (pathProjMatrix m n i * X) γ' γ =
      if hloop : γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ then
        (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (γ'.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
          ∑ w : Fin (m - 1),
            if hw : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) w then
              (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) w : ℂ) *
                X (coxeterPathUpdate γ' i hloop w hw) γ
            else 0
      else 0 := by
  rw [Matrix.mul_apply]; simp_rw [pathProjMatrix_eq_amp hm]
  split_ifs with hloop
  · have hcond : ∀ ξ : CoxeterPath m n,
        (ξ.1 ⟨(i : ℕ), by omega⟩ = ξ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = ξ.1 k) ↔
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = ξ.1 k := fun ξ ↦
      ⟨And.right, fun h ↦ ⟨by
        rw [← h ⟨(i : ℕ), by omega⟩ (by simp), ← h ⟨(i : ℕ) + 2, by omega⟩ (by simp)]
        exact hloop, h⟩⟩
    have hsum_eq : ∑ ξ : CoxeterPath m n,
          (if ξ.1 ⟨(i : ℕ), by omega⟩ = ξ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
              ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = ξ.1 k then
            (pathStepAmp m (ξ.1 ⟨(i : ℕ), by omega⟩) (γ'.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
              (pathStepAmp m (ξ.1 ⟨(i : ℕ), by omega⟩) (ξ.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ)
          else 0) * X ξ γ =
        ∑ ξ : CoxeterPath m n with ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = ξ.1 k,
          (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (γ'.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
            ((pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (ξ.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
              X ξ γ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp only [hcond ξ]; split_ifs with h
      · rw [← h ⟨(i : ℕ), by omega⟩ (by simp), mul_assoc]
      · simp
    rw [hsum_eq, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
    have hupd_eq : ∀ ξ : CoxeterPath m n,
        (hξ : ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = ξ.1 k) →
        ∀ (hw : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) (ξ.1 ⟨(i : ℕ) + 1, by omega⟩)),
        coxeterPathUpdate γ' i hloop (ξ.1 ⟨(i : ℕ) + 1, by omega⟩) hw = ξ := by
      intro ξ hξ hw; apply Subtype.ext; funext k
      by_cases hk : (k : ℕ) = (i : ℕ) + 1
      · rw [(Fin.ext hk : k = ⟨(i : ℕ) + 1, by omega⟩), coxeterPathUpdate_self]
      · rw [coxeterPathUpdate_of_ne _ _ _ _ _ hk, hξ k hk]
    refine Finset.sum_bij'
      (fun ξ hξ ↦ ⟨ξ.1 ⟨(i : ℕ) + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [(Finset.mem_filter.mp hξ).2 ⟨(i : ℕ), by omega⟩ (by simp)]
        exact ξ.2.2 ⟨(i : ℕ), by omega⟩⟩⟩)
      (fun w _ ↦ coxeterPathUpdate γ' i hloop w.1 (Finset.mem_filter.mp w.2).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun k hk ↦ (coxeterPathUpdate_of_ne _ _ _ _ _ hk).symm⟩)
      (fun ξ hξ ↦ hupd_eq ξ (Finset.mem_filter.mp hξ).2 _)
      (fun _ _ ↦ by apply Subtype.ext; simp)
      (fun ξ hξ ↦ by congr 2; exact (hupd_eq ξ (Finset.mem_filter.mp hξ).2 _).symm)
  · refine Finset.sum_eq_zero fun ξ _ ↦ ?_; split_ifs with h
    · exfalso; apply hloop
      rw [h.2 ⟨(i : ℕ), by omega⟩ (by simp), h.2 ⟨(i : ℕ) + 2, by omega⟩ (by simp)]; exact h.1
    · simp

private lemma pathProjMatrix_adjacent {m n : ℕ} (hm : 3 ≤ m) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    pathProjMatrix m n i * pathProjMatrix m n j * pathProjMatrix m n i =
      (pathIndexParam m : ℂ)⁻¹ • pathProjMatrix m n i := by
  ext γ' γ
  rw [mul_assoc, pathProjMatrix_mul_apply hm i, Matrix.smul_apply, smul_eq_mul,
    pathProjMatrix_eq_amp hm i]
  by_cases hli : γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩
  · rw [dite_eq_left_of_eq_true (eq_true hli)]
    set s_far : Fin (n + 1) :=
      if (i : ℕ) + 1 = j then ⟨(j : ℕ) + 2, by omega⟩ else ⟨(j : ℕ), by omega⟩
    have hj_mid_adj : IsPathAdj (γ'.1 s_far) (γ'.1 ⟨(j : ℕ) + 1, by omega⟩) := by
      dsimp [s_far]; split_ifs
      · exact (γ'.2.2 ⟨(j : ℕ) + 1, by omega⟩).symm
      · exact γ'.2.2 ⟨(j : ℕ), by omega⟩
    have hj_mid_eq : γ'.1 ⟨(j : ℕ) + 1, by omega⟩ = γ'.1 ⟨(i : ℕ), by omega⟩ := by
      rcases hij with h | h
      · conv_lhs => rw [show (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) + 2, by omega⟩ by
          ext; simp [← h]]
        exact hli.symm
      · exact congrArg γ'.1 (by ext; simp [← h])
    have hloop_iff : ∀ w (hw : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) w),
        ((coxeterPathUpdate γ' i hli w hw).1 ⟨(j : ℕ), by omega⟩ =
          (coxeterPathUpdate γ' i hli w hw).1 ⟨(j : ℕ) + 2, by omega⟩) ↔ w = γ'.1 s_far := by
      intro w hw; dsimp [coxeterPathUpdate, s_far]; rcases hij with h | h
      · rw [ite_eq_left h, show (⟨(j : ℕ), by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) + 1, by omega⟩ by
          ext; simp [← h], Function.update_self,
          Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
      · have hne_ij : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
        rw [ite_eq_right hne_ij, Function.update_of_ne (by simp [Fin.ext_iff]; omega),
          show (⟨(j : ℕ) + 2, by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) + 1, by omega⟩ by ext; simp [← h],
          Function.update_self, eq_comm]
    by_cases hcond : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k
    · rw [ite_eq_left hcond]
      have hw_far : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) (γ'.1 s_far) := hj_mid_eq ▸ hj_mid_adj.symm
      rw [Finset.sum_eq_single (γ'.1 s_far)]
      · rw [dite_eq_left_of_eq_true (eq_true hw_far), pathProjMatrix_mul_apply hm j]
        have hlj := (hloop_iff _ hw_far).mpr rfl
        rw [dite_eq_left_of_eq_true (eq_true hlj)]
        have hupd_j : (coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1 ⟨(j : ℕ), by omega⟩ =
            γ'.1 s_far := by
          dsimp [coxeterPathUpdate, s_far]; rcases hij with h | h
          · rw [ite_eq_left h, show (⟨(j : ℕ), by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) + 1, by omega⟩ by
              ext; simp [← h], Function.update_self]
          · have hne_ij : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
            rw [ite_eq_right hne_ij, Function.update_of_ne (by simp [Fin.ext_iff]; omega)]
        have hupd_j1 : (coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1
            ⟨(j : ℕ) + 1, by omega⟩ = γ'.1 ⟨(i : ℕ), by omega⟩ :=
          hj_mid_eq ▸ Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
        have hu_mem : IsPathAdj
            ((coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1 ⟨(j : ℕ), by omega⟩)
            (γ'.1 ⟨(i : ℕ), by omega⟩) := by rw [hupd_j]; exact hw_far.symm
        rw [Finset.sum_eq_single (γ'.1 ⟨(i : ℕ), by omega⟩)]
        · rw [dite_eq_left_of_eq_true (eq_true hu_mem), pathProjMatrix_eq_amp hm i]
          have hc2 : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
              ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 →
                (coxeterPathUpdate (coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far)
                  j hlj (γ'.1 ⟨(i : ℕ), by omega⟩) hu_mem).1 k = γ.1 k := by
            refine ⟨hcond.1, fun k hki ↦ ?_⟩
            by_cases hkj : (k : ℕ) = (j : ℕ) + 1
            · rw [(Fin.ext hkj : k = ⟨(j : ℕ) + 1, by omega⟩), coxeterPathUpdate_self, ← hj_mid_eq]
              exact hcond.2 ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega)
            · rw [coxeterPathUpdate_of_ne _ _ _ _ _ hkj, coxeterPathUpdate_of_ne _ _ _ _ _ hki,
                hcond.2 k hki]
          rw [ite_eq_left hc2]
          have hdouble_i1 : (coxeterPathUpdate (coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far)
              j hlj (γ'.1 ⟨(i : ℕ), by omega⟩) hu_mem).1 ⟨(i : ℕ) + 1, by omega⟩ = γ'.1 s_far := by
            rw [coxeterPathUpdate_of_ne _ _ _ _ _ (by simp; omega), coxeterPathUpdate_self]
          have ha1 : pathStepAmp m
              ((coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1 ⟨(j : ℕ), by omega⟩)
              ((coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1 ⟨(j : ℕ) + 1, by omega⟩) =
              pathStepAmp m (γ'.1 s_far) (γ'.1 ⟨(i : ℕ), by omega⟩) := by rw [hupd_j, hupd_j1]
          have ha2 : pathStepAmp m
              ((coxeterPathUpdate γ' i hli (γ'.1 s_far) hw_far).1 ⟨(j : ℕ), by omega⟩)
              (γ'.1 ⟨(i : ℕ), by omega⟩) =
              pathStepAmp m (γ'.1 s_far) (γ'.1 ⟨(i : ℕ), by omega⟩) := by rw [hupd_j]
          rw [ha1, ha2, hdouble_i1, ← hcond.2 ⟨(i : ℕ), by omega⟩ (by simp),
            show ∀ a b c d : ℂ, a * (b * (c * (c * (b * d)))) = (b * b * (c * c)) * (a * d)
              from fun _ _ _ _ ↦ by ring, pathStepAmp_mul_swap hm]
        · intro u _ hune; split_ifs with hu
          · rw [pathProjMatrix_eq_amp hm i]; split_ifs with hc2
            · exfalso; apply hune
              have := hc2.2 ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega)
              simp only [coxeterPathUpdate, Function.update_self] at this
              rw [this, ← hcond.2 ⟨(j : ℕ) + 1, by omega⟩ (by simp; omega), hj_mid_eq]
            · simp
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro w _ hwne; split_ifs with hw
        · rw [pathProjMatrix_mul_apply hm j,
            dite_eq_right_of_eq_false (eq_false (mt (hloop_iff w hw).mp hwne)), mul_zero]
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hcond, mul_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_); split_ifs with hw
      · refine mul_eq_zero_of_right _ ?_; rw [pathProjMatrix_mul_apply hm j]; split_ifs with hlj
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ ?_); split_ifs with hu
          · refine mul_eq_zero_of_right _ ?_; rw [pathProjMatrix_eq_amp hm i]; split_ifs with hc2
            · exfalso; apply hcond; refine ⟨hc2.1, fun k hki ↦ ?_⟩
              by_cases hkj : (k : ℕ) = (j : ℕ) + 1
              · rw [(Fin.ext hkj : k = ⟨(j : ℕ) + 1, by omega⟩)]
                rcases hij with h | h
                · have hi_eq := hc2.2 ⟨(i : ℕ), by omega⟩ (by simp)
                  rw [coxeterPathUpdate_of_ne _ _ _ _ _ (by simp; omega),
                    coxeterPathUpdate_of_ne _ _ _ _ _ (by simp)] at hi_eq
                  rw [show (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) + 2, by omega⟩ by
                    ext; simp [← h], ← hli, hi_eq, hc2.1]
                · have hi2_eq := hc2.2 ⟨(i : ℕ) + 2, by omega⟩ (by simp)
                  rw [coxeterPathUpdate_of_ne _ _ _ _ _ (by simp; omega),
                    coxeterPathUpdate_of_ne _ _ _ _ _ (by simp)] at hi2_eq
                  rw [show (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ), by omega⟩ by
                    ext; simp [← h], hli, hi2_eq, ← hc2.1]
              · have hk_eq := hc2.2 k hki
                rwa [coxeterPathUpdate_of_ne _ _ _ _ _ hkj,
                  coxeterPathUpdate_of_ne _ _ _ _ _ hki] at hk_eq
            · rfl
          · rfl
        · rfl
      · rfl
  · rw [dite_eq_right_of_eq_false (eq_false hli)]; split_ifs with hc
    · exfalso; apply hli
      rw [hc.2 ⟨(i : ℕ), by omega⟩ (by simp), hc.2 ⟨(i : ℕ) + 2, by omega⟩ (by simp)]; exact hc.1
    · simp

private lemma pathProjMatrix_commute_step {m n : ℕ} (hm : 3 ≤ m) {i j : Fin (n - 1)}
    (hdisj : (j : ℕ) ≠ (i : ℕ) + 1 ∧ (j : ℕ) + 2 ≠ (i : ℕ) + 1 ∧
      (i : ℕ) ≠ (j : ℕ) + 1 ∧ (i : ℕ) + 2 ≠ (j : ℕ) + 1 ∧ (i : ℕ) + 1 ≠ (j : ℕ) + 1)
    (γ' γ : CoxeterPath m n) :
    (pathProjMatrix m n i * pathProjMatrix m n j) γ' γ =
      if γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          γ'.1 ⟨(j : ℕ), by omega⟩ = γ'.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → γ'.1 k = γ.1 k then
        ((pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (γ'.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) *
          (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (γ.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ)) *
        ((pathStepAmp m (γ'.1 ⟨(j : ℕ), by omega⟩) (γ'.1 ⟨(j : ℕ) + 1, by omega⟩) : ℂ) *
          (pathStepAmp m (γ'.1 ⟨(j : ℕ), by omega⟩) (γ.1 ⟨(j : ℕ) + 1, by omega⟩) : ℂ))
      else 0 := by
  rw [pathProjMatrix_mul_apply hm i]; simp_rw [pathProjMatrix_eq_amp hm j]
  by_cases hli : γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩
  · rw [dite_eq_left_of_eq_true (eq_true hli)]
    by_cases hrest : γ'.1 ⟨(j : ℕ), by omega⟩ = γ'.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → γ'.1 k = γ.1 k
    · rw [ite_eq_left ⟨hli, hrest⟩]; obtain ⟨hlj, hout⟩ := hrest
      have hlgj : γ.1 ⟨(j : ℕ), by omega⟩ = γ.1 ⟨(j : ℕ) + 2, by omega⟩ := by
        rw [← hout ⟨(j : ℕ), by omega⟩ (by simp; omega) (by simp),
          ← hout ⟨(j : ℕ) + 2, by omega⟩ (by simp; omega) (by simp)]; exact hlj
      have hwi : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) (γ.1 ⟨(i : ℕ) + 1, by omega⟩) := by
        rw [hout ⟨(i : ℕ), by omega⟩ (by simp) (by simp; omega)]; exact γ.2.2 ⟨(i : ℕ), by omega⟩
      rw [Finset.sum_eq_single (γ.1 ⟨(i : ℕ) + 1, by omega⟩)]
      · rw [dite_eq_left_of_eq_true (eq_true hwi)]
        have hci : γ.1 ⟨(j : ℕ), by omega⟩ = γ.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
            ∀ k : Fin (n + 1), (k : ℕ) ≠ (j : ℕ) + 1 →
              (coxeterPathUpdate γ' i hli (γ.1 ⟨(i : ℕ) + 1, by omega⟩) hwi).1 k = γ.1 k := by
          refine ⟨hlgj, fun k hk ↦ ?_⟩
          by_cases hki : (k : ℕ) = (i : ℕ) + 1
          · rw [(Fin.ext hki : k = ⟨(i : ℕ) + 1, by omega⟩), coxeterPathUpdate_self]
          · rw [coxeterPathUpdate_of_ne _ _ _ _ _ hki, hout k hki hk]
        rw [ite_eq_left hci]
        rw [coxeterPathUpdate_of_ne _ _ _ _ _ (by simp; omega),
          hout ⟨(j : ℕ), by omega⟩ (by simp; omega) (by simp)]; ring
      · intro w _ hwne; split_ifs with hw hc
        · exfalso; apply hwne
          simpa [coxeterPathUpdate] using hc.2 ⟨(i : ℕ) + 1, by omega⟩ (by simp; omega)
        · simp
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right (fun h ↦ hrest h.2)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_); split_ifs with hw hc
      · exfalso; apply hrest; refine ⟨?_, fun k hki hkj ↦ ?_⟩
        · have h1 := hc.2 ⟨(j : ℕ), by omega⟩ (by simp)
          have h2 := hc.2 ⟨(j : ℕ) + 2, by omega⟩ (by simp)
          rw [coxeterPathUpdate_of_ne _ _ _ _ _ (by simp; omega)] at h1 h2
          exact h1.trans (hc.1.trans h2.symm)
        · have hk_eq := hc.2 k hkj
          rwa [coxeterPathUpdate_of_ne _ _ _ _ _ hki] at hk_eq
      · simp
      · rfl
  · rw [dite_eq_right_of_eq_false (eq_false hli), ite_eq_right (fun h ↦ hli h.1)]

/-- The matrices $(E_i)_{0 \le i < n-1}$ form a Temperley–Lieb–Jones projection family of
parameter $\beta_m$ in $M_{\Omega_n}(\mathbb{C})$. -/
theorem isTLJProjectionFamily_pathProjMatrix {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    IsTLJProjectionFamily (pathIndexParam m) (pathProjMatrix m n) := by
  refine ⟨pathIndexParam_pos hm, fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_,
    fun _ _ hij ↦ pathProjMatrix_adjacent hm hij⟩
  · ext γ' γ
    change (pathProjMatrix m n i * pathProjMatrix m n i) γ' γ = pathProjMatrix m n i γ' γ
    rw [pathProjMatrix_mul_apply hm, pathProjMatrix_eq_amp hm]
    by_cases h1 : γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases h2 : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k
      · rw [ite_eq_left h2]
        have hbody (w : Fin (m - 1)) :
            (if hw : IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) w then
              (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) w : ℂ) *
                pathProjMatrix m n i (coxeterPathUpdate γ' i h1 w hw) γ
            else 0) =
            (if IsPathAdj (γ'.1 ⟨(i : ℕ), by omega⟩) w then
              (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) w : ℂ) *
                (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) w : ℂ)
            else 0) *
              (pathStepAmp m (γ'.1 ⟨(i : ℕ), by omega⟩) (γ.1 ⟨(i : ℕ) + 1, by omega⟩) : ℂ) := by
          split_ifs with hw
          · rw [pathProjMatrix_eq_amp hm, ite_eq_left ⟨h2.1, fun k hk ↦
              (coxeterPathUpdate_of_ne _ _ _ _ _ hk).trans (h2.2 k hk)⟩,
              coxeterPathUpdate_self, h2.2 ⟨(i : ℕ), by omega⟩ (by simp), mul_assoc]
          · simp
        simp_rw [hbody, ← Finset.sum_mul, sum_pathStepAmp_sq hm, one_mul,
          h2.2 ⟨(i : ℕ), by omega⟩ (by simp)]
      · rw [ite_eq_right h2]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_); split_ifs with hw
        · refine mul_eq_zero_of_right _ ?_; rw [pathProjMatrix_eq_amp hm]; split_ifs with hc
          · exact absurd ⟨hc.1, fun k hk ↦
              (coxeterPathUpdate_of_ne _ _ _ _ _ hk).symm.trans (hc.2 k hk)⟩ h2
          · rfl
        · rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1)]; split_ifs with h2
      · exfalso; apply h1
        rw [h2.2 ⟨(i : ℕ), by omega⟩ (by simp), h2.2 ⟨(i : ℕ) + 2, by omega⟩ (by simp)]; exact h2.1
      · rfl
  · ext γ' γ; change star (pathProjMatrix m n i γ γ') = pathProjMatrix m n i γ' γ
    rw [pathProjMatrix_eq_amp hm, pathProjMatrix_eq_amp hm]
    have hiff : (γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ.1 k = γ'.1 k) ↔
        (γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k) := by
      refine ⟨fun ⟨hl, hc⟩ ↦ ⟨?_, fun k hk ↦ (hc k hk).symm⟩,
        fun ⟨hl, hc⟩ ↦ ⟨?_, fun k hk ↦ (hc k hk).symm⟩⟩ <;>
        (rw [hc ⟨(i : ℕ), by omega⟩ (by simp), hc ⟨(i : ℕ) + 2, by omega⟩ (by simp)]; exact hl)
    by_cases hc : γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, star_mul', Complex.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, hc.2 ⟨(i : ℕ), by omega⟩ (by simp), mul_comm]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, star_zero]
  · ext γ' γ
    have hd1 : (j : ℕ) ≠ (i : ℕ) + 1 ∧ (j : ℕ) + 2 ≠ (i : ℕ) + 1 ∧
        (i : ℕ) ≠ (j : ℕ) + 1 ∧ (i : ℕ) + 2 ≠ (j : ℕ) + 1 ∧ (i : ℕ) + 1 ≠ (j : ℕ) + 1 := by
      rcases hij with h | h <;> omega
    have hd2 : (i : ℕ) ≠ (j : ℕ) + 1 ∧ (i : ℕ) + 2 ≠ (j : ℕ) + 1 ∧
        (j : ℕ) ≠ (i : ℕ) + 1 ∧ (j : ℕ) + 2 ≠ (i : ℕ) + 1 ∧ (j : ℕ) + 1 ≠ (i : ℕ) + 1 := by
      rcases hij with h | h <;> omega
    rw [pathProjMatrix_commute_step hm hd1, pathProjMatrix_commute_step hm hd2]
    have hiff : (γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          γ'.1 ⟨(j : ℕ), by omega⟩ = γ'.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → γ'.1 k = γ.1 k) ↔
        (γ'.1 ⟨(j : ℕ), by omega⟩ = γ'.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
          γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (j : ℕ) + 1 → (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k) := by
      tauto
    by_cases hc : γ'.1 ⟨(i : ℕ), by omega⟩ = γ'.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
        γ'.1 ⟨(j : ℕ), by omega⟩ = γ'.1 ⟨(j : ℕ) + 2, by omega⟩ ∧
        ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → γ'.1 k = γ.1 k
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), mul_comm]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]

/-- Bounded operator space $\mathcal{B}(\mathcal{H}_n)$ on
$\mathcal{H}_n = \mathbb{C}^{\Omega_n}$. -/
abbrev PathHilbertOp (m n : ℕ) : Type :=
  EuclideanSpace ℂ (CoxeterPath m n) →L[ℂ] EuclideanSpace ℂ (CoxeterPath m n)

/-- Path-model Temperley–Lieb–Jones projection $E_i \in \mathcal{B}(\mathcal{H}_n)$. -/
noncomputable def pathProj (m n : ℕ) (i : Fin (n - 1)) : PathHilbertOp m n :=
  Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) (pathProjMatrix m n i)

/-- Definitional unfolding of `pathProj`. -/
lemma pathProj_def (m n : ℕ) (i : Fin (n - 1)) :
    pathProj m n i = Matrix.toEuclideanCLM (𝕜 := ℂ) (pathProjMatrix m n i) := (rfl)

/-- Matrix elements $\langle \delta_{\gamma'}, E_i \delta_\gamma \rangle$ of `pathProj m n i` on
standard basis vectors $\delta_\gamma = \mathrm{single}(\gamma, 1) \in \mathcal{H}_n$. -/
theorem inner_single_pathProj_single {m n : ℕ} (i : Fin (n - 1)) (γ' γ : CoxeterPath m n) :
    @inner ℂ _ _ (EuclideanSpace.single γ' (1 : ℂ))
      (pathProj m n i (EuclideanSpace.single γ (1 : ℂ))) =
      if γ.1 ⟨(i : ℕ), by omega⟩ = γ.1 ⟨(i : ℕ) + 2, by omega⟩ ∧
          ∀ k : Fin (n + 1), (k : ℕ) ≠ (i : ℕ) + 1 → γ'.1 k = γ.1 k then
        ((Real.sqrt (pathVertexWeight m (γ.1 ⟨(i : ℕ) + 1, by omega⟩) *
            pathVertexWeight m (γ'.1 ⟨(i : ℕ) + 1, by omega⟩)) /
          (pathLoopParam m * pathVertexWeight m (γ.1 ⟨(i : ℕ), by omega⟩)) : ℝ) : ℂ)
      else 0 := by
  rw [pathProj_def, EuclideanSpace.inner_single_left, map_one, one_mul, ← pathProjMatrix_apply]
  change (WithLp.ofLp (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ)
    (pathProjMatrix m n i) (EuclideanSpace.single γ 1))) γ' = pathProjMatrix m n i γ' γ
  simp

/-- The operators $(E_i)_{0 \le i < n-1}$ form a Temperley–Lieb–Jones projection family of index
parameter $\beta_m = 4\cos^2(\pi/m)$ in $\mathcal{B}(\mathcal{H}_n)$. -/
theorem isTLJProjectionFamily_pathProj {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    IsTLJProjectionFamily (pathIndexParam m) (pathProj m n) :=
  (isTLJProjectionFamily_pathProjMatrix hm n).map
    (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ)).toStarAlgHom

/-- Unital $*$-representation $\pi_n : \mathrm{TL}_n(\delta_m) \to \mathcal{B}(\mathcal{H}_n)$
induced by `pathProj m n` for $m \ge 3$. -/
noncomputable def pathRepCoxeterPathAlgebra {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    TemperleyLieb ℂ (pathLoopParam m : ℂ) n →⋆ₐ[ℂ] PathHilbertOp m n :=
  (isTLJProjectionFamily_pathProj hm n).liftStarAlgHomOfSq (pathLoopParam_sq m)

/-- Evaluation of `pathRepCoxeterPathAlgebra` on the Temperley–Lieb generator `e δ_m i`. -/
@[simp] lemma pathRep_e_coxeter_path_algebra {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (i : Fin (n - 1)) :
    pathRepCoxeterPathAlgebra hm n (e (pathLoopParam m : ℂ) i) =
      (pathLoopParam m : ℂ) • pathProj m n i :=
  (isTLJProjectionFamily_pathProj hm n).liftStarAlgHomOfSq_e (pathLoopParam_sq m) i

/-- Matrix representation of $\mathrm{TL}_n(\delta_m)$ on $\Omega_n$ underlying
`pathRepCoxeterPathAlgebra`. -/
noncomputable def pathMatrixRep {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    TemperleyLieb ℂ (pathLoopParam m : ℂ) n →⋆ₐ[ℂ] Matrix (CoxeterPath m n) (CoxeterPath m n) ℂ :=
  (isTLJProjectionFamily_pathProjMatrix hm n).liftStarAlgHomOfSq (pathLoopParam_sq m)

/-- Evaluation of `pathMatrixRep` on the Temperley–Lieb generator `e δ_m i`. -/
@[simp] lemma pathMatrixRep_e {m : ℕ} (hm : 3 ≤ m) (n : ℕ) (i : Fin (n - 1)) :
    pathMatrixRep hm n (e (pathLoopParam m : ℂ) i) =
      (pathLoopParam m : ℂ) • pathProjMatrix m n i :=
  (isTLJProjectionFamily_pathProjMatrix hm n).liftStarAlgHomOfSq_e (pathLoopParam_sq m) i

/-- Compatibility between `pathRepCoxeterPathAlgebra` and `pathMatrixRep` via
`Matrix.toEuclideanCLM`. -/
lemma pathRep_eq_toEuclideanCLM {m : ℕ} (hm : 3 ≤ m) (n : ℕ)
    (x : TemperleyLieb ℂ (pathLoopParam m : ℂ) n) :
    pathRepCoxeterPathAlgebra hm n x =
      Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) (pathMatrixRep hm n x) := by
  have h : pathRepCoxeterPathAlgebra hm n =
      (Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ)).toStarAlgHom.comp
        (pathMatrixRep hm n) :=
    starAlgHom_ext fun i ↦ by
      change pathRepCoxeterPathAlgebra hm n (e _ i) =
        Matrix.toEuclideanCLM (n := CoxeterPath m n) (𝕜 := ℂ) (pathMatrixRep hm n (e _ i))
      rw [pathRep_e_coxeter_path_algebra, pathMatrixRep_e, map_smul, pathProj_def]
  exact DFunLike.congr_fun h x

end TauCeti.TemperleyLieb
