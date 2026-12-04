module

public import PaperLib.Algebra.Octonion.FanoBasis
public import TauCeti.Analysis.CayleyDickson.Quaternion

/-!
# Octonionic Pre-Hilbert and Hilbert Spaces

Foundations of left octonionic inner-product and Hilbert spaces over `TauCeti.DivisionOctonionReal`
(`TauCeti.CayleyDickson ℍ[ℝ]`), formalized under standard Lean axioms:

1. **Euclidean and orthonormal Fano bridges**: `fanoBasis_orthonormal`, `fanoOrthonormalBasis`,
   `norm_star_divisionOctonionReal`, `eq_sum_re_mul_star_fanoBasis`, `eq_sum_re_star_mul_fanoBasis`.
2. **Core interfaces and Goldstine–Horwitz equivalence**: `OctInner` (`⟪u, v⟫ₒ`), `IsOctPreHilbert`,
   `IsOctHilbert`, `IsGoldstineHorwitzInner`, `IsOctonionInnerProduct`,
   `IsOctonionInnerProduct.toInnerProductSpaceCore`,
   `isGoldstineHorwitzInner_iff_isOctonionInnerProduct`, and
   `isOctPreHilbert_iff_isOctonionInnerProduct`.
3. **Para-linearity, second associator, Cauchy–Schwarz, and continuity**: `IsOctParaLinear`,
   `octAssoc`, `inner_modAssociator_left`, `octAssoc_swap`, `octAssoc_mul_left`,
   `mem_assocSubmodule_iff_octAssoc`, `octInner_smul_right`, `octInner_smul_smul`, `octInner_self`,
   `norm_oct_smul`, `norm_octInner_le`, `octInnerCLM`, `continuous_octInner`, `octSmulCLM`, and
   `continuous_oct_smul`.

## Main declarations

* `OctonionHilbert.fanoBasis_orthonormal`, `OctonionHilbert.fanoOrthonormalBasis`,
  `OctonionHilbert.norm_star_divisionOctonionReal`, `OctonionHilbert.eq_sum_re_mul_star_fanoBasis`,
  `OctonionHilbert.eq_sum_re_star_mul_fanoBasis`.
* `OctonionHilbert.OctInner`, `OctonionHilbert.IsOctPreHilbert`, `OctonionHilbert.IsOctHilbert`,
  `OctonionHilbert.IsGoldstineHorwitzInner`, `OctonionHilbert.IsOctonionInnerProduct`,
  `OctonionHilbert.IsOctonionInnerProduct.toInnerProductSpaceCore`,
  `OctonionHilbert.isGoldstineHorwitzInner_iff_isOctonionInnerProduct`,
  `OctonionHilbert.isOctPreHilbert_iff_isOctonionInnerProduct`.
* `OctonionHilbert.IsOctParaLinear`, `OctonionHilbert.octAssoc`,
  `OctonionHilbert.inner_modAssociator_left`, `OctonionHilbert.octAssoc_swap`,
  `OctonionHilbert.octAssoc_mul_left`, `OctonionHilbert.mem_assocSubmodule_iff_octAssoc`,
  `OctonionHilbert.octInner_smul_right`, `OctonionHilbert.octInner_smul_smul`,
  `OctonionHilbert.octInner_self`, `OctonionHilbert.norm_oct_smul`,
  `OctonionHilbert.norm_octInner_le`, `OctonionHilbert.octInnerCLM`,
  `OctonionHilbert.continuous_octInner`, `OctonionHilbert.octSmulCLM`,
  `OctonionHilbert.continuous_oct_smul`.

## Source correspondence

* H. H. Goldstine and L. P. Horwitz, *Hilbert space with non-associative scalars. I*, Math. Ann.
  **154** (1964), 1--27.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace OctonionHilbert

open NonAssocModule OctonionModule TauCeti TauCeti.CayleyDickson

/-! ### 1. Euclidean and orthonormal Fano bridges on `DivisionOctonionReal` -/

/-- The Fano basis `fanoBasis ℝ` of `DivisionOctonionReal` is orthonormal under `⟪x, y⟫_ℝ`. -/
theorem fanoBasis_orthonormal : Orthonormal ℝ (fanoBasis ℝ : Fin 8 → DivisionOctonionReal) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [norm_eq_sqrt_normSq, normSq_fanoBasis, Real.sqrt_one]
  · dsimp only; rw [real_inner_eq_re_mul_star, re_fanoBasis_mul_star_of_ne ℝ hij]

/-- The standard Fano orthonormal basis of `DivisionOctonionReal`. -/
def fanoOrthonormalBasis : OrthonormalBasis (Fin 8) ℝ DivisionOctonionReal :=
  (fanoBasis ℝ).toOrthonormalBasis fanoBasis_orthonormal

/-- Definitional characterization of `fanoOrthonormalBasis`. -/
theorem fanoOrthonormalBasis_def :
    fanoOrthonormalBasis = (fanoBasis ℝ).toOrthonormalBasis fanoBasis_orthonormal := by rfl

@[simp, grind =] theorem fanoOrthonormalBasis_apply (i : Fin 8) :
    fanoOrthonormalBasis i = fanoBasis ℝ i := by
  rw [fanoOrthonormalBasis_def, Module.Basis.coe_toOrthonormalBasis]

/-- Conjugation preserves the Euclidean norm on `DivisionOctonionReal`. -/
theorem norm_star_divisionOctonionReal (x : DivisionOctonionReal) : ‖star x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_normSq, normSq_star, ← norm_eq_sqrt_normSq]

/-- Every real octonion expands in `fanoBasis ℝ` with coefficients
`(x * star (fanoBasis ℝ i)).fst.re`. -/
theorem eq_sum_re_mul_star_fanoBasis (x : DivisionOctonionReal) :
    x = ∑ i : Fin 8, (x * star (fanoBasis ℝ i)).fst.re • fanoBasis ℝ i := by
  conv_lhs => rw [← fanoOrthonormalBasis.sum_repr' x]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fanoOrthonormalBasis_apply, real_inner_comm, real_inner_eq_re_mul_star]

/-- Every real octonion expands in `fanoBasis ℝ` with coefficients
`(star (fanoBasis ℝ i) * x).fst.re`. -/
theorem eq_sum_re_star_mul_fanoBasis (x : DivisionOctonionReal) :
    x = ∑ i : Fin 8, (star (fanoBasis ℝ i) * x).fst.re • fanoBasis ℝ i := by
  conv_lhs => rw [eq_sum_re_mul_star_fanoBasis x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [re_mul_comm]

private theorem eq_of_forall_re_mul_eq {x y : DivisionOctonionReal}
    (h : ∀ q : DivisionOctonionReal, (q * x).fst.re = (q * y).fst.re) : x = y := by
  rw [eq_sum_re_star_mul_fanoBasis x, eq_sum_re_star_mul_fanoBasis y]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h (star (fanoBasis ℝ i))]

private theorem re_smul_real (t : ℝ) (x : DivisionOctonionReal) :
    (t • x).fst.re = t * x.fst.re := by simp

private theorem re_star_eq (x : DivisionOctonionReal) : (star x).fst.re = x.fst.re := by simp

private theorem re_mul_star_comm (x y : DivisionOctonionReal) :
    (x * star y).fst.re = (y * star x).fst.re := by
  rw [← re_star_eq (x * star y), star_mul, star_star]

private theorem re_associator_eq_zero (a b c : DivisionOctonionReal) :
    (associator a b c).fst.re = 0 := by
  rw [associator_apply, sub_fst, QuaternionAlgebra.re_sub, re_mul_mul, sub_self]

private theorem re_associator_mul (a b c d : DivisionOctonionReal) :
    (associator a b c * d).fst.re = -(a * associator b c d).fst.re := by
  rw [associator_apply, associator_apply, sub_mul, mul_sub, sub_fst, sub_fst,
    QuaternionAlgebra.re_sub, QuaternionAlgebra.re_sub, re_mul_mul (a * b) c d,
    re_mul_mul a b (c * d), re_mul_mul a (b * c) d, neg_sub]

private theorem re_associator_mul_star_add (r p x q : DivisionOctonionReal) :
    (associator r p x * star q + associator r p q * star x).fst.re = 0 := by
  have h1 : (associator r p x * star q).fst.re = (associator r p q * x).fst.re := by
    rw [re_mul_comm, star_eq_trace_smul_one_sub, sub_mul, smul_mul_assoc, sub_fst,
      QuaternionAlgebra.re_sub, re_smul_real, one_mul, re_associator_eq_zero, mul_zero, zero_sub,
      ← re_associator_mul, associator_cycle_right r p q]
  have hst : star (associator r p q) = -associator r p q := by
    rw [star_eq_trace_smul_one_sub, trace_apply, re_associator_eq_zero, mul_zero, zero_smul,
      zero_sub]
  have h2 : (associator r p q * star x).fst.re = -(associator r p q * x).fst.re := by
    rw [← re_star_eq (associator r p q * star x), star_mul, star_star, hst, mul_neg, neg_fst,
      QuaternionAlgebra.re_neg, re_mul_comm]
  rw [add_fst, QuaternionAlgebra.re_add, h1, h2, add_neg_cancel]

/-! ### 2. Octonionic inner product interfaces and Goldstine–Horwitz equivalence -/

/-- Typeclass providing an octonion-valued inner product `⟪u, v⟫ₒ : DivisionOctonionReal`. -/
class OctInner (H : Type*) where
  /-- The octonion-valued inner product on `H`. -/
  octInner : H → H → DivisionOctonionReal

/-- Scoped notation `⟪u, v⟫ₒ` for the octonion-valued inner product. -/
scoped[OctonionHilbert] notation:max "⟪" u ", " v "⟫ₒ" => OctonionHilbert.OctInner.octInner u v

open scoped OctonionHilbert

/-- Compatibility mixin for a left alternative `DivisionOctonionReal`-module equipped with a real
inner product space structure and an octonion-valued inner product `⟪·, ·⟫ₒ`. -/
class IsOctPreHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
    [OctInner H] : Prop where
  /-- Real part compatibility: `⟪u, v⟫ₒ.fst.re = ⟪u, v⟫_ℝ`. -/
  re_octInner (u v : H) : (OctInner.octInner u v).fst.re = ⟪u, v⟫_ℝ
  /-- Additivity in the left argument. -/
  octInner_add_left (u v w : H) :
    OctInner.octInner (u + v) w = OctInner.octInner u w + OctInner.octInner v w
  /-- Real homogeneity in the left argument. -/
  octInner_smul_real_left (t : ℝ) (u v : H) :
    OctInner.octInner (t • u) v = t • OctInner.octInner u v
  /-- Octonionic conjugate symmetry. -/
  octInner_conj_symm (u v : H) : OctInner.octInner u v = star (OctInner.octInner v u)
  /-- Left octonionic para-linearity: `Re ⟪p • u, v⟫ₒ = Re (p * ⟪u, v⟫ₒ)`. -/
  re_octInner_smul_left (p : DivisionOctonionReal) (u v : H) :
    (OctInner.octInner (p • u) v).fst.re = (p * OctInner.octInner u v).fst.re

/-- Unfolding characterization of `IsOctPreHilbert`. -/
theorem isOctPreHilbert_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H] [OctInner H] :
    IsOctPreHilbert H ↔ (∀ u v : H, (OctInner.octInner u v).fst.re = ⟪u, v⟫_ℝ) ∧
      (∀ u v w : H,
        OctInner.octInner (u + v) w = OctInner.octInner u w + OctInner.octInner v w) ∧
      (∀ (t : ℝ) (u v : H), OctInner.octInner (t • u) v = t • OctInner.octInner u v) ∧
      (∀ u v : H, OctInner.octInner u v = star (OctInner.octInner v u)) ∧
      (∀ (p : DivisionOctonionReal) (u v : H),
        (OctInner.octInner (p • u) v).fst.re = (p * OctInner.octInner u v).fst.re) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Equational characterization of `IsOctPreHilbert`. -/
theorem isOctPreHilbert_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H] [OctInner H] :
    IsOctPreHilbert H ↔ (∀ u v : H, ⟪u, v⟫ₒ.fst.re = ⟪u, v⟫_ℝ) ∧
      (∀ u v w : H, ⟪u + v, w⟫ₒ = ⟪u, w⟫ₒ + ⟪v, w⟫ₒ) ∧
      (∀ (t : ℝ) (u v : H), ⟪t • u, v⟫ₒ = t • ⟪u, v⟫ₒ) ∧
      (∀ u v : H, ⟪u, v⟫ₒ = star ⟪v, u⟫ₒ) ∧
      (∀ (p : DivisionOctonionReal) (u v : H), ⟪p • u, v⟫ₒ.fst.re = (p * ⟪u, v⟫ₒ).fst.re) :=
  isOctPreHilbert_def H

/-- An octonionic Hilbert space: a complete octonionic pre-Hilbert space. -/
class IsOctHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
    [OctInner H] : Prop extends IsOctPreHilbert H

/-- Characterization of `IsOctHilbert` over a complete inner product space. -/
theorem isOctHilbert_iff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
    [OctInner H] : IsOctHilbert H ↔ IsOctPreHilbert H :=
  ⟨fun h ↦ h.toIsOctPreHilbert, fun _ ↦ ⟨⟩⟩

section BarePredicates

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [SMul DivisionOctonionReal M]
  (ip : M → M → DivisionOctonionReal)

/-- Goldstine–Horwitz six-axiom octonionic inner product on a real vector space equipped with a
left `DivisionOctonionReal` action. -/
structure IsGoldstineHorwitzInner : Prop where
  /-- Axiom (a): additivity in the first argument. -/
  add_left : ∀ u v w : M, ip (u + v) w = ip u w + ip v w
  /-- Axiom (b): octonionic conjugate symmetry. -/
  conj_symm : ∀ u v : M, ip u v = star (ip v u)
  /-- Axiom (c1): nonnegativity and reality of self-pairings. -/
  self_nonneg : ∀ u : M, ∃ r : ℝ, 0 ≤ r ∧ ip u u = r • (1 : DivisionOctonionReal)
  /-- Axiom (c2): definiteness of self-pairings. -/
  self_eq_zero_iff : ∀ u : M, ip u u = 0 ↔ u = 0
  /-- Axiom (d): real homogeneity in the first argument. -/
  smul_real_left : ∀ (t : ℝ) (u v : M), ip (t • u) v = t • ip u v
  /-- Axiom (e): real-part compatibility with octonionic scalar multiplication. -/
  re_smul_left : ∀ (p : DivisionOctonionReal) (u v : M),
    (ip (p • u) v).fst.re = (p * ip u v).fst.re
  /-- Axiom (f): exact left octonionic linearity on self-pairings. -/
  smul_self : ∀ (p : DivisionOctonionReal) (u : M), ip (p • u) u = p * ip u u

/-- Unfolding characterization of `IsGoldstineHorwitzInner`. -/
theorem isGoldstineHorwitzInner_iff : IsGoldstineHorwitzInner ip ↔
    (∀ u v w : M, ip (u + v) w = ip u w + ip v w) ∧ (∀ u v : M, ip u v = star (ip v u)) ∧
    (∀ u : M, ∃ r : ℝ, 0 ≤ r ∧ ip u u = r • (1 : DivisionOctonionReal)) ∧
    (∀ u : M, ip u u = 0 ↔ u = 0) ∧ (∀ (t : ℝ) (u v : M), ip (t • u) v = t • ip u v) ∧
    (∀ (p : DivisionOctonionReal) (u v : M), (ip (p • u) v).fst.re = (p * ip u v).fst.re) ∧
    (∀ (p : DivisionOctonionReal) (u : M), ip (p • u) u = p * ip u u) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
   fun ⟨a, b, c1, c2, d, e, f⟩ ↦ ⟨a, b, c1, c2, d, e, f⟩⟩

/-- Para-linear octonionic inner product on a real vector space equipped with a left
`DivisionOctonionReal` action: `ℝ`-bilinearity, octonionic para-linearity, octonionic hermiticity,
and positivity. -/
structure IsOctonionInnerProduct : Prop where
  /-- Additivity in the first argument. -/
  add_left : ∀ u v w : M, ip (u + v) w = ip u w + ip v w
  /-- Additivity in the second argument. -/
  add_right : ∀ u v w : M, ip u (v + w) = ip u v + ip u w
  /-- Real homogeneity in the first argument. -/
  smul_real_left : ∀ (t : ℝ) (u v : M), ip (t • u) v = t • ip u v
  /-- Real homogeneity in the second argument. -/
  smul_real_right : ∀ (t : ℝ) (u v : M), ip u (t • v) = t • ip u v
  /-- Left octonionic para-linearity. -/
  para_linear_left : ∀ (p : DivisionOctonionReal) (u v : M), (ip (p • u) v - p * ip u v).fst.re = 0
  /-- Octonionic conjugate symmetry. -/
  conj_symm : ∀ u v : M, ip u v = star (ip v u)
  /-- Nonnegativity and reality of self-pairings. -/
  self_nonneg : ∀ u : M, ∃ r : ℝ, 0 ≤ r ∧ ip u u = r • (1 : DivisionOctonionReal)
  /-- Definiteness of self-pairings. -/
  self_eq_zero_iff : ∀ u : M, ip u u = 0 ↔ u = 0

/-- Unfolding characterization of `IsOctonionInnerProduct`. -/
theorem isOctonionInnerProduct_iff : IsOctonionInnerProduct ip ↔
    (∀ u v w : M, ip (u + v) w = ip u w + ip v w) ∧
    (∀ u v w : M, ip u (v + w) = ip u v + ip u w) ∧
    (∀ (t : ℝ) (u v : M), ip (t • u) v = t • ip u v) ∧
    (∀ (t : ℝ) (u v : M), ip u (t • v) = t • ip u v) ∧
    (∀ (p : DivisionOctonionReal) (u v : M), (ip (p • u) v - p * ip u v).fst.re = 0) ∧
    (∀ u v : M, ip u v = star (ip v u)) ∧
    (∀ u : M, ∃ r : ℝ, 0 ≤ r ∧ ip u u = r • (1 : DivisionOctonionReal)) ∧
    (∀ u : M, ip u u = 0 ↔ u = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Construct an `InnerProductSpace.Core ℝ M` from `IsOctonionInnerProduct ip` via the real part
`(ip u v).fst.re`. -/
@[instance_reducible]
def IsOctonionInnerProduct.toInnerProductSpaceCore {ip : M → M → DivisionOctonionReal}
    (hip : IsOctonionInnerProduct ip) : InnerProductSpace.Core ℝ M where
  inner u v := (ip u v).fst.re
  conj_inner_symm u v := by
    change (ip v u).fst.re = (ip u v).fst.re; rw [hip.conj_symm u v, re_star_eq]
  re_inner_nonneg u := by
    obtain ⟨r, hr, hru⟩ := hip.self_nonneg u; change 0 ≤ (ip u u).fst.re; simpa [hru] using hr
  add_left u v w := by
    change (ip (u + v) w).fst.re = (ip u w).fst.re + (ip v w).fst.re
    rw [hip.add_left, add_fst, QuaternionAlgebra.re_add]
  smul_left u v t := by
    change (ip (t • u) v).fst.re = t * (ip u v).fst.re; rw [hip.smul_real_left, re_smul_real]
  definite u hu := by
    obtain ⟨r, _, hru⟩ := hip.self_nonneg u; change (ip u u).fst.re = 0 at hu
    have hr0 : r = 0 := by simpa [hru] using hu
    rw [hr0, zero_smul] at hru; exact (hip.self_eq_zero_iff u).mp hru

/-- The real inner product induced by `IsOctonionInnerProduct.toInnerProductSpaceCore` equals the
real part `(ip u v).fst.re`. -/
theorem IsOctonionInnerProduct.toInnerProductSpaceCore_inner
    {ip : M → M → DivisionOctonionReal} (hip : IsOctonionInnerProduct ip) (u v : M) :
    let _ := hip.toInnerProductSpaceCore.toInner
    ⟪u, v⟫_ℝ = (ip u v).fst.re := by rfl

end BarePredicates

/-! ### 3. Para-linearity, second associator, Cauchy–Schwarz, and continuity -/

section BasicDefs

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] [SMul DivisionOctonionReal H]

/-- A real-linear functional `f : H →ₗ[ℝ] DivisionOctonionReal` is *octonionic para-linear* if
`Re (f (p • x) - p * f x) = 0` for all `p : DivisionOctonionReal` and `x : H`. -/
def IsOctParaLinear (f : H →ₗ[ℝ] DivisionOctonionReal) : Prop :=
  ∀ (p : DivisionOctonionReal) (x : H), (f (p • x) - p * f x).fst.re = 0

/-- Definitional characterization of `IsOctParaLinear`. -/
theorem isOctParaLinear_def (f : H →ₗ[ℝ] DivisionOctonionReal) :
    IsOctParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : H), (f (p • x) - p * f x).fst.re = 0 := by rfl

/-- Characterization of `IsOctParaLinear` as equality of real parts. -/
theorem isOctParaLinear_iff (f : H →ₗ[ℝ] DivisionOctonionReal) :
    IsOctParaLinear f ↔
      ∀ (p : DivisionOctonionReal) (x : H), (f (p • x)).fst.re = (p * f x).fst.re := by
  simp only [isOctParaLinear_def, sub_fst, QuaternionAlgebra.re_sub, sub_eq_zero]

end BasicDefs

/-- The second associator `[p, u, v] = ⟪p • u, v⟫ₒ - p * ⟪u, v⟫ₒ` on an octonionic inner
product space. -/
def octAssoc {H : Type*} [SMul DivisionOctonionReal H] [OctInner H]
    (p : DivisionOctonionReal) (u v : H) : DivisionOctonionReal :=
  ⟪p • u, v⟫ₒ - p * ⟪u, v⟫ₒ

/-- Definitional unfolding of `octAssoc`. -/
theorem octAssoc_def {H : Type*} [SMul DivisionOctonionReal H] [OctInner H]
    (p : DivisionOctonionReal) (u v : H) : octAssoc p u v = ⟪p • u, v⟫ₒ - p * ⟪u, v⟫ₒ := by rfl

@[simp] theorem octAssoc_one_left {H : Type*} [AddCommGroup H] [SMul DivisionOctonionReal H]
    [IsNonAssocModule DivisionOctonionReal H] [OctInner H] (u v : H) :
    octAssoc (1 : DivisionOctonionReal) u v = 0 := by
  simp [octAssoc_def, IsNonAssocModule.one_smul]

section PreHilbertIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
  [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
  [OctInner H] [IsOctPreHilbert H]

/-- Additivity of `octInner` in the right argument. -/
theorem octInner_add_right (u v w : H) : ⟪u, v + w⟫ₒ = ⟪u, v⟫ₒ + ⟪u, w⟫ₒ := by
  rw [IsOctPreHilbert.octInner_conj_symm u (v + w), IsOctPreHilbert.octInner_add_left,
    star_add, ← IsOctPreHilbert.octInner_conj_symm, ← IsOctPreHilbert.octInner_conj_symm]

/-- Real homogeneity of `octInner` in the right argument. -/
theorem octInner_smul_real_right (t : ℝ) (u v : H) : ⟪u, t • v⟫ₒ = t • ⟪u, v⟫ₒ := by
  rw [IsOctPreHilbert.octInner_conj_symm u (t • v), IsOctPreHilbert.octInner_smul_real_left,
    CayleyDickson.star_smul, ← IsOctPreHilbert.octInner_conj_symm]

@[simp] theorem octInner_zero_left (v : H) : ⟪(0 : H), v⟫ₒ = 0 := by
  simpa using IsOctPreHilbert.octInner_smul_real_left (0 : ℝ) (0 : H) v

@[simp] theorem octInner_zero_right (u : H) : ⟪u, (0 : H)⟫ₒ = 0 := by
  rw [IsOctPreHilbert.octInner_conj_symm, octInner_zero_left, star_zero]

@[simp] theorem octInner_neg_left (u v : H) : ⟪-u, v⟫ₒ = -⟪u, v⟫ₒ := by
  simpa using IsOctPreHilbert.octInner_smul_real_left (-1 : ℝ) u v

@[simp] theorem octInner_neg_right (u v : H) : ⟪u, -v⟫ₒ = -⟪u, v⟫ₒ := by
  rw [IsOctPreHilbert.octInner_conj_symm, octInner_neg_left, star_neg,
    ← IsOctPreHilbert.octInner_conj_symm]

/-- Left subtraction property of `octInner`. -/
theorem octInner_sub_left (u₁ u₂ v : H) : ⟪u₁ - u₂, v⟫ₒ = ⟪u₁, v⟫ₒ - ⟪u₂, v⟫ₒ := by
  rw [sub_eq_add_neg, IsOctPreHilbert.octInner_add_left, octInner_neg_left, ← sub_eq_add_neg]

/-- Right subtraction property of `octInner`. -/
theorem octInner_sub_right (u v₁ v₂ : H) : ⟪u, v₁ - v₂⟫ₒ = ⟪u, v₁⟫ₒ - ⟪u, v₂⟫ₒ := by
  rw [sub_eq_add_neg, octInner_add_right, octInner_neg_right, ← sub_eq_add_neg]

/-- `octInner (·, v)` as an `ℝ`-linear map `H →ₗ[ℝ] DivisionOctonionReal`. -/
def octInnerLeftLinear (v : H) : H →ₗ[ℝ] DivisionOctonionReal where
  toFun u := ⟪u, v⟫ₒ
  map_add' u₁ u₂ := IsOctPreHilbert.octInner_add_left u₁ u₂ v
  map_smul' t u := IsOctPreHilbert.octInner_smul_real_left t u v

@[simp, grind =] theorem octInnerLeftLinear_apply (v u : H) :
    octInnerLeftLinear v u = ⟪u, v⟫ₒ := by rfl

/-- For every `v : H`, `u ↦ ⟪u, v⟫ₒ` is octonionic para-linear. -/
theorem isOctParaLinear_octInner_left (v : H) : IsOctParaLinear (octInnerLeftLinear v) := by
  rw [isOctParaLinear_iff]; intro p u; simpa using IsOctPreHilbert.re_octInner_smul_left p u v

/-- Self-pairing identity: `⟪u, u⟫ₒ = ‖u‖ ^ 2 • 1`. -/
theorem octInner_self (u : H) : ⟪u, u⟫ₒ = (‖u‖ ^ 2) • (1 : DivisionOctonionReal) := by
  have hstar : ⟪u, u⟫ₒ = star ⟪u, u⟫ₒ := IsOctPreHilbert.octInner_conj_symm u u
  have hsum : (2 : ℝ) • ⟪u, u⟫ₒ = (2 * ‖u‖ ^ 2) • (1 : DivisionOctonionReal) := by
    have h2 := self_add_star ⟪u, u⟫ₒ
    rwa [← hstar, ← two_smul ℝ, trace_apply, IsOctPreHilbert.re_octInner,
      real_inner_self_eq_norm_sq] at h2
  exact smul_right_injective DivisionOctonionReal (two_ne_zero (α := ℝ))
    (by simpa [smul_smul] using hsum)

/-- An octonionic pre-Hilbert space yields a para-linear `IsOctonionInnerProduct` on `H`. -/
theorem IsOctPreHilbert.isOctonionInnerProduct :
    IsOctonionInnerProduct (OctInner.octInner : H → H → DivisionOctonionReal) where
  add_left := IsOctPreHilbert.octInner_add_left
  add_right := octInner_add_right
  smul_real_left := IsOctPreHilbert.octInner_smul_real_left
  smul_real_right := octInner_smul_real_right
  para_linear_left p u v := by
    rw [sub_fst, QuaternionAlgebra.re_sub, IsOctPreHilbert.re_octInner_smul_left, sub_self]
  conj_symm := IsOctPreHilbert.octInner_conj_symm
  self_nonneg u := ⟨‖u‖ ^ 2, sq_nonneg _, octInner_self u⟩
  self_eq_zero_iff u := ⟨fun h0 ↦ inner_self_eq_zero.mp <| by
      rw [← IsOctPreHilbert.re_octInner u u, h0]; simp, fun h0 ↦ h0 ▸ octInner_zero_left (0 : H)⟩

/-- Real-part adjointness: `Re ⟪u, p • v⟫ₒ = Re (⟪u, v⟫ₒ * star p)`. -/
theorem re_octInner_smul_right_star (p : DivisionOctonionReal) (u v : H) :
    ⟪u, p • v⟫ₒ.fst.re = (⟪u, v⟫ₒ * star p).fst.re := by
  rw [← re_star_eq ⟪u, p • v⟫ₒ, ← IsOctPreHilbert.octInner_conj_symm,
    IsOctPreHilbert.re_octInner_smul_left, ← re_star_eq (p * ⟪v, u⟫ₒ), star_mul,
    ← IsOctPreHilbert.octInner_conj_symm]

/-- Real-part adjointness: `Re ⟪p • u, v⟫ₒ = Re ⟪u, star p • v⟫ₒ`. -/
theorem re_octInner_smul_left_star (p : DivisionOctonionReal) (u v : H) :
    ⟪p • u, v⟫ₒ.fst.re = ⟪u, star p • v⟫ₒ.fst.re := by
  rw [re_octInner_smul_right_star, star_star, re_mul_comm, IsOctPreHilbert.re_octInner_smul_left]

/-- Real inner-product adjointness for left octonionic scalar multiplication on the left. -/
theorem real_inner_oct_smul_left (p : DivisionOctonionReal) (u v : H) :
    ⟪p • u, v⟫_ℝ = ⟪u, star p • v⟫_ℝ := by
  rw [← IsOctPreHilbert.re_octInner, ← IsOctPreHilbert.re_octInner, re_octInner_smul_left_star]

/-- Real inner-product adjointness for left octonionic scalar multiplication on the right. -/
theorem real_inner_oct_smul_right (p : DivisionOctonionReal) (u v : H) :
    ⟪u, p • v⟫_ℝ = ⟪star p • u, v⟫_ℝ := by
  simpa only [star_star] using (real_inner_oct_smul_left (star p) u v).symm

private theorem re_octInner_smul_self_same (a : DivisionOctonionReal) (u : H) :
    ⟪a • u, a • u⟫ₒ.fst.re = normSq a * ‖u‖ ^ 2 := by
  have hst : star a • (a • u) = normSq a • u := by
    rw [star_eq_trace_smul_one_sub, IsNonAssocModule.sub_smul, smul_assoc,
      IsNonAssocModule.one_smul, ← IsLeftAltModule.smul_self_smul, ← smul_assoc,
      ← IsNonAssocModule.sub_smul]
    have h : trace a • a - a * a = normSq a • (1 : DivisionOctonionReal) := by rw [mul_self]; abel
    rw [h, smul_assoc, IsNonAssocModule.one_smul]
  rw [re_octInner_smul_left_star, hst, octInner_smul_real_right, re_smul_real,
    IsOctPreHilbert.re_octInner, real_inner_self_eq_norm_sq]

private theorem re_octInner_smul_smul_same (a b : DivisionOctonionReal) (u : H) :
    ⟪a • u, b • u⟫ₒ.fst.re = (a * star b).fst.re * ‖u‖ ^ 2 := by
  have hadd := re_octInner_smul_self_same (a + b) u
  rw [IsNonAssocModule.add_smul, IsOctPreHilbert.octInner_add_left, octInner_add_right,
    octInner_add_right, add_fst, add_fst, add_fst, QuaternionAlgebra.re_add,
    QuaternionAlgebra.re_add, QuaternionAlgebra.re_add, re_octInner_smul_self_same,
    re_octInner_smul_self_same, normSq_add, add_mul, add_mul] at hadd
  have hsym : ⟪b • u, a • u⟫ₒ.fst.re = ⟪a • u, b • u⟫ₒ.fst.re := by
    rw [← re_star_eq ⟪b • u, a • u⟫ₒ, ← IsOctPreHilbert.octInner_conj_symm]
  linarith

/-- Self-pairing identity (Goldstine–Horwitz axiom (f)): `⟪p • u, u⟫ₒ = p * ⟪u, u⟫ₒ`. -/
theorem octInner_smul_self (p : DivisionOctonionReal) (u : H) : ⟪p • u, u⟫ₒ = p * ⟪u, u⟫ₒ := by
  refine eq_of_forall_re_mul_eq fun q ↦ ?_
  have hmod : q • (p • u) = (q * p + p * q) • u - p • (q • u) := calc
    q • (p • u) = (q * p) • u - modAssociator q p u := by rw [modAssociator_apply]; abel
    _ = (q * p) • u + modAssociator p q u := by rw [modAssociator_swap p q u, sub_neg_eq_add]
    _ = (q * p + p * q) • u - p • (q • u) := by
        rw [modAssociator_apply, IsNonAssocModule.add_smul]; abel
  have h1 : (q * ⟪p • u, u⟫ₒ).fst.re =
      ((q * p + p * q) * ⟪u, u⟫ₒ).fst.re - ⟪p • (q • u), u⟫ₒ.fst.re := by
    rw [← IsOctPreHilbert.re_octInner_smul_left, hmod, octInner_sub_left, sub_fst,
      QuaternionAlgebra.re_sub, IsOctPreHilbert.re_octInner_smul_left]
  have h2 : ((q * p + p * q) * ⟪u, u⟫ₒ).fst.re = 2 * (q * p).fst.re * ‖u‖ ^ 2 := by
    rw [octInner_self u, mul_smul_comm, re_smul_real, mul_one, add_fst,
      QuaternionAlgebra.re_add, re_mul_comm p q]; ring
  have h3 : ⟪p • (q • u), u⟫ₒ.fst.re = (q * p).fst.re * ‖u‖ ^ 2 := by
    rw [re_octInner_smul_left_star, re_octInner_smul_smul_same, star_star]
  have h4 : (q * (p * ⟪u, u⟫ₒ)).fst.re = (q * p).fst.re * ‖u‖ ^ 2 := by
    rw [octInner_self u, mul_smul_comm, mul_smul_comm, re_smul_real, mul_one, mul_comm]
  rw [h1, h2, h3, h4]; ring

@[simp] theorem octAssoc_self (p : DivisionOctonionReal) (u : H) : octAssoc p u u = 0 := by
  rw [octAssoc_def, octInner_smul_self, sub_self]

@[simp] theorem re_octAssoc (p : DivisionOctonionReal) (u v : H) : (octAssoc p u v).fst.re = 0 := by
  rw [octAssoc_def, sub_fst, QuaternionAlgebra.re_sub, IsOctPreHilbert.re_octInner_smul_left,
    sub_self]

/-- Left additivity of `octAssoc` in the octonion scalar. -/
theorem octAssoc_add_left (p q : DivisionOctonionReal) (u v : H) :
    octAssoc (p + q) u v = octAssoc p u v + octAssoc q u v := by
  simp only [octAssoc_def, IsNonAssocModule.add_smul, IsOctPreHilbert.octInner_add_left, add_mul]
  abel

/-- Middle additivity of `octAssoc`. -/
theorem octAssoc_add_middle (p : DivisionOctonionReal) (u₁ u₂ v : H) :
    octAssoc p (u₁ + u₂) v = octAssoc p u₁ v + octAssoc p u₂ v := by
  simp only [octAssoc_def, IsNonAssocModule.smul_add, IsOctPreHilbert.octInner_add_left, mul_add]
  abel

/-- Right additivity of `octAssoc`. -/
theorem octAssoc_add_right (p : DivisionOctonionReal) (u v₁ v₂ : H) :
    octAssoc p u (v₁ + v₂) = octAssoc p u v₁ + octAssoc p u v₂ := by
  simp only [octAssoc_def, octInner_add_right, mul_add]; abel

/-- Real homogeneity of `octAssoc` in the octonion scalar. -/
theorem octAssoc_smul_real_left (t : ℝ) (p : DivisionOctonionReal) (u v : H) :
    octAssoc (t • p) u v = t • octAssoc p u v := by
  simp only [octAssoc_def, smul_assoc, IsOctPreHilbert.octInner_smul_real_left, smul_mul_assoc,
    smul_sub]

/-- Real homogeneity of `octAssoc` in the middle argument. -/
theorem octAssoc_smul_real_middle (t : ℝ) (p : DivisionOctonionReal) (u v : H) :
    octAssoc p (t • u) v = t • octAssoc p u v := by
  simp only [octAssoc_def, ← smul_comm t p u, IsOctPreHilbert.octInner_smul_real_left,
    mul_smul_comm, smul_sub]

/-- Real homogeneity of `octAssoc` in the right argument. -/
theorem octAssoc_smul_real_right (t : ℝ) (p : DivisionOctonionReal) (u v : H) :
    octAssoc p u (t • v) = t • octAssoc p u v := by
  simp only [octAssoc_def, octInner_smul_real_right, mul_smul_comm, smul_sub]

@[simp] theorem octAssoc_zero_left (u v : H) : octAssoc (0 : DivisionOctonionReal) u v = 0 := by
  simp [octAssoc_def]

@[simp] theorem octAssoc_zero_middle (p : DivisionOctonionReal) (v : H) : octAssoc p 0 v = 0 := by
  simp [octAssoc_def]

@[simp] theorem octAssoc_zero_right (p : DivisionOctonionReal) (u : H) : octAssoc p u 0 = 0 := by
  simp [octAssoc_def]

/-- Left negation property of `octAssoc`. -/
theorem octAssoc_neg_left (p : DivisionOctonionReal) (u v : H) :
    octAssoc (-p) u v = -octAssoc p u v := by simpa using octAssoc_smul_real_left (-1) p u v

/-- Conjugation in the first argument negates `octAssoc`. -/
theorem octAssoc_conj_left (p : DivisionOctonionReal) (u v : H) :
    octAssoc (star p) u v = -octAssoc p u v := by
  rw [star_eq_trace_smul_one_sub, sub_eq_add_neg, octAssoc_add_left,
    octAssoc_smul_real_left, octAssoc_one_left, smul_zero, zero_add, octAssoc_neg_left]

/-- Skew-symmetry of the left module associator under the real inner product:
`⟪modAssociator p q u, v⟫_ℝ = -⟪u, modAssociator p q v⟫_ℝ`. -/
theorem inner_modAssociator_left (p q : DivisionOctonionReal) (u v : H) :
    ⟪modAssociator p q u, v⟫_ℝ = -⟪u, modAssociator p q v⟫_ℝ := by
  have hmL (t : ℝ) (a b : DivisionOctonionReal) (w : H) :
      modAssociator (t • a) b w = t • modAssociator a b w := by
    simp only [modAssociator_apply, smul_mul_assoc, smul_assoc, smul_sub]
  have hmM (t : ℝ) (a b : DivisionOctonionReal) (w : H) :
      modAssociator a (t • b) w = t • modAssociator a b w := by
    simp only [modAssociator_apply, mul_smul_comm, smul_assoc, smul_comm t a (b • w), smul_sub]
  have hst : modAssociator (star q) (star p) v = -modAssociator p q v := by
    rw [star_eq_trace_smul_one_sub q, star_eq_trace_smul_one_sub p, sub_eq_add_neg, sub_eq_add_neg,
      modAssociator_add_left, modAssociator_add_middle, modAssociator_add_middle]
    simp only [hmL, hmM, modAssociator_one_left, modAssociator_one_middle,
      modAssociator_neg_middle, modAssociator_neg_left, smul_zero, neg_zero, zero_add, neg_neg,
      modAssociator_swap p q v]
  rw [modAssociator_apply, inner_sub_left, real_inner_oct_smul_left, real_inner_oct_smul_left,
    real_inner_oct_smul_left, star_mul, ← inner_sub_right, ← modAssociator_apply, hst,
    inner_neg_right]

/-- Antisymmetry of the second associator in its module arguments:
`octAssoc p v u = -octAssoc p u v`. -/
theorem octAssoc_swap (p : DivisionOctonionReal) (v u : H) : octAssoc p v u = -octAssoc p u v := by
  have h := octAssoc_self p (u + v)
  rw [octAssoc_add_middle, octAssoc_add_right, octAssoc_add_right, octAssoc_self, octAssoc_self,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Multiplication identity for the second associator in its octonion scalar argument. -/
theorem octAssoc_mul_left (p q : DivisionOctonionReal) (v u : H) :
    octAssoc (p * q) v u =
      ⟪modAssociator p q v, u⟫ₒ - associator p q ⟪v, u⟫ₒ + p * octAssoc q v u +
        octAssoc p (q • v) u := by
  simp only [octAssoc_def, modAssociator_apply, associator_apply, octInner_sub_left, mul_sub]; abel

/-- Characterization of `NonAssocModule.assocSubmodule` via vanishing of `octAssoc`. -/
theorem mem_assocSubmodule_iff_octAssoc {x : H} :
    x ∈ NonAssocModule.assocSubmodule ℝ DivisionOctonionReal H ↔
      ∀ (p : DivisionOctonionReal) (y : H), octAssoc p x y = 0 := by
  rw [NonAssocModule.mem_assocSubmodule_iff_modAssociator]
  refine ⟨fun h p y ↦ eq_of_forall_re_mul_eq fun q ↦ ?_, fun h p q ↦ ?_⟩
  · rw [octAssoc_def, mul_sub, sub_fst, QuaternionAlgebra.re_sub, mul_zero,
      ← IsOctPreHilbert.re_octInner_smul_left, ← sub_eq_zero.mp (h q p),
      IsOctPreHilbert.re_octInner_smul_left, re_mul_mul, sub_self]; simp
  · have h1 : ⟪q • x, modAssociator p q x⟫ₒ = q * ⟪x, modAssociator p q x⟫ₒ :=
      sub_eq_zero.mp (by simpa [octAssoc_def] using h q (modAssociator p q x))
    have hnorm : ‖modAssociator p q x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, modAssociator_apply, inner_sub_left,
        ← IsOctPreHilbert.re_octInner, ← IsOctPreHilbert.re_octInner,
        IsOctPreHilbert.re_octInner_smul_left, IsOctPreHilbert.re_octInner_smul_left,
        ← modAssociator_apply, h1, re_mul_mul, sub_self]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Second-argument octonionic multiplication formula:
`⟪u, p • v⟫ₒ = ⟪u, v⟫ₒ * star p + octAssoc p u v`. -/
theorem octInner_smul_right (p : DivisionOctonionReal) (u v : H) :
    ⟪u, p • v⟫ₒ = ⟪u, v⟫ₒ * star p + octAssoc p u v := by
  have hconj : ⟪p • v, u⟫ₒ = p * ⟪v, u⟫ₒ + octAssoc p v u := by rw [octAssoc_def]; abel
  have hstar : star (octAssoc p u v) = -octAssoc p u v := by
    rw [star_eq_trace_smul_one_sub, trace_apply, re_octAssoc, mul_zero, zero_smul, zero_sub]
  rw [IsOctPreHilbert.octInner_conj_symm u (p • v), hconj, star_add, star_mul,
    ← IsOctPreHilbert.octInner_conj_symm, octAssoc_swap p v u, star_neg, hstar, neg_neg]

private theorem re_octInner_smul_smul_eq (a b : DivisionOctonionReal) (u v : H) :
    ⟪a • u, b • v⟫ₒ.fst.re = ((a * ⟪u, v⟫ₒ) * star b).fst.re + ⟪modAssociator a b v, u⟫_ℝ := by
  have h1 : ⟪modAssociator a b v, u⟫_ℝ = ((a * b) * ⟪v, u⟫ₒ).fst.re - ⟪star a • u, b • v⟫_ℝ := by
    rw [modAssociator_apply, inner_sub_left, ← IsOctPreHilbert.re_octInner ((a * b) • v) u,
      IsOctPreHilbert.re_octInner_smul_left, real_inner_oct_smul_left, real_inner_comm]
  have h2 : ((a * b) * ⟪v, u⟫ₒ).fst.re = ((star b * star a) * ⟪u, v⟫ₒ).fst.re := by
    rw [IsOctPreHilbert.octInner_conj_symm v u, re_mul_star_comm, star_mul, re_mul_comm]
  have h3 : ((a * ⟪u, v⟫ₒ) * star b).fst.re = ((star b * a) * ⟪u, v⟫ₒ).fst.re := by
    rw [re_mul_comm (a * ⟪u, v⟫ₒ) (star b), ← re_mul_mul]
  have h4 : ⟪star a • u, b • v⟫_ℝ =
      trace a * (star b * ⟪u, v⟫ₒ).fst.re - ⟪a • u, b • v⟫ₒ.fst.re := by
    rw [star_eq_trace_smul_one_sub, IsNonAssocModule.sub_smul, smul_assoc,
      IsNonAssocModule.one_smul, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      ← IsOctPreHilbert.re_octInner u (b • v), re_octInner_smul_right_star, re_mul_comm,
      ← IsOctPreHilbert.re_octInner (a • u) (b • v)]
  have h5 : ((star b * a) * ⟪u, v⟫ₒ).fst.re + ((star b * star a) * ⟪u, v⟫ₒ).fst.re =
      trace a * (star b * ⟪u, v⟫ₒ).fst.re := by
    rw [← QuaternionAlgebra.re_add, ← add_fst, ← add_mul, ← mul_add, self_add_star,
      mul_smul_comm, smul_mul_assoc, mul_one, re_smul_real]
  linarith

/-- Bilinear octonionic multiplication formula:
`⟪p • u, q • v⟫ₒ = (p * ⟪u, v⟫ₒ) * star q + octAssoc (p * q) u v + ⟪modAssociator p q v, u⟫ₒ`. -/
theorem octInner_smul_smul (p q : DivisionOctonionReal) (u v : H) :
    ⟪p • u, q • v⟫ₒ =
      (p * ⟪u, v⟫ₒ) * star q + octAssoc (p * q) u v + ⟪modAssociator p q v, u⟫ₒ := by
  refine eq_of_forall_re_mul_eq fun r ↦ ?_
  have hL : (r * ⟪p • u, q • v⟫ₒ).fst.re = (((r * p) * ⟪u, v⟫ₒ) * star q).fst.re +
      ⟪modAssociator (r * p) q v + modAssociator r p (q • v), u⟫_ℝ := by
    have hrp : r • (p • u) = (r * p) • u - modAssociator r p u := by rw [modAssociator_apply]; abel
    rw [← IsOctPreHilbert.re_octInner_smul_left, hrp, octInner_sub_left, sub_fst,
      QuaternionAlgebra.re_sub, re_octInner_smul_smul_eq, IsOctPreHilbert.re_octInner,
      inner_modAssociator_left r p u (q • v), sub_neg_eq_add, add_assoc,
      real_inner_comm (modAssociator r p (q • v)) u, ← inner_add_left]
  have hcoc : modAssociator (r * p) q v + modAssociator r p (q • v) =
      associator r p q • v + r • modAssociator p q v + modAssociator r (p * q) v := by
    have hc := modAssociator_cocycle r p q v; rw [sub_add_eq_add_sub] at hc
    simpa [add_assoc] using (congrArg (· + modAssociator r (p * q) v) hc).symm
  have hmod_r : ⟪modAssociator r (p * q) v, u⟫_ℝ = (r * octAssoc (p * q) u v).fst.re := by
    rw [octAssoc_swap (p * q) u v, mul_neg, neg_fst, QuaternionAlgebra.re_neg, octAssoc_def,
      mul_sub, sub_fst, QuaternionAlgebra.re_sub, ← IsOctPreHilbert.re_octInner_smul_left,
      ← re_mul_mul r (p * q) ⟪v, u⟫ₒ, ← IsOctPreHilbert.re_octInner_smul_left,
      IsOctPreHilbert.re_octInner, IsOctPreHilbert.re_octInner, modAssociator_apply,
      inner_sub_left]; ring
  rw [hcoc, inner_add_left, inner_add_left, ← IsOctPreHilbert.re_octInner (associator r p q • v) u,
    IsOctPreHilbert.re_octInner_smul_left, IsOctPreHilbert.octInner_conj_symm v u,
    ← IsOctPreHilbert.re_octInner (r • modAssociator p q v) u,
    IsOctPreHilbert.re_octInner_smul_left, hmod_r] at hL
  have hassoc : (((r * p) * ⟪u, v⟫ₒ) * star q).fst.re +
      (associator r p q * star ⟪u, v⟫ₒ).fst.re = (r * ((p * ⟪u, v⟫ₒ) * star q)).fst.re := by
    have h0 := re_associator_mul_star_add r p ⟪u, v⟫ₒ q
    rw [add_fst, QuaternionAlgebra.re_add, associator_apply, sub_mul, sub_fst,
      QuaternionAlgebra.re_sub, re_mul_mul r (p * ⟪u, v⟫ₒ) (star q)] at h0; linarith
  rw [mul_add, mul_add, add_fst, add_fst, QuaternionAlgebra.re_add, QuaternionAlgebra.re_add]
  linarith

/-- Norm scaling under octonionic scalar multiplication: `‖p • u‖ = ‖p‖ * ‖u‖`. -/
theorem norm_oct_smul (p : DivisionOctonionReal) (u : H) : ‖p • u‖ = ‖p‖ * ‖u‖ := by
  have hsq : ‖p • u‖ ^ 2 = (‖p‖ * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← IsOctPreHilbert.re_octInner,
      re_octInner_smul_self_same, ← norm_sq_eq_normSq, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- **Octonionic Cauchy–Schwarz inequality**: `‖⟪u, v⟫ₒ‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_octInner_le (u v : H) : ‖⟪u, v⟫ₒ‖ ≤ ‖u‖ * ‖v‖ := by
  by_cases huv : ‖⟪u, v⟫ₒ‖ = 0
  · rw [huv]; exact mul_nonneg (norm_nonneg u) (norm_nonneg v)
  · have hpos : 0 < ‖⟪u, v⟫ₒ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm huv)
    have hsq : ‖⟪u, v⟫ₒ‖ ^ 2 ≤ ‖⟪u, v⟫ₒ‖ * (‖u‖ * ‖v‖) := by
      calc ‖⟪u, v⟫ₒ‖ ^ 2 = normSq ⟪u, v⟫ₒ := norm_sq_eq_normSq _
        _ = (star ⟪u, v⟫ₒ * ⟪u, v⟫ₒ).fst.re := by simp [star_mul_self]
        _ = ⟪star ⟪u, v⟫ₒ • u, v⟫_ℝ := by
            rw [← IsOctPreHilbert.re_octInner (H := H), IsOctPreHilbert.re_octInner_smul_left]
        _ ≤ ‖star ⟪u, v⟫ₒ • u‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖⟪u, v⟫ₒ‖ * (‖u‖ * ‖v‖) := by
            rw [norm_oct_smul, norm_star_divisionOctonionReal, mul_assoc]
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hpos

variable (H) in
/-- The octonionic inner product as a bounded `ℝ`-bilinear map. -/
def octInnerCLM : H →L[ℝ] H →L[ℝ] DivisionOctonionReal :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫ₒ
          map_add' := octInner_add_right u
          map_smul' := fun t v ↦ octInner_smul_real_right t u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ IsOctPreHilbert.octInner_add_left u₁ u₂ v
      map_smul' := fun t u ↦ LinearMap.ext fun v ↦ IsOctPreHilbert.octInner_smul_real_left t u v }
    1 (fun u v ↦ by simpa using norm_octInner_le u v)

@[simp, grind =] theorem octInnerCLM_apply (u v : H) : octInnerCLM H u v = ⟪u, v⟫ₒ := by rfl

/-- Continuity of the octonionic inner product. -/
@[fun_prop] theorem continuous_octInner : Continuous fun p : H × H ↦ ⟪p.1, p.2⟫ₒ :=
  (octInnerCLM H).continuous₂

variable (H) in
/-- Left octonionic scalar multiplication as a bounded `ℝ`-bilinear map. -/
def octSmulCLM : DivisionOctonionReal →L[ℝ] H →L[ℝ] H :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun u ↦ p • u
          map_add' := IsNonAssocModule.smul_add p
          map_smul' := fun t u ↦ (smul_comm t p u).symm }
      map_add' := fun p q ↦ LinearMap.ext fun u ↦ IsNonAssocModule.add_smul p q u
      map_smul' := fun t p ↦ LinearMap.ext fun u ↦ smul_assoc t p u }
    1 (fun p u ↦ by simp [norm_oct_smul])

@[simp, grind =] theorem octSmulCLM_apply (p : DivisionOctonionReal) (u : H) :
    octSmulCLM H p u = p • u := by rfl

/-- Continuity of left octonionic scalar multiplication on an octonionic pre-Hilbert space. -/
theorem continuous_oct_smul :
    Continuous fun p : DivisionOctonionReal × H ↦ p.1 • p.2 := (octSmulCLM H).continuous₂

scoped[OctonionHilbert] attribute [fun_prop] continuous_oct_smul

end PreHilbertIdentities

/-- **Redundancy of Goldstine–Horwitz axiom (f)**: on any left alternative
`DivisionOctonionReal`-module `M`, the six-axiom Goldstine–Horwitz condition is equivalent to the
para-linear octonionic inner product condition. -/
theorem isGoldstineHorwitzInner_iff_isOctonionInnerProduct {M : Type*} [AddCommGroup M]
    [Module ℝ M] [SMul DivisionOctonionReal M] [IsLeftAltModule DivisionOctonionReal M]
    [IsScalarTower ℝ DivisionOctonionReal M] [SMulCommClass ℝ DivisionOctonionReal M]
    (ip : M → M → DivisionOctonionReal) :
    IsGoldstineHorwitzInner ip ↔ IsOctonionInnerProduct ip := by
  constructor
  · intro h
    refine ⟨h.add_left, fun u v w ↦ ?_, h.smul_real_left, fun t u v ↦ ?_, fun p u v ↦ ?_,
      h.conj_symm, h.self_nonneg, h.self_eq_zero_iff⟩
    · rw [h.conj_symm u (v + w), h.add_left, star_add, ← h.conj_symm, ← h.conj_symm]
    · rw [h.conj_symm u (t • v), h.smul_real_left, CayleyDickson.star_smul, ← h.conj_symm]
    · rw [sub_fst, QuaternionAlgebra.re_sub, h.re_smul_left, sub_self]
  · intro h
    let core := h.toInnerProductSpaceCore
    let _ : NormedAddCommGroup M := core.toNormedAddCommGroup
    let _ : InnerProductSpace ℝ M := InnerProductSpace.ofCore core.toCore
    let _ : OctInner M := ⟨ip⟩
    have hre (p : DivisionOctonionReal) (u v : M) :
        (ip (p • u) v).fst.re = (p * ip u v).fst.re := by
      have hp := h.para_linear_left p u v
      rw [sub_fst, QuaternionAlgebra.re_sub, sub_eq_zero] at hp; exact hp
    have _ : IsOctPreHilbert M :=
      { re_octInner := fun _ _ ↦ rfl
        octInner_add_left := h.add_left
        octInner_smul_real_left := h.smul_real_left
        octInner_conj_symm := h.conj_symm
        re_octInner_smul_left := hre }
    exact ⟨h.add_left, h.conj_symm, h.self_nonneg, h.self_eq_zero_iff, h.smul_real_left, hre,
      fun p u ↦ octInner_smul_self p u⟩

/-- Characterization of `IsOctPreHilbert` in terms of `IsOctonionInnerProduct` and real-part
compatibility. -/
theorem isOctPreHilbert_iff_isOctonionInnerProduct (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
    [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H] [OctInner H] :
    IsOctPreHilbert H ↔
      IsOctonionInnerProduct (OctInner.octInner : H → H → DivisionOctonionReal) ∧
        ∀ u v : H, ⟪u, v⟫ₒ.fst.re = ⟪u, v⟫_ℝ :=
  ⟨fun h ↦ ⟨IsOctPreHilbert.isOctonionInnerProduct, h.re_octInner⟩, fun ⟨h1, h2⟩ ↦
    { re_octInner := h2
      octInner_add_left := h1.add_left
      octInner_smul_real_left := h1.smul_real_left
      octInner_conj_symm := h1.conj_symm
      re_octInner_smul_left := fun p u v ↦ by
        have hp := h1.para_linear_left p u v
        rw [sub_fst, QuaternionAlgebra.re_sub, sub_eq_zero] at hp; exact hp }⟩

end OctonionHilbert
