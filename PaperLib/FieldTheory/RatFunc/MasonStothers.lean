module

public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.FieldTheory.RatFunc.IntermediateField

import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.RingTheory.Derivation.Wronskian.Basic

/-!
# Frobenius Subfields, Wronskians, and Vaserstein–Wheland Mason–Stothers in `RatFunc`

This module develops the Frobenius power subfield $K(X^p) \subseteq K(X)$, characterizes the
kernel of `RatFunc.deriv` in prime characteristic, establishes the Wronskian linear-independence
criterion over $K(X^p)$, proves the Vaserstein–Wheland characteristic-$p$ generalization of the
Mason–Stothers inequality (`Polynomial.vaserstein_wheland_mason_stothers`), and records
standard Lean axioms non-vacuity and sharpness witnesses over $\mathbb{F}_5$ and $\mathbb{F}_3$.

## Main declarations

- `RatFunc.powSubstAlgHom`, `RatFunc.powSubstAlgHom_def`, `RatFunc.powSubstAlgHom_X`,
  `RatFunc.powSubstAlgHom_C`, `RatFunc.powSubstAlgHom_algebraMap`, `RatFunc.powSubstAlgHom_div`,
  `RatFunc.powSubstAlgHom_injective`: the $K$-algebra endomorphism $X \mapsto X^p$ of $K(X)$.
- `RatFunc.powSubfield`, `RatFunc.powSubfield_def`, `RatFunc.mem_powSubfield_iff`,
  `RatFunc.powSubfield_eq_adjoin_X_pow`, `RatFunc.finrank_powSubfield`,
  `RatFunc.span_pow_lt_eq_top`, `RatFunc.le_of_linearIndependent_powSubfield`: the Frobenius
  subfield $K(X^p) \subseteq K(X)$, its spanning set $\{1, X, \dots, X^{p-1}\}$, and $m \le p$.
- `RatFunc.deriv_eq_zero_iff_mem_powSubfield`: kernel characterization
  $\mathrm{deriv}\,f = 0 \iff f \in K(X^p)$ in characteristic $p$.
- `RatFunc.wronskianMatrix`, `RatFunc.wronskianMatrix_def`, `RatFunc.wronskianMatrix_apply`,
  `RatFunc.wronskianMatrix_det_ne_zero_of_linearIndependent`,
  `RatFunc.wronskianMatrix_det_ne_zero_iff`: rational-function Wronskian matrix and
  $K(X^p)$-linear-independence criterion.
- `Polynomial.wronskianMatrix`, `Polynomial.wronskianMatrix_def`,
  `Polynomial.wronskianMatrix_apply`, `Polynomial.map_wronskianMatrix`,
  `Polynomial.algebraMap_ratFunc_wronskianMatrix`: polynomial Wronskian matrix and covariance.
- `Polynomial.distinctRootsNotDvdFinset`, `Polynomial.distinctRootsNotDvdFinset_def`,
  `Polynomial.mem_distinctRootsNotDvdFinset`, `Polynomial.distinctRootsNotDvdCard`,
  `Polynomial.distinctRootsNotDvdCard_def`, `Polynomial.distinctRootsNotDvdCard_zero`,
  `Polynomial.distinctRootsNotDvdCard_C`, `Polynomial.distinctRootsNotDvdCard_C_mul`,
  `Polynomial.distinctRootsNotDvdCard_C_mul_prod_X_sub_le`,
  `Polynomial.distinctRootsNotDvdCard_C_mul_X_sub_C_pow`: distinct roots in $\overline{K}$ with
  multiplicity not divisible by $p$.
- `Polynomial.vaserstein_wheland_mason_stothers`: Vaserstein–Wheland generalized Mason–Stothers
  inequality in prime characteristic $p$.
- `Polynomial.vaserstein_wheland_witness_zmod5`, `Polynomial.vaserstein_wheland_sharpness_zmod3`,
  `RatFunc.X_notMem_powSubfield_zmod3`: standard Lean axioms positive witness over $\mathbb{F}_5$,
  $K(X^3)$-linear-independence sharpness witness over $\mathbb{F}_3$, and non-membership witness.
-/

@[expose] public section

open scoped Polynomial nonZeroDivisors

namespace RatFunc

/-- Any `p : ℕ` satisfying `[Fact p.Prime]` is nonzero (`NeZero p`). -/
instance (priority := 50) instNeZeroOfFactPrime (p : ℕ) [hp : Fact p.Prime] : NeZero p :=
  ⟨hp.out.ne_zero⟩

section PowSubfield

/-- The $K$-algebra endomorphism of `RatFunc K` sending `X ↦ X ^ p` (`p ≠ 0`). -/
noncomputable def powSubstAlgHom (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (Polynomial.aeval ((X : RatFunc K) ^ p))
    (fun q hq ↦ mem_nonZeroDivisors_of_ne_zero <| by
      rw [← Polynomial.expand_aeval p q (X : RatFunc K), aeval_X_left_eq_algebraMap]
      exact algebraMap_ne_zero
        ((Polynomial.expand_ne_zero (NeZero.pos p)).mpr (nonZeroDivisors.ne_zero hq)))

/-- Definitional unfolding of `RatFunc.powSubstAlgHom`. -/
theorem powSubstAlgHom_def (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    powSubstAlgHom K p =
      RatFunc.liftAlgHom (Polynomial.aeval ((X : RatFunc K) ^ p))
        (fun q hq ↦ mem_nonZeroDivisors_of_ne_zero <| by
          rw [← Polynomial.expand_aeval p q (X : RatFunc K), aeval_X_left_eq_algebraMap]
          exact algebraMap_ne_zero
            ((Polynomial.expand_ne_zero (NeZero.pos p)).mpr (nonZeroDivisors.ne_zero hq))) :=
  rfl

/-- The $p$-th-power Frobenius subfield $K(X^p) \subseteq K(X)$, realized as the field range of
`RatFunc.powSubstAlgHom K p`. -/
noncomputable def powSubfield (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    IntermediateField K (RatFunc K) :=
  (powSubstAlgHom K p).fieldRange

/-- Definitional unfolding of `RatFunc.powSubfield`. -/
theorem powSubfield_def (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    powSubfield K p = (powSubstAlgHom K p).fieldRange :=
  rfl

/-- `RatFunc.powSubstAlgHom K p` maps a polynomial `q` to its expansion
`Polynomial.expand K p q`. -/
@[simp, grind =]
theorem powSubstAlgHom_algebraMap {K : Type*} [Field K] {p : ℕ} [NeZero p] (q : K[X]) :
    powSubstAlgHom K p (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K p q) := by
  have hdiv : algebraMap K[X] (RatFunc K) q =
      algebraMap K[X] (RatFunc K) q / algebraMap K[X] (RatFunc K) 1 := by simp
  rw [powSubstAlgHom_def, hdiv]
  refine (liftAlgHom_apply_div (Polynomial.aeval ((X : RatFunc K) ^ p)) _ q 1).trans ?_
  rw [map_one, div_one, ← Polynomial.expand_aeval p q (X : RatFunc K),
    aeval_X_left_eq_algebraMap]

/-- `RatFunc.powSubstAlgHom K p` sends `X` to `X ^ p`. -/
@[simp, grind =]
theorem powSubstAlgHom_X {K : Type*} [Field K] {p : ℕ} [NeZero p] :
    powSubstAlgHom K p X = X ^ p := by
  rw [← algebraMap_X, powSubstAlgHom_algebraMap, Polynomial.expand_X, map_pow, algebraMap_X]

/-- `RatFunc.powSubstAlgHom K p` fixes constants `C c`. -/
@[simp, grind =]
theorem powSubstAlgHom_C {K : Type*} [Field K] {p : ℕ} [NeZero p] (c : K) :
    powSubstAlgHom K p (C c) = C c := by
  rw [← algebraMap_eq_C, AlgHom.commutes]

/-- `RatFunc.powSubstAlgHom K p` maps `a / b` to `(expand K p a) / (expand K p b)`. -/
theorem powSubstAlgHom_div {K : Type*} [Field K] {p : ℕ} [NeZero p] (a b : K[X]) :
    powSubstAlgHom K p (algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K p a) /
        algebraMap K[X] (RatFunc K) (Polynomial.expand K p b) := by
  rw [map_div₀, powSubstAlgHom_algebraMap, powSubstAlgHom_algebraMap]

/-- `RatFunc.powSubstAlgHom K p` is injective. -/
theorem powSubstAlgHom_injective {K : Type*} [Field K] {p : ℕ} [NeZero p] :
    Function.Injective (powSubstAlgHom K p) :=
  (powSubstAlgHom K p).toRingHom.injective

/-- Membership in `RatFunc.powSubfield K p` means lying in the image of `powSubstAlgHom K p`. -/
@[simp, grind =]
theorem mem_powSubfield_iff {K : Type*} [Field K] {p : ℕ} [NeZero p] {f : RatFunc K} :
    f ∈ powSubfield K p ↔ ∃ g : RatFunc K, powSubstAlgHom K p g = f :=
  AlgHom.mem_fieldRange

/-- `RatFunc.powSubfield K p` coincides with the intermediate field `K⟮X ^ p⟯`. -/
theorem powSubfield_eq_adjoin_X_pow (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    powSubfield K p = IntermediateField.adjoin K {(X : RatFunc K) ^ p} := by
  rw [powSubfield_def]
  refine IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq (A := K[X])
    (g := Polynomial.aeval ((X : RatFunc K) ^ p)) ?_
    (Algebra.adjoin_singleton_eq_range_aeval K _).symm
  have hcomp :
      (powSubstAlgHom K p).comp (IsScalarTower.toAlgHom K K[X] (RatFunc K)) =
        Polynomial.aeval ((X : RatFunc K) ^ p) :=
    Polynomial.algHom_ext (by simp)
  exact congrArg (fun φ : K[X] →ₐ[K] RatFunc K ↦ (φ : K[X] →+* RatFunc K)) hcomp

/-- The extension degree $[K(X) : K(X^p)]$ equals $p$. -/
theorem finrank_powSubfield (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    Module.finrank (powSubfield K p) (RatFunc K) = p := by
  rw [powSubfield_eq_adjoin_X_pow, TauCeti.RatFunc.finrank_adjoin_X_pow K p]

/-- The powers `{1, X, ..., X ^ (p - 1)}` span `RatFunc K` over `RatFunc.powSubfield K p`. -/
theorem span_pow_lt_eq_top (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    Submodule.span (powSubfield K p) (Set.range fun i : Fin p ↦ (X : RatFunc K) ^ (i : ℕ)) =
      ⊤ := by
  let xpSub : powSubfield K p :=
    ⟨(X : RatFunc K) ^ p, mem_powSubfield_iff.mpr ⟨X, powSubstAlgHom_X⟩⟩
  have hX_alg : IsAlgebraic (powSubfield K p) (X : RatFunc K) :=
    ⟨Polynomial.X ^ p - Polynomial.C xpSub,
      Polynomial.X_pow_sub_C_ne_zero (NeZero.pos p) xpSub,
      by simp [xpSub, IntermediateField.algebraMap_apply]⟩
  have halg_top : Algebra.adjoin (powSubfield K p) {(X : RatFunc K)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hX_alg]
    exact IntermediateField.adjoin_X (powSubfield K p)
  rw [eq_top_iff]
  intro f _
  have hf_mem : f ∈ (Polynomial.aeval (R := powSubfield K p) (X : RatFunc K)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, halg_top]
    trivial
  obtain ⟨q, rfl⟩ := hf_mem
  change Polynomial.aeval (X : RatFunc K) q ∈ _
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  have hrem_lt : n % p < p := Nat.mod_lt n (NeZero.pos p)
  have hpow_eq : (X : RatFunc K) ^ n = ((xpSub ^ (n / p)) : powSubfield K p) •
      ((X : RatFunc K) ^ (⟨n % p, hrem_lt⟩ : Fin p).val) := by
    change (X : RatFunc K) ^ n = (((X : RatFunc K) ^ p) ^ (n / p)) * (X : RatFunc K) ^ (n % p)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod n p]
  rw [hpow_eq, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n % p, hrem_lt⟩, rfl⟩)

/-- Every `RatFunc.powSubfield K p`-linearly independent family `f : Fin m → RatFunc K` satisfies
`m ≤ p`. -/
theorem le_of_linearIndependent_powSubfield {K : Type*} [Field K] {p : ℕ} [NeZero p] {m : ℕ}
    {f : Fin m → RatFunc K} (hf : LinearIndependent (powSubfield K p) f) : m ≤ p := by
  have hpos : 0 < Module.finrank (powSubfield K p) (RatFunc K) := by
    rw [finrank_powSubfield]; exact NeZero.pos p
  have hfin : Module.Finite (powSubfield K p) (RatFunc K) := Module.finite_of_finrank_pos hpos
  simpa only [Fintype.card_fin, finrank_powSubfield] using hf.fintype_card_le_finrank

end PowSubfield

section CharPKernel

private theorem derivative_eq_zero_of_dvd_derivative {K : Type*} [Field K] {q : K[X]}
    (hdvd : q ∣ q.derivative) : q.derivative = 0 := by
  by_contra hq'
  have hdeg : q.natDegree ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    exact hq' (by rw [← hc, Polynomial.derivative_C])
  have hle := Polynomial.natDegree_le_of_dvd hdvd hq'
  have hlt := Polynomial.natDegree_derivative_lt hdeg
  omega

/-- Over a field `K` of prime characteristic `p`, `RatFunc.deriv f = 0` if and only if
`f ∈ RatFunc.powSubfield K p`. -/
theorem deriv_eq_zero_iff_mem_powSubfield {K : Type*} [Field K] (p : ℕ) [CharP K p]
    [hp : Fact p.Prime] (f : RatFunc K) :
    deriv f = 0 ↔ f ∈ powSubfield K p := by
  refine ⟨fun hderiv ↦ ?_, fun hf ↦ ?_⟩
  · rw [deriv_def, div_eq_zero_iff] at hderiv
    have hden_ne : algebraMap K[X] (RatFunc K) (f.denom ^ 2) ≠ 0 :=
      algebraMap_ne_zero (pow_ne_zero 2 f.denom_ne_zero)
    have hmul : f.num.derivative * f.denom = f.num * f.denom.derivative := sub_eq_zero.mp <|
      (algebraMap_injective K) <| by simpa using hderiv.resolve_right hden_ne
    have hden_deriv : f.denom.derivative = 0 := derivative_eq_zero_of_dvd_derivative <|
      f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left f.denom f.num.derivative)
    rw [hden_deriv, mul_zero] at hmul
    have hnum_deriv : f.num.derivative = 0 := (mul_eq_zero.mp hmul).resolve_right f.denom_ne_zero
    refine mem_powSubfield_iff.mpr
      ⟨algebraMap K[X] (RatFunc K) (Polynomial.contract p f.num) /
        algebraMap K[X] (RatFunc K) (Polynomial.contract p f.denom), ?_⟩
    rw [powSubstAlgHom_div, Polynomial.expand_contract p hnum_deriv hp.out.ne_zero,
      Polynomial.expand_contract p hden_deriv hp.out.ne_zero, f.num_div_denom]
  · obtain ⟨g, rfl⟩ := mem_powSubfield_iff.mp hf
    conv_lhs => rw [← g.num_div_denom, powSubstAlgHom_div, deriv_div]
    have hderiv_exp (q : K[X]) : (Polynomial.expand K p q).derivative = 0 := by
      rw [Polynomial.derivative_expand, CharP.cast_eq_zero K[X] p, zero_mul, mul_zero]
    rw [hderiv_exp, hderiv_exp, zero_mul, mul_zero, sub_self, map_zero, zero_div]

end CharPKernel

section Wronskian

/-- The `m × m` Wronskian matrix of `f : Fin m → RatFunc K`, whose `(i, j)` entry is
`RatFunc.deriv^[i.val] (f j)`. -/
noncomputable def wronskianMatrix {K : Type*} [Field K] {m : ℕ} (f : Fin m → RatFunc K) :
    Matrix (Fin m) (Fin m) (RatFunc K) :=
  Matrix.of fun i j ↦ RatFunc.deriv^[i.val] (f j)

/-- Definitional unfolding of `RatFunc.wronskianMatrix`. -/
theorem wronskianMatrix_def {K : Type*} [Field K] {m : ℕ} (f : Fin m → RatFunc K) :
    wronskianMatrix f = Matrix.of fun i j ↦ RatFunc.deriv^[i.val] (f j) :=
  rfl

/-- Entry formula for `RatFunc.wronskianMatrix`. -/
@[simp, grind =]
theorem wronskianMatrix_apply {K : Type*} [Field K] {m : ℕ} (f : Fin m → RatFunc K)
    (i j : Fin m) :
    wronskianMatrix f i j = RatFunc.deriv^[i.val] (f j) :=
  rfl

private noncomputable def derivSubfieldDerivation (K : Type*) [Field K] (p : ℕ) [CharP K p]
    [Fact p.Prime] :
    Derivation (powSubfield K p) (RatFunc K) (RatFunc K) where
  toFun := RatFunc.deriv
  map_add' := RatFunc.deriv_add
  map_smul' c f := by
    have hc0 := (deriv_eq_zero_iff_mem_powSubfield p (c : RatFunc K)).mpr c.prop
    change RatFunc.deriv ((c : RatFunc K) * f) = (c : RatFunc K) * RatFunc.deriv f
    rw [RatFunc.deriv_mul, hc0, zero_mul, zero_add]
  map_one_eq_zero' := RatFunc.deriv_one
  leibniz' f g := by
    change RatFunc.deriv (f * g) = f • RatFunc.deriv g + g • RatFunc.deriv f
    simp only [smul_eq_mul]
    rw [RatFunc.deriv_mul]; ring

/-- Over a field `K` of prime characteristic `p`, `(RatFunc.wronskianMatrix f).det ≠ 0` if and
only if `f` is `RatFunc.powSubfield K p`-linearly independent. -/
theorem wronskianMatrix_det_ne_zero_iff {K : Type*} [Field K] {p : ℕ} [CharP K p]
    [Fact p.Prime] {m : ℕ} (f : Fin m → RatFunc K) :
    (wronskianMatrix f).det ≠ 0 ↔ LinearIndependent (powSubfield K p) f := by
  let D := derivSubfieldDerivation K p
  have hconst : ∀ y : RatFunc K, D y = 0 →
      ∃ a : powSubfield K p, algebraMap (powSubfield K p) (RatFunc K) a = y := fun y hy ↦
    ⟨⟨y, (deriv_eq_zero_iff_mem_powSubfield p y).mp hy⟩, rfl⟩
  have hdet_eq : (wronskianMatrix f).det = D.wronskian f := by
    rw [Derivation.wronskian_def, wronskianMatrix_def]; rfl
  rw [hdet_eq]
  exact D.wronskian_ne_zero_iff hconst f

/-- If `f : Fin m → RatFunc K` is linearly independent over `RatFunc.powSubfield K p`, then
`(RatFunc.wronskianMatrix f).det ≠ 0`. -/
theorem wronskianMatrix_det_ne_zero_of_linearIndependent {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {m : ℕ} {f : Fin m → RatFunc K}
    (hf : LinearIndependent (powSubfield K p) f) :
    (wronskianMatrix f).det ≠ 0 :=
  (wronskianMatrix_det_ne_zero_iff f).mpr hf

end Wronskian

end RatFunc

namespace Polynomial

section WronskianMatrix

/-- The `m × m` Wronskian matrix of a polynomial tuple `f : Fin m → R[X]`, whose `(i, j)` entry is
`Polynomial.derivative^[i.val] (f j)`. -/
noncomputable def wronskianMatrix {R : Type*} [CommSemiring R] {m : ℕ} (f : Fin m → R[X]) :
    Matrix (Fin m) (Fin m) R[X] :=
  Matrix.of fun i j ↦ Polynomial.derivative^[i.val] (f j)

/-- Definitional unfolding of `Polynomial.wronskianMatrix`. -/
theorem wronskianMatrix_def {R : Type*} [CommSemiring R] {m : ℕ} (f : Fin m → R[X]) :
    wronskianMatrix f = Matrix.of fun i j ↦ Polynomial.derivative^[i.val] (f j) :=
  rfl

/-- Entry formula for `Polynomial.wronskianMatrix`. -/
@[simp, grind =]
theorem wronskianMatrix_apply {R : Type*} [CommSemiring R] {m : ℕ} (f : Fin m → R[X])
    (i j : Fin m) :
    wronskianMatrix f i j = Polynomial.derivative^[i.val] (f j) :=
  rfl

private theorem iterate_derivative_map_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (q : R[X]) :
    Polynomial.derivative^[n] (q.map φ) = (Polynomial.derivative^[n] q).map φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_map]

/-- Mapping coefficients via `φ : R →+* S` commutes with `Polynomial.wronskianMatrix`. -/
theorem map_wronskianMatrix {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {m : ℕ} (f : Fin m → R[X]) :
    (wronskianMatrix f).map (Polynomial.mapRingHom φ) =
      wronskianMatrix (fun j ↦ (f j).map φ) := by
  ext i j
  rw [Matrix.map_apply, wronskianMatrix_apply, wronskianMatrix_apply,
    Polynomial.coe_mapRingHom, iterate_derivative_map_apply]

private theorem iterate_deriv_algebraMap_apply {K : Type*} [Field K] (n : ℕ) (q : K[X]) :
    RatFunc.deriv^[n] (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.derivative^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, RatFunc.deriv_algebraMap]

/-- Mapping `Polynomial.wronskianMatrix f` into `RatFunc K` gives
`RatFunc.wronskianMatrix (fun j ↦ algebraMap K[X] (RatFunc K) (f j))`. -/
theorem algebraMap_ratFunc_wronskianMatrix {K : Type*} [Field K] {m : ℕ} (f : Fin m → K[X]) :
    (wronskianMatrix f).map (algebraMap K[X] (RatFunc K)) =
      RatFunc.wronskianMatrix (fun j ↦ algebraMap K[X] (RatFunc K) (f j)) := by
  ext i j
  simp [iterate_deriv_algebraMap_apply]

private theorem iterate_derivative_sum_apply {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → R[X]) (n : ℕ) :
    Polynomial.derivative^[n] (∑ j ∈ s, g j) = ∑ j ∈ s, Polynomial.derivative^[n] (g j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply']
    rw [ih, Polynomial.derivative_sum]

private theorem det_wronskianMatrix_update_eq_of_sum {R : Type*} [CommRing R] {m : ℕ}
    {Y₀ : R[X]} {Y : Fin m → R[X]} (hsum : Y₀ = ∑ j : Fin m, Y j) (j₀ : Fin m) :
    (wronskianMatrix (Function.update Y j₀ Y₀)).det = (wronskianMatrix Y).det := by
  have hcol : wronskianMatrix (Function.update Y j₀ Y₀) =
      (wronskianMatrix Y).updateCol j₀
        (fun i ↦ ∑ j : Fin m, (1 : R[X]) • (wronskianMatrix Y) i j) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      simp only [wronskianMatrix_apply, Function.update_self, Matrix.updateCol_self,
        one_smul, hsum]
      exact iterate_derivative_sum_apply Finset.univ Y i.val
    · simp [hj]
  rw [hcol, Matrix.det_updateCol_sum, one_smul]

private theorem natDegree_iterate_derivative_add_le {R : Type*} [CommRing R]
    {q : R[X]} {i : ℕ} (hi : Polynomial.derivative^[i] q ≠ 0) :
    (Polynomial.derivative^[i] q).natDegree + i ≤ q.natDegree := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : Polynomial.derivative^[i] q ≠ 0 := fun h0 ↦ hi <| by
      rw [Function.iterate_succ_apply', h0, Polynomial.derivative_zero]
    have hdeg_pos : (Polynomial.derivative^[i] q).natDegree ≠ 0 := fun h0 ↦ by
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
      exact hi (by rw [Function.iterate_succ_apply', ← hc, Polynomial.derivative_C])
    have hlt : (Polynomial.derivative^[i + 1] q).natDegree <
        (Polynomial.derivative^[i] q).natDegree := by
      rw [Function.iterate_succ_apply']
      exact Polynomial.natDegree_derivative_lt hdeg_pos
    have ih' := ih hi'
    omega

private theorem natDegree_det_wronskianMatrix_add_le {R : Type*} [CommRing R]
    {m : ℕ} {Y : Fin m → R[X]} (hW : (wronskianMatrix Y).det ≠ 0) :
    (wronskianMatrix Y).det.natDegree + m * (m - 1) / 2 ≤ ∑ j : Fin m, (Y j).natDegree := by
  classical
  have hsum_id : ∑ i : Fin m, (i : ℕ) = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x) m, Finset.sum_range_id]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix Y) (σ i) i).natDegree ≤
        ∑ j : Fin m, (Y j).natDegree - m * (m - 1) / 2 ∧
      (Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix Y) (σ i) i = 0 ∨
        m * (m - 1) / 2 ≤ ∑ j : Fin m, (Y j).natDegree) := by
    intro σ
    by_cases hprod : ∏ i : Fin m, (wronskianMatrix Y) (σ i) i = 0
    · simp only [hprod, smul_zero, Polynomial.natDegree_zero, Nat.zero_le, true_or, and_self]
    · have hfac : ∀ i : Fin m, (wronskianMatrix Y) (σ i) i ≠ 0 := fun i hi ↦
        hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hsum_le : ∑ i : Fin m, ((wronskianMatrix Y) (σ i) i).natDegree +
          ∑ i : Fin m, (σ i : ℕ) ≤ ∑ i : Fin m, (Y i).natDegree := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ natDegree_iterate_derivative_add_le (hfac i)
      rw [Equiv.sum_comp σ (fun i : Fin m ↦ (i : ℕ)), hsum_id] at hsum_le
      have hdeg_le : (Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix Y) (σ i) i).natDegree ≤
          ∑ j : Fin m, (Y j).natDegree - m * (m - 1) / 2 := by
        rw [Units.smul_def, zsmul_eq_mul]
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_intCast, zero_add]
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        omega
      exact ⟨hdeg_le, Or.inr (by omega)⟩
  have hdet_eq : (wronskianMatrix Y).det =
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix Y) (σ i) i :=
    Matrix.det_apply (wronskianMatrix Y)
  have hne : ∃ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • ∏ i : Fin m, (wronskianMatrix Y) (σ i) i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hW (hdet_eq ▸ Finset.sum_eq_zero fun σ _ ↦ hnone σ)
  obtain ⟨σ₀, hσ₀⟩ := hne
  have hge := (hterm σ₀).2.resolve_left hσ₀
  have hnat_det : (wronskianMatrix Y).det.natDegree ≤
      ∑ j : Fin m, (Y j).natDegree - m * (m - 1) / 2 := by
    rw [hdet_eq]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ (hterm σ).1
  omega

end WronskianMatrix

section DistinctRoots

/-- The finite set of distinct roots `α` in `AlgebraicClosure K` of
`f.map (algebraMap K (AlgebraicClosure K))` whose root multiplicity is not divisible by `p`. -/
noncomputable def distinctRootsNotDvdFinset (K : Type*) [Field K] (p : ℕ) (f : K[X]) :
    Finset (AlgebraicClosure K) := by
  classical
  exact (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter
    fun α ↦ ¬ p ∣ (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α

/-- Definitional characterization of `Polynomial.distinctRootsNotDvdFinset`. -/
theorem distinctRootsNotDvdFinset_def (K : Type*) [Field K] (p : ℕ) (f : K[X])
    [DecidableEq (AlgebraicClosure K)] :
    distinctRootsNotDvdFinset K p f =
      (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter
        fun α ↦ ¬ p ∣ (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α := by
  unfold distinctRootsNotDvdFinset
  convert rfl

/-- Membership characterization for `Polynomial.distinctRootsNotDvdFinset`. -/
@[simp, grind =]
theorem mem_distinctRootsNotDvdFinset {K : Type*} [Field K] {p : ℕ} {f : K[X]}
    {α : AlgebraicClosure K} :
    α ∈ distinctRootsNotDvdFinset K p f ↔
      α ∈ (f.map (algebraMap K (AlgebraicClosure K))).roots ∧
        ¬ p ∣ (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α := by
  classical
  rw [distinctRootsNotDvdFinset_def, Finset.mem_filter, Multiset.mem_toFinset]

/-- The number of distinct roots `α` in `AlgebraicClosure K` of
`f.map (algebraMap K (AlgebraicClosure K))` whose root multiplicity is not divisible by `p`.
When `f = 0`, this evaluates to `0`. -/
noncomputable def distinctRootsNotDvdCard (K : Type*) [Field K] (p : ℕ) (f : K[X]) : ℕ :=
  (distinctRootsNotDvdFinset K p f).card

/-- Definitional unfolding of `Polynomial.distinctRootsNotDvdCard` in terms of `Finset.filter` on
`(f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset`. -/
theorem distinctRootsNotDvdCard_def (K : Type*) [Field K] (p : ℕ) (f : K[X])
    [DecidableEq (AlgebraicClosure K)] :
    distinctRootsNotDvdCard K p f =
      ((f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter
        fun α ↦ ¬ p ∣ (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α).card := by
  rw [distinctRootsNotDvdCard, distinctRootsNotDvdFinset_def]

/-- `Polynomial.distinctRootsNotDvdCard` vanishes on `0`. -/
@[simp]
theorem distinctRootsNotDvdCard_zero (K : Type*) [Field K] (p : ℕ) :
    distinctRootsNotDvdCard K p 0 = 0 := by
  rw [distinctRootsNotDvdCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro α hα; simp at hα

/-- `Polynomial.distinctRootsNotDvdCard` vanishes on constants `C c`. -/
@[simp]
theorem distinctRootsNotDvdCard_C (K : Type*) [Field K] (p : ℕ) (c : K) :
    distinctRootsNotDvdCard K p (C c) = 0 := by
  rw [distinctRootsNotDvdCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro α hα; simp at hα

/-- Scaling a polynomial by a nonzero constant `c ≠ 0` preserves `distinctRootsNotDvdCard`. -/
@[simp]
theorem distinctRootsNotDvdCard_C_mul {K : Type*} [Field K] (p : ℕ) {c : K} (hc : c ≠ 0)
    (f : K[X]) :
    distinctRootsNotDvdCard K p (C c * f) = distinctRootsNotDvdCard K p f := by
  have hc' : algebraMap K (AlgebraicClosure K) c ≠ 0 :=
    (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
  rw [distinctRootsNotDvdCard, distinctRootsNotDvdCard]
  congr 1; ext α
  simp [Polynomial.roots_C_mul _ hc', Polynomial.rootMultiplicity_C_mul hc']

/-- If `f = C c * ∏ r ∈ S, (X - C (g r)) ^ (e r)` with `c ≠ 0`, then
`distinctRootsNotDvdCard K p f ≤ S.card`. -/
theorem distinctRootsNotDvdCard_C_mul_prod_X_sub_le {K ι : Type*} [Field K] (p : ℕ)
    {c : K} (hc : c ≠ 0) (S : Finset ι) (g : ι → K) (e : ι → ℕ) {f : K[X]}
    (hf : f = C c * ∏ r ∈ S, (X - C (g r)) ^ (e r)) :
    distinctRootsNotDvdCard K p f ≤ S.card := by
  classical
  let ιK := algebraMap K (AlgebraicClosure K)
  have hc' : ιK c ≠ 0 := (map_ne_zero_iff ιK (RingHom.injective ιK)).mpr hc
  have hf_map : f.map ιK = C (ιK c) * ∏ r ∈ S, (X - C (ιK (g r))) ^ (e r) := by
    rw [hf, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ by simp
  have hf_ne : f.map ιK ≠ 0 := by
    rw [hf_map]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc')
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hsub : distinctRootsNotDvdFinset K p f ⊆ S.image (fun r ↦ ιK (g r)) := by
    intro α hα
    rw [mem_distinctRootsNotDvdFinset, Polynomial.mem_roots hf_ne] at hα
    have hev : (f.map ιK).eval α = 0 := hα.1
    rw [hf_map, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hev
    rcases hev with hc0 | hprod0
    · exact absurd hc0 hc'
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
      obtain ⟨r, hrS, hr0⟩ := hprod0
      rw [Polynomial.eval_pow, pow_eq_zero_iff', Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hr0
      exact Finset.mem_image.mpr ⟨r, hrS, hr0.1.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Exact formula for `distinctRootsNotDvdCard` on `C c * (X - C a) ^ e` (`c ≠ 0`). -/
theorem distinctRootsNotDvdCard_C_mul_X_sub_C_pow {K : Type*} [Field K] (p : ℕ)
    {c : K} (hc : c ≠ 0) (a : K) (e : ℕ) :
    distinctRootsNotDvdCard K p (C c * (X - C a) ^ e) =
      if 0 < e ∧ ¬ p ∣ e then 1 else 0 := by
  classical
  let ιK := algebraMap K (AlgebraicClosure K)
  rw [distinctRootsNotDvdCard_C_mul p hc, distinctRootsNotDvdCard]
  have hmap : ((X - C a : K[X]) ^ e).map ιK = (X - C (ιK a)) ^ e := by simp
  by_cases hcond : 0 < e ∧ ¬ p ∣ e
  · have hset : distinctRootsNotDvdFinset K p ((X - C a) ^ e) = {ιK a} := by
      ext α
      rw [mem_distinctRootsNotDvdFinset, Finset.mem_singleton, hmap, Polynomial.roots_pow,
        Polynomial.roots_X_sub_C, Multiset.mem_nsmul, Multiset.mem_singleton]
      exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h, by rintro rfl; exact ⟨⟨hcond.1.ne', rfl⟩,
        by rw [Polynomial.rootMultiplicity_X_sub_C_pow]; exact hcond.2⟩⟩
    rw [hset, Finset.card_singleton]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hcond h).symm
  · have hset : distinctRootsNotDvdFinset K p ((X - C a) ^ e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro α hα
      rw [mem_distinctRootsNotDvdFinset, hmap, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
        Multiset.mem_nsmul, Multiset.mem_singleton] at hα
      rcases hα with ⟨⟨he0, rfl⟩, hndvd⟩
      rw [Polynomial.rootMultiplicity_X_sub_C_pow] at hndvd
      exact hcond ⟨Nat.pos_of_ne_zero he0, hndvd⟩
    rw [hset, Finset.card_empty]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hcond).symm

end DistinctRoots

section VasersteinWheland

private lemma dvd_descFactorial_of_pos {e r : ℕ} (hr : 0 < r) : e ∣ e.descFactorial r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  cases e with
  | zero => simp
  | succ e => rw [Nat.succ_descFactorial_succ]; exact dvd_mul_right _ _

private lemma pow_dvd_iterate_derivative_of_dvd_rootMultiplicity {L : Type*} [Field L]
    (p : ℕ) [CharP L p] (f : L[X]) (α : L) (m : ℕ) (i : ℕ) (hi : i < m) :
    (X - C α) ^ (if p ∣ f.rootMultiplicity α then f.rootMultiplicity α
        else f.rootMultiplicity α - (m - 1)) ∣ Polynomial.derivative^[i] f := by
  by_cases hf : f = 0
  · subst hf
    have h0 : ∀ n : ℕ, Polynomial.derivative^[n] (0 : L[X]) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]
    rw [h0]; exact dvd_zero _
  set e := f.rootMultiplicity α
  by_cases hdvd : p ∣ e
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨g, hfg, _⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf α
    change f = (X - C α) ^ e * g at hfg
    rw [hfg, Polynomial.iterate_derivative_mul]
    refine Finset.dvd_sum fun r hr_mem ↦ ?_
    by_cases hr : r = i
    · subst hr
      simp only [Nat.sub_self, Function.iterate_zero_apply, nsmul_eq_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · have hir_pos : 0 < i - r :=
        Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)) hr)
      have hsub : (X - C α : L[X]) ^ e = (X + C (-α)) ^ e := by simp [sub_eq_add_neg]
      rw [hsub, Polynomial.iterate_derivative_X_add_pow]
      have hdesc : (e.descFactorial (i - r) : L[X]) = 0 :=
        (CharP.cast_eq_zero_iff L[X] p _).mpr (hdvd.trans (dvd_descFactorial_of_pos hir_pos))
      rw [nsmul_eq_mul, nsmul_eq_mul, hdesc, zero_mul, zero_mul, mul_zero]
      exact dvd_zero _
  · simp only [hdvd, ↓reduceIte]
    exact (pow_dvd_pow _ (Nat.sub_le_sub_left (Nat.le_pred_of_lt hi) e)).trans
      (Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd i (f.pow_rootMultiplicity_dvd α))

private lemma prod_dvd_det_of_col_dvd {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (d : Fin m → R) (hd : ∀ i j : Fin m, d j ∣ M i j) :
    (∏ j : Fin m, d j) ∣ M.det := by
  choose B hB using hd
  let Bmat : Matrix (Fin m) (Fin m) R := Matrix.of B
  have hM : M = Matrix.of fun i j ↦ d j * Bmat i j := Matrix.ext hB
  rw [hM, Matrix.det_mul_row d Bmat]
  exact dvd_mul_right _ _

private lemma rootMultiplicity_wronskian_bound_at {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {m : ℕ} (Y₀ : K[X]) (Y : Fin m → K[X]) (hsum : Y₀ = ∑ j : Fin m, Y j)
    (hgcd : ∀ q : K[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q)
    (hW : (wronskianMatrix Y).det ≠ 0) (α : AlgebraicClosure K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let e₀ := (Y₀.map ιK).rootMultiplicity α
    let e : Fin m → ℕ := fun j ↦ ((Y j).map ιK).rootMultiplicity α
    let ind : ℕ → ℕ := fun n ↦ if p ∣ n then 0 else 1
    e₀ + ∑ j : Fin m, e j ≤
      ((wronskianMatrix Y).det.map ιK).rootMultiplicity α +
        (m - 1) * (ind e₀ + ∑ j : Fin m, ind (e j)) := by
  intro ιK e₀ e ind
  have hW_map_ne : (wronskianMatrix Y).det.map ιK ≠ 0 := fun h0 ↦ hW <|
    Polynomial.map_injective ιK (RingHom.injective ιK) (by simpa using h0)
  have hnot_all_root : ¬ (Y₀.map ιK).IsRoot α ∨ ∃ j₀ : Fin m, ¬ ((Y j₀).map ιK).IsRoot α := by
    by_contra h
    push Not at h
    exact minpoly.not_isUnit K α <| hgcd (minpoly K α)
      (minpoly.dvd_iff.mpr <| by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact h.1)
      (fun j ↦ minpoly.dvd_iff.mpr <| by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact h.2 j)
  have hcol_bound : ∀ {Z : Fin m → K[X]}, (wronskianMatrix Z).det = (wronskianMatrix Y).det →
      (∑ j : Fin m, if p ∣ ((Z j).map ιK).rootMultiplicity α then ((Z j).map ιK).rootMultiplicity α
        else ((Z j).map ιK).rootMultiplicity α - (m - 1)) ≤
        ((wronskianMatrix Y).det.map ιK).rootMultiplicity α := by
    intro Z hZ
    let d : Fin m → ℕ := fun j ↦
      if p ∣ ((Z j).map ιK).rootMultiplicity α then ((Z j).map ιK).rootMultiplicity α
      else ((Z j).map ιK).rootMultiplicity α - (m - 1)
    have hdet_dvd := prod_dvd_det_of_col_dvd (wronskianMatrix (fun j ↦ (Z j).map ιK))
      (fun j ↦ (X - C α) ^ d j) fun i j ↦
        pow_dvd_iterate_derivative_of_dvd_rootMultiplicity p ((Z j).map ιK) α m i.val i.isLt
    have hdet_eq : (wronskianMatrix (fun j ↦ (Z j).map ιK)).det =
        (wronskianMatrix Y).det.map ιK := by
      have hmap := (Polynomial.mapRingHom ιK).map_det (wronskianMatrix Z)
      rw [RingHom.mapMatrix_apply, map_wronskianMatrix ιK Z, hZ] at hmap
      exact hmap.symm
    rw [hdet_eq, Finset.prod_pow_eq_pow_sum] at hdet_dvd
    exact (Polynomial.le_rootMultiplicity_iff hW_map_ne).mpr hdet_dvd
  have hstep (n : ℕ) : n ≤ (if p ∣ n then n else n - (m - 1)) + (m - 1) * ind n := by
    dsimp only [ind]; split_ifs <;> omega
  rcases hnot_all_root with h0 | ⟨j₀, hj₀⟩
  · have he₀ : e₀ = 0 := Polynomial.rootMultiplicity_eq_zero h0
    have hind₀ : ind e₀ = 0 := by simp [ind, he₀]
    calc
      e₀ + ∑ j : Fin m, e j = ∑ j : Fin m, e j := by rw [he₀, zero_add]
      _ ≤ ∑ j : Fin m, ((if p ∣ e j then e j else e j - (m - 1)) + (m - 1) * ind (e j)) :=
          Finset.sum_le_sum fun j _ ↦ hstep (e j)
      _ = (∑ j : Fin m, if p ∣ e j then e j else e j - (m - 1)) +
            (m - 1) * ∑ j : Fin m, ind (e j) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ((wronskianMatrix Y).det.map ιK).rootMultiplicity α +
            (m - 1) * (ind e₀ + ∑ j : Fin m, ind (e j)) := by
          rw [hind₀, zero_add]; exact Nat.add_le_add_right (hcol_bound rfl) _
  · have hej₀ : e j₀ = 0 := Polynomial.rootMultiplicity_eq_zero hj₀
    have hindj₀ : ind (e j₀) = 0 := by simp [ind, hej₀]
    let Y' : Fin m → K[X] := Function.update Y j₀ Y₀
    have hsum_e : ∑ j : Fin m, e j = ∑ j ∈ Finset.univ.erase j₀, e j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hej₀, zero_add]
    have hsum_ind : ∑ j : Fin m, ind (e j) = ∑ j ∈ Finset.univ.erase j₀, ind (e j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hindj₀, zero_add]
    have hsum_d :
        (∑ j : Fin m,
          if p ∣ ((Y' j).map ιK).rootMultiplicity α then ((Y' j).map ιK).rootMultiplicity α
          else ((Y' j).map ιK).rootMultiplicity α - (m - 1)) =
        (if p ∣ e₀ then e₀ else e₀ - (m - 1)) +
          ∑ j ∈ Finset.univ.erase j₀, (if p ∣ e j then e j else e j - (m - 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      exact congrArg₂ (· + ·) (by simp [Y', e₀])
        (Finset.sum_congr rfl fun j hj ↦ by simp [Y', Finset.ne_of_mem_erase hj, e])
    calc
      e₀ + ∑ j : Fin m, e j = e₀ + ∑ j ∈ Finset.univ.erase j₀, e j := by rw [hsum_e]
      _ ≤ ((if p ∣ e₀ then e₀ else e₀ - (m - 1)) + (m - 1) * ind e₀) +
            ∑ j ∈ Finset.univ.erase j₀,
              ((if p ∣ e j then e j else e j - (m - 1)) + (m - 1) * ind (e j)) :=
          Nat.add_le_add (hstep e₀) (Finset.sum_le_sum fun j _ ↦ hstep (e j))
      _ = ((if p ∣ e₀ then e₀ else e₀ - (m - 1)) +
            ∑ j ∈ Finset.univ.erase j₀, (if p ∣ e j then e j else e j - (m - 1))) +
            (m - 1) * (ind e₀ + ∑ j ∈ Finset.univ.erase j₀, ind (e j)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]; ring
      _ ≤ ((wronskianMatrix Y).det.map ιK).rootMultiplicity α +
            (m - 1) * (ind e₀ + ∑ j : Fin m, ind (e j)) := by
          rw [← hsum_d, ← hsum_ind]
          exact Nat.add_le_add_right (hcol_bound (det_wronskianMatrix_update_eq_of_sum hsum j₀)) _

private lemma natDegree_eq_sum_rootMultiplicity {K : Type*} [Field K] {f : K[X]}
    [DecidableEq (AlgebraicClosure K)] {T : Finset (AlgebraicClosure K)}
    (hT : (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset ⊆ T) :
    f.natDegree = ∑ α ∈ T, (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α := by
  let fbar := f.map (algebraMap K (AlgebraicClosure K))
  have hdeg : f.natDegree = fbar.natDegree :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) f).symm
  have hsum_tofin : fbar.roots.card = ∑ α ∈ fbar.roots.toFinset, fbar.rootMultiplicity α := by
    rw [← Multiset.sum_count_eq_card]
    · exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.count_roots fbar
    · exact fun _ ↦ Multiset.mem_toFinset.mpr
  rw [hdeg, (IsAlgClosed.splits fbar).natDegree_eq_card_roots, hsum_tofin]
  refine Finset.sum_subset hT fun α _ hα ↦ ?_
  rw [Multiset.mem_toFinset] at hα
  by_cases hf0 : fbar = 0
  · simp [hf0]
  · exact Polynomial.rootMultiplicity_eq_zero ((Polynomial.mem_roots hf0).not.mp hα)

private lemma sum_rootMultiplicity_le_natDegree {K : Type*} [Field K] (f : K[X])
    (T : Finset (AlgebraicClosure K)) :
    ∑ α ∈ T, (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α ≤ f.natDegree := by
  classical
  let fbar := f.map (algebraMap K (AlgebraicClosure K))
  exact (Finset.sum_le_sum_of_subset Finset.subset_union_left).trans
    (natDegree_eq_sum_rootMultiplicity (T := T ∪ fbar.roots.toFinset)
      Finset.subset_union_right).symm.le

private lemma distinctRootsNotDvdCard_eq_sum {K : Type*} [Field K] (p : ℕ)
    {f : K[X]} [DecidableEq (AlgebraicClosure K)] {T : Finset (AlgebraicClosure K)}
    (hT : (f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset ⊆ T) :
    distinctRootsNotDvdCard K p f =
      ∑ α ∈ T, if p ∣ (f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity α
        then 0 else 1 := by
  classical
  let fbar := f.map (algebraMap K (AlgebraicClosure K))
  have hfilter_eq : T.filter (fun α ↦ ¬ p ∣ fbar.rootMultiplicity α) =
      distinctRootsNotDvdFinset K p f := by
    ext α; rw [Finset.mem_filter, mem_distinctRootsNotDvdFinset]
    refine ⟨fun ⟨_, hndvd⟩ ↦ ⟨?_, hndvd⟩, fun ⟨hα, hndvd⟩ ↦ ⟨hT (Multiset.mem_toFinset.mpr hα),
      hndvd⟩⟩
    by_contra hnot
    have hm0 : fbar.rootMultiplicity α = 0 := by
      by_cases hf0 : fbar = 0
      · simp [hf0]
      · exact Polynomial.rootMultiplicity_eq_zero ((Polynomial.mem_roots hf0).not.mp hnot)
    exact hndvd (hm0 ▸ dvd_zero p)
  rw [distinctRootsNotDvdCard, ← hfilter_eq, Finset.card_filter]
  exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).symm

/-- **Vaserstein–Wheland generalized Mason–Stothers inequality.**
Over a field $K$ of prime characteristic $p$, let $m \ge 2$ and let $Y_0, Y_1, \dots, Y_{m-1} \in
K[X]$ satisfy $Y_0 = \sum_j Y_j$, no non-unit polynomial divides $Y_0$ and all $Y_j$, and
$(Y_j)$ are linearly independent over $K(X^p)$. Then
\[
  \deg Y_0 \le -\frac{m(m - 1)}{2} + (m - 1)\Bigl(N_p(Y_0) + \sum_{j=0}^{m-1} N_p(Y_j)\Bigr),
\]
where $N_p(f)$ is `Polynomial.distinctRootsNotDvdCard K p f`. -/
theorem vaserstein_wheland_mason_stothers {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {m : ℕ} (hm : 2 ≤ m) {Y₀ : K[X]} {Y : Fin m → K[X]}
    (hsum : Y₀ = ∑ j : Fin m, Y j)
    (hgcd : ∀ q : K[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q)
    (hli : LinearIndependent (RatFunc.powSubfield K p)
      (fun j ↦ algebraMap K[X] (RatFunc K) (Y j))) :
    (Y₀.natDegree : ℤ) ≤
      -((m * (m - 1) / 2 : ℕ) : ℤ) +
        ((m - 1 : ℕ) : ℤ) *
          ((distinctRootsNotDvdCard K p Y₀ +
            ∑ j : Fin m, distinctRootsNotDvdCard K p (Y j) : ℕ) : ℤ) := by
  classical
  have hY₀_ne : Y₀ ≠ 0 := fun h0 ↦ by
    have hrel : ∑ j : Fin m, (1 : RatFunc.powSubfield K p) •
        algebraMap K[X] (RatFunc K) (Y j) = 0 := by
      simp only [one_smul, ← map_sum, ← hsum, h0, map_zero]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hrel ⟨0, by omega⟩)
  have hW_rat := RatFunc.wronskianMatrix_det_ne_zero_of_linearIndependent hli
  have hW_ne : (wronskianMatrix Y).det ≠ 0 := fun h0 ↦ hW_rat <| by
    have hmap := (algebraMap K[X] (RatFunc K)).map_det (wronskianMatrix Y)
    rw [RingHom.mapMatrix_apply, algebraMap_ratFunc_wronskianMatrix, h0, map_zero] at hmap
    exact hmap.symm
  have hdeg_upper := natDegree_det_wronskianMatrix_add_le hW_ne
  let ιK := algebraMap K (AlgebraicClosure K)
  let T : Finset (AlgebraicClosure K) :=
    (Y₀.map ιK).roots.toFinset ∪ Finset.univ.biUnion fun j : Fin m ↦ ((Y j).map ιK).roots.toFinset
  have hT₀ : (Y₀.map ιK).roots.toFinset ⊆ T := Finset.subset_union_left
  have hTj : ∀ j : Fin m, ((Y j).map ιK).roots.toFinset ⊆ T := fun j ↦
    (Finset.subset_biUnion_of_mem (fun k : Fin m ↦ ((Y k).map ιK).roots.toFinset)
      (Finset.mem_univ j)).trans Finset.subset_union_right
  have hsum_point := Finset.sum_le_sum fun α (_ : α ∈ T) ↦
    rootMultiplicity_wronskian_bound_at p Y₀ Y hsum hgcd hW_ne α
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_point
  rw [Finset.sum_comm (s := T) (t := Finset.univ),
    Finset.sum_comm (s := T) (t := Finset.univ), (natDegree_eq_sum_rootMultiplicity hT₀).symm,
    (distinctRootsNotDvdCard_eq_sum p hT₀).symm,
    Finset.sum_congr rfl (fun j _ ↦ (natDegree_eq_sum_rootMultiplicity (hTj j)).symm),
    Finset.sum_congr rfl (fun j _ ↦ (distinctRootsNotDvdCard_eq_sum p (hTj j)).symm)]
    at hsum_point
  have hdegW := sum_rootMultiplicity_le_natDegree (wronskianMatrix Y).det T
  have hint : ((Y₀.natDegree + m * (m - 1) / 2 : ℕ) : ℤ) ≤
      (((m - 1) * (distinctRootsNotDvdCard K p Y₀ +
        ∑ j : Fin m, distinctRootsNotDvdCard K p (Y j)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (by omega)
  rw [Nat.cast_add, Nat.cast_mul] at hint
  linarith

end VasersteinWheland

end Polynomial

namespace RatFunc

section Witnesses

/-- Non-tautology witness over `ZMod 3`: `X` is not in `RatFunc.powSubfield (ZMod 3) 3`
(since `RatFunc.deriv X = 1 ≠ 0`), whereas `X ^ 3` is in `RatFunc.powSubfield (ZMod 3) 3`. -/
theorem X_notMem_powSubfield_zmod3 :
    (X : RatFunc (ZMod 3)) ∉ powSubfield (ZMod 3) 3 ∧
      (X : RatFunc (ZMod 3)) ^ 3 ∈ powSubfield (ZMod 3) 3 := by
  refine ⟨fun h ↦ ?_, mem_powSubfield_iff.mpr ⟨X, powSubstAlgHom_X⟩⟩
  have hd := (deriv_eq_zero_iff_mem_powSubfield 3 (X : RatFunc (ZMod 3))).mpr h
  rw [deriv_X] at hd
  exact one_ne_zero hd

end Witnesses

end RatFunc

namespace Polynomial

section Witnesses

private lemma zmod5_prime : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_two_mul_two : (2 : ZMod 5) * 2 = -1 := by decide

private lemma zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide

/-- Standard Lean axioms positive witness for `Polynomial.vaserstein_wheland_mason_stothers` over
  `ZMod 5`
with `m = 2`: `Y₀ = 2 * X + 1 = (X + 1)^2 + (-X^2)` satisfies all hypotheses of
`vaserstein_wheland_mason_stothers` and gives `1 ≤ -1 + 1 * (1 + (1 + 1)) = 2`. -/
theorem vaserstein_wheland_witness_zmod5 :
    have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Y₀ : (ZMod 5)[X] := 2 * X + 1
    let Y : Fin 2 → (ZMod 5)[X] := ![(X + 1) ^ 2, -(X ^ 2)]
    Y₀ = ∑ j : Fin 2, Y j ∧
      (∀ q : (ZMod 5)[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q) ∧
      LinearIndependent (RatFunc.powSubfield (ZMod 5) 5)
        (fun j ↦ algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) (Y j)) ∧
      Y₀.natDegree = 1 ∧ distinctRootsNotDvdCard (ZMod 5) 5 Y₀ = 1 ∧
      (∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 5) 5 (Y j)) = 2 ∧
      (Y₀.natDegree : ℤ) ≤ -((2 * (2 - 1) / 2 : ℕ) : ℤ) +
        ((2 - 1 : ℕ) : ℤ) * ((distinctRootsNotDvdCard (ZMod 5) 5 Y₀ +
          ∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 5) 5 (Y j) : ℕ) : ℤ) := by
  have h5 : Fact (Nat.Prime 5) := zmod5_prime
  dsimp only
  let Y₀ : (ZMod 5)[X] := 2 * X + 1
  let Y : Fin 2 → (ZMod 5)[X] := ![(X + 1) ^ 2, -(X ^ 2)]
  have hsum : Y₀ = ∑ j : Fin 2, Y j := by rw [Fin.sum_univ_two]; dsimp [Y, Y₀]; ring
  have hgcd : ∀ q : (ZMod 5)[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q := fun q _ hq ↦
    ((show IsCoprime (X + 1 : (ZMod 5)[X]) X from ⟨1, -1, by ring⟩).pow).isUnit_of_dvd'
      (hq 0) (dvd_neg.mp (hq 1))
  have hW_ne : (wronskianMatrix Y).det ≠ 0 := by
    have hdet : (wronskianMatrix Y).det = -C (2 : ZMod 5) * X * (X + 1) := by
      rw [wronskianMatrix_def, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero_apply,
        Function.iterate_one, Y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, derivative_neg, derivative_pow, derivative_add, derivative_X,
        derivative_one, add_zero, mul_one]
      rw [show C ((2 : ℕ) : ZMod 5) = C (2 : ZMod 5) from by rw [Nat.cast_ofNat]]; ring
    rw [hdet]
    have hX1 : (X + 1 : (ZMod 5)[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 1) h
      simp [Polynomial.coeff_one] at hc
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr zmod5_two_ne_zero)) X_ne_zero)
      hX1
  have hli : LinearIndependent (RatFunc.powSubfield (ZMod 5) 5)
      (fun j ↦ algebraMap (ZMod 5)[X] (RatFunc (ZMod 5)) (Y j)) := by
    rw [← RatFunc.wronskianMatrix_det_ne_zero_iff]
    have hmap := (algebraMap (ZMod 5)[X] (RatFunc (ZMod 5))).map_det (wronskianMatrix Y)
    rw [RingHom.mapMatrix_apply, algebraMap_ratFunc_wronskianMatrix] at hmap
    exact hmap ▸ RatFunc.algebraMap_ne_zero hW_ne
  have hdeg : Y₀.natDegree = 1 := by
    have hC2 : (2 * X + 1 : (ZMod 5)[X]) = C 2 * X + C 1 := by rw [C_ofNat, C_1]
    rw [show Y₀ = C 2 * X + C 1 from hC2, natDegree_add_C, natDegree_C_mul_X 2 zmod5_two_ne_zero]
  have hN₀ : distinctRootsNotDvdCard (ZMod 5) 5 Y₀ = 1 := by
    have hY₀_eq : Y₀ = C (2 : ZMod 5) * (X - C (2 : ZMod 5)) ^ 1 := by
      calc (2 * X + 1 : (ZMod 5)[X]) = C 2 * X - C (-1) := by
            rw [C_ofNat, map_neg, C_1, sub_neg_eq_add]
        _ = C 2 * X - C (2 * 2) := by rw [zmod5_two_mul_two]
        _ = C (2 : ZMod 5) * (X - C (2 : ZMod 5)) ^ 1 := by simp [mul_sub, ← map_mul]
    rw [hY₀_eq, distinctRootsNotDvdCard_C_mul_X_sub_C_pow 5 zmod5_two_ne_zero 2 1]; simp
  have hNj : (∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 5) 5 (Y j)) = 2 := by
    have h0 : distinctRootsNotDvdCard (ZMod 5) 5 (Y 0) = 1 := by
      rw [show Y 0 = C (1 : ZMod 5) * (X - C (-1 : ZMod 5)) ^ 2 by simp [Y, sub_neg_eq_add],
        distinctRootsNotDvdCard_C_mul_X_sub_C_pow 5 one_ne_zero (-1) 2]; norm_num
    have h1 : distinctRootsNotDvdCard (ZMod 5) 5 (Y 1) = 1 := by
      rw [show Y 1 = C (-1 : ZMod 5) * (X - C (0 : ZMod 5)) ^ 2 by simp [Y],
        distinctRootsNotDvdCard_C_mul_X_sub_C_pow 5 (neg_ne_zero.mpr one_ne_zero) 0 2]; norm_num
    rw [Fin.sum_univ_two, h0, h1]
  exact ⟨hsum, hgcd, hli, hdeg, hN₀, hNj,
    vaserstein_wheland_mason_stothers (by decide : 2 ≤ 2) hsum hgcd hli⟩

/-- Hypothesis-sharpness counterexample over `ZMod 3` with `m = 2`:
`Y₀ = 1 = (X + 1)^3 + (-X^3)` satisfies both `Y₀ = ∑ j, Y j` and coprimality, but
`Y = ![(X + 1)^3, -X^3]` is linearly dependent over `𝔽₃(X³)`, and the Vaserstein–Wheland
inequality fails (`0 ≤ -1` is false). -/
theorem vaserstein_wheland_sharpness_zmod3 :
    let Y₀ : (ZMod 3)[X] := 1
    let Y : Fin 2 → (ZMod 3)[X] := ![(X + 1) ^ 3, -(X ^ 3)]
    Y₀ = ∑ j : Fin 2, Y j ∧
      (∀ q : (ZMod 3)[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q) ∧
      ¬ LinearIndependent (RatFunc.powSubfield (ZMod 3) 3)
        (fun j ↦ algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Y j)) ∧
      Y₀.natDegree = 0 ∧ distinctRootsNotDvdCard (ZMod 3) 3 Y₀ = 0 ∧
      (∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 3) 3 (Y j)) = 0 ∧
      ¬ ((Y₀.natDegree : ℤ) ≤ -((2 * (2 - 1) / 2 : ℕ) : ℤ) +
        ((2 - 1 : ℕ) : ℤ) * ((distinctRootsNotDvdCard (ZMod 3) 3 Y₀ +
          ∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 3) 3 (Y j) : ℕ) : ℤ)) := by
  dsimp only
  let Y₀ : (ZMod 3)[X] := 1
  let Y : Fin 2 → (ZMod 3)[X] := ![(X + 1) ^ 3, -(X ^ 3)]
  have hsum : Y₀ = ∑ j : Fin 2, Y j := by
    rw [Fin.sum_univ_two]; dsimp [Y, Y₀]
    rw [add_pow_char (X : (ZMod 3)[X]) 1 3, one_pow]; ring
  have hgcd : ∀ q : (ZMod 3)[X], q ∣ Y₀ → (∀ j, q ∣ Y j) → IsUnit q := fun _ hq _ ↦
    isUnit_of_dvd_one hq
  have hnot_li : ¬ LinearIndependent (RatFunc.powSubfield (ZMod 3) 3)
      (fun j ↦ algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (Y j)) := by
    rw [← RatFunc.wronskianMatrix_det_ne_zero_iff, not_not]
    have hmap := (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))).map_det (wronskianMatrix Y)
    rw [RingHom.mapMatrix_apply, algebraMap_ratFunc_wronskianMatrix] at hmap
    have h3 : C ((3 : ℕ) : ZMod 3) = 0 := by rw [Nat.cast_ofNat, zmod3_three_eq_zero, map_zero]
    have hW0 : (wronskianMatrix Y).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ ?_
      fin_cases j
      · change Polynomial.derivative ((X + 1 : (ZMod 3)[X]) ^ 3) = 0
        rw [derivative_pow, derivative_add, derivative_X, derivative_one, add_zero, mul_one,
          h3, zero_mul]
      · change Polynomial.derivative (-(X ^ 3 : (ZMod 3)[X])) = 0
        rw [derivative_neg, derivative_X_pow, h3, zero_mul, neg_zero]
    rw [← hmap, hW0, map_zero]
  have hdeg : Y₀.natDegree = 0 := natDegree_one
  have hN₀ : distinctRootsNotDvdCard (ZMod 3) 3 Y₀ = 0 := by
    rw [show Y₀ = C (1 : ZMod 3) from C_1.symm, distinctRootsNotDvdCard_C]
  have hNj : (∑ j : Fin 2, distinctRootsNotDvdCard (ZMod 3) 3 (Y j)) = 0 := by
    have h0 : distinctRootsNotDvdCard (ZMod 3) 3 (Y 0) = 0 := by
      rw [show Y 0 = C (1 : ZMod 3) * (X - C (-1 : ZMod 3)) ^ 3 by
            dsimp [Y]; rw [map_neg, C_1, sub_neg_eq_add, one_mul],
        distinctRootsNotDvdCard_C_mul_X_sub_C_pow 3 one_ne_zero (-1) 3]; norm_num
    have h1 : distinctRootsNotDvdCard (ZMod 3) 3 (Y 1) = 0 := by
      rw [show Y 1 = C (-1 : ZMod 3) * (X - C (0 : ZMod 3)) ^ 3 by
            dsimp [Y]; rw [map_neg, C_1, map_zero, sub_zero, neg_one_mul],
        distinctRootsNotDvdCard_C_mul_X_sub_C_pow 3 (neg_ne_zero.mpr one_ne_zero) 0 3]; norm_num
    rw [Fin.sum_univ_two, h0, h1]
  refine ⟨hsum, hgcd, hnot_li, hdeg, hN₀, hNj, ?_⟩
  rw [hdeg, hN₀, hNj]; norm_num

end Witnesses

end Polynomial
