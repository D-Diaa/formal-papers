module

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial Differential Operators and Exactness of 2D and 3D Polynomial Stokes Complexes

Establishes degree-lowering bridges for Euclidean partial derivatives, gradient, divergence, and
curl on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`, characterizes polynomials with
vanishing gradient, proves exactness (polynomial Poincaré lemmas) of the 2D and 3D polynomial
Stokes complexes at every polynomial degree via Euler's homogeneous polynomial identity, and proves
surjectivity of `PaperLib.Analysis.PDE.spatialDiv` from degree-`≤ k + 1` polynomial vector fields
onto degree-`≤ k` scalar polynomials on `ℝ^d` for all `d ≥ 1` (with `d = 0` sharpness).

## Main declarations

- **Polynomial calculus bridges**: `FiniteElement.partialDeriv_mem_polyFunSubmodule`,
  `FiniteElement.partialDeriv_eq_zero_of_mem_polyFunSubmodule_zero`,
  `FiniteElement.partialDeriv_mem_polyFunSubmodule_pred`,
  `FiniteElement.spatialGrad_mem_polyFunSubmodule`, `FiniteElement.spatialDiv_mem_polyFunSubmodule`,
  `FiniteElement.spatialCurl_mem_polyFunSubmodule`,
  `FiniteElement.eq_const_of_forall_partialDeriv_eq_zero`,
  `FiniteElement.spatialGrad_eq_zero_iff_exists_const`.
- **2D & 3D polynomial Stokes exactness**: `FiniteElement.eq_const_of_curl2D_eq_zero`,
  `FiniteElement.curl2D_eq_zero_iff_exists_const`,
  `FiniteElement.spatialDiv_eq_zero_iff_exists_polyFunSubmodule_curl2D`,
  `FiniteElement.spatialCurl_eq_zero_iff_exists_polyFunSubmodule_spatialGrad`,
  `FiniteElement.spatialDiv_eq_zero_iff_exists_polyFunSubmodule_spatialCurl`.
- **Polynomial divergence surjectivity**: `FiniteElement.exists_polyFunSubmodule_spatialDiv_eq`,
  `FiniteElement.not_exists_spatialDiv_eq_const_fin_zero`.
-/

public section

noncomputable section

namespace FiniteElement

open PaperLib.Analysis.PDE TauCeti TauCeti.PDE

/-! ### 1. Polynomial Calculus Bridges and Constant Characterization -/

section PolynomialCalculusBridges

private theorem euclidean3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

private theorem differentiable_eval_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using differentiable_const a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
      have h : (fun y : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval y.ofLp (p * MvPolynomial.X j)) =
          fun y ↦ MvPolynomial.eval y.ofLp p * (EuclideanSpace.proj (𝕜 := ℝ) j) y := by ext y; simp
      rw [h]; exact hp.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable

private theorem partialDeriv_eval_mvPolynomial {d : ℕ} (i : Fin d) (p : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    PaperLib.Analysis.PDE.partialDeriv i
        (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have hc : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (MvPolynomial.C a)) =
          fun _ ↦ a := by ext y; simp
      rw [hc, PaperLib.Analysis.PDE.partialDeriv_const, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq =>
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (p + q)) =
          fun y ↦ MvPolynomial.eval y.ofLp p + MvPolynomial.eval y.ofLp q := by ext y; simp
      rw [heq, PaperLib.Analysis.PDE.partialDeriv_add i
        (differentiable_eval_mvPolynomial p x) (differentiable_eval_mvPolynomial q x),
        hp, hq, map_add, map_add]
  | mul_X p j hp =>
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval y.ofLp (p * MvPolynomial.X j)) =
          fun y ↦ MvPolynomial.eval y.ofLp p * (EuclideanSpace.proj (𝕜 := ℝ) j) y := by ext y; simp
      rw [heq, PaperLib.Analysis.PDE.partialDeriv_fun_mul i (differentiable_eval_mvPolynomial p x)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt),
        PaperLib.Analysis.PDE.partialDeriv_clm, hp, MvPolynomial.pderiv_mul]
      by_cases hij : j = i
      · subst hij
        rw [MvPolynomial.pderiv_X_self, map_add, map_mul, map_mul, map_one, MvPolynomial.eval_X]
        change MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p) * x j +
            MvPolynomial.eval x.ofLp p * (EuclideanSpace.single j (1 : ℝ) j) = _; simp
      · rw [MvPolynomial.pderiv_X_of_ne hij, mul_zero, add_zero, map_mul, MvPolynomial.eval_X]
        change MvPolynomial.eval x.ofLp (MvPolynomial.pderiv i p) * x j +
            MvPolynomial.eval x.ofLp p * (EuclideanSpace.single i (1 : ℝ) j) = _; simp [hij]

private theorem spatialCurl_eval_mvPolynomial
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {P : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hu : ∀ r : Fin 3, (fun y ↦ u y r) = fun y ↦ MvPolynomial.eval y.ofLp (P r))
    (x : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.spatialCurl u x 0 =
        MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 1 (P 2) - MvPolynomial.pderiv 2 (P 1)) ∧
      TauCeti.PDE.spatialCurl u x 1 =
        MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 2 (P 0) - MvPolynomial.pderiv 0 (P 2)) ∧
      TauCeti.PDE.spatialCurl u x 2 =
        MvPolynomial.eval x.ofLp (MvPolynomial.pderiv 0 (P 1) - MvPolynomial.pderiv 1 (P 0)) :=
  ⟨by rw [TauCeti.PDE.spatialCurl_apply_zero, hu 2, hu 1, partialDeriv_eval_mvPolynomial,
        partialDeriv_eval_mvPolynomial, map_sub],
    by rw [TauCeti.PDE.spatialCurl_apply_one, hu 0, hu 2, partialDeriv_eval_mvPolynomial,
        partialDeriv_eval_mvPolynomial, map_sub],
    by rw [TauCeti.PDE.spatialCurl_apply_two, hu 1, hu 0, partialDeriv_eval_mvPolynomial,
        partialDeriv_eval_mvPolynomial, map_sub]⟩

private theorem pderiv_mem_restrictTotalDegree {d k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)) (i : Fin d) :
    MvPolynomial.pderiv i p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_; by_contra hlt
  have hne : (MvPolynomial.pderiv i p).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hne
  have hsdeg : s.degree = s.sum fun _ e ↦ e := by simp [Finsupp.sum, Finsupp.degree_apply]
  have hdeg : k + 1 < (s + Finsupp.single i 1).degree := by
    rw [map_add, Finsupp.degree_single, hsdeg]; change ¬ (s.sum fun _ e ↦ e) ≤ k at hlt; omega
  exact hne (by rw [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hp hdeg, zero_mul])

private theorem pderiv_eq_zero_of_mem_restrictTotalDegree_zero {d : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ 0)
    (i : Fin d) : MvPolynomial.pderiv i p = 0 := by
  ext s; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hdeg : 0 < (s + Finsupp.single i 1).degree := by rw [map_add, Finsupp.degree_single]; omega
  rw [MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hp hdeg, zero_mul]

/-- Partial differentiation lowers polynomial degree by one on `Module.polyFunSubmodule`. -/
theorem partialDeriv_mem_polyFunSubmodule {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k + 1)) (i : Fin d) :
    PaperLib.Analysis.PDE.partialDeriv i p ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp; rw [funext hpq]
  exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.pderiv i q, pderiv_mem_restrictTotalDegree hq i,
      fun x ↦ partialDeriv_eval_mvPolynomial i q x⟩

/-- Partial derivatives of degree-`0` polynomials in `Module.polyFunSubmodule` vanish. -/
theorem partialDeriv_eq_zero_of_mem_polyFunSubmodule_zero {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 0) (i : Fin d) :
    PaperLib.Analysis.PDE.partialDeriv i p = 0 := by
  obtain ⟨q, hq, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp; rw [funext hpq]; ext x
  rw [partialDeriv_eval_mvPolynomial, pderiv_eq_zero_of_mem_restrictTotalDegree_zero hq i,
    map_zero, Pi.zero_apply]

/-- Unified degree-lowering rule for `Module.polyFunSubmodule` across all `k : ℕ`. -/
theorem partialDeriv_mem_polyFunSubmodule_pred {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) (i : Fin d) :
    PaperLib.Analysis.PDE.partialDeriv i p ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k - 1) := by
  cases k with
  | zero => rw [partialDeriv_eq_zero_of_mem_polyFunSubmodule_zero hp i]; exact Submodule.zero_mem _
  | succ _ => exact partialDeriv_mem_polyFunSubmodule hp i

/-- Coordinate components of `PaperLib.Analysis.PDE.spatialGrad` lower polynomial degree by one on
`Module.polyFunSubmodule`. -/
theorem spatialGrad_mem_polyFunSubmodule {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k + 1)) (i : Fin d) :
    (fun x ↦ PaperLib.Analysis.PDE.spatialGrad p x i) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  simpa only [PaperLib.Analysis.PDE.spatialGrad_apply] using partialDeriv_mem_polyFunSubmodule hp i

/-- `PaperLib.Analysis.PDE.spatialDiv` lowers polynomial degree by one on componentwise polynomial
vector fields in `Module.polyFunSubmodule`. -/
theorem spatialDiv_mem_polyFunSubmodule {d k : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i : Fin d,
      (fun x ↦ v x i) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k + 1)) :
    PaperLib.Analysis.PDE.spatialDiv v ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k := by
  have heq : PaperLib.Analysis.PDE.spatialDiv v =
      ∑ i : Fin d, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ v y i) := by
    ext x; simp [PaperLib.Analysis.PDE.spatialDiv_apply]
  rw [heq]; exact Submodule.sum_mem _ fun i _ ↦ partialDeriv_mem_polyFunSubmodule (hv i) i

/-- Coordinate components of `TauCeti.PDE.spatialCurl` lower polynomial degree by one on 3D
componentwise polynomial vector fields in `Module.polyFunSubmodule`. -/
theorem spatialCurl_mem_polyFunSubmodule {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ r : Fin 3,
      (fun x ↦ u x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (k + 1))
    (r : Fin 3) :
    (fun x ↦ TauCeti.PDE.spatialCurl u x r) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k := by
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have heq : (fun x ↦ TauCeti.PDE.spatialCurl u x 0) =
        PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ u y 2) -
          PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 1) := by
      ext x; rw [TauCeti.PDE.spatialCurl_apply_zero, Pi.sub_apply]
    rw [heq]
    exact Submodule.sub_mem _ (partialDeriv_mem_polyFunSubmodule (hu 2) 1)
      (partialDeriv_mem_polyFunSubmodule (hu 1) 2)
  · have heq : (fun x ↦ TauCeti.PDE.spatialCurl u x 1) =
        PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 0) -
          PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ u y 2) := by
      ext x; rw [TauCeti.PDE.spatialCurl_apply_one, Pi.sub_apply]
    rw [heq]
    exact Submodule.sub_mem _ (partialDeriv_mem_polyFunSubmodule (hu 0) 2)
      (partialDeriv_mem_polyFunSubmodule (hu 2) 0)
  · have heq : (fun x ↦ TauCeti.PDE.spatialCurl u x 2) =
        PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ u y 1) -
          PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ u y 0) := by
      ext x; rw [TauCeti.PDE.spatialCurl_apply_two, Pi.sub_apply]
    rw [heq]
    exact Submodule.sub_mem _ (partialDeriv_mem_polyFunSubmodule (hu 1) 0)
      (partialDeriv_mem_polyFunSubmodule (hu 0) 1)

private theorem pderiv_homogeneousComponent_succ {d m : ℕ} (i : Fin d)
    (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (m + 1) q) =
      MvPolynomial.homogeneousComponent m (MvPolynomial.pderiv i q) := by
  ext s
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv, map_add,
    Finsupp.degree_single]
  by_cases hs : s.degree = m <;> simp [hs]

private theorem sum_range_homogeneousComponent_of_mem_restrictTotalDegree {d k : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    ∑ m ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent m q = q := by
  have hle : q.totalDegree + 1 ≤ k + 1 :=
    Nat.add_le_add_right ((MvPolynomial.mem_restrictTotalDegree (Fin d) k q).mp hq) 1
  rw [← Finset.sum_subset (Finset.range_mono hle)]
  · exact MvPolynomial.sum_homogeneousComponent q
  · intro m _ hm; rw [Finset.mem_range, not_lt] at hm
    exact MvPolynomial.homogeneousComponent_eq_zero m q (by omega)

private theorem mvPoly_eq_C_of_forall_pderiv_eq_zero {d : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : ∀ i : Fin d, MvPolynomial.pderiv i q = 0) :
    q = MvPolynomial.C (q.coeff 0) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
  rw [Finset.sum_eq_single 0]
  · exact MvPolynomial.homogeneousComponent_zero q
  · intro m _ hm0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have heul := (MvPolynomial.homogeneousComponent_isHomogeneous (n + 1) q).sum_X_mul_pderiv
    have hzero : ∑ i : Fin d, MvPolynomial.X i *
        MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (n + 1) q) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [pderiv_homogeneousComponent_succ, hq i, map_zero, mul_zero]
    rw [hzero, ← Nat.cast_smul_eq_nsmul ℝ] at heul
    exact (smul_eq_zero.mp heul.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- **Polynomial Constant Characterization**: any polynomial function in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` whose partial derivatives all vanish
everywhere on `ℝ^d` is constant (exactness at `ℝ ↪ 𝒫_k(ℝ^d)`). -/
theorem eq_const_of_forall_partialDeriv_eq_zero {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    (hderiv : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      PaperLib.Analysis.PDE.partialDeriv i p x = 0) :
    ∃ c : ℝ, p = fun _ ↦ c := by
  obtain ⟨q, _, hpq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  have hpderiv : ∀ i : Fin d, MvPolynomial.pderiv i q = 0 := fun i ↦
    MvPolynomial.funext fun y ↦ by
      have hx := hderiv i (WithLp.toLp 2 y)
      rw [funext hpq, partialDeriv_eval_mvPolynomial] at hx; simpa using hx
  let c : ℝ := q.coeff 0; refine ⟨c, funext fun x ↦ ?_⟩
  rw [hpq x, mvPoly_eq_C_of_forall_pderiv_eq_zero hpderiv, MvPolynomial.eval_C]

/-- A polynomial in `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` has identically zero
spatial gradient on `ℝ^d` if and only if it is constant. -/
theorem spatialGrad_eq_zero_iff_exists_const {d k : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    (∀ x, PaperLib.Analysis.PDE.spatialGrad p x = 0) ↔ ∃ c : ℝ, p = fun _ ↦ c := by
  refine ⟨fun hg ↦ eq_const_of_forall_partialDeriv_eq_zero hp fun i x ↦ ?_, ?_⟩
  · simpa only [PaperLib.Analysis.PDE.spatialGrad_apply, PiLp.zero_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hg x)
  · rintro ⟨c, rfl⟩ x; ext i
    rw [PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.partialDeriv_const,
      PiLp.zero_apply]

end PolynomialCalculusBridges

/-! ### 2. Exactness of the 2D and 3D Polynomial Stokes Complexes -/

section PolynomialStokesExactness

private theorem exists_mvPoly_pderiv_eq_of_isHomogeneous {d m : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℝ} (hH : ∀ i : Fin d, (P i).IsHomogeneous m)
    (hcomm : ∀ i j : Fin d, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i)) :
    ∃ χ : MvPolynomial (Fin d) ℝ,
      χ.IsHomogeneous (m + 1) ∧ ∀ i : Fin d, MvPolynomial.pderiv i χ = P i := by
  let S : MvPolynomial (Fin d) ℝ := ∑ j : Fin d, MvPolynomial.X j * P j
  have hSH : S.IsHomogeneous (m + 1) :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ (m + 1) fun j _ ↦ by
      simpa only [Nat.add_comm 1 m] using (MvPolynomial.isHomogeneous_X ℝ j).mul (hH j)
  refine ⟨((m + 1 : ℕ) : ℝ)⁻¹ • S,
    (MvPolynomial.homogeneousSubmodule (Fin d) ℝ (m + 1)).smul_mem _ hSH, fun i ↦ ?_⟩
  rw [(MvPolynomial.pderiv i).map_smul]
  have hderivS : MvPolynomial.pderiv i S = ((m + 1 : ℕ) : ℝ) • P i := by
    dsimp only [S]; rw [map_sum]
    have hterm : ∀ j : Fin d, MvPolynomial.pderiv i (MvPolynomial.X j * P j) =
        (if j = i then P i else 0) + MvPolynomial.X j * MvPolynomial.pderiv j (P i) := fun j ↦ by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, hcomm i j]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ,
      ite_true, (hH i).sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
  rw [hderivS, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m), one_smul]

private theorem exists_mvPoly_pderiv_eq {d k : ℕ} {P : Fin d → MvPolynomial (Fin d) ℝ}
    (hP : ∀ i : Fin d, P i ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k)
    (hcomm : ∀ i j : Fin d, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i)) :
    ∃ χ ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1),
      ∀ i : Fin d, MvPolynomial.pderiv i χ = P i := by
  have hhom : ∀ m : ℕ, ∃ χm : MvPolynomial (Fin d) ℝ, χm.IsHomogeneous (m + 1) ∧
      ∀ i : Fin d, MvPolynomial.pderiv i χm = MvPolynomial.homogeneousComponent m (P i) := fun m ↦
    exists_mvPoly_pderiv_eq_of_isHomogeneous
      (fun i ↦ MvPolynomial.homogeneousComponent_isHomogeneous m (P i)) fun i j ↦ by
      cases m with
      | zero => rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C,
          MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C]
      | succ _ => rw [pderiv_homogeneousComponent_succ, pderiv_homogeneousComponent_succ, hcomm i j]
  choose χm hχH hχd using hhom
  refine ⟨∑ m ∈ Finset.range (k + 1), χm m, Submodule.sum_mem _ fun m hm ↦
    MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin d) ℝ
      (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) (hχH m), fun i ↦ ?_⟩
  rw [map_sum]; simp_rw [hχd]
  exact sum_range_homogeneousComponent_of_mem_restrictTotalDegree (hP i)

/-- **2D Polynomial Stokes Exactness at Stream Functions**: any 2D polynomial `ψ` in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m` whose scalar-to-vector curl
`(∂₁ ψ, -∂₀ ψ)` vanishes identically on `ℝ²` is constant. -/
theorem eq_const_of_curl2D_eq_zero {m : ℕ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ψ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m)
    (hcurl : ∀ x : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![PaperLib.Analysis.PDE.partialDeriv 1 ψ x,
        -PaperLib.Analysis.PDE.partialDeriv 0 ψ x] = 0) :
    ∃ c : ℝ, ψ = fun _ ↦ c := by
  refine eq_const_of_forall_partialDeriv_eq_zero hψ fun i x ↦ ?_
  fin_cases i
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hcurl x)
    dsimp at h1; exact neg_eq_zero.mp h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hcurl x); dsimp at h0; exact h0

/-- A 2D polynomial `ψ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m` has identically
zero 2D curl `(∂₁ ψ, -∂₀ ψ)` if and only if `ψ` is constant. -/
theorem curl2D_eq_zero_iff_exists_const {m : ℕ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ψ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) m) :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      WithLp.toLp 2 ![PaperLib.Analysis.PDE.partialDeriv 1 ψ x,
        -PaperLib.Analysis.PDE.partialDeriv 0 ψ x] = 0) ↔
      ∃ c : ℝ, ψ = fun _ ↦ c := by
  refine ⟨eq_const_of_curl2D_eq_zero hψ, ?_⟩
  rintro ⟨c, rfl⟩ x; ext i; fin_cases i <;> simp [PaperLib.Analysis.PDE.partialDeriv_const]

/-- **2D Polynomial Stokes Exactness (Divergence–Curl)**: a 2D polynomial vector field `v` of
degree at most `k` is pointwise divergence-free if and only if it is the 2D scalar-to-vector curl
`(∂₁ ψ, -∂₀ ψ)` of a polynomial stream function `ψ` of degree at most `k + 1`. -/
theorem spatialDiv_eq_zero_iff_exists_polyFunSubmodule_curl2D (k : ℕ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ r : Fin 2, (fun x ↦ v x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) k) :
    (∀ x, PaperLib.Analysis.PDE.spatialDiv v x = 0) ↔
      ∃ ψ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) (k + 1),
        ∀ x, WithLp.toLp 2 ![PaperLib.Analysis.PDE.partialDeriv 1 ψ x,
          -PaperLib.Analysis.PDE.partialDeriv 0 ψ x] = v x := by
  constructor
  · intro hdiv
    choose V hVdeg hVeval using fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mp (hv r)
    have hpdiv : MvPolynomial.pderiv 0 (V 0) + MvPolynomial.pderiv 1 (V 1) = 0 :=
      MvPolynomial.funext fun y ↦ by
        have hx := hdiv (WithLp.toLp 2 y)
        rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_two, funext (hVeval 0),
          funext (hVeval 1), partialDeriv_eval_mvPolynomial, partialDeriv_eval_mvPolynomial] at hx
        simpa using hx
    let P : Fin 2 → MvPolynomial (Fin 2) ℝ := ![-V 1, V 0]
    have hPdeg : ∀ i : Fin 2, P i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := fun i ↦ by
      fin_cases i
      · exact Submodule.neg_mem _ (hVdeg 1)
      · exact hVdeg 0
    have hPcomm : ∀ i j : Fin 2, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i) := by
      intro i j; fin_cases i <;> fin_cases j
      · rfl
      · dsimp [P]; rw [map_neg]; exact eq_neg_of_add_eq_zero_left hpdiv
      · dsimp [P]; rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hpdiv).symm
      · rfl
    obtain ⟨q, hqdeg, hqd⟩ := exists_mvPoly_pderiv_eq hPdeg hPcomm
    refine ⟨fun x ↦ MvPolynomial.eval x.ofLp q,
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨q, hqdeg, fun _ ↦ rfl⟩,
      fun x ↦ PiLp.ext fun r ↦ ?_⟩
    fin_cases r
    · change PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ MvPolynomial.eval y.ofLp q) x = v x 0
      rw [partialDeriv_eval_mvPolynomial, hqd 1]; dsimp [P]; exact (hVeval 0 x).symm
    · change -PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ MvPolynomial.eval y.ofLp q) x = v x 1
      rw [partialDeriv_eval_mvPolynomial, hqd 0]; dsimp [P]; rw [map_neg, neg_neg, hVeval 1 x]
  · rintro ⟨ψ, hψ, hvψ⟩ x
    obtain ⟨q, _, hψq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hψ
    have hv0 : (fun y ↦ v y 0) = fun y ↦ MvPolynomial.eval y.ofLp (MvPolynomial.pderiv 1 q) :=
      funext fun y ↦ by
        have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (hvψ y)
        dsimp at hy; rw [← hy, funext hψq, partialDeriv_eval_mvPolynomial]
    have hv1 : (fun y ↦ v y 1) = fun y ↦ MvPolynomial.eval y.ofLp (-MvPolynomial.pderiv 0 q) :=
      funext fun y ↦ by
        have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) (hvψ y)
        dsimp at hy; rw [← hy, funext hψq, partialDeriv_eval_mvPolynomial, map_neg]
    rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_two, hv0, hv1,
      partialDeriv_eval_mvPolynomial, partialDeriv_eval_mvPolynomial, map_neg, map_neg,
      MvPolynomial.pderiv_comm (0 : Fin 2) 1 q, add_neg_cancel]

/-- **3D Polynomial Stokes Exactness (Curl–Gradient)**: for any degree bound `m : ℕ` (in
particular `m = k + 1`, giving `χ` of degree at most `k + 2`), a 3D polynomial vector field `Ψ` of
degree at most `m` is pointwise curl-free if and only if it is the spatial gradient `∇χ` of a
scalar polynomial `χ` of degree at most `m + 1`. -/
theorem spatialCurl_eq_zero_iff_exists_polyFunSubmodule_spatialGrad (m : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ∀ r : Fin 3, (fun x ↦ Ψ x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) m) :
    (∀ x, TauCeti.PDE.spatialCurl Ψ x = 0) ↔
      ∃ χ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (m + 1),
        ∀ x, PaperLib.Analysis.PDE.spatialGrad χ x = Ψ x := by
  constructor
  · intro hcurl
    choose P hPdeg hPeval using fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mp (hΨ r)
    have hΨr : ∀ r : Fin 3, (fun y ↦ Ψ y r) = fun y ↦ MvPolynomial.eval y.ofLp (P r) :=
      fun r ↦ funext (hPeval r)
    have hcz : ∀ y : Fin 3 → ℝ,
        MvPolynomial.eval y (MvPolynomial.pderiv 1 (P 2) - MvPolynomial.pderiv 2 (P 1)) = 0 ∧
        MvPolynomial.eval y (MvPolynomial.pderiv 2 (P 0) - MvPolynomial.pderiv 0 (P 2)) = 0 ∧
        MvPolynomial.eval y (MvPolynomial.pderiv 0 (P 1) - MvPolynomial.pderiv 1 (P 0)) = 0 :=
      fun y ↦ by
        obtain ⟨e0, e1, e2⟩ := spatialCurl_eval_mvPolynomial hΨr (WithLp.toLp 2 y)
        rw [hcurl (WithLp.toLp 2 y)] at e0 e1 e2; exact ⟨e0.symm, e1.symm, e2.symm⟩
    have hc0 : MvPolynomial.pderiv 1 (P 2) = MvPolynomial.pderiv 2 (P 1) :=
      sub_eq_zero.mp (MvPolynomial.funext fun y ↦ (hcz y).1.trans (map_zero _).symm)
    have hc1 : MvPolynomial.pderiv 2 (P 0) = MvPolynomial.pderiv 0 (P 2) :=
      sub_eq_zero.mp (MvPolynomial.funext fun y ↦ (hcz y).2.1.trans (map_zero _).symm)
    have hc2 : MvPolynomial.pderiv 0 (P 1) = MvPolynomial.pderiv 1 (P 0) :=
      sub_eq_zero.mp (MvPolynomial.funext fun y ↦ (hcz y).2.2.trans (map_zero _).symm)
    have hPcomm : ∀ i j : Fin 3, MvPolynomial.pderiv i (P j) = MvPolynomial.pderiv j (P i) := by
      intro i j; fin_cases i <;> fin_cases j <;>
        first | rfl | exact hc0 | exact hc0.symm | exact hc1 | exact hc1.symm |
          exact hc2 | exact hc2.symm
    obtain ⟨q, hqdeg, hqd⟩ := exists_mvPoly_pderiv_eq hPdeg hPcomm
    refine ⟨fun x ↦ MvPolynomial.eval x.ofLp q,
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨q, hqdeg, fun _ ↦ rfl⟩,
      fun x ↦ PiLp.ext fun r ↦ ?_⟩
    rw [PaperLib.Analysis.PDE.spatialGrad_apply, partialDeriv_eval_mvPolynomial, hqd r, hPeval r x]
  · rintro ⟨χ, hχ, hΨχ⟩ x
    obtain ⟨q, _, hχq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hχ
    have hΨr : ∀ r : Fin 3,
        (fun y ↦ Ψ y r) = fun y ↦ MvPolynomial.eval y.ofLp (MvPolynomial.pderiv r q) :=
      fun r ↦ funext fun y ↦ by
        have hy := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u r) (hΨχ y)
        rw [PaperLib.Analysis.PDE.spatialGrad_apply] at hy
        rw [← hy, funext hχq, partialDeriv_eval_mvPolynomial]
    obtain ⟨e0, e1, e2⟩ := spatialCurl_eval_mvPolynomial hΨr x
    exact euclidean3_ext
      (e0.trans (by rw [MvPolynomial.pderiv_comm (1 : Fin 3) 2 q, sub_self, map_zero]; rfl))
      (e1.trans (by rw [MvPolynomial.pderiv_comm (2 : Fin 3) 0 q, sub_self, map_zero]; rfl))
      (e2.trans (by rw [MvPolynomial.pderiv_comm (0 : Fin 3) 1 q, sub_self, map_zero]; rfl))

private theorem pderiv_cross_cyclic {m : ℕ} {V : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i) (hiH : (V i).IsHomogeneous m)
    (hsum : MvPolynomial.X 0 * MvPolynomial.pderiv 0 (V i) +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 (V i) +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 (V i) =
      MvPolynomial.X i * MvPolynomial.pderiv i (V i) +
      MvPolynomial.X j * MvPolynomial.pderiv j (V i) +
      MvPolynomial.X k * MvPolynomial.pderiv k (V i))
    (hdiv : MvPolynomial.pderiv j (V j) + MvPolynomial.pderiv k (V k) =
      -MvPolynomial.pderiv i (V i)) :
    MvPolynomial.pderiv j (V i * MvPolynomial.X j - V j * MvPolynomial.X i) -
      MvPolynomial.pderiv k (V k * MvPolynomial.X i - V i * MvPolynomial.X k) =
      ((m + 2 : ℕ) : ℝ) • V i := by
  have heul := hiH.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, hsum, ← Nat.cast_smul_eq_nsmul ℝ] at heul
  simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_X_of_ne hki.symm]
  have hlin : (MvPolynomial.pderiv j (V i) * MvPolynomial.X j + V i * 1 -
      (MvPolynomial.pderiv j (V j) * MvPolynomial.X i + V j * 0)) -
      (MvPolynomial.pderiv k (V k) * MvPolynomial.X i + V k * 0 -
      (MvPolynomial.pderiv k (V i) * MvPolynomial.X k + V i * 1)) =
      (MvPolynomial.X i * MvPolynomial.pderiv i (V i) +
        MvPolynomial.X j * MvPolynomial.pderiv j (V i) +
        MvPolynomial.X k * MvPolynomial.pderiv k (V i)) -
        MvPolynomial.X i * (MvPolynomial.pderiv i (V i) +
          (MvPolynomial.pderiv j (V j) + MvPolynomial.pderiv k (V k))) +
        (2 : ℝ) • V i := by rw [two_smul]; ring
  rw [hlin, hdiv, add_neg_cancel, mul_zero, sub_zero, heul, ← add_smul]; push_cast; rfl

private theorem exists_mvPoly_curl3D_eq_of_isHomogeneous {m : ℕ}
    {V : Fin 3 → MvPolynomial (Fin 3) ℝ} (hH : ∀ i : Fin 3, (V i).IsHomogeneous m)
    (hdiv : MvPolynomial.pderiv 0 (V 0) + MvPolynomial.pderiv 1 (V 1) +
      MvPolynomial.pderiv 2 (V 2) = 0) :
    ∃ W : Fin 3 → MvPolynomial (Fin 3) ℝ,
      (∀ i : Fin 3, (W i).IsHomogeneous (m + 1)) ∧
      MvPolynomial.pderiv 1 (W 2) - MvPolynomial.pderiv 2 (W 1) = V 0 ∧
      MvPolynomial.pderiv 2 (W 0) - MvPolynomial.pderiv 0 (W 2) = V 1 ∧
      MvPolynomial.pderiv 0 (W 1) - MvPolynomial.pderiv 1 (W 0) = V 2 := by
  let c : ℝ := ((m + 2 : ℕ) : ℝ)⁻¹
  have hc : c * ((m + 2 : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (by omega : m + 2 ≠ 0))
  let U : Fin 3 → MvPolynomial (Fin 3) ℝ
    | 0 => V 1 * MvPolynomial.X 2 - V 2 * MvPolynomial.X 1
    | 1 => V 2 * MvPolynomial.X 0 - V 0 * MvPolynomial.X 2
    | 2 => V 0 * MvPolynomial.X 1 - V 1 * MvPolynomial.X 0
  have hUH : ∀ i : Fin 3, (U i).IsHomogeneous (m + 1) := fun i ↦ by
    fin_cases i <;>
      exact ((hH _).mul (MvPolynomial.isHomogeneous_X ℝ _)).sub
        ((hH _).mul (MvPolynomial.isHomogeneous_X ℝ _))
  refine ⟨fun i ↦ c • U i,
    fun i ↦ (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (m + 1)).smul_mem c (hUH i),
    ?_, ?_, ?_⟩
  · dsimp only [U]
    rw [(MvPolynomial.pderiv 1).map_smul, (MvPolynomial.pderiv 2).map_smul, ← smul_sub,
      pderiv_cross_cyclic 0 1 2 (by decide) (by decide) (hH 0) rfl
        (eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using hdiv)),
      smul_smul, hc, one_smul]
  · dsimp only [U]
    rw [(MvPolynomial.pderiv 2).map_smul, (MvPolynomial.pderiv 0).map_smul, ← smul_sub,
      pderiv_cross_cyclic 1 2 0 (by decide) (by decide) (hH 1) (by abel)
        (by have h1 : MvPolynomial.pderiv 1 (V 1) +
                (MvPolynomial.pderiv 2 (V 2) + MvPolynomial.pderiv 0 (V 0)) = 0 := by
              calc _ = MvPolynomial.pderiv 0 (V 0) + MvPolynomial.pderiv 1 (V 1) +
                       MvPolynomial.pderiv 2 (V 2) := by abel
                _ = 0 := hdiv
            exact eq_neg_of_add_eq_zero_right h1),
      smul_smul, hc, one_smul]
  · dsimp only [U]
    rw [(MvPolynomial.pderiv 0).map_smul, (MvPolynomial.pderiv 1).map_smul, ← smul_sub,
      pderiv_cross_cyclic 2 0 1 (by decide) (by decide) (hH 2) (by abel)
        (eq_neg_of_add_eq_zero_left hdiv),
      smul_smul, hc, one_smul]

/-- **3D Polynomial Stokes Exactness (Divergence–Curl)**: a 3D polynomial vector field `v` of
degree at most `k` is pointwise divergence-free if and only if it is the spatial curl `curl Ψ` of
a 3D polynomial vector potential `Ψ` of degree at most `k + 1`. -/
theorem spatialDiv_eq_zero_iff_exists_polyFunSubmodule_spatialCurl (k : ℕ)
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ r : Fin 3, (fun x ↦ v x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) k) :
    (∀ x, PaperLib.Analysis.PDE.spatialDiv v x = 0) ↔
      ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        (∀ r : Fin 3,
          (fun x ↦ Ψ x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) (k + 1)) ∧
        ∀ x, TauCeti.PDE.spatialCurl Ψ x = v x := by
  constructor
  · intro hdiv
    choose V hVdeg hVeval using fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mp (hv r)
    have hpdiv : MvPolynomial.pderiv 0 (V 0) + MvPolynomial.pderiv 1 (V 1) +
        MvPolynomial.pderiv 2 (V 2) = 0 :=
      MvPolynomial.funext fun y ↦ by
        have hx := hdiv (WithLp.toLp 2 y)
        rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_three, funext (hVeval 0),
          funext (hVeval 1), funext (hVeval 2), partialDeriv_eval_mvPolynomial,
          partialDeriv_eval_mvPolynomial, partialDeriv_eval_mvPolynomial] at hx
        simpa [add_assoc] using hx
    have hhom : ∀ m : ℕ, ∃ Wm : Fin 3 → MvPolynomial (Fin 3) ℝ,
        (∀ r : Fin 3, (Wm r).IsHomogeneous (m + 1)) ∧
        MvPolynomial.pderiv 1 (Wm 2) - MvPolynomial.pderiv 2 (Wm 1) =
          MvPolynomial.homogeneousComponent m (V 0) ∧
        MvPolynomial.pderiv 2 (Wm 0) - MvPolynomial.pderiv 0 (Wm 2) =
          MvPolynomial.homogeneousComponent m (V 1) ∧
        MvPolynomial.pderiv 0 (Wm 1) - MvPolynomial.pderiv 1 (Wm 0) =
          MvPolynomial.homogeneousComponent m (V 2) := fun m ↦ by
      refine exists_mvPoly_curl3D_eq_of_isHomogeneous
        (fun r ↦ MvPolynomial.homogeneousComponent_isHomogeneous m (V r)) ?_
      cases m with
      | zero =>
          rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C,
            MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C,
            MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C, add_zero, add_zero]
      | succ _ =>
          rw [pderiv_homogeneousComponent_succ, pderiv_homogeneousComponent_succ,
            pderiv_homogeneousComponent_succ, ← map_add, ← map_add, hpdiv, map_zero]
    choose Wm hWmH hWm0 hWm1 hWm2 using hhom
    let W : Fin 3 → MvPolynomial (Fin 3) ℝ := fun r ↦ ∑ m ∈ Finset.range (k + 1), Wm m r
    have hWdeg : ∀ r : Fin 3, W r ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k + 1) :=
      fun r ↦ Submodule.sum_mem _ fun m hm ↦
        MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree
          (Fin 3) ℝ (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) (hWmH m r)
    let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 fun r ↦ MvPolynomial.eval x.ofLp (W r)
    have hΨr : ∀ r : Fin 3, (fun y ↦ Ψ y r) = fun y ↦ MvPolynomial.eval y.ofLp (W r) := fun _ ↦ rfl
    refine ⟨Ψ, fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨W r, hWdeg r, fun _ ↦ rfl⟩,
      fun x ↦ ?_⟩
    obtain ⟨hc0, hc1, hc2⟩ := spatialCurl_eval_mvPolynomial hΨr x
    have hsum : ∀ (a b c : Fin 3),
        (∀ m, MvPolynomial.pderiv a (Wm m b) - MvPolynomial.pderiv b (Wm m a) =
          MvPolynomial.homogeneousComponent m (V c)) →
        MvPolynomial.pderiv a (W b) - MvPolynomial.pderiv b (W a) = V c := fun a b c hm ↦ by
      dsimp only [W]; rw [map_sum, map_sum, ← Finset.sum_sub_distrib]; simp_rw [hm]
      exact sum_range_homogeneousComponent_of_mem_restrictTotalDegree (hVdeg c)
    exact euclidean3_ext (by rw [hc0, hsum 1 2 0 hWm0, hVeval 0 x])
      (by rw [hc1, hsum 2 0 1 hWm1, hVeval 1 x]) (by rw [hc2, hsum 0 1 2 hWm2, hVeval 2 x])
  · rintro ⟨Ψ, hΨ, hvΨ⟩ x
    choose W _ hWeval using fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mp (hΨ r)
    have hΨr : ∀ r : Fin 3, (fun y ↦ Ψ y r) = fun y ↦ MvPolynomial.eval y.ofLp (W r) :=
      fun r ↦ funext (hWeval r)
    have h0 : (fun y ↦ v y 0) = fun y ↦ MvPolynomial.eval y.ofLp
        (MvPolynomial.pderiv 1 (W 2) - MvPolynomial.pderiv 2 (W 1)) :=
      funext fun y ↦ (congrArg (fun u ↦ u 0) (hvΨ y)).symm.trans
        (spatialCurl_eval_mvPolynomial hΨr y).1
    have h1 : (fun y ↦ v y 1) = fun y ↦ MvPolynomial.eval y.ofLp
        (MvPolynomial.pderiv 2 (W 0) - MvPolynomial.pderiv 0 (W 2)) :=
      funext fun y ↦ (congrArg (fun u ↦ u 1) (hvΨ y)).symm.trans
        (spatialCurl_eval_mvPolynomial hΨr y).2.1
    have h2 : (fun y ↦ v y 2) = fun y ↦ MvPolynomial.eval y.ofLp
        (MvPolynomial.pderiv 0 (W 1) - MvPolynomial.pderiv 1 (W 0)) :=
      funext fun y ↦ (congrArg (fun u ↦ u 2) (hvΨ y)).symm.trans
        (spatialCurl_eval_mvPolynomial hΨr y).2.2
    rw [PaperLib.Analysis.PDE.spatialDiv_apply, Fin.sum_univ_three, h0, h1, h2,
      partialDeriv_eval_mvPolynomial, partialDeriv_eval_mvPolynomial,
      partialDeriv_eval_mvPolynomial, ← map_add, ← map_add]
    have hzero : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (W 2) - MvPolynomial.pderiv 2 (W 1)) +
        MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (W 0) - MvPolynomial.pderiv 0 (W 2)) +
        MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 (W 1) - MvPolynomial.pderiv 1 (W 0)) = 0 := by
      simp only [map_sub]
      rw [MvPolynomial.pderiv_comm (0 : Fin 3) 1 (W 2),
        MvPolynomial.pderiv_comm (0 : Fin 3) 2 (W 1),
        MvPolynomial.pderiv_comm (1 : Fin 3) 2 (W 0)]; abel
    rw [hzero, map_zero]

end PolynomialStokesExactness

/-! ### 3. Surjectivity of Polynomial Divergence in Dimension `d ≥ 1` -/

section PolynomialDivSurjectivity

private theorem exists_mvPoly_div_eq_of_isHomogeneous {d m : ℕ} (hd : 1 ≤ d)
    {Q : MvPolynomial (Fin d) ℝ} (hH : Q.IsHomogeneous m) :
    ∃ V : Fin d → MvPolynomial (Fin d) ℝ,
      (∀ r : Fin d, (V r).IsHomogeneous (m + 1)) ∧
      ∑ r : Fin d, MvPolynomial.pderiv r (V r) = Q := by
  let c : ℝ := ((d + m : ℕ) : ℝ)⁻¹
  have hc : c * ((d + m : ℕ) : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (by omega : d + m ≠ 0))
  refine ⟨fun r ↦ c • (MvPolynomial.X r * Q), fun r ↦ ?_, ?_⟩
  · have hXr : (MvPolynomial.X r * Q).IsHomogeneous (m + 1) := by
      simpa only [Nat.add_comm 1 m] using (MvPolynomial.isHomogeneous_X ℝ r).mul hH
    exact (MvPolynomial.homogeneousSubmodule (Fin d) ℝ (m + 1)).smul_mem c hXr
  · have hterm : ∀ r : Fin d, MvPolynomial.pderiv r (c • (MvPolynomial.X r * Q)) =
        c • (Q + MvPolynomial.X r * MvPolynomial.pderiv r Q) := fun r ↦ by
      rw [(MvPolynomial.pderiv r).map_smul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
        one_mul]
    simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hH.sum_X_mul_pderiv, ← add_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, hc, one_smul]

/-- **Surjectivity of Polynomial Divergence**: for any dimension `d ≥ 1`, degree `k : ℕ`, and
scalar polynomial `q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k`, there exists a
polynomial vector field `v` on `ℝ^d` of degree at most `k + 1` satisfying
`PaperLib.Analysis.PDE.spatialDiv v x = q x` everywhere on `ℝ^d`. -/
theorem exists_polyFunSubmodule_spatialDiv_eq {d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∃ v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ r : Fin d,
        (fun x ↦ v x r) ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) (k + 1)) ∧
      ∀ x, PaperLib.Analysis.PDE.spatialDiv v x = q x := by
  obtain ⟨Q, hQdeg, hQeval⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hq
  have hhom : ∀ m : ℕ, ∃ Vm : Fin d → MvPolynomial (Fin d) ℝ,
      (∀ r : Fin d, (Vm r).IsHomogeneous (m + 1)) ∧
      ∑ r : Fin d, MvPolynomial.pderiv r (Vm r) = MvPolynomial.homogeneousComponent m Q :=
    fun m ↦ exists_mvPoly_div_eq_of_isHomogeneous hd
      (MvPolynomial.homogeneousComponent_isHomogeneous m Q)
  choose Vm hVmH hVmDiv using hhom
  let V : Fin d → MvPolynomial (Fin d) ℝ := fun r ↦ ∑ m ∈ Finset.range (k + 1), Vm m r
  have hVdeg : ∀ r : Fin d, V r ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1) :=
    fun r ↦ Submodule.sum_mem _ fun m hm ↦
      MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree
        (Fin d) ℝ (Nat.succ_le_of_lt (Finset.mem_range.mp hm)) (hVmH m r)
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun r ↦ MvPolynomial.eval x.ofLp (V r)
  refine ⟨v, fun r ↦ Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨V r, hVdeg r, fun _ ↦ rfl⟩,
    fun x ↦ ?_⟩
  have hvr : ∀ r : Fin d, (fun y ↦ v y r) = fun y ↦ MvPolynomial.eval y.ofLp (V r) := fun _ ↦ rfl
  rw [PaperLib.Analysis.PDE.spatialDiv_apply]
  simp_rw [hvr, partialDeriv_eval_mvPolynomial, ← map_sum]
  have hsum : (∑ r : Fin d, MvPolynomial.pderiv r (V r)) = Q := by
    dsimp only [V]; simp_rw [map_sum]; rw [Finset.sum_comm]; simp_rw [hVmDiv]
    exact sum_range_homogeneousComponent_of_mem_restrictTotalDegree hQdeg
  rw [hsum, hQeval x]

/-- **Sharpness of `1 ≤ d` in `exists_polyFunSubmodule_spatialDiv_eq`**: in dimension `d = 0`, no
vector field has nonzero divergence, even though nonzero constants lie in
`Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 0)) k`. -/
theorem not_exists_spatialDiv_eq_const_fin_zero {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0),
        ∀ x, PaperLib.Analysis.PDE.spatialDiv v x = c := by
  rintro ⟨v, hv⟩; have h0 := hv 0
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, Finset.univ_eq_empty, Finset.sum_empty] at h0
  exact hc h0.symm

end PolynomialDivSurjectivity

end FiniteElement

end
