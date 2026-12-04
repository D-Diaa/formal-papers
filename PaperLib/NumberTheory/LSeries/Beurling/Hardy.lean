module

public import PaperLib.NumberTheory.LSeries.Beurling.Defs
public import PaperLib.NumberTheory.LSeries.Beurling.Primes
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Beurling Hardy Spaces and Helson's Conjecture

This module develops Beurling Dirichlet polynomials, multiplicative Dirichlet convolution over
$\mathbb{N}_P$, Besicovitch vertical mean-power norms, the Hilbert--Hardy space $\mathcal{H}_P^2$
and bounded Hardy space $\mathcal{H}_P^\infty$, outer (cyclic) elements, Beurling character twists,
Besicovitch $L^2$ and $L^4$ mean-value identities, multiplicative Cauchy--Schwarz inequalities,
invertible outerness criteria, and Helson's zero-free conjecture on half-planes of pointwise
convergence.

## Main declarations

- `PaperLib.Beurling.evalDirichletPoly`, `PaperLib.Beurling.deltaOne`, `PaperLib.Beurling.mulConv`,
  `PaperLib.Beurling.finite_mulFiber`,
  `PaperLib.Beurling.mulConv_eq_sum`, `PaperLib.Beurling.mulConv_comm`,
  `PaperLib.Beurling.mulConv_assoc`,
  `PaperLib.Beurling.mulConvPoly`, `PaperLib.Beurling.evalDirichletPoly_mulConvPoly`,
  `PaperLib.Beurling.besicovitchMeanPow`
- `PaperLib.Beurling.HardyH2`, `PaperLib.Beurling.MemHardyH2`,
  `PaperLib.Beurling.norm_toHardyH2_sq`,
  `PaperLib.Beurling.memHardyH2_mulConv_finsupp`,
  `PaperLib.Beurling.norm_mulConv_finsupp_toHardyH2_le`,
  `PaperLib.Beurling.seqCoeff`, `PaperLib.Beurling.MemHardyHInf`,
  `PaperLib.Beurling.memHardyHInf_finsupp`, `PaperLib.Beurling.IsOuter`,
  `PaperLib.Beurling.not_isOuter_zero`, `PaperLib.Beurling.isOuter_of_dense_finsupp`,
  `PaperLib.Beurling.extendChar`,
  `PaperLib.Beurling.eq_extendChar`, `PaperLib.Beurling.twistCoeff`
- `PaperLib.Beurling.tendsto_besicovitchMeanPow_two`,
  `PaperLib.Beurling.tendsto_besicovitchMeanPow_four`,
  `PaperLib.Beurling.memHardyH2_mulConv_of_norm_sq`,
  `PaperLib.Beurling.tsum_norm_mulConv_sq_le_of_norm`,
  `PaperLib.Beurling.memHardyH2_mulConv_of_sq`, `PaperLib.Beurling.tsum_norm_mulConv_sq_le`,
  `PaperLib.Beurling.isOuter_of_mulConv_eq_deltaOne`, `PaperLib.Beurling.isOuter_deltaOne`
- `PaperLib.Beurling.HelsonPropertyFor`, `PaperLib.Beurling.HelsonConjecture`,
  `PaperLib.Beurling.HelsonConjecture.helsonPropertyFor`,
  `PaperLib.Beurling.genDirichletSum_deltaOne_ne_zero`
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology ENNReal NNReal ComplexConjugate

namespace PaperLib.Beurling

/-! ### 1. Dirichlet Polynomials, Multiplicative Convolution, and Besicovitch Norms -/

private lemma ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x : ℝ) : ℂ) ^ (-s) = Complex.exp (-(Real.log x : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le, mul_neg, neg_mul]

/-- Evaluation $D_c(s) = \sum_{\nu \in \mathrm{supp}(c)} c(\nu) \nu^{-s}$ of a finitely supported
Beurling Dirichlet polynomial $c : \mathbb{N}_P \to_0 \mathbb{C}$ at $s \in \mathbb{C}$. -/
noncomputable def evalDirichletPoly (P : Set ℝ) (c : integers P →₀ ℂ) (s : ℂ) : ℂ :=
  c.sum fun ν z ↦ z * ((ν : ℝ) : ℂ) ^ (-s)

/-- Definitional unfolding of `PaperLib.Beurling.evalDirichletPoly`. -/
theorem evalDirichletPoly_def (P : Set ℝ) (c : integers P →₀ ℂ) (s : ℂ) :
    evalDirichletPoly P c s = c.sum fun ν z ↦ z * ((ν : ℝ) : ℂ) ^ (-s) := by rfl

@[simp, grind =]
theorem evalDirichletPoly_zero (P : Set ℝ) (s : ℂ) : evalDirichletPoly P 0 s = 0 := by
  simp [evalDirichletPoly_def]

/-- Additivity of `PaperLib.Beurling.evalDirichletPoly` in the coefficient polynomial. -/
theorem evalDirichletPoly_add (P : Set ℝ) (c d : integers P →₀ ℂ) (s : ℂ) :
    evalDirichletPoly P (c + d) s = evalDirichletPoly P c s + evalDirichletPoly P d s :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Complex scalar linearity of `PaperLib.Beurling.evalDirichletPoly`. -/
theorem evalDirichletPoly_smul (P : Set ℝ) (w : ℂ) (c : integers P →₀ ℂ) (s : ℂ) :
    evalDirichletPoly P (w • c) s = w * evalDirichletPoly P c s := by
  rw [evalDirichletPoly_def, evalDirichletPoly_def, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

@[simp, grind =]
theorem evalDirichletPoly_single (P : Set ℝ) (ν : integers P) (z s : ℂ) :
    evalDirichletPoly P (Finsupp.single ν z) s = z * ((ν : ℝ) : ℂ) ^ (-s) :=
  Finsupp.sum_single_index (zero_mul _)

/-- The multiplicative identity $\delta_1 : \mathbb{N}_P \to \mathbb{C}$ for Dirichlet convolution,
supported at $1 \in \mathbb{N}_P$. -/
noncomputable def deltaOne (P : Set ℝ) (ν : integers P) : ℂ :=
  have := Classical.propDecidable (ν = 1); if ν = 1 then 1 else 0

/-- Definitional unfolding of `PaperLib.Beurling.deltaOne`. -/
theorem deltaOne_def (P : Set ℝ) (ν : integers P) :
    deltaOne P ν = (have := Classical.propDecidable (ν = 1); if ν = 1 then 1 else 0) := by rfl

@[simp, grind =]
theorem deltaOne_one (P : Set ℝ) : deltaOne P 1 = 1 := by simp [deltaOne_def]

/-- Off the multiplicative unit $1 \in \mathbb{N}_P$, `PaperLib.Beurling.deltaOne` vanishes. -/
theorem deltaOne_of_ne_one {P : Set ℝ} {ν : integers P} (h : ν ≠ 1) : deltaOne P ν = 0 := by
  simp [deltaOne_def, h]

private lemma deltaOne_eq_single (P : Set ℝ) :
    deltaOne P = ⇑(Finsupp.single (1 : integers P) (1 : ℂ)) := by
  classical ext ν; by_cases h : ν = 1
  · subst h; simp
  · rw [deltaOne_of_ne_one h, Finsupp.single_eq_of_ne h]

/-- Multiplicative Dirichlet convolution $(a \star b)(\nu) = \sum_{u v = \nu} a(u) b(v)$ on
$\mathbb{N}_P$. -/
noncomputable def mulConv (P : Set ℝ) (a b : integers P → ℂ) (ν : integers P) : ℂ :=
  ∑' uv : {uv : integers P × integers P // uv.1 * uv.2 = ν}, a uv.1.1 * b uv.1.2

/-- Definitional unfolding of `PaperLib.Beurling.mulConv`. -/
theorem mulConv_def (P : Set ℝ) (a b : integers P → ℂ) (ν : integers P) :
    mulConv P a b ν =
      ∑' uv : {uv : integers P × integers P // uv.1 * uv.2 = ν}, a uv.1.1 * b uv.1.2 := by rfl

private theorem finite_integers_le {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    {μ : integers P | (μ : ℝ) ≤ x}.Finite :=
  ((finite_integers_inter_Iic hP x).preimage Subtype.val_injective.injOn).subset
    fun μ hμ ↦ ⟨μ.2, hμ⟩

private noncomputable def iicFinset {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    Finset (integers P) := (finite_integers_le hP x).toFinset

private lemma mem_iicFinset_iff {P : Set ℝ} {hP : IsPrimeSet P} {x : ℝ} {μ : integers P} :
    μ ∈ iicFinset hP x ↔ (μ : ℝ) ≤ x := (finite_integers_le hP x).mem_toFinset

private lemma divisor_le_of_mul_eq {P : Set ℝ} (hP : IsPrimeSet P) {u v ν : integers P}
    (h : u * v = ν) : (u : ℝ) ≤ (ν : ℝ) ∧ (v : ℝ) ≤ (ν : ℝ) := by
  have hval : (u : ℝ) * (v : ℝ) = (ν : ℝ) := congrArg Subtype.val h
  have hu1 := hP.one_le_of_mem_integers u.2; have hv1 := hP.one_le_of_mem_integers v.2
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans hu1) hv1).trans_eq hval,
    (le_mul_of_one_le_left (zero_le_one.trans hv1) hu1).trans_eq hval⟩

/-- For any Beurling prime set $P$ and $\nu \in \mathbb{N}_P$, the divisor fiber
$\{(u, v) \in \mathbb{N}_P^2 : u v = \nu\}$ is finite. -/
theorem finite_mulFiber {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) :
    {uv : integers P × integers P | uv.1 * uv.2 = ν}.Finite := by
  refine ((iicFinset hP ν.1 ×ˢ iicFinset hP ν.1).finite_toSet).subset fun uv huv ↦ ?_
  obtain ⟨hu, hv⟩ := divisor_le_of_mul_eq hP huv
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨mem_iicFinset_iff.mpr hu, mem_iicFinset_iff.mpr hv⟩)

/-- Finite-sum evaluation of `PaperLib.Beurling.mulConv` over `(finite_mulFiber hP ν).toFinset`. -/
theorem mulConv_eq_sum {P : Set ℝ} (hP : IsPrimeSet P) (a b : integers P → ℂ) (ν : integers P) :
    mulConv P a b ν = ∑ uv ∈ (finite_mulFiber hP ν).toFinset, a uv.1 * b uv.2 := by
  let hf := finite_mulFiber hP ν
  have : Fintype {uv : integers P × integers P // uv.1 * uv.2 = ν} := hf.fintype
  rw [mulConv_def, tsum_fintype]
  exact (Finset.sum_bij (fun uv huv ↦ ⟨uv, hf.mem_toFinset.mp huv⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x _ ↦ ⟨x.1, hf.mem_toFinset.mpr x.2, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma mulConv_eq_sum_filter_product {P : Set ℝ} [DecidableEq (integers P)]
    (hP : IsPrimeSet P) (a b : integers P → ℂ) {ν : integers P} {x : ℝ}
    {F : Finset (integers P)} (hν : (ν : ℝ) ≤ x) (hF : iicFinset hP x ⊆ F) :
    mulConv P a b ν = ∑ u ∈ F, ∑ v ∈ F, if u * v = ν then a u * b v else 0 := by
  rw [mulConv_eq_sum hP]
  have hfilter : (finite_mulFiber hP ν).toFinset = (F ×ˢ F).filter (fun uv ↦ uv.1 * uv.2 = ν) := by
    ext uv; simp only [(finite_mulFiber hP ν).mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_product]
    exact ⟨fun hmul ↦ ⟨⟨hF (mem_iicFinset_iff.mpr ((divisor_le_of_mul_eq hP hmul).1.trans hν)),
      hF (mem_iicFinset_iff.mpr ((divisor_le_of_mul_eq hP hmul).2.trans hν))⟩, hmul⟩, And.right⟩
  rw [hfilter, Finset.sum_filter, Finset.sum_product]

/-- Commutativity of multiplicative Dirichlet convolution. -/
theorem mulConv_comm (P : Set ℝ) (a b : integers P → ℂ) : mulConv P a b = mulConv P b a := by
  ext ν; rw [mulConv_def, mulConv_def]
  let e : {uv : integers P × integers P // uv.1 * uv.2 = ν} ≃
      {uv : integers P × integers P // uv.1 * uv.2 = ν} :=
    { toFun := fun uv ↦ ⟨uv.1.swap, (mul_comm uv.1.2 uv.1.1).trans uv.2⟩
      invFun := fun uv ↦ ⟨uv.1.swap, (mul_comm uv.1.2 uv.1.1).trans uv.2⟩
      left_inv := fun uv ↦ Subtype.ext (Prod.swap_swap uv.1)
      right_inv := fun uv ↦ Subtype.ext (Prod.swap_swap uv.1) }
  rw [← e.tsum_eq]; exact tsum_congr fun uv ↦ mul_comm (a uv.1.2) (b uv.1.1)

private lemma mulConv_triple_eq {P : Set ℝ} [DecidableEq (integers P)] (hP : IsPrimeSet P)
    (a b c : integers P → ℂ) (ν : integers P) :
    mulConv P (mulConv P a b) c ν =
      ∑ u ∈ iicFinset hP ν.1, ∑ v ∈ iicFinset hP ν.1, ∑ w ∈ iicFinset hP ν.1,
        if u * v * w = ν then a u * b v * c w else 0 := by
  let F := iicFinset hP ν.1
  rw [mulConv_eq_sum_filter_product hP (mulConv P a b) c le_rfl Finset.Subset.rfl]
  trans ∑ x ∈ F, ∑ w ∈ F, ∑ u ∈ F, ∑ v ∈ F,
      if x * w = ν ∧ u * v = x then a u * b v * c w else 0
  · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mulConv_eq_sum_filter_product hP a b (mem_iicFinset_iff.mp hx) Finset.Subset.rfl]
    by_cases hxw : x * w = ν
    · simp only [hxw, ↓reduceIte, true_and, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp [hxw]
  · trans ∑ u ∈ F, ∑ v ∈ F, ∑ w ∈ F, ∑ x ∈ F,
        if x * w = ν ∧ u * v = x then a u * b v * c w else 0
    · rw [Finset.sum_comm]
      trans ∑ w ∈ F, ∑ u ∈ F, ∑ v ∈ F, ∑ x ∈ F,
          if x * w = ν ∧ u * v = x then a u * b v * c w else 0
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huvw : u * v * w = ν
      · rw [Finset.sum_eq_single (u * v)]
        · simp [huvw]
        · intro _ _ hxne; simp [Ne.symm hxne]
        · exact fun hnot ↦ absurd (mem_iicFinset_iff.mpr (divisor_le_of_mul_eq hP huvw).1) hnot
      · simp only [huvw, ↓reduceIte]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        split_ifs with h
        · exact absurd (h.2 ▸ h.1) huvw
        · rfl

/-- Associativity of multiplicative Dirichlet convolution for any Beurling prime set $P$. -/
theorem mulConv_assoc {P : Set ℝ} (hP : IsPrimeSet P) (a b c : integers P → ℂ) :
    mulConv P (mulConv P a b) c = mulConv P a (mulConv P b c) := by
  classical
  ext ν
  rw [mulConv_comm P a (mulConv P b c), mulConv_comm P b c, mulConv_triple_eq hP a b c ν,
    mulConv_triple_eq hP c b a ν]
  let F := iicFinset hP ν.1
  trans ∑ v ∈ F, ∑ w ∈ F, ∑ u ∈ F, if u * v * w = ν then a u * b v * c w else 0
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun u _ ↦ ?_
    have hm : u * v * w = w * v * u := by ac_rfl
    rw [hm]; split_ifs <;> ring

@[simp, grind =]
theorem mulConv_deltaOne_right (P : Set ℝ) (a : integers P → ℂ) :
    mulConv P a (deltaOne P) = a := by
  ext ν; rw [mulConv_def, tsum_eq_single ⟨(ν, 1), mul_one ν⟩]
  · simp
  · intro uv huv
    have hne1 : uv.1.2 ≠ 1 := fun h1 ↦ huv <| Subtype.ext <| Prod.ext
      (by have h := uv.2; rw [h1, mul_one] at h; exact h) h1
    rw [deltaOne_of_ne_one hne1, mul_zero]

@[simp, grind =]
theorem mulConv_deltaOne_left (P : Set ℝ) (a : integers P → ℂ) :
    mulConv P (deltaOne P) a = a := by rw [mulConv_comm, mulConv_deltaOne_right]

/-- Right distributivity of `PaperLib.Beurling.mulConv` over addition. -/
theorem mulConv_add {P : Set ℝ} (hP : IsPrimeSet P) (a b c : integers P → ℂ) :
    mulConv P a (b + c) = mulConv P a b + mulConv P a c := by
  ext ν; simp only [Pi.add_apply, mulConv_eq_sum hP, mul_add, Finset.sum_add_distrib]

/-- Left distributivity of `PaperLib.Beurling.mulConv` over addition. -/
theorem add_mulConv {P : Set ℝ} (hP : IsPrimeSet P) (a b c : integers P → ℂ) :
    mulConv P (a + b) c = mulConv P a c + mulConv P b c := by
  ext ν; simp only [Pi.add_apply, mulConv_eq_sum hP, add_mul, Finset.sum_add_distrib]

private lemma zero_mulConv (P : Set ℝ) (a : integers P → ℂ) : mulConv P 0 a = 0 := by
  ext ν; simp [mulConv_def]

private lemma mulConv_sub {P : Set ℝ} (hP : IsPrimeSet P) (a b c : integers P → ℂ) :
    mulConv P a (b - c) = mulConv P a b - mulConv P a c := by
  ext ν; simp only [Pi.sub_apply, mulConv_eq_sum hP, mul_sub, Finset.sum_sub_distrib]

private lemma sub_mulConv {P : Set ℝ} (hP : IsPrimeSet P) (a b c : integers P → ℂ) :
    mulConv P (a - b) c = mulConv P a c - mulConv P b c := by
  ext ν; simp only [Pi.sub_apply, mulConv_eq_sum hP, sub_mul, Finset.sum_sub_distrib]

/-- Finitely supported multiplicative Dirichlet convolution on `integers P →₀ ℂ`. -/
noncomputable def mulConvPoly (P : Set ℝ) (c d : integers P →₀ ℂ) : integers P →₀ ℂ :=
  c.sum fun u z₁ ↦ d.sum fun v z₂ ↦ Finsupp.single (u * v) (z₁ * z₂)

/-- Definitional unfolding of `PaperLib.Beurling.mulConvPoly`. -/
theorem mulConvPoly_def (P : Set ℝ) (c d : integers P →₀ ℂ) :
    mulConvPoly P c d =
      c.sum fun u z₁ ↦ d.sum fun v z₂ ↦ Finsupp.single (u * v) (z₁ * z₂) := by rfl

@[simp]
theorem coe_mulConvPoly (P : Set ℝ) (c d : integers P →₀ ℂ) :
    (mulConvPoly P c d : integers P → ℂ) = mulConv P c d := by
  classical
  ext ν; rw [mulConvPoly_def, Finsupp.sum_apply, Finsupp.sum]
  trans ∑ u ∈ c.support, ∑ v ∈ d.support, if u * v = ν then c u * d v else 0
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u * v = ν
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]
  · let S := (c.support ×ˢ d.support).subtype fun uv ↦ uv.1 * uv.2 = ν
    rw [mulConv_def, tsum_eq_sum (s := S) fun uv huv ↦ by
      simp only [S, Finset.mem_subtype, Finset.mem_product, Finsupp.mem_support_iff,
        not_and_or, not_not] at huv
      rcases huv with hu | hv
      · rw [hu, zero_mul]
      · rw [hv, mul_zero]]
    rw [← Finset.sum_product', ← Finset.sum_filter]
    exact (Finset.sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hx, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun uv huv ↦ ⟨⟨uv, (Finset.mem_filter.mp huv).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp huv).1, rfl⟩) (fun _ _ ↦ rfl)).symm

/-- Evaluation of `PaperLib.Beurling.mulConvPoly` multiplies Dirichlet polynomial values. -/
theorem evalDirichletPoly_mulConvPoly {P : Set ℝ} (hP : IsPrimeSet P)
    (c d : integers P →₀ ℂ) (s : ℂ) :
    evalDirichletPoly P (mulConvPoly P c d) s =
      evalDirichletPoly P c s * evalDirichletPoly P d s := by
  have hpow : ∀ u v : integers P,
      (((u * v : integers P) : ℝ) : ℂ) ^ (-s) =
        ((u : ℝ) : ℂ) ^ (-s) * ((v : ℝ) : ℂ) ^ (-s) := fun u v ↦ by
    have hu := hP.pos_of_mem_integers u.2; have hv := hP.pos_of_mem_integers v.2
    rw [Submonoid.coe_mul, ofReal_cpow_neg (mul_pos hu hv), ofReal_cpow_neg hu,
      ofReal_cpow_neg hv, Real.log_mul hu.ne' hv.ne', Complex.ofReal_add, ← Complex.exp_add]
    congr 1; ring
  rw [mulConvPoly_def, evalDirichletPoly_def,
    Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ x y ↦ add_mul x y _)]
  trans c.sum fun u z₁ ↦ d.sum fun v z₂ ↦
      (z₁ * ((u : ℝ) : ℂ) ^ (-s)) * (z₂ * ((v : ℝ) : ℂ) ^ (-s))
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only; rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ x y ↦ add_mul x y _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only; rw [Finsupp.sum_single_index (zero_mul _), hpow u v]; ring
  · simp only [evalDirichletPoly_def, Finsupp.sum, Finset.sum_mul_sum]

/-- Vertical Besicovitch mean $p$-th power
$\frac{1}{2T} \int_{-T}^T \lvert D_c(i t) \rvert^p\,dt$ of a Beurling Dirichlet polynomial. -/
noncomputable def besicovitchMeanPow (P : Set ℝ) (c : integers P →₀ ℂ) (p : ℝ) (T : ℝ) : ℝ :=
  (2 * T)⁻¹ * ∫ t in (-T)..T, ‖evalDirichletPoly P c ((t : ℂ) * I)‖ ^ p

/-- Definitional unfolding of `PaperLib.Beurling.besicovitchMeanPow`. -/
theorem besicovitchMeanPow_def (P : Set ℝ) (c : integers P →₀ ℂ) (p : ℝ) (T : ℝ) :
    besicovitchMeanPow P c p T =
      (2 * T)⁻¹ * ∫ t in (-T)..T, ‖evalDirichletPoly P c ((t : ℂ) * I)‖ ^ p := by rfl

/-! ### 2. Hardy Spaces $\mathcal{H}_P^2$ and $\mathcal{H}_P^\infty$, Outer Elements, and Twists -/

/-- The Beurling Hilbert--Hardy space $\mathcal{H}_P^2 = \ell^2(\mathbb{N}_P, \mathbb{C})$. -/
noncomputable abbrev HardyH2 (P : Set ℝ) := lp (fun _ : integers P ↦ ℂ) 2

/-- Square-summability membership predicate $a \in \mathcal{H}_P^2$ on $\mathbb{N}_P \to
\mathbb{C}$. -/
def MemHardyH2 (P : Set ℝ) (a : integers P → ℂ) : Prop := Memℓp a 2

/-- Definitional unfolding of `PaperLib.Beurling.MemHardyH2`. -/
theorem memHardyH2_def (P : Set ℝ) (a : integers P → ℂ) : MemHardyH2 P a ↔ Memℓp a 2 := Iff.rfl

@[simp, grind =]
theorem memHardyH2_iff_summable_sq {P : Set ℝ} {a : integers P → ℂ} :
    MemHardyH2 P a ↔ Summable (fun ν : integers P ↦ ‖a ν‖ ^ 2) := by
  rw [memHardyH2_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]; simp

/-- Bundled element of `PaperLib.Beurling.HardyH2 P` attached to `ha : MemHardyH2 P a`. -/
def MemHardyH2.toHardyH2 {P : Set ℝ} {a : integers P → ℂ} (ha : MemHardyH2 P a) : HardyH2 P :=
  ⟨a, ha⟩

@[simp]
theorem MemHardyH2.coe_toHardyH2 {P : Set ℝ} {a : integers P → ℂ} (ha : MemHardyH2 P a) :
    (ha.toHardyH2 : integers P → ℂ) = a := by rfl

/-- Squared $\mathcal{H}_P^2$ norm identity $\|a\|_{\mathcal{H}_P^2}^2 = \sum_{\nu \in
\mathbb{N}_P} |a(\nu)|^2$. -/
theorem norm_toHardyH2_sq {P : Set ℝ} {a : integers P → ℂ} (ha : MemHardyH2 P a) :
    ‖ha.toHardyH2‖ ^ 2 = ∑' ν : integers P, ‖a ν‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ha.toHardyH2

/-- Norm formula $\|a\|_{\mathcal{H}_P^2} = \sqrt{\sum_{\nu \in \mathbb{N}_P} |a(\nu)|^2}$. -/
theorem norm_toHardyH2 {P : Set ℝ} {a : integers P → ℂ} (ha : MemHardyH2 P a) :
    ‖ha.toHardyH2‖ = Real.sqrt (∑' ν : integers P, ‖a ν‖ ^ 2) := by
  rw [← norm_toHardyH2_sq ha, Real.sqrt_sq (norm_nonneg _)]

/-- Every finitely supported Beurling Dirichlet polynomial belongs to $\mathcal{H}_P^2$. -/
theorem memHardyH2_finsupp (P : Set ℝ) (c : integers P →₀ ℂ) : MemHardyH2 P c :=
  memHardyH2_iff_summable_sq.mpr <| summable_of_ne_finset_zero (s := c.support) fun _ hν ↦ by
    simp [Finsupp.notMem_support_iff.mp hν]

/-- The multiplicative identity $\delta_1$ belongs to $\mathcal{H}_P^2$. -/
theorem memHardyH2_deltaOne (P : Set ℝ) : MemHardyH2 P (deltaOne P) := by
  rw [deltaOne_eq_single]; exact memHardyH2_finsupp P _

/-- For any nonempty Beurling prime set $P$, the constant-$1$ coefficient family does not belong
to $\mathcal{H}_P^2$. -/
theorem not_memHardyH2_const_one {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) :
    ¬ MemHardyH2 P (fun _ ↦ 1) := by
  rw [memHardyH2_iff_summable_sq]; simp only [norm_one, one_pow]
  have : Infinite (integers P) := (infinite_integers hP hne).to_subtype
  exact fun hsum ↦ Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one hsum)

private lemma memHardyH2_mulConv_single {P : Set ℝ} (hP : IsPrimeSet P) {a : integers P → ℂ}
    (ha : MemHardyH2 P a) (v : integers P) (z : ℂ) :
    MemHardyH2 P (mulConv P a (Finsupp.single v z)) ∧
      (∑' ν : integers P, ‖mulConv P a (Finsupp.single v z) ν‖ ^ 2) =
        ‖z‖ ^ 2 * ‖ha.toHardyH2‖ ^ 2 := by
  classical
  have hinj : Function.Injective (fun u : integers P ↦ u * v) := fun _ _ h ↦
    Subtype.ext (mul_right_cancel₀ (hP.pos_of_mem_integers v.2).ne' (congrArg Subtype.val h))
  have heval_mul : ∀ u : integers P,
      mulConv P a (Finsupp.single v z) (u * v) = a u * z := fun u ↦ by
    rw [mulConv_def, tsum_eq_single ⟨(u, v), rfl⟩]
    · simp
    · intro uv huv
      have hne : uv.1.2 ≠ v := fun hv_eq ↦ huv <| Subtype.ext <| Prod.ext
        (hinj (by have h := uv.2; rw [hv_eq] at h; exact h)) hv_eq
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
  have hout : ∀ ν ∉ Set.range (fun u : integers P ↦ u * v),
      ‖mulConv P a (Finsupp.single v z) ν‖ ^ 2 = 0 := fun ν hν ↦ by
    have hzero : ∀ uv : {uv : integers P × integers P // uv.1 * uv.2 = ν},
        a uv.1.1 * (Finsupp.single v z) uv.1.2 = 0 := fun uv ↦ by
      have hne : uv.1.2 ≠ v := fun hv_eq ↦
        hν ⟨uv.1.1, by have h := uv.2; rw [hv_eq] at h; exact h⟩
      rw [Finsupp.single_eq_of_ne hne, mul_zero]
    simp [mulConv_def, hzero]
  have hcomp_pt : ∀ u : integers P,
      ‖mulConv P a (Finsupp.single v z) (u * v)‖ ^ 2 = ‖z‖ ^ 2 * ‖a u‖ ^ 2 := fun u ↦ by
    rw [heval_mul u, norm_mul, mul_pow, mul_comm]
  have hsum : Summable (fun ν : integers P ↦ ‖mulConv P a (Finsupp.single v z) ν‖ ^ 2) :=
    (hinj.summable_iff hout).mp
      (((memHardyH2_iff_summable_sq.mp ha).mul_left (‖z‖ ^ 2)).congr fun u ↦ (hcomp_pt u).symm)
  refine ⟨memHardyH2_iff_summable_sq.mpr hsum, ?_⟩
  have hsupp : Function.support (fun ν : integers P ↦
      ‖mulConv P a (Finsupp.single v z) ν‖ ^ 2) ⊆
      Set.range (fun u : integers P ↦ u * v) := fun ν hν ↦ by_contra fun h ↦ hν (hout ν h)
  rw [← hinj.tsum_eq hsupp, tsum_congr hcomp_pt, tsum_mul_left, norm_toHardyH2_sq ha]

private lemma finsupp_apply_eq_sum_single {P : Set ℝ} (c : integers P →₀ ℂ) (μ : integers P) :
    c μ = ∑ v ∈ c.support, (Finsupp.single v (c v) : integers P → ℂ) μ := by
  classical
  by_cases hμ : μ ∈ c.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · exact fun _ _ hv ↦ Finsupp.single_eq_of_ne (Ne.symm hv)
    · exact fun hnot ↦ absurd hμ hnot
  · rw [Finsupp.notMem_support_iff.mp hμ, Finset.sum_eq_zero]
    exact fun _ hv ↦ Finsupp.single_eq_of_ne fun heq ↦ hμ (heq ▸ hv)

/-- Convolving any $a \in \mathcal{H}_P^2$ with a finitely supported Beurling Dirichlet polynomial
$c : \mathbb{N}_P \to_0 \mathbb{C}$ stays in $\mathcal{H}_P^2$. -/
theorem memHardyH2_mulConv_finsupp {P : Set ℝ} (hP : IsPrimeSet P) {a : integers P → ℂ}
    (ha : MemHardyH2 P a) (c : integers P →₀ ℂ) : MemHardyH2 P (mulConv P a c) := by
  have hdecomp : mulConv P a c =
      fun ν ↦ ∑ v ∈ c.support, mulConv P a (Finsupp.single v (c v)) ν := by
    ext ν; simp only [mulConv_eq_sum hP]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun uv _ ↦ by
      rw [← Finset.mul_sum, ← finsupp_apply_eq_sum_single c uv.2]
  rw [hdecomp, memHardyH2_def]
  exact Memℓp.finsetSum c.support fun v _ ↦ (memHardyH2_mulConv_single hP ha v (c v)).1

/-- Operator-norm bound $\|a \star c\|_{\mathcal{H}_P^2} \le \bigl(\sum_{\nu \in \mathrm{supp}(c)}
|c(\nu)|\bigr) \|a\|_{\mathcal{H}_P^2}$ for $a \in \mathcal{H}_P^2$ and finitely supported $c$. -/
theorem norm_mulConv_finsupp_toHardyH2_le {P : Set ℝ} (hP : IsPrimeSet P) {a : integers P → ℂ}
    (ha : MemHardyH2 P a) (c : integers P →₀ ℂ) :
    ‖(memHardyH2_mulConv_finsupp hP ha c).toHardyH2‖ ≤
      (∑ ν ∈ c.support, ‖c ν‖) * ‖ha.toHardyH2‖ := by
  let term : integers P → HardyH2 P := fun v ↦
    (memHardyH2_mulConv_single hP ha v (c v)).1.toHardyH2
  have heq : (memHardyH2_mulConv_finsupp hP ha c).toHardyH2 = ∑ v ∈ c.support, term v := by
    ext ν; rw [MemHardyH2.coe_toHardyH2, lp.coeFn_sum, Finset.sum_apply]
    simp only [term, MemHardyH2.coe_toHardyH2, mulConv_eq_sum hP]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun uv _ ↦ by
      rw [← Finset.mul_sum, ← finsupp_apply_eq_sum_single c uv.2]
  have hterm_norm : ∀ v, ‖term v‖ = ‖c v‖ * ‖ha.toHardyH2‖ := fun v ↦ by
    have hsq : ‖term v‖ ^ 2 = (‖c v‖ * ‖ha.toHardyH2‖) ^ 2 := by
      rw [norm_toHardyH2_sq, (memHardyH2_mulConv_single hP ha v (c v)).2, mul_pow]
    nlinarith [norm_nonneg (term v), mul_nonneg (norm_nonneg (c v)) (norm_nonneg ha.toHardyH2)]
  rw [heq]; exact (norm_sum_le c.support term).trans_eq (by simp_rw [hterm_norm, ← Finset.sum_mul])

/-- Sequence-indexed Dirichlet coefficients $n \mapsto a(\nu_n)$ for a nonempty Beurling prime set
$P$. -/
noncomputable def seqCoeff {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : integers P → ℂ) (n : ℕ) : ℂ := a (integerOrderIsoNat hP hne n)

/-- Definitional unfolding of `PaperLib.Beurling.seqCoeff`. -/
theorem seqCoeff_def {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : integers P → ℂ) (n : ℕ) : seqCoeff hP hne a n = a (integerOrderIsoNat hP hne n) := by rfl

/-- Evaluation of `PaperLib.Beurling.seqCoeff` at $n \in \mathbb{N}$. -/
@[grind =]
theorem seqCoeff_apply {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (a : integers P → ℂ) (n : ℕ) : seqCoeff hP hne a n = a (integerOrderIsoNat hP hne n) := by rfl

/-- Evaluation of `PaperLib.Beurling.seqCoeff` at index $0$, corresponding to $1 \in \mathbb{N}_P$.
-/
theorem seqCoeff_zero {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty) (a : integers P → ℂ) :
    seqCoeff hP hne a 0 = a 1 := by
  rw [seqCoeff_def]; congr 1; ext
  simp [coe_integerOrderIsoNat_apply]

/-- The bounded Beurling Hardy space predicate $b \in \mathcal{H}_P^\infty$: for nonempty $P$, the
ordered generalized Dirichlet series $\sum_{n=0}^\infty b(\nu_n) \nu_n^{-s}$ converges on
$\{\mathrm{Re}(s) > 0\}$ to a bounded function (and `True` when $P = \emptyset$). -/
def MemHardyHInf {P : Set ℝ} (hP : IsPrimeSet P) (b : integers P → ℂ) : Prop :=
  have := Classical.propDecidable P.Nonempty
  if hne : P.Nonempty then
    (∀ s : ℂ, 0 < s.re →
      GenDirichletConverges (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s) ∧
    BddAbove ((fun s : ℂ ↦
      ‖genDirichletSum (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s‖) ''
        {s : ℂ | 0 < s.re})
  else True

/-- Definitional unfolding of `PaperLib.Beurling.MemHardyHInf`. -/
theorem memHardyHInf_def {P : Set ℝ} (hP : IsPrimeSet P) (b : integers P → ℂ) :
    MemHardyHInf hP b ↔
      have := Classical.propDecidable P.Nonempty
      if hne : P.Nonempty then
        (∀ s : ℂ, 0 < s.re →
          GenDirichletConverges (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s) ∧
        BddAbove ((fun s : ℂ ↦
          ‖genDirichletSum (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s‖) ''
            {s : ℂ | 0 < s.re})
      else True := Iff.rfl

/-- Characterization of `PaperLib.Beurling.MemHardyHInf` when $P$ is nonempty. -/
theorem memHardyHInf_iff_of_nonempty {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {b : integers P → ℂ} :
    MemHardyHInf hP b ↔
      (∀ s : ℂ, 0 < s.re →
        GenDirichletConverges (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s) ∧
      BddAbove ((fun s : ℂ ↦
        ‖genDirichletSum (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne b) s‖) ''
          {s : ℂ | 0 < s.re}) := by simp [memHardyHInf_def, hne]

/-- Every finitely supported Beurling Dirichlet polynomial has an everywhere absolutely convergent
ordered Dirichlet series. -/
theorem genDirichletAbsConverges_seqCoeff_finsupp {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) (c : integers P →₀ ℂ) (s : ℂ) :
    GenDirichletAbsConverges (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne c) s := by
  rw [genDirichletAbsConverges_iff]
  let S : Finset ℕ := c.support.map (integerOrderIsoNat hP hne).symm.toEquiv.toEmbedding
  refine summable_of_ne_finset_zero (s := S) fun n hn ↦ ?_
  have hc0 : c (integerOrderIsoNat hP hne n) = 0 := by_contra fun hne0 ↦
    hn (Finset.mem_map.mpr ⟨integerOrderIsoNat hP hne n,
      Finsupp.mem_support_iff.mpr hne0, (integerOrderIsoNat hP hne).symm_apply_apply n⟩)
  simp [seqCoeff_def, hc0]

/-- For finitely supported $c : \mathbb{N}_P \to_0 \mathbb{C}$, `genDirichletSum` coincides
everywhere on $\mathbb{C}$ with `evalDirichletPoly P c`. -/
theorem genDirichletSum_seqCoeff_finsupp {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (c : integers P →₀ ℂ) (s : ℂ) :
    genDirichletSum (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne c) s =
      evalDirichletPoly P c s := by
  rw [(genDirichletAbsConverges_seqCoeff_finsupp hP hne c s).genDirichletSum_eq_tsum]
  let e : ℕ ≃ integers P := (integerOrderIsoNat hP hne).toEquiv
  rw [← e.symm.tsum_eq]
  have hterm : ∀ ν : integers P,
      genDirichletTerm (fun n ↦ Real.log (integerSeq hP hne n)) (seqCoeff hP hne c) s (e.symm ν) =
        c ν * ((ν : ℝ) : ℂ) ^ (-s) := fun ν ↦ by
    have happ : integerOrderIsoNat hP hne (e.symm ν) = ν := e.apply_symm_apply ν
    rw [genDirichletTerm_def, seqCoeff_def, happ, integerSeq_def,
      show (integerOrderIsoNat hP hne (e.symm ν)).1 = (ν : ℝ) from congrArg Subtype.val happ,
      ofReal_cpow_neg (hP.pos_of_mem_integers ν.2) s]
  simp_rw [hterm]
  exact tsum_eq_sum (s := c.support) fun _ hν ↦ by rw [Finsupp.notMem_support_iff.mp hν, zero_mul]

/-- Every finitely supported Beurling Dirichlet polynomial belongs to $\mathcal{H}_P^\infty$. -/
theorem memHardyHInf_finsupp {P : Set ℝ} (hP : IsPrimeSet P) (c : integers P →₀ ℂ) :
    MemHardyHInf hP c := by
  by_cases hne : P.Nonempty
  · rw [memHardyHInf_iff_of_nonempty hP hne]
    refine ⟨fun s _ ↦ (genDirichletAbsConverges_seqCoeff_finsupp hP hne c s).converges,
      ⟨∑ ν ∈ c.support, ‖c ν‖, ?_⟩⟩
    rintro _ ⟨s, hs, rfl⟩; dsimp only
    rw [genDirichletSum_seqCoeff_finsupp hP hne c s, evalDirichletPoly_def, Finsupp.sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ ?_)
    rw [norm_mul, ofReal_cpow_neg (hP.pos_of_mem_integers ν.2) s, Complex.norm_exp]
    have hre : (-(Real.log (ν : ℝ) : ℂ) * s).re ≤ 0 := by
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_nonpos]
      exact mul_nonneg (Real.log_nonneg (hP.one_le_of_mem_integers ν.2)) hs.le
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
  · simp [memHardyHInf_def, hne]

/-- The constant-$1$ sequence over `ordinaryPrimeSet` does not satisfy `MemHardyHInf`. -/
theorem not_memHardyHInf_const_one_ordinaryPrimeSet :
    ¬ MemHardyHInf isPrimeSet_ordinaryPrimeSet (fun _ ↦ 1) := by
  rw [memHardyHInf_iff_of_nonempty isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty]
  rintro ⟨hconv, -⟩
  have h1 := hconv 1 (by norm_num)
  have hlam : (fun n : ℕ ↦
      Real.log (integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty n)) =
      fun n : ℕ ↦ Real.log ((n : ℝ) + 1) := funext fun n ↦ by rw [integerSeq_ordinaryPrimeSet]
  exact not_genDirichletConverges_log_add_one_one (hlam ▸ h1)

/-- Outerness (cyclicity) in $\mathcal{H}_P^2$: $a \in \mathcal{H}_P^2$ and
$\{a \star b \in \mathcal{H}_P^2 : b \in \mathcal{H}_P^\infty\}$ is norm-dense in
$\mathcal{H}_P^2$. -/
def IsOuter {P : Set ℝ} (hP : IsPrimeSet P) (a : integers P → ℂ) : Prop :=
  MemHardyH2 P a ∧
    Dense {x : HardyH2 P |
      ∃ b : integers P → ℂ, MemHardyHInf hP b ∧
        ∃ hab : MemHardyH2 P (mulConv P a b), x = hab.toHardyH2}

/-- Definitional unfolding of `PaperLib.Beurling.IsOuter`. -/
theorem isOuter_def {P : Set ℝ} (hP : IsPrimeSet P) (a : integers P → ℂ) :
    IsOuter hP a ↔
      MemHardyH2 P a ∧
        Dense {x : HardyH2 P |
          ∃ b : integers P → ℂ, MemHardyHInf hP b ∧
            ∃ hab : MemHardyH2 P (mulConv P a b), x = hab.toHardyH2} := Iff.rfl

/-- The zero coefficient family is never outer in $\mathcal{H}_P^2$. -/
theorem not_isOuter_zero {P : Set ℝ} (hP : IsPrimeSet P) : ¬ IsOuter hP 0 := by
  rintro ⟨-, hdense⟩
  have hsub : {x : HardyH2 P |
      ∃ b : integers P → ℂ, MemHardyHInf hP b ∧
        ∃ hab : MemHardyH2 P (mulConv P 0 b), x = hab.toHardyH2} ⊆ {(0 : HardyH2 P)} := by
    rintro x ⟨_, -, _, rfl⟩; rw [Set.mem_singleton_iff]; ext; simp [zero_mulConv]
  have hcl : closure {(0 : HardyH2 P)} = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hdense.closure_eq ▸ closure_mono hsub)
  rw [isClosed_singleton.closure_eq] at hcl
  have hmem : (memHardyH2_deltaOne P).toHardyH2 ∈ ({(0 : HardyH2 P)} : Set (HardyH2 P)) :=
    hcl ▸ Set.mem_univ _
  have h1 : deltaOne P 1 = 0 := congrArg (fun f : HardyH2 P ↦ f 1) (Set.mem_singleton_iff.mp hmem)
  simp at h1

/-- Density of Dirichlet-polynomial multiples $\{a \star c : c : \mathbb{N}_P \to_0 \mathbb{C}\}$
in $\mathcal{H}_P^2$ implies `IsOuter hP a`. -/
theorem isOuter_of_dense_finsupp {P : Set ℝ} (hP : IsPrimeSet P) {a : integers P → ℂ}
    (ha : MemHardyH2 P a)
    (hdense : Dense (Set.range fun c : integers P →₀ ℂ ↦
      (memHardyH2_mulConv_finsupp hP ha c).toHardyH2)) : IsOuter hP a := by
  refine ⟨ha, hdense.mono ?_⟩
  rintro _ ⟨c, rfl⟩; exact ⟨c, memHardyHInf_finsupp hP c, memHardyH2_mulConv_finsupp hP ha c, rfl⟩

/-- Canonical completely multiplicative extension $\chi : \mathbb{N}_P \to^* \mathbb{T}$ of a
Beurling prime character $\chi_0 : P \to \mathbb{T}$ via unique prime factorization. -/
noncomputable def extendChar {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle) :
    integers P →* Circle :=
  MonoidHom.comp
    { toFun := fun e ↦ (Multiplicative.toAdd e).prod fun p k ↦ χ₀ p ^ k
      map_one' := by simp
      map_mul' := fun _ _ ↦
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _) }
    (factorizationMulEquiv hP).symm.toMonoidHom

/-- Definitional evaluation of `PaperLib.Beurling.extendChar` via `factorizationMulEquiv`. -/
theorem extendChar_def {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle) (ν : integers P) :
    extendChar hP χ₀ ν =
      (Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)).prod (fun p k ↦ χ₀ p ^ k) := by rfl

/-- Evaluation of `PaperLib.Beurling.extendChar` at $1 \in \mathbb{N}_P$. -/
theorem extendChar_one {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle) :
    extendChar hP χ₀ 1 = 1 := map_one _

/-- Evaluation of `PaperLib.Beurling.extendChar` on any Beurling prime $p \in P$. -/
@[grind =]
theorem extendChar_prime {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle) (p : P) :
    extendChar hP χ₀ ⟨p.1, subset_integers P p.2⟩ = χ₀ p := by
  have heq : (⟨p.1, subset_integers P p.2⟩ : integers P) =
      ⟨p.1 ^ 1, Submonoid.pow_mem _ (subset_integers P p.2) 1⟩ := Subtype.ext (pow_one p.1).symm
  rw [heq, extendChar_def, factorizationMulEquiv_symm_single]
  exact (Finsupp.prod_single_index (h := fun q k ↦ χ₀ q ^ k) (pow_zero _)).trans (pow_one _)

/-- Uniqueness of the completely multiplicative extension `PaperLib.Beurling.extendChar`. -/
theorem eq_extendChar {P : Set ℝ} (hP : IsPrimeSet P) {χ₀ : P → Circle}
    {ψ : integers P →* Circle} (hψ : ∀ p : P, ψ ⟨p.1, subset_integers P p.2⟩ = χ₀ p) :
    ψ = extendChar hP χ₀ := by
  refine DFunLike.ext _ _ fun ν ↦ ?_
  let e : P →₀ ℕ := Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)
  have hν : ν = e.prod (fun p k ↦ (⟨p.1, subset_integers P p.2⟩ : integers P) ^ k) := by
    apply Subtype.ext
    have h1 := congrArg (Subtype.val : integers P → ℝ)
      ((factorizationMulEquiv hP).apply_symm_apply ν)
    rw [coe_factorizationMulEquiv_apply] at h1
    change (ν : ℝ) = (integers P).subtype (e.prod _)
    rw [← h1, map_finsuppProd]; rfl
  rw [extendChar_def]; nth_rw 1 [hν]; rw [map_finsuppProd]
  refine Finset.prod_congr rfl fun p _ ↦ ?_; dsimp only; rw [map_pow, hψ p]

/-- Character-twisted coefficients $a_\chi(\nu) = a(\nu) \chi(\nu)$ attached to $\chi_0 : P \to
\mathbb{T}$. -/
noncomputable def twistCoeff {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle)
    (a : integers P → ℂ) (ν : integers P) : ℂ := a ν * (extendChar hP χ₀ ν : ℂ)

/-- Definitional unfolding of `PaperLib.Beurling.twistCoeff`. -/
theorem twistCoeff_def {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle)
    (a : integers P → ℂ) (ν : integers P) :
    twistCoeff hP χ₀ a ν = a ν * (extendChar hP χ₀ ν : ℂ) := by rfl

/-- Pointwise norm preservation under `PaperLib.Beurling.twistCoeff`. -/
@[grind =]
theorem norm_twistCoeff {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle)
    (a : integers P → ℂ) (ν : integers P) : ‖twistCoeff hP χ₀ a ν‖ = ‖a ν‖ := by
  rw [twistCoeff_def, norm_mul, Circle.norm_coe, mul_one]

/-- Twisting by `fun _ ↦ 1` leaves coefficients unchanged. -/
theorem twistCoeff_const_one {P : Set ℝ} (hP : IsPrimeSet P) (a : integers P → ℂ) :
    twistCoeff hP (fun _ ↦ 1) a = a := by
  ext ν; rw [twistCoeff_def, extendChar_def, Finsupp.prod,
    Finset.prod_eq_one fun _ _ ↦ one_pow _, Circle.coe_one, mul_one]

/-- Twisting by the trivial character $1 : P \to \mathbb{T}$ leaves coefficients unchanged. -/
theorem twistCoeff_one {P : Set ℝ} (hP : IsPrimeSet P) (a : integers P → ℂ) :
    twistCoeff hP 1 a = a := twistCoeff_const_one hP a

/-- Twisting `PaperLib.Beurling.deltaOne` by any character leaves `deltaOne` unchanged. -/
theorem twistCoeff_deltaOne {P : Set ℝ} (hP : IsPrimeSet P) (χ₀ : P → Circle) :
    twistCoeff hP χ₀ (deltaOne P) = deltaOne P := by
  ext ν; by_cases h : ν = 1
  · subst h; simp [twistCoeff_def]
  · simp [twistCoeff_def, deltaOne_of_ne_one h]

/-! ### 3. Besicovitch Mean Identities, Cauchy--Schwarz, and Outerness -/

private lemma tendsto_mean_oscillatory (a b ω : ℝ) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, (a * Real.cos (ω * t) - b * Real.sin (ω * t)))
      atTop (nhds (if ω = 0 then a else 0)) := by
  by_cases hω : ω = 0
  · subst hω; simp only [zero_mul, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero,
      ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; field_simp [hT.ne']; ring
  · simp only [hω, ↓reduceIte]
    let F : ℝ → ℝ := fun t ↦ a * ω⁻¹ * Real.sin (ω * t) + b * ω⁻¹ * Real.cos (ω * t)
    have hderiv : ∀ t : ℝ, HasDerivAt F (a * Real.cos (ω * t) - b * Real.sin (ω * t)) t := fun t ↦
      ((((hasDerivAt_id t).const_mul ω).sin.const_mul (a * ω⁻¹)).add
        (((hasDerivAt_id t).const_mul ω).cos.const_mul (b * ω⁻¹))).congr_deriv
          (by dsimp only [id_eq]; field_simp [hω]; ring)
    have hcont : Continuous (fun t : ℝ ↦ a * Real.cos (ω * t) - b * Real.sin (ω * t)) := by
      fun_prop
    have hint : ∀ T : ℝ, ∫ t in (-T)..T, (a * Real.cos (ω * t) - b * Real.sin (ω * t)) =
        2 * a * ω⁻¹ * Real.sin (ω * T) := fun T ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (hcont.intervalIntegrable _ _)]
      simp only [F, mul_neg, Real.sin_neg, Real.cos_neg]; ring
    have hbound := tendsto_inv_atTop_zero.const_mul |a * ω⁻¹|
    rw [mul_zero] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hint T, Real.norm_eq_abs, show (2 * T)⁻¹ * (2 * a * ω⁻¹ * Real.sin (ω * T)) =
      (a * ω⁻¹) * Real.sin (ω * T) * T⁻¹ by field_simp [hT.ne'], abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hT)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (inv_pos.mpr hT).le

/-- **Besicovitch $L^2$ Parseval identity.** -/
theorem tendsto_besicovitchMeanPow_two {P : Set ℝ} (hP : IsPrimeSet P)
    (c : integers P →₀ ℂ) :
    Tendsto (besicovitchMeanPow P c 2) atTop (nhds (∑ ν ∈ c.support, ‖c ν‖ ^ 2)) := by
  classical
  have hexpand : ∀ t : ℝ, ‖evalDirichletPoly P c ((t : ℂ) * I)‖ ^ (2 : ℝ) =
      ∑ u ∈ c.support, ∑ v ∈ c.support,
        ((c u * conj (c v)).re * Real.cos ((Real.log v.1 - Real.log u.1) * t) -
          (c u * conj (c v)).im * Real.sin ((Real.log v.1 - Real.log u.1) * t)) := fun t ↦ by
    set z : ℂ := evalDirichletPoly P c ((t : ℂ) * I)
    rw [Real.rpow_two, show ‖z‖ ^ 2 = (z * conj z).re by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
    have hz : z = ∑ u ∈ c.support,
        c u * Complex.exp (((-(Real.log u.1 * t) : ℝ) : ℂ) * I) := by
      simp only [z, evalDirichletPoly_def, Finsupp.sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ofReal_cpow_neg (hP.pos_of_mem_integers u.2)]; congr 2; push_cast; ring
    have hzc : conj z = ∑ v ∈ c.support,
        conj (c v) * Complex.exp (((Real.log v.1 * t : ℝ) : ℂ) * I) := by
      rw [hz, map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]
    rw [hzc, hz, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmul : (c u * Complex.exp (((-(Real.log u.1 * t) : ℝ) : ℂ) * I)) *
          (conj (c v) * Complex.exp (((Real.log v.1 * t : ℝ) : ℂ) * I)) =
        (c u * conj (c v)) *
          Complex.exp ((((Real.log v.1 - Real.log u.1) * t : ℝ) : ℂ) * I) := by
      rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hmean : besicovitchMeanPow P c 2 = fun T : ℝ ↦
      ∑ u ∈ c.support, ∑ v ∈ c.support, (2 * T)⁻¹ * ∫ t in (-T)..T,
        ((c u * conj (c v)).re * Real.cos ((Real.log v.1 - Real.log u.1) * t) -
          (c u * conj (c v)).im * Real.sin ((Real.log v.1 - Real.log u.1) * t)) := by
    ext T; rw [besicovitchMeanPow_def]; simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun u _ ↦
      (continuous_finsetSum _ fun v _ ↦ by fun_prop).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun v _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.mul_sum]
  rw [hmean]
  have hlim_sum : (∑ ν ∈ c.support, ‖c ν‖ ^ 2) =
      ∑ u ∈ c.support, ∑ v ∈ c.support,
        if Real.log v.1 - Real.log u.1 = 0 then (c u * conj (c v)).re else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_eq_single u]
    · simp only [sub_self, ↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    · intro v _ hvu
      have hlog_ne : Real.log v.1 - Real.log u.1 ≠ 0 := fun h0 ↦ hvu <| Subtype.ext <|
        Real.log_injOn_pos (hP.pos_of_mem_integers v.2) (hP.pos_of_mem_integers u.2)
          (sub_eq_zero.mp h0)
      simp [hlog_ne]
    · exact fun hnot ↦ absurd hu hnot
  rw [hlim_sum]
  exact tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun _ _ ↦ tendsto_mean_oscillatory _ _ _

/-- **Besicovitch $L^4$ identity.** -/
theorem tendsto_besicovitchMeanPow_four {P : Set ℝ} (hP : IsPrimeSet P)
    (c : integers P →₀ ℂ) :
    Tendsto (besicovitchMeanPow P c 4) atTop
      (nhds (∑ ν ∈ (mulConvPoly P c c).support, ‖mulConvPoly P c c ν‖ ^ 2)) := by
  have heq : besicovitchMeanPow P c 4 = besicovitchMeanPow P (mulConvPoly P c c) 2 := by
    ext T; rw [besicovitchMeanPow_def, besicovitchMeanPow_def]; congr 2; ext t
    rw [evalDirichletPoly_mulConvPoly hP c c, norm_mul,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_two]; ring
  exact heq ▸ tendsto_besicovitchMeanPow_two hP (mulConvPoly P c c)

private lemma intervalIntegral_mul_sq_le {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (-T)..T, f t * g t) ^ 2 ≤
      (∫ t in (-T)..T, f t ^ 2) * (∫ t in (-T)..T, g t ^ 2) := by
  set A : ℝ := ∫ t in (-T)..T, f t ^ 2
  set B : ℝ := ∫ t in (-T)..T, f t * g t
  set C : ℝ := ∫ t in (-T)..T, g t ^ 2
  have hC_nonneg : 0 ≤ C :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ sq_nonneg (g t)
  have hquad : ∀ x : ℝ, 0 ≤ A - 2 * x * B + x ^ 2 * C := fun x ↦ by
    have hpos : 0 ≤ ∫ t in (-T)..T, (f t - x * g t) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hexp : (fun t : ℝ ↦ (f t - x * g t) ^ 2) =
        fun t : ℝ ↦ f t ^ 2 - (2 * x) * (f t * g t) + x ^ 2 * g t ^ 2 := funext fun _ ↦ by ring
    have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume (-T) T :=
      (hf.pow 2).intervalIntegrable _ _
    have hfg : IntervalIntegrable (fun t ↦ f t * g t) volume (-T) T :=
      (hf.mul hg).intervalIntegrable _ _
    have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume (-T) T :=
      (hg.pow 2).intervalIntegrable _ _
    rwa [hexp, intervalIntegral.integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
      intervalIntegral.integral_sub hf2 (hfg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hpos
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    have hB0 : B = 0 := by_contra fun hBne ↦ by
      have hq := hquad ((A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero, show 2 * ((A + 1) / (2 * B)) * B = A + 1 by
        field_simp [hBne]] at hq; linarith
    simp [hB0]
  · have hmul := mul_le_mul_of_nonneg_right (hquad (B / C)) hC_pos.le
    have hsimp : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']; ring
    linarith

/-- Finite Dirichlet-polynomial multiplicative Cauchy--Schwarz inequality. -/
theorem sum_norm_mulConvPoly_sq_le {P : Set ℝ} (hP : IsPrimeSet P) (c d : integers P →₀ ℂ) :
    (∑ ν ∈ (mulConvPoly P c d).support, ‖mulConvPoly P c d ν‖ ^ 2) ≤
      Real.sqrt (∑ ν ∈ (mulConvPoly P c c).support, ‖mulConvPoly P c c ν‖ ^ 2) *
        Real.sqrt (∑ ν ∈ (mulConvPoly P d d).support, ‖mulConvPoly P d d ν‖ ^ 2) := by
  have hcont_poly : ∀ q : integers P →₀ ℂ,
      Continuous (fun t : ℝ ↦ ‖evalDirichletPoly P q ((t : ℂ) * I)‖ ^ (2 : ℝ)) := fun q ↦ by
    simp only [evalDirichletPoly_def, Finsupp.sum, Real.rpow_two]
    refine (continuous_finsetSum _ fun ν _ ↦ ?_).norm.pow 2
    have h : (fun t : ℝ ↦ q ν * ((ν : ℝ) : ℂ) ^ (-((t : ℂ) * I))) =
        fun t : ℝ ↦ q ν * Complex.exp (-(Real.log ν.1 : ℂ) * ((t : ℂ) * I)) :=
      funext fun _ ↦ by rw [ofReal_cpow_neg (hP.pos_of_mem_integers ν.2)]
    rw [h]; fun_prop
  have hT_ineq : ∀ᶠ T : ℝ in atTop,
      (besicovitchMeanPow P (mulConvPoly P c d) 2 T) ^ 2 ≤
        besicovitchMeanPow P c 4 T * besicovitchMeanPow P d 4 T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; simp only [besicovitchMeanPow_def]
    have hprod : (fun t : ℝ ↦ ‖evalDirichletPoly P (mulConvPoly P c d) ((t : ℂ) * I)‖ ^ (2 : ℝ)) =
        fun t : ℝ ↦ (‖evalDirichletPoly P c ((t : ℂ) * I)‖ ^ (2 : ℝ)) *
          (‖evalDirichletPoly P d ((t : ℂ) * I)‖ ^ (2 : ℝ)) := funext fun _ ↦ by
      rw [evalDirichletPoly_mulConvPoly hP c d, norm_mul, Real.rpow_two, Real.rpow_two,
        Real.rpow_two, mul_pow]
    have hpow4 : ∀ q : integers P →₀ ℂ,
        (fun t : ℝ ↦ ‖evalDirichletPoly P q ((t : ℂ) * I)‖ ^ (4 : ℝ)) =
          fun t : ℝ ↦ (‖evalDirichletPoly P q ((t : ℂ) * I)‖ ^ (2 : ℝ)) ^ 2 := fun q ↦
      funext fun _ ↦ by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_two]; ring
    rw [hprod, hpow4 c, hpow4 d, mul_pow, mul_mul_mul_comm, ← sq]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral_mul_sq_le hT.le (hcont_poly c) (hcont_poly d)) (sq_nonneg _)
  have hsq_le := le_of_tendsto_of_tendsto ((tendsto_besicovitchMeanPow_two hP _).pow 2)
    ((tendsto_besicovitchMeanPow_four hP c).mul (tendsto_besicovitchMeanPow_four hP d)) hT_ineq
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_le

private noncomputable def truncFinsupp {P : Set ℝ} (a : integers P → ℂ)
    (F : Finset (integers P)) : integers P →₀ ℂ := ∑ μ ∈ F, Finsupp.single μ (a μ)

private lemma truncFinsupp_apply {P : Set ℝ} [DecidableEq (integers P)] (a : integers P → ℂ)
    (F : Finset (integers P)) (μ : integers P) :
    truncFinsupp a F μ = if μ ∈ F then a μ else 0 := by
  dsimp only [truncFinsupp]
  have h : (∑ x ∈ F, Finsupp.single x (a x)) μ = ∑ x ∈ F, Finsupp.single x (a x) μ := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih => rw [Finset.sum_insert hb, Finsupp.add_apply, ih, Finset.sum_insert hb]
  rw [h]; by_cases hμ : μ ∈ F
  · rw [ite_eq_left hμ, Finset.sum_eq_single μ]
    · simp
    · exact fun _ _ hx ↦ Finsupp.single_eq_of_ne (Ne.symm hx)
    · exact fun hnot ↦ absurd hμ hnot
  · rw [ite_eq_right hμ, Finset.sum_eq_zero]
    exact fun _ hx ↦ Finsupp.single_eq_of_ne fun heq ↦ hμ (heq ▸ hx)

private lemma norm_mulConv_ofReal_nonneg {P : Set ℝ} (hP : IsPrimeSet P)
    {u v : integers P → ℝ} (hu : ∀ μ, 0 ≤ u μ) (hv : ∀ μ, 0 ≤ v μ) (ν : integers P) :
    ‖mulConv P (fun μ ↦ (u μ : ℂ)) (fun μ ↦ (v μ : ℂ)) ν‖ =
      ∑ uv ∈ (finite_mulFiber hP ν).toFinset, u uv.1 * v uv.2 := by
  rw [mulConv_eq_sum hP]
  have hcast : (∑ uv ∈ (finite_mulFiber hP ν).toFinset, (u uv.1 : ℂ) * (v uv.2 : ℂ)) =
      ((∑ uv ∈ (finite_mulFiber hP ν).toFinset, u uv.1 * v uv.2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hu uv.1) (hv uv.2))]

private lemma sum_norm_mulConv_sq_le_of_norm_finset {P : Set ℝ} (hP : IsPrimeSet P)
    {a b : integers P → ℂ}
    (haa : MemHardyH2 P (mulConv P (fun ν ↦ (‖a ν‖ : ℂ)) (fun ν ↦ (‖a ν‖ : ℂ))))
    (hbb : MemHardyH2 P (mulConv P (fun ν ↦ (‖b ν‖ : ℂ)) (fun ν ↦ (‖b ν‖ : ℂ))))
    (S : Finset (integers P)) :
    ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 ≤
      Real.sqrt (∑' ν, ‖mulConv P (fun μ ↦ (‖a μ‖ : ℂ)) (fun μ ↦ (‖a μ‖ : ℂ)) ν‖ ^ 2) *
        Real.sqrt (∑' ν, ‖mulConv P (fun μ ↦ (‖b μ‖ : ℂ)) (fun μ ↦ (‖b μ‖ : ℂ)) ν‖ ^ 2) := by
  classical
  let x : ℝ := ∑ μ ∈ S, (μ : ℝ); let F : Finset (integers P) := iicFinset hP x
  let cF := truncFinsupp (fun μ ↦ (‖a μ‖ : ℂ)) F; let dF := truncFinsupp (fun μ ↦ (‖b μ‖ : ℂ)) F
  have hpoint_S : ∀ ν ∈ S, ‖mulConv P a b ν‖ ≤ ‖mulConvPoly P cF dF ν‖ := fun ν hν ↦ by
    have hνx := Finset.single_le_sum (fun μ _ ↦ (hP.pos_of_mem_integers μ.2).le) hν
    have heq : (mulConvPoly P cF dF : integers P → ℂ) ν =
        mulConv P (fun μ ↦ (‖a μ‖ : ℂ)) (fun μ ↦ (‖b μ‖ : ℂ)) ν := by
      rw [coe_mulConvPoly, mulConv_eq_sum hP, mulConv_eq_sum hP]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      obtain ⟨hu, hv⟩ := divisor_le_of_mul_eq hP ((finite_mulFiber hP ν).mem_toFinset.mp huv)
      rw [truncFinsupp_apply, truncFinsupp_apply,
        ite_eq_left (mem_iicFinset_iff.mpr (hu.trans hνx)),
        ite_eq_left (mem_iicFinset_iff.mpr (hv.trans hνx))]
    change ‖mulConv P a b ν‖ ≤ ‖(mulConvPoly P cF dF : integers P → ℂ) ν‖
    rw [heq, norm_mulConv_ofReal_nonneg hP (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _),
      mulConv_eq_sum hP]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_mul _ _).le)
  have htrunc_sq_le : ∀ (u : integers P → ℂ),
      MemHardyH2 P (mulConv P (fun μ ↦ (‖u μ‖ : ℂ)) (fun μ ↦ (‖u μ‖ : ℂ))) →
        (∑ μ ∈ (mulConvPoly P (truncFinsupp (fun ρ ↦ (‖u ρ‖ : ℂ)) F)
            (truncFinsupp (fun ρ ↦ (‖u ρ‖ : ℂ)) F)).support,
          ‖mulConvPoly P (truncFinsupp (fun ρ ↦ (‖u ρ‖ : ℂ)) F)
            (truncFinsupp (fun ρ ↦ (‖u ρ‖ : ℂ)) F) μ‖ ^ 2) ≤
          ∑' μ, ‖mulConv P (fun ρ ↦ (‖u ρ‖ : ℂ)) (fun ρ ↦ (‖u ρ‖ : ℂ)) μ‖ ^ 2 := fun u huu ↦ by
    let uF := truncFinsupp (fun ρ ↦ (‖u ρ‖ : ℂ)) F
    refine (Summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
      (memHardyH2_iff_summable_sq.mp huu)).trans' (Finset.sum_le_sum fun μ _ ↦ ?_)
    have hle : ‖(mulConvPoly P uF uF : integers P → ℂ) μ‖ ≤
        ‖mulConv P (fun ρ ↦ (‖u ρ‖ : ℂ)) (fun ρ ↦ (‖u ρ‖ : ℂ)) μ‖ := by
      have huF_eq : (uF : integers P → ℂ) = fun ρ ↦ ((if ρ ∈ F then ‖u ρ‖ else 0 : ℝ) : ℂ) := by
        ext ρ; change truncFinsupp _ F ρ = _; rw [truncFinsupp_apply]; split_ifs <;> simp
      rw [coe_mulConvPoly, huF_eq,
        norm_mulConv_ofReal_nonneg hP (fun ρ ↦ by split_ifs <;> positivity)
          (fun ρ ↦ by split_ifs <;> positivity),
        norm_mulConv_ofReal_nonneg hP (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)]
      refine Finset.sum_le_sum fun uv _ ↦ mul_le_mul ?_ ?_ (by split_ifs <;> positivity)
        (norm_nonneg _) <;> (split_ifs; exact le_rfl; exact norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hS_supp : ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 ≤
      ∑ ν ∈ (mulConvPoly P cF dF).support, ‖mulConvPoly P cF dF ν‖ ^ 2 :=
    (Finset.sum_le_sum fun ν hν ↦ pow_le_pow_left₀ (norm_nonneg _) (hpoint_S ν hν) 2).trans <|
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ ↦ sq_nonneg _).trans_eq
        (Finset.sum_subset Finset.subset_union_right fun ν _ hnot ↦ by
          rw [Finsupp.notMem_support_iff.mp hnot]; simp).symm
  exact hS_supp.trans <| (sum_norm_mulConvPoly_sq_le hP cF dF).trans <|
    mul_le_mul (Real.sqrt_le_sqrt (htrunc_sq_le a haa)) (Real.sqrt_le_sqrt (htrunc_sq_le b hbb))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Dominated $\mathcal{H}_P^2$ convolution closure. -/
theorem memHardyH2_mulConv_of_norm_sq {P : Set ℝ} (hP : IsPrimeSet P)
    {a b : integers P → ℂ}
    (haa : MemHardyH2 P (mulConv P (fun ν ↦ (‖a ν‖ : ℂ)) (fun ν ↦ (‖a ν‖ : ℂ))))
    (hbb : MemHardyH2 P (mulConv P (fun ν ↦ (‖b ν‖ : ℂ)) (fun ν ↦ (‖b ν‖ : ℂ)))) :
    MemHardyH2 P (mulConv P a b) :=
  memHardyH2_iff_summable_sq.mpr <| summable_of_sum_le (fun _ ↦ sq_nonneg _)
    (sum_norm_mulConv_sq_le_of_norm_finset hP haa hbb)

/-- Dominated multiplicative Cauchy--Schwarz inequality. -/
theorem tsum_norm_mulConv_sq_le_of_norm {P : Set ℝ} (hP : IsPrimeSet P)
    {a b : integers P → ℂ}
    (haa : MemHardyH2 P (mulConv P (fun ν ↦ (‖a ν‖ : ℂ)) (fun ν ↦ (‖a ν‖ : ℂ))))
    (hbb : MemHardyH2 P (mulConv P (fun ν ↦ (‖b ν‖ : ℂ)) (fun ν ↦ (‖b ν‖ : ℂ)))) :
    (∑' ν, ‖mulConv P a b ν‖ ^ 2) ≤
      Real.sqrt (∑' ν, ‖mulConv P (fun μ ↦ (‖a μ‖ : ℂ)) (fun μ ↦ (‖a μ‖ : ℂ)) ν‖ ^ 2) *
        Real.sqrt (∑' ν, ‖mulConv P (fun μ ↦ (‖b μ‖ : ℂ)) (fun μ ↦ (‖b μ‖ : ℂ)) ν‖ ^ 2) :=
  (memHardyH2_iff_summable_sq.mp (memHardyH2_mulConv_of_norm_sq hP haa hbb)).tsum_le_of_sum_le
    (sum_norm_mulConv_sq_le_of_norm_finset hP haa hbb)

private lemma mulConv_l1_memHardyH2 {P : Set ℝ} (hP : IsPrimeSet P)
    {f g : integers P → ℂ} (hf : Summable (fun μ ↦ ‖f μ‖)) (hg : Summable (fun μ ↦ ‖g μ‖)) :
    ∃ hfg : MemHardyH2 P (mulConv P f g),
      ‖hfg.toHardyH2‖ ≤ (∑' μ, ‖f μ‖) * (∑' μ, ‖g μ‖) := by
  classical
  have hsum_l1 : ∀ S : Finset (integers P),
      ∑ ν ∈ S, ‖mulConv P f g ν‖ ≤ (∑' μ, ‖f μ‖) * (∑' μ, ‖g μ‖) := fun S ↦ by
    let F : Finset (integers P) := iicFinset hP (∑ μ ∈ S, (μ : ℝ))
    have hstep1 : ∑ ν ∈ S, ‖mulConv P f g ν‖ ≤
        ∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0 := by
      have hcomm : (∑ ν ∈ S, ∑ u ∈ F, ∑ v ∈ F, if u * v = ν then ‖f u‖ * ‖g v‖ else 0) =
          ∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [← hcomm]; refine Finset.sum_le_sum fun ν hν ↦ ?_
      rw [mulConv_eq_sum_filter_product hP f g
        (Finset.single_le_sum (fun μ _ ↦ (hP.pos_of_mem_integers μ.2).le) hν) Finset.Subset.rfl]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
      split_ifs <;> simp
    have hstep2 : (∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0) ≤
        (∑ u ∈ F, ‖f u‖) * (∑ v ∈ F, ‖g v‖) := by
      rw [Finset.sum_mul_sum]; refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : u * v ∈ S
      · rw [Finset.sum_eq_single (u * v)]
        · simp
        · intro _ _ hne; simp [Ne.symm hne]
        · exact fun hnot ↦ absurd huv hnot
      · rw [Finset.sum_eq_zero fun ν hν ↦ ite_eq_right fun (heq : u * v = ν) ↦ huv (heq.symm ▸ hν)]
        positivity
    exact hstep1.trans <| hstep2.trans <| mul_le_mul
      (hf.sum_le_tsum F fun _ _ ↦ norm_nonneg _) (hg.sum_le_tsum F fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  let C : ℝ := (∑' μ, ‖f μ‖) * (∑' μ, ‖g μ‖)
  have hC : 0 ≤ C := mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
    (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hsum_l2 : ∀ S : Finset (integers P), ∑ ν ∈ S, ‖mulConv P f g ν‖ ^ 2 ≤ C ^ 2 := fun S ↦ by
    have hsq : ∑ ν ∈ S, ‖mulConv P f g ν‖ ^ 2 ≤ (∑ ν ∈ S, ‖mulConv P f g ν‖) ^ 2 := by
      rw [sq, Finset.mul_sum]; refine Finset.sum_le_sum fun ν hν ↦ ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hν) (norm_nonneg _)
    exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hsum_l1 S) 2)
  have hfg := memHardyH2_iff_summable_sq.mpr (summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_l2)
  refine ⟨hfg, ?_⟩; change ‖hfg.toHardyH2‖ ≤ C
  rw [norm_toHardyH2 hfg, ← Real.sqrt_sq hC]
  exact Real.sqrt_le_sqrt ((memHardyH2_iff_summable_sq.mp hfg).tsum_le_of_sum_le hsum_l2)

private lemma tendsto_norm_mulConvPoly_trunc {P : Set ℝ} (hP : IsPrimeSet P)
    {f g : integers P → ℂ} (hf : Summable (fun μ ↦ ‖f μ‖)) (hg : Summable (fun μ ↦ ‖g μ‖)) :
    Tendsto (fun F : Finset (integers P) ↦
      ∑ ν ∈ (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F)).support,
        ‖mulConvPoly P (truncFinsupp f F) (truncFinsupp g F) ν‖ ^ 2)
      atTop (nhds (∑' ν, ‖mulConv P f g ν‖ ^ 2)) := by
  classical
  obtain ⟨hfg, -⟩ := mulConv_l1_memHardyH2 hP hf hg
  have hsub_le : ∀ (u : integers P → ℂ) (F : Finset (integers P)) (μ : integers P),
      ‖(u - ⇑(truncFinsupp u F)) μ‖ ≤ ‖u μ‖ := fun u F μ ↦ by
    change ‖u μ - truncFinsupp u F μ‖ ≤ ‖u μ‖
    rw [truncFinsupp_apply]; split_ifs <;> simp
  have htail : ∀ {u : integers P → ℂ} (hu : Summable (fun μ ↦ ‖u μ‖)),
      Tendsto (fun F : Finset (integers P) ↦ ∑' μ, ‖(u - ⇑(truncFinsupp u F)) μ‖)
        atTop (nhds 0) := fun {u} hu ↦ by
    have heq : ∀ F : Finset (integers P),
        (∑' μ, ‖(u - ⇑(truncFinsupp u F)) μ‖) = (∑' μ, ‖u μ‖) - ∑ μ ∈ F, ‖u μ‖ := fun F ↦ by
      have hp : ∀ μ, ‖(u - ⇑(truncFinsupp u F)) μ‖ + (if μ ∈ F then ‖u μ‖ else 0) = ‖u μ‖ :=
        fun μ ↦ by
          change ‖u μ - truncFinsupp u F μ‖ + _ = ‖u μ‖
          rw [truncFinsupp_apply]; split_ifs <;> simp
      have hs1 : Summable (fun μ ↦ ‖(u - ⇑(truncFinsupp u F)) μ‖) :=
        hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hsub_le u F)
      have hs2 : Summable (fun μ ↦ if μ ∈ F then ‖u μ‖ else 0) :=
        summable_of_ne_finset_zero (s := F) fun _ hμ ↦ ite_eq_right hμ
      have hadd := hs1.tsum_add hs2; simp_rw [hp] at hadd
      rw [tsum_eq_sum (s := F) fun _ hμ ↦ ite_eq_right hμ,
        Finset.sum_congr rfl fun _ hμ ↦ ite_eq_left hμ] at hadd; linarith
    simp_rw [heq, ← sub_self (∑' μ, ‖u μ‖)]; exact tendsto_const_nhds.sub hu.hasSum
  have hzero : Tendsto (fun F : Finset (integers P) ↦
      (∑' μ, ‖(f - ⇑(truncFinsupp f F)) μ‖) * (∑' μ, ‖g μ‖) +
        (∑' μ, ‖f μ‖) * (∑' μ, ‖(g - ⇑(truncFinsupp g F)) μ‖)) atTop (nhds 0) := by
    have h := ((htail hf).mul_const (∑' μ, ‖g μ‖)).add ((htail hg).const_mul (∑' μ, ‖f μ‖))
    rwa [zero_mul, mul_zero, add_zero] at h
  have hnorm_diff : Tendsto (fun F : Finset (integers P) ↦
      ‖hfg.toHardyH2 -
        (memHardyH2_finsupp P (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F))).toHardyH2‖)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun F ↦ ?_) hzero
    let fF : integers P → ℂ := ⇑(truncFinsupp f F); let gF : integers P → ℂ := ⇑(truncFinsupp g F)
    have hf_sub := hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hsub_le f F)
    have hg_sub := hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hsub_le g F)
    have hfF_pt : ∀ μ, ‖fF μ‖ ≤ ‖f μ‖ := fun μ ↦ by
      change ‖truncFinsupp f F μ‖ ≤ ‖f μ‖; rw [truncFinsupp_apply]; split_ifs <;> simp
    have hfF := hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfF_pt
    obtain ⟨h1, hb1⟩ := mulConv_l1_memHardyH2 hP hf_sub hg
    obtain ⟨h2, hb2⟩ := mulConv_l1_memHardyH2 hP hfF hg_sub
    have hsplit : hfg.toHardyH2 -
        (memHardyH2_finsupp P (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F))).toHardyH2 =
        h1.toHardyH2 + h2.toHardyH2 := by
      ext ν; simp only [lp.coeFn_sub, lp.coeFn_add, MemHardyH2.coe_toHardyH2, coe_mulConvPoly,
        Pi.sub_apply, Pi.add_apply]
      exact congrFun (by rw [sub_mulConv hP, mulConv_sub hP]; abel :
        mulConv P f g - mulConv P fF gF = mulConv P (f - fF) g + mulConv P fF (g - gF)) ν
    rw [hsplit]; exact (norm_add_le _ _).trans <| add_le_add hb1 <|
      hb2.trans (mul_le_mul_of_nonneg_right (hfF.tsum_le_tsum hfF_pt hf)
        (tsum_nonneg fun _ ↦ norm_nonneg _))
  have htend_norm : Tendsto (fun F : Finset (integers P) ↦
      ‖(memHardyH2_finsupp P (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F))).toHardyH2‖)
      atTop (nhds ‖hfg.toHardyH2‖) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (Metric.tendsto_nhds.mp hnorm_diff ε hε).mono fun F hF ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hF
      exact (abs_norm_sub_norm_le _ _).trans_lt hF
  have htend_sq : Tendsto (fun F : Finset (integers P) ↦
      ∑ ν ∈ (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F)).support,
        ‖mulConvPoly P (truncFinsupp f F) (truncFinsupp g F) ν‖ ^ 2)
      atTop (nhds (‖hfg.toHardyH2‖ ^ 2)) :=
    (htend_norm.pow 2).congr fun F ↦ by
      rw [norm_toHardyH2_sq,
        tsum_eq_sum (s := (mulConvPoly P (truncFinsupp f F) (truncFinsupp g F)).support)
          fun _ hν ↦ by simp [Finsupp.notMem_support_iff.mp hν]]
  rwa [norm_toHardyH2_sq hfg] at htend_sq

private lemma tsum_norm_mulConv_sq_le_of_summable_norm {P : Set ℝ} (hP : IsPrimeSet P)
    {f g : integers P → ℂ} (hf : Summable (fun μ ↦ ‖f μ‖)) (hg : Summable (fun μ ↦ ‖g μ‖)) :
    (∑' ν, ‖mulConv P f g ν‖ ^ 2) ≤
      Real.sqrt (∑' ν, ‖mulConv P f f ν‖ ^ 2) * Real.sqrt (∑' ν, ‖mulConv P g g ν‖ ^ 2) :=
  le_of_tendsto_of_tendsto (tendsto_norm_mulConvPoly_trunc hP hf hg)
    (((tendsto_norm_mulConvPoly_trunc hP hf hf).sqrt).mul
      ((tendsto_norm_mulConvPoly_trunc hP hg hg).sqrt))
    (.of_forall fun F ↦ sum_norm_mulConvPoly_sq_le hP (truncFinsupp f F) (truncFinsupp g F))

private noncomputable def factExp {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) : P →₀ ℕ :=
  Multiplicative.toAdd ((factorizationMulEquiv hP).symm ν)

private lemma factExp_mul {P : Set ℝ} (hP : IsPrimeSet P) (u v : integers P) :
    factExp hP (u * v) = factExp hP u + factExp hP v := by simp [factExp, map_mul]

private def inSubmonoid {P : Set ℝ} (hP : IsPrimeSet P) (Q : Finset P) (ν : integers P) : Prop :=
  (factExp hP ν).support ⊆ Q

private lemma inSubmonoid_mul_iff {P : Set ℝ} (hP : IsPrimeSet P) (Q : Finset P)
    (u v : integers P) :
    inSubmonoid hP Q (u * v) ↔ inSubmonoid hP Q u ∧ inSubmonoid hP Q v := by
  have hsupp : (factExp hP (u * v)).support = (factExp hP u).support ∪ (factExp hP v).support := by
    classical ext p; simp only [factExp_mul, Finsupp.mem_support_iff, Finset.mem_union,
      Finsupp.add_apply]; omega
  simp only [inSubmonoid, hsupp, Finset.union_subset_iff]

private noncomputable def bigOmega {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) : ℕ :=
  (factExp hP ν).sum fun _ k ↦ k

private lemma bigOmega_mul {P : Set ℝ} (hP : IsPrimeSet P) (u v : integers P) :
    bigOmega hP (u * v) = bigOmega hP u + bigOmega hP v := by
  rw [bigOmega, factExp_mul, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; rfl

private lemma summable_pow_bigOmega_inSubmonoid {P : Set ℝ}
    (hP : IsPrimeSet P) (Q : Finset P) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    [DecidablePred (inSubmonoid hP Q)] :
    Summable (fun ν : integers P ↦ if inSubmonoid hP Q ν then ρ ^ bigOmega hP ν else 0) := by
  classical
  have hg := summable_geometric_of_lt_one hρ0 hρ1
  let G : ℝ := ∑' k : ℕ, ρ ^ k
  refine summable_of_sum_le (fun _ ↦ by split_ifs <;> positivity) (c := G ^ Q.card) fun T ↦ ?_
  let K : ℕ := T.sup (bigOmega hP) + 1
  let T_Q : Finset (integers P) := T.filter (inSubmonoid hP Q)
  let box : Finset (Q → ℕ) := Fintype.piFinset fun _ : Q ↦ Finset.range K
  let toTuple : integers P → (Q → ℕ) := fun ν q ↦ factExp hP ν q.1
  have hmaps : ∀ ν ∈ T_Q, toTuple ν ∈ box := fun ν hν ↦ by
    rw [Fintype.mem_piFinset]; intro q; rw [Finset.mem_range]
    have hle : factExp hP ν q.1 ≤ bigOmega hP ν := by
      by_cases hq : q.1 ∈ (factExp hP ν).support
      · exact Finset.single_le_sum (f := fun p ↦ factExp hP ν p) (fun _ _ ↦ Nat.zero_le _) hq
      · rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
    exact Nat.lt_succ_of_le (hle.trans (Finset.le_sup (Finset.mem_filter.mp hν).1))
  have hinj : Set.InjOn toTuple T_Q := fun ν₁ hν₁ ν₂ hν₂ h ↦ by
    have hext : factExp hP ν₁ = factExp hP ν₂ := by
      ext p; by_cases hp : p ∈ Q
      · exact congrFun h ⟨p, hp⟩
      · have h1 : p ∉ (factExp hP ν₁).support := fun hm ↦ hp ((Finset.mem_filter.mp hν₁).2 hm)
        have h2 : p ∉ (factExp hP ν₂).support := fun hm ↦ hp ((Finset.mem_filter.mp hν₂).2 hm)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    exact (factorizationMulEquiv hP).symm.injective (Multiplicative.toAdd.injective hext)
  have hval : ∀ ν ∈ T_Q, ρ ^ bigOmega hP ν = ∏ q : Q, ρ ^ toTuple ν q := fun ν hν ↦ by
    have hsum_eq : bigOmega hP ν = ∑ q : Q, toTuple ν q := by
      rw [bigOmega, Finsupp.sum, Finset.sum_subset (Finset.mem_filter.mp hν).2
        fun _ _ hp ↦ Finsupp.notMem_support_iff.mp hp]
      exact (Finset.sum_coe_sort Q (fun p ↦ factExp hP ν p)).symm
    rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.sum_filter, Finset.sum_congr rfl hval,
    ← Finset.sum_image (f := fun g : Q → ℕ ↦ ∏ q : Q, ρ ^ g q) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0 _).trans ?_
  rw [← Finset.prod_univ_sum (fun _ : Q ↦ Finset.range K) fun (_ : Q) k ↦ ρ ^ k,
    Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _)
    (hg.sum_le_tsum _ fun _ _ ↦ pow_nonneg hρ0 _) Q.card

private noncomputable def radialWeight {P : Set ℝ} (hP : IsPrimeSet P) (Q : Finset P) (r : ℝ)
    (a : integers P → ℂ) (ν : integers P) : ℂ :=
  have := Classical.propDecidable (inSubmonoid hP Q ν)
  if inSubmonoid hP Q ν then a ν * (r : ℂ) ^ bigOmega hP ν else 0

private lemma mulConv_radialWeight {P : Set ℝ} (hP : IsPrimeSet P) (Q : Finset P) (r : ℝ)
    (a b : integers P → ℂ) (ν : integers P) :
    mulConv P (radialWeight hP Q r a) (radialWeight hP Q r b) ν =
      radialWeight hP Q r (mulConv P a b) ν := by
  classical
  simp only [mulConv_eq_sum hP, radialWeight]
  by_cases hν : inSubmonoid hP Q ν
  · simp only [hν, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hmul : uv.1 * uv.2 = ν := (finite_mulFiber hP ν).mem_toFinset.mp huv
    obtain ⟨hu, hv⟩ := (inSubmonoid_mul_iff hP Q uv.1 uv.2).mp (hmul.symm ▸ hν)
    rw [ite_eq_left hu, ite_eq_left hv, ← hmul, bigOmega_mul hP uv.1 uv.2, pow_add]; ring
  · simp only [hν, ↓reduceIte]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have hmul : uv.1 * uv.2 = ν := (finite_mulFiber hP ν).mem_toFinset.mp huv
    have hnot : ¬ (inSubmonoid hP Q uv.1 ∧ inSubmonoid hP Q uv.2) :=
      fun h ↦ hν (hmul ▸ (inSubmonoid_mul_iff hP Q uv.1 uv.2).mpr h)
    by_cases hu : inSubmonoid hP Q uv.1
    · have hv : ¬ inSubmonoid hP Q uv.2 := fun hv ↦ hnot ⟨hu, hv⟩; simp [hv]
    · simp [hu]

private lemma sum_norm_mulConv_sq_le_finset {P : Set ℝ} (hP : IsPrimeSet P)
    {a b : integers P → ℂ} (ha : MemHardyH2 P a) (hb : MemHardyH2 P b)
    (haa : MemHardyH2 P (mulConv P a a)) (hbb : MemHardyH2 P (mulConv P b b))
    (S : Finset (integers P)) :
    ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 ≤
      Real.sqrt (∑' ν, ‖mulConv P a a ν‖ ^ 2) * Real.sqrt (∑' ν, ‖mulConv P b b ν‖ ^ 2) := by
  classical
  let Q : Finset P := S.biUnion fun ν ↦ (factExp hP ν).support
  have hS_Q : ∀ ν ∈ S, inSubmonoid hP Q ν := fun ν hν _ hp ↦ Finset.mem_biUnion.mpr ⟨ν, hν, hp⟩
  let M : ℝ := Real.sqrt (∑' ν, ‖mulConv P a a ν‖ ^ 2) * Real.sqrt (∑' ν, ‖mulConv P b b ν‖ ^ 2)
  have hrad_l1 : ∀ {u : integers P → ℂ}, MemHardyH2 P u → ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      Summable (fun ν ↦ ‖radialWeight hP Q r u ν‖) := fun {u} hu {r} hr0 hr1 ↦ by
    have hgeom := summable_pow_bigOmega_inSubmonoid hP Q (sq_nonneg r) (by nlinarith)
    refine (((memHardyH2_iff_summable_sq.mp hu).add hgeom).mul_left (1 / 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ν ↦ ?_
    simp only [radialWeight]
    by_cases hν : inSubmonoid hP Q ν
    · simp only [hν, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      rw [show (r ^ 2) ^ bigOmega hP ν = (r ^ bigOmega hP ν) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]]
      nlinarith [sq_nonneg (‖u ν‖ - r ^ bigOmega hP ν)]
    · simp only [hν, ↓reduceIte, norm_zero]; positivity
  let rSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hr_ineq : ∀ n : ℕ,
      ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 * (rSeq n) ^ (2 * bigOmega hP ν) ≤ M := fun n ↦ by
    have hr0 : 0 ≤ rSeq n := by
      dsimp only [rSeq]
      linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 2)]
    have hr1 : rSeq n < 1 := by
      dsimp only [rSeq]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hfa := hrad_l1 ha hr0 hr1; have hfb := hrad_l1 hb hr0 hr1
    have hdom : ∀ {u : integers P → ℂ}, MemHardyH2 P (mulConv P u u) →
        (∑' ν, ‖mulConv P (radialWeight hP Q (rSeq n) u) (radialWeight hP Q (rSeq n) u) ν‖ ^ 2) ≤
          ∑' ν, ‖mulConv P u u ν‖ ^ 2 := fun {u} huu ↦ by
      have hle : ∀ ν,
          ‖mulConv P (radialWeight hP Q (rSeq n) u) (radialWeight hP Q (rSeq n) u) ν‖ ^ 2 ≤
            ‖mulConv P u u ν‖ ^ 2 := fun ν ↦ by
        rw [mulConv_radialWeight]; simp only [radialWeight]
        by_cases h : inSubmonoid hP Q ν
        · rw [ite_eq_left h]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1.le)
        · simp [h]
      exact ((memHardyH2_iff_summable_sq.mp huu).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        hle).tsum_le_tsum hle (memHardyH2_iff_summable_sq.mp huu)
    have hsum_ab := memHardyH2_iff_summable_sq.mp (mulConv_l1_memHardyH2 hP hfa hfb).1
    have hlow : ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 * (rSeq n) ^ (2 * bigOmega hP ν) ≤
        ∑' ν, ‖mulConv P (radialWeight hP Q (rSeq n) a) (radialWeight hP Q (rSeq n) b) ν‖ ^ 2 := by
      refine (hsum_ab.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans' (Finset.sum_le_sum fun ν hν ↦ ?_)
      rw [mulConv_radialWeight]
      simp only [radialWeight, hS_Q ν hν, ↓reduceIte, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm 2]; exact le_rfl
    exact hlow.trans <| (tsum_norm_mulConv_sq_le_of_summable_norm hP hfa hfb).trans <|
      mul_le_mul (Real.sqrt_le_sqrt (hdom haa)) (Real.sqrt_le_sqrt (hdom hbb))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr_tendsto : Tendsto rSeq atTop (nhds 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    rwa [sub_zero] at h
  have hlim : Tendsto (fun n : ℕ ↦
      ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 * (rSeq n) ^ (2 * bigOmega hP ν))
      atTop (nhds (∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2)) := by
    rw [show (∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2) =
      ∑ ν ∈ S, ‖mulConv P a b ν‖ ^ 2 * (1 : ℝ) ^ (2 * bigOmega hP ν) by simp]
    exact tendsto_finsetSum S fun _ _ ↦ (hr_tendsto.pow _).const_mul _
  exact le_of_tendsto hlim (.of_forall hr_ineq)

/-- Signed $\mathcal{H}_P^2$ convolution closure. -/
theorem memHardyH2_mulConv_of_sq {P : Set ℝ} (hP : IsPrimeSet P) {a b : integers P → ℂ}
    (ha : MemHardyH2 P a) (hb : MemHardyH2 P b)
    (haa : MemHardyH2 P (mulConv P a a)) (hbb : MemHardyH2 P (mulConv P b b)) :
    MemHardyH2 P (mulConv P a b) :=
  memHardyH2_iff_summable_sq.mpr <| summable_of_sum_le (fun _ ↦ sq_nonneg _)
    (sum_norm_mulConv_sq_le_finset hP ha hb haa hbb)

/-- Signed multiplicative Cauchy--Schwarz inequality in $\mathcal{H}_P^2$. -/
theorem tsum_norm_mulConv_sq_le {P : Set ℝ} (hP : IsPrimeSet P) {a b : integers P → ℂ}
    (ha : MemHardyH2 P a) (hb : MemHardyH2 P b)
    (haa : MemHardyH2 P (mulConv P a a)) (hbb : MemHardyH2 P (mulConv P b b)) :
    (∑' ν, ‖mulConv P a b ν‖ ^ 2) ≤
      Real.sqrt (∑' ν, ‖mulConv P a a ν‖ ^ 2) * Real.sqrt (∑' ν, ‖mulConv P b b ν‖ ^ 2) :=
  (memHardyH2_iff_summable_sq.mp (memHardyH2_mulConv_of_sq hP ha hb haa hbb)).tsum_le_of_sum_le
    (sum_norm_mulConv_sq_le_finset hP ha hb haa hbb)

/-- Invertible outerness criterion. -/
theorem isOuter_of_mulConv_eq_deltaOne {P : Set ℝ} (hP : IsPrimeSet P)
    {a g : integers P → ℂ} (ha : MemHardyH2 P a) (haa : MemHardyH2 P (mulConv P a a))
    (hg : MemHardyH2 P g) (hinv : mulConv P a g = deltaOne P)
    (hgg : MemHardyH2 P (mulConv P (fun ν ↦ (‖g ν‖ : ℂ)) (fun ν ↦ (‖g ν‖ : ℂ)))) :
    IsOuter hP a := by
  classical
  refine isOuter_of_dense_finsupp hP ha (fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  have hsingle := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp hsingle (ε / 2) (half_pos hε)).exists_forall_of_atTop
  let q : integers P →₀ ℂ := truncFinsupp x S
  have hq_eq : (memHardyH2_finsupp P q).toHardyH2 = ∑ ν ∈ S, lp.single 2 ν (x ν) := by
    ext μ; rw [MemHardyH2.coe_toHardyH2, truncFinsupp_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.single_apply, Finset.sum_pi_single]
  have hdist_q : dist x (memHardyH2_finsupp P q).toHardyH2 < ε / 2 := by
    rw [hq_eq, dist_comm]; exact hS S Finset.Subset.rfl
  let Cq : ℝ := (∑ ν ∈ q.support, ‖q ν‖) + 1
  have hCq : 0 < Cq := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  let Ca : ℝ := Real.sqrt (∑' ν, ‖mulConv P a a ν‖ ^ 2) + 1
  have hCa : 0 < Ca := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  let δ : ℝ := ((ε / (4 * Cq)) ^ 2 / Ca) ^ 2
  let G_abs : integers P → ℂ := mulConv P (fun ν ↦ (‖g ν‖ : ℂ)) (fun ν ↦ (‖g ν‖ : ℂ))
  have hG_sum : Summable (fun ν ↦ ‖G_abs ν‖ ^ 2) := memHardyH2_iff_summable_sq.mp hgg
  obtain ⟨T, hT⟩ := (Metric.tendsto_nhds.mp hG_sum.hasSum δ (by positivity)).exists_forall_of_atTop
  have hT_tail : (∑' ν, ‖G_abs ν‖ ^ 2) - ∑ ν ∈ T, ‖G_abs ν‖ ^ 2 < δ := by
    have h1 := hT T Finset.Subset.rfl
    rwa [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hG_sum.sum_le_tsum T fun _ _ ↦ sq_nonneg _))] at h1
  let F : Finset (integers P) := iicFinset hP (∑ ν ∈ T, (ν : ℝ))
  let pF : integers P →₀ ℂ := truncFinsupp g F; let rem : integers P → ℂ := g - pF
  have hrem_h2 : MemHardyH2 P rem := Memℓp.sub hg (memHardyH2_finsupp P pF)
  have hrem_conv_le : ∀ ν, ‖mulConv P rem rem ν‖ ≤ ‖G_abs ν‖ := fun ν ↦ by
    rw [mulConv_eq_sum hP, show ‖G_abs ν‖ =
      ∑ uv ∈ (finite_mulFiber hP ν).toFinset, ‖g uv.1‖ * ‖g uv.2‖ from
      norm_mulConv_ofReal_nonneg hP (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ν]
    have hle_rem : ∀ μ, ‖rem μ‖ ≤ ‖g μ‖ := fun μ ↦ by
      simp only [rem, pF, Pi.sub_apply, truncFinsupp_apply]; split_ifs <;> simp
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun uv _ ↦ by
      rw [norm_mul]; exact mul_le_mul (hle_rem uv.1) (hle_rem uv.2) (norm_nonneg _) (norm_nonneg _)
  have hrem_zero_T : ∀ ν ∈ T, mulConv P rem rem ν = 0 := fun ν hν ↦ by
    rw [mulConv_eq_sum hP]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
    obtain ⟨hu, -⟩ := divisor_le_of_mul_eq hP ((finite_mulFiber hP ν).mem_toFinset.mp huv)
    have huF : uv.1 ∈ F := mem_iicFinset_iff.mpr
      (hu.trans (Finset.single_le_sum (fun μ _ ↦ (hP.pos_of_mem_integers μ.2).le) hν))
    simp [rem, pF, truncFinsupp_apply, huF]
  have hrem_sq_sum : Summable (fun ν ↦ ‖mulConv P rem rem ν‖ ^ 2) :=
    hG_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ν ↦
      pow_le_pow_left₀ (norm_nonneg _) (hrem_conv_le ν) 2
  have hrem_tsum_lt : (∑' ν, ‖mulConv P rem rem ν‖ ^ 2) < δ := by
    have hp : ∀ ν, ‖mulConv P rem rem ν‖ ^ 2 + (if ν ∈ T then ‖G_abs ν‖ ^ 2 else 0) ≤
        ‖G_abs ν‖ ^ 2 := fun ν ↦ by
      by_cases hν : ν ∈ T
      · simp [hν, hrem_zero_T ν hν]
      · simp only [hν, ↓reduceIte, add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (hrem_conv_le ν) 2
    have hsT : Summable (fun ν ↦ if ν ∈ T then ‖G_abs ν‖ ^ 2 else 0) :=
      summable_of_ne_finset_zero (s := T) fun _ hν ↦ ite_eq_right hν
    have hadd := (hrem_sq_sum.add hsT).tsum_le_tsum hp hG_sum
    rw [hrem_sq_sum.tsum_add hsT, tsum_eq_sum (s := T) fun _ hν ↦ ite_eq_right hν,
      Finset.sum_congr rfl fun _ hν ↦ ite_eq_left hν] at hadd; linarith
  have herr_h2 : MemHardyH2 P (deltaOne P - mulConv P a pF) :=
    Memℓp.sub (memHardyH2_deltaOne P) (memHardyH2_mulConv_finsupp hP ha pF)
  have herr_sq_le : ‖herr_h2.toHardyH2‖ ^ 2 ≤ Ca * Real.sqrt δ := by
    rw [norm_toHardyH2_sq]
    simp_rw [congrFun (by rw [← hinv, ← mulConv_sub hP] :
      deltaOne P - mulConv P a pF = mulConv P a rem)]
    exact (tsum_norm_mulConv_sq_le hP ha hrem_h2 haa
      (memHardyH2_iff_summable_sq.mpr hrem_sq_sum)).trans <|
        mul_le_mul (by dsimp [Ca]; linarith) (Real.sqrt_le_sqrt hrem_tsum_lt.le)
          (Real.sqrt_nonneg _) hCa.le
  have herr_norm_le : ‖herr_h2.toHardyH2‖ ≤ ε / (4 * Cq) := by
    rw [← Real.sqrt_sq (norm_nonneg herr_h2.toHardyH2)]
    refine (Real.sqrt_le_sqrt herr_sq_le).trans_eq ?_
    rw [show Real.sqrt δ = (ε / (4 * Cq)) ^ 2 / Ca from Real.sqrt_sq (by positivity),
      mul_div_cancel₀ _ hCa.ne', Real.sqrt_sq (by positivity)]
  let c : integers P →₀ ℂ := mulConvPoly P pF q
  refine ⟨(memHardyH2_mulConv_finsupp hP ha c).toHardyH2, ⟨c, rfl⟩, ?_⟩
  have hdiff_qc : (memHardyH2_finsupp P q).toHardyH2 -
      (memHardyH2_mulConv_finsupp hP ha c).toHardyH2 =
      (memHardyH2_mulConv_finsupp hP herr_h2 q).toHardyH2 := by
    ext ν; simp only [lp.coeFn_sub, MemHardyH2.coe_toHardyH2, Pi.sub_apply]
    exact (congrFun (by rw [sub_mulConv hP, mulConv_deltaOne_left, coe_mulConvPoly,
      mulConv_assoc hP] : mulConv P (deltaOne P - mulConv P a pF) q =
        q - mulConv P a (mulConvPoly P pF q)) ν).symm
  have hdist_qc : dist (memHardyH2_finsupp P q).toHardyH2
      (memHardyH2_mulConv_finsupp hP ha c).toHardyH2 < ε / 2 := by
    rw [dist_eq_norm, hdiff_qc]
    calc ‖(memHardyH2_mulConv_finsupp hP herr_h2 q).toHardyH2‖
        ≤ (∑ ν ∈ q.support, ‖q ν‖) * ‖herr_h2.toHardyH2‖ :=
          norm_mulConv_finsupp_toHardyH2_le hP herr_h2 q
      _ ≤ Cq * (ε / (4 * Cq)) := mul_le_mul (by dsimp [Cq]; linarith) herr_norm_le
          (norm_nonneg _) hCq.le
      _ = ε / 4 := by field_simp [hCq.ne']
      _ < ε / 2 := by linarith
  exact (dist_triangle x (memHardyH2_finsupp P q).toHardyH2 _).trans_lt (by linarith)

/-- **Outerness of the multiplicative unit.**
For every Beurling prime set $P$, $\delta_1$ is outer in $\mathcal{H}_P^2$. -/
theorem isOuter_deltaOne {P : Set ℝ} (hP : IsPrimeSet P) : IsOuter hP (deltaOne P) := by
  have hnorm_delta : (fun ν : integers P ↦ (‖deltaOne P ν‖ : ℂ)) = deltaOne P := by
    ext ν; by_cases h : ν = 1
    · subst h; simp
    · simp [deltaOne_of_ne_one h]
  exact isOuter_of_mulConv_eq_deltaOne hP (memHardyH2_deltaOne P)
    (by rw [mulConv_deltaOne_left]; exact memHardyH2_deltaOne P) (memHardyH2_deltaOne P)
    (mulConv_deltaOne_left P _)
    (by rw [hnorm_delta, mulConv_deltaOne_left]; exact memHardyH2_deltaOne P)

/-! ### 4. Helson's Conjecture for Beurling Systems -/

/-- System-wise Helson property for a Beurling prime sequence $q : \mathbb{N} \to \mathbb{R}$:
for every outer element $a \in \mathcal{H}_{\mathrm{im}(q)}^2$ and Beurling character
$\chi_0 : \mathrm{im}(q) \to \mathbb{T}$, the twisted Dirichlet series $f_{a, \chi}$ has no zeros
in its open half-plane of pointwise convergence. -/
def HelsonPropertyFor {q : ℕ → ℝ} (hq : IsPrimeSeq q) : Prop :=
  ∀ (a : integers (Set.range q) → ℂ), IsOuter hq.isPrimeSet_range a →
    ∀ (χ₀ : Set.range q → Circle) (s : ℂ),
      genAbscissaConv
        (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (twistCoeff hq.isPrimeSet_range χ₀ a)) < s.re →
      genDirichletSum
        (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (twistCoeff hq.isPrimeSet_range χ₀ a)) s ≠ 0

/-- Definitional unfolding of `PaperLib.Beurling.HelsonPropertyFor`. -/
theorem helsonPropertyFor_def {q : ℕ → ℝ} (hq : IsPrimeSeq q) :
    HelsonPropertyFor hq ↔
      ∀ (a : integers (Set.range q) → ℂ), IsOuter hq.isPrimeSet_range a →
        ∀ (χ₀ : Set.range q → Circle) (s : ℂ),
          genAbscissaConv
            (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
            (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
              (twistCoeff hq.isPrimeSet_range χ₀ a)) < s.re →
          genDirichletSum
            (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
            (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
              (twistCoeff hq.isPrimeSet_range χ₀ a)) s ≠ 0 := Iff.rfl

/-- **Helson's Conjecture for Beurling Systems.** -/
def HelsonConjecture : Prop :=
  ∀ (q : ℕ → ℝ) (hq : IsPrimeSeq q),
    SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n)) →
    HelsonPropertyFor hq

/-- Definitional unfolding of `PaperLib.Beurling.HelsonConjecture`. -/
theorem helsonConjecture_def :
    HelsonConjecture ↔ ∀ (q : ℕ → ℝ) (hq : IsPrimeSeq q),
      SatisfiesBohrCondition
        (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n)) →
      HelsonPropertyFor hq := Iff.rfl

/-- Conditional specialization of `PaperLib.Beurling.HelsonConjecture` to any Bohr-spaced prime
sequence. -/
theorem HelsonConjecture.helsonPropertyFor (h : HelsonConjecture) {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))) :
    HelsonPropertyFor hq := h q hq hbohr

/-- Conditional specialization of `PaperLib.Beurling.HelsonPropertyFor` at the trivial character. -/
theorem HelsonPropertyFor.genDirichletSum_ne_zero_of_trivialChar {q : ℕ → ℝ} {hq : IsPrimeSeq q}
    (h : HelsonPropertyFor hq) {a : integers (Set.range q) → ℂ}
    (ha : IsOuter hq.isPrimeSet_range a) {s : ℂ}
    (hs : genAbscissaConv
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ a) < s.re) :
    genDirichletSum
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ a) s ≠ 0 := by
  have h1 := h a ha (fun _ ↦ 1) s; rw [twistCoeff_const_one] at h1; exact h1 hs

/-- Unconditional evaluation of the twisted Dirichlet series of $\delta_1$. -/
theorem genDirichletSum_twistCoeff_deltaOne {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (χ₀ : P → Circle) (s : ℂ) :
    genDirichletSum (fun n ↦ Real.log (integerSeq hP hne n))
      (seqCoeff hP hne (twistCoeff hP χ₀ (deltaOne P))) s = 1 := by
  rw [twistCoeff_deltaOne, deltaOne_eq_single, genDirichletSum_seqCoeff_finsupp hP hne]; simp

/-- Unconditional unit-element nonvanishing for Helson's conjecture at $a = \delta_1$. -/
theorem genDirichletSum_deltaOne_ne_zero {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (χ₀ : Set.range q → Circle) (s : ℂ) :
    genDirichletSum
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n))
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
        (twistCoeff hq.isPrimeSet_range χ₀ (deltaOne (Set.range q)))) s ≠ 0 := by
  rw [genDirichletSum_twistCoeff_deltaOne (hne := ⟨q 0, Set.mem_range_self 0⟩)]; exact one_ne_zero

/-- Active hypothesis witness: `Nat.nth Nat.Prime` satisfies Bohr's frequency-gap condition. -/
theorem satisfiesBohrCondition_nth_prime :
    SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq isPrimeSeq_nth_prime.isPrimeSet_range
        ⟨(Nat.nth Nat.Prime 0 : ℝ), Set.mem_range_self 0⟩ n)) := by
  have hrange : Set.range (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ)) = ordinaryPrimeSet := by
    ext x; simp only [Set.mem_range, mem_ordinaryPrimeSet_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n, hn⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩; exact ⟨Nat.count Nat.Prime p, congrArg Nat.cast (Nat.nth_count hp)⟩
  have hseq : integerSeq isPrimeSeq_nth_prime.isPrimeSet_range
      ⟨(Nat.nth Nat.Prime 0 : ℝ), Set.mem_range_self 0⟩ = fun n : ℕ ↦ (n : ℝ) + 1 := by
    symm; refine eq_integerSeq _ _ (fun a b hab ↦ by linarith [Nat.cast_lt (α := ℝ).mpr hab]) ?_
    rw [hrange, ← range_integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty,
      funext integerSeq_ordinaryPrimeSet]
  simpa [hseq] using satisfiesBohrCondition_log_add_one

end PaperLib.Beurling
