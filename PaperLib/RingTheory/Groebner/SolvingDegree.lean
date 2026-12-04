module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases

/-!
# Macaulay Matrices, Degree of Regularity, Solving Degree, and Salizzoni's Theorem

This module develops the general commutative-algebra framework linking the degree of regularity
$d_{\mathrm{reg}}(F)$ of a multivariate polynomial system $F \subseteq K[x_i]_{i \in \sigma}$
over a field $K$ to its solving degree $d_{\mathrm{sol}}(F)$ under a degree-compatible monomial
order, culminating in Salizzoni's upper bound
$$d_{\mathrm{sol}}(F) \le \max\left\{d_{\mathrm{reg}}(F) + 1,\ \max_{f \in F} \deg(f)\right\}.$$

## Main declarations

* `MvPolynomial.topComponent`, `MvPolynomial.topComponentSet`:
  the top homogeneous component $f^{\mathrm{top}}$ of a polynomial $f$ and the set
  $F^{\mathrm{top}} = \{f^{\mathrm{top}} \mid f \in F\}$.
* `MvPolynomial.macaulaySpace`, `MvPolynomial.IsMacaulayClosed`, `MvPolynomial.macaulayClosure`:
  the degree-$\le d$ Macaulay row space and the iterated degree-$\le d$ Macaulay closure
  (capturing linear algebra and degree-fall re-multiplications at degree $\le d$ as performed by
  F4, XL, and MutantXL).
* `MvPolynomial.IsRegularAtDegree`, `MvPolynomial.idealRegularityDegree`,
  `MvPolynomial.regularityDegree`:
  regularity at degree $d$ ($I \cap R_{\sigma, d} = R_{\sigma, d}$) and the Bardet–Faugère–Salvy
  degree of regularity $d_{\mathrm{reg}}(F) = d_{\mathrm{reg}}((F^{\mathrm{top}}))$.
* `MonomialOrder.isDegreeCompatible_degRevLex`:
  the graded reverse lexicographic order `TauCeti.MonomialOrder.degRevLex` is degree-compatible.
* `MonomialOrder.IsSolvedAtDegree`, `MonomialOrder.solvingDegree`:
  solving at degree $d$ (`m.IsGroebnerBasis (macaulayClosure F d) (Ideal.span F)`) and the solving
  degree $d_{\mathrm{sol}}(F)$.
* `MonomialOrder.solvingDegree_le_max_regularityDegree_add_one`:
  Salizzoni's Theorem (`Salizzoni 2023`), proved via an inductive degree-drop lemma on
  `MvPolynomial.macaulayClosure`.
* `MonomialOrder.solvingDegree_singleton_X`, `MonomialOrder.solvingDegree_salizzoni_sharp_witness`:
  exact solving degree computations for the positive-dimensional ideal $\{x_0\}$
  ($d_{\mathrm{sol}} = 1$) and the degree-fall system
  $\{x_0^2, x_1^2, x_0 x_1 + 1\} \subset \mathbb{Q}[x_0, x_1]$
  ($d_{\mathrm{reg}} = 2$, $d_{\mathrm{sol}} = 3$), showing that Salizzoni's bound is sharp.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace MvPolynomial

/-! ### Top Homogeneous Components -/

section TopComponent

variable {σ R : Type*} [CommSemiring R]

/-- The homogeneous component of highest total degree $f^{\mathrm{top}}$ of a multivariate
polynomial $f \in R[x_i]_{i \in \sigma}$. -/
def topComponent (f : MvPolynomial σ R) : MvPolynomial σ R :=
  homogeneousComponent f.totalDegree f

theorem topComponent_def (f : MvPolynomial σ R) :
    topComponent f = homogeneousComponent f.totalDegree f := by rfl

@[simp]
theorem topComponent_zero : topComponent (0 : MvPolynomial σ R) = 0 := by
  simp [topComponent]

/-- The top component $f^{\mathrm{top}}$ is homogeneous of degree `f.totalDegree`. -/
theorem isHomogeneous_topComponent (f : MvPolynomial σ R) :
    (topComponent f).IsHomogeneous f.totalDegree :=
  homogeneousComponent_isHomogeneous f.totalDegree f

/-- For every monomial exponent `d`, `(topComponent f).coeff d` agrees with `f.coeff d` when
`d.degree = f.totalDegree` and vanishes otherwise. -/
theorem coeff_topComponent (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (topComponent f).coeff d = if d.degree = f.totalDegree then f.coeff d else 0 := by
  rw [topComponent, coeff_homogeneousComponent]

/-- The top component of a nonzero polynomial is nonzero. -/
theorem topComponent_ne_zero {f : MvPolynomial σ R} (hf : f ≠ 0) :
    topComponent f ≠ 0 :=
  homogeneousComponent_totalDegree_ne_zero f hf

/-- The total degree of $f^{\mathrm{top}}$ equals `f.totalDegree`. -/
@[simp]
theorem totalDegree_topComponent (f : MvPolynomial σ R) :
    (topComponent f).totalDegree = f.totalDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (isHomogeneous_topComponent f).totalDegree (topComponent_ne_zero hf)

/-- A homogeneous polynomial equals its own top component. -/
theorem topComponent_eq_self_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : topComponent f = f := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · rw [topComponent, hf.totalDegree hf0,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hf)]
    simp

/-- Adding a polynomial of strictly smaller total degree does not change the top component. -/
theorem topComponent_add_of_totalDegree_lt {f g : MvPolynomial σ R}
    (h : g.totalDegree < f.totalDegree) :
    topComponent (f + g) = topComponent f := by
  have hdeg : (f + g).totalDegree = f.totalDegree := by
    apply le_antisymm
    · exact (totalDegree_add f g).trans (max_le le_rfl h.le)
    · by_contra! hlt
      have hle : f.totalDegree ≤ max (f + g).totalDegree g.totalDegree := by
        rw [totalDegree]
        refine Finset.sup_le fun d hd ↦ ?_
        by_cases hdg : d ∈ g.support
        · exact (le_totalDegree hdg).trans (le_max_right _ _)
        · have hdfg : d ∈ (f + g).support := by
            rw [mem_support_iff]
            simpa [notMem_support_iff.mp hdg] using mem_support_iff.mp hd
          exact (le_totalDegree hdfg).trans (le_max_left _ _)
      exact not_lt_of_ge hle (max_lt hlt h)
  rw [topComponent, hdeg, map_add,
    homogeneousComponent_eq_zero _ g h, add_zero, ← topComponent]

/-- Adding a constant to a polynomial of positive total degree preserves its top component. -/
@[simp]
theorem topComponent_add_C {f : MvPolynomial σ R} (c : R) (hf : 0 < f.totalDegree) :
    topComponent (f + C c) = topComponent f :=
  topComponent_add_of_totalDegree_lt (by simpa [totalDegree_C] using hf)

/-- The set $F^{\mathrm{top}} = \{f^{\mathrm{top}} \mid f \in F\}$ of top homogeneous components
of a polynomial family $F$. -/
def topComponentSet (F : Set (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  topComponent '' F

theorem topComponentSet_def (F : Set (MvPolynomial σ R)) :
    topComponentSet F = topComponent '' F := by rfl

theorem mem_topComponentSet_iff {F : Set (MvPolynomial σ R)} {g : MvPolynomial σ R} :
    g ∈ topComponentSet F ↔ ∃ f ∈ F, topComponent f = g := Iff.rfl

@[simp]
theorem topComponentSet_empty :
    topComponentSet (∅ : Set (MvPolynomial σ R)) = ∅ := by
  simp [topComponentSet]

@[simp]
theorem topComponentSet_union (F G : Set (MvPolynomial σ R)) :
    topComponentSet (F ∪ G) = topComponentSet F ∪ topComponentSet G :=
  Set.image_union topComponent F G

theorem topComponentSet_mono {F G : Set (MvPolynomial σ R)} (h : F ⊆ G) :
    topComponentSet F ⊆ topComponentSet G :=
  Set.image_mono h

end TopComponent

section TopComponentRing

variable {σ R : Type*} [CommRing R]

/-- Subtracting a polynomial of strictly smaller total degree does not change the top component. -/
theorem topComponent_sub_of_totalDegree_lt {f g : MvPolynomial σ R}
    (h : g.totalDegree < f.totalDegree) :
    topComponent (f - g) = topComponent f := by
  rw [sub_eq_add_neg]
  exact topComponent_add_of_totalDegree_lt (by simpa [totalDegree_neg] using h)

/-- Subtracting a constant from a polynomial of positive total degree preserves its top
component. -/
@[simp]
theorem topComponent_sub_C {f : MvPolynomial σ R} (c : R) (hf : 0 < f.totalDegree) :
    topComponent (f - C c) = topComponent f :=
  topComponent_sub_of_totalDegree_lt (by simpa [totalDegree_C] using hf)

end TopComponentRing

/-! ### Macaulay Row Spaces, Iterated Macaulay Closure, and Degree of Regularity -/

section MacaulayAndRegularity

variable {σ K : Type*} [CommSemiring K]

/-- The row space of the Macaulay matrix $M_{\le d}(F)$ of degree $d$: the $K$-submodule of
$K[x_i]_{i \in \sigma}$ spanned by the shifted polynomials $x^\alpha f$ with $f \in F$ and
$\deg(x^\alpha) + \deg(f) \le d$. -/
def macaulaySpace (F : Set (MvPolynomial σ K)) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {q : MvPolynomial σ K |
    ∃ α : σ →₀ ℕ, ∃ f ∈ F, α.degree + f.totalDegree ≤ d ∧ q = monomial α 1 * f}

theorem monomial_mul_mem_macaulaySpace {F : Set (MvPolynomial σ K)} {d : ℕ}
    {α : σ →₀ ℕ} {f : MvPolynomial σ K} (hf : f ∈ F) (hdeg : α.degree + f.totalDegree ≤ d) :
    monomial α 1 * f ∈ macaulaySpace F d :=
  Submodule.subset_span ⟨α, f, hf, hdeg, rfl⟩

theorem mem_macaulaySpace_of_mem {F : Set (MvPolynomial σ K)} {d : ℕ}
    {f : MvPolynomial σ K} (hf : f ∈ F) (hdeg : f.totalDegree ≤ d) :
    f ∈ macaulaySpace F d := by
  simpa using monomial_mul_mem_macaulaySpace hf (α := 0) (by simpa using hdeg)

theorem macaulaySpace_mono_degree {F : Set (MvPolynomial σ K)} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    macaulaySpace F d₁ ≤ macaulaySpace F d₂ :=
  Submodule.span_mono fun _ ⟨α, f, hf, hdeg, hq⟩ ↦ ⟨α, f, hf, hdeg.trans h, hq⟩

theorem macaulaySpace_le_ideal_span (F : Set (MvPolynomial σ K)) (d : ℕ) :
    (macaulaySpace F d : Set (MvPolynomial σ K)) ⊆ Ideal.span F := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α, f, hf, -, rfl⟩ := hq
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hf)
  | zero => exact Ideal.zero_mem _
  | add _ _ _ _ hx hy => exact Ideal.add_mem _ hx hy
  | smul c _ _ hx =>
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hx

theorem totalDegree_le_of_mem_macaulaySpace {F : Set (MvPolynomial σ K)} {d : ℕ}
    {p : MvPolynomial σ K} (hp : p ∈ macaulaySpace F d) :
    p.totalDegree ≤ d := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α, f, -, hdeg, rfl⟩ := hq
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans hdeg)
  | zero => simp
  | add x y _ _ hx hy => exact (totalDegree_add x y).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, algebraMap_eq]
    exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hx)

/-- A $K$-submodule `V` of $K[x_i]_{i \in \sigma}$ is *Macaulay-closed* for `(F, d)` if it
contains every generator $f \in F$ of total degree $\le d$ and is closed under multiplication by
any monomial $x^\alpha$ whenever $\deg(x^\alpha) + \deg(g) \le d$. -/
def IsMacaulayClosed (F : Set (MvPolynomial σ K)) (d : ℕ)
    (V : Submodule K (MvPolynomial σ K)) : Prop :=
  (∀ f ∈ F, f.totalDegree ≤ d → f ∈ V) ∧
  (∀ g ∈ V, ∀ α : σ →₀ ℕ, α.degree + g.totalDegree ≤ d → monomial α 1 * g ∈ V)

/-- The *iterated degree-$\le d$ Macaulay closure* of a polynomial system $F$: the smallest
$K$-submodule of $K[x_i]_{i \in \sigma}$ containing all $f \in F$ of degree $\le d$ and closed
under degree-$\le d$ monomial shifts $g \mapsto x^\alpha g$ whenever
$\deg(x^\alpha) + \deg(g) \le d$. This models linear elimination on Macaulay matrices together
with degree-fall re-multiplications up to degree $d$ (as in F4, XL, and MutantXL). -/
def macaulayClosure (F : Set (MvPolynomial σ K)) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  sInf {V : Submodule K (MvPolynomial σ K) | IsMacaulayClosed F d V}

theorem isMacaulayClosed_macaulayClosure (F : Set (MvPolynomial σ K)) (d : ℕ) :
    IsMacaulayClosed F d (macaulayClosure F d) :=
  ⟨fun f hf hdeg ↦ Submodule.mem_sInf.mpr fun _ hV ↦ hV.1 f hf hdeg,
    fun g hg α hdeg ↦ Submodule.mem_sInf.mpr fun V hV ↦
      hV.2 g (Submodule.mem_sInf.mp hg V hV) α hdeg⟩

theorem mem_macaulayClosure_of_mem {F : Set (MvPolynomial σ K)} {d : ℕ}
    {f : MvPolynomial σ K} (hf : f ∈ F) (hdeg : f.totalDegree ≤ d) :
    f ∈ macaulayClosure F d :=
  (isMacaulayClosed_macaulayClosure F d).1 f hf hdeg

theorem monomial_mul_mem_macaulayClosure {F : Set (MvPolynomial σ K)} {d : ℕ}
    {g : MvPolynomial σ K} (hg : g ∈ macaulayClosure F d) {α : σ →₀ ℕ}
    (hdeg : α.degree + g.totalDegree ≤ d) :
    monomial α 1 * g ∈ macaulayClosure F d :=
  (isMacaulayClosed_macaulayClosure F d).2 g hg α hdeg

theorem macaulayClosure_le_of_isMacaulayClosed {F : Set (MvPolynomial σ K)} {d : ℕ}
    {V : Submodule K (MvPolynomial σ K)} (hV : IsMacaulayClosed F d V) :
    macaulayClosure F d ≤ V :=
  sInf_le hV

theorem macaulaySpace_le_macaulayClosure (F : Set (MvPolynomial σ K)) (d : ℕ) :
    macaulaySpace F d ≤ macaulayClosure F d := by
  rw [macaulaySpace, Submodule.span_le]
  rintro _ ⟨α, f, hf, hdeg, rfl⟩
  exact monomial_mul_mem_macaulayClosure
    (mem_macaulayClosure_of_mem hf (Nat.le_of_add_left_le hdeg)) hdeg

theorem macaulayClosure_mono_degree {F : Set (MvPolynomial σ K)} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    macaulayClosure F d₁ ≤ macaulayClosure F d₂ :=
  macaulayClosure_le_of_isMacaulayClosed
    ⟨fun _ hf hdeg ↦ mem_macaulayClosure_of_mem hf (hdeg.trans h),
      fun _ hg _ hdeg ↦ monomial_mul_mem_macaulayClosure hg (hdeg.trans h)⟩

theorem macaulayClosure_le_ideal_span (F : Set (MvPolynomial σ K)) (d : ℕ) :
    (macaulayClosure F d : Set (MvPolynomial σ K)) ⊆ Ideal.span F := by
  have hle : macaulayClosure F d ≤ (Ideal.span F).restrictScalars K :=
    macaulayClosure_le_of_isMacaulayClosed
      ⟨fun _ hf _ ↦ Ideal.subset_span hf, fun _ hg _ _ ↦ Ideal.mul_mem_left _ _ hg⟩
  exact fun _ hp ↦ hle hp

theorem totalDegree_le_of_mem_macaulayClosure {F : Set (MvPolynomial σ K)} {d : ℕ}
    {p : MvPolynomial σ K} (hp : p ∈ macaulayClosure F d) :
    p.totalDegree ≤ d := by
  let V : Submodule K (MvPolynomial σ K) :=
    { carrier := {q | q.totalDegree ≤ d}
      add_mem' := fun hx hy ↦ (totalDegree_add _ _).trans (max_le hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        change (c • x).totalDegree ≤ d
        rw [Algebra.smul_def, algebraMap_eq]
        exact (totalDegree_mul _ _).trans (by simpa [totalDegree_C] using hx) }
  have hV : IsMacaulayClosed F d V :=
    ⟨fun _ _ hdeg ↦ hdeg, fun _ _ _ hdeg ↦
      (totalDegree_mul _ _).trans
        ((Nat.add_le_add_right (totalDegree_monomial_le _ _) _).trans hdeg)⟩
  exact macaulayClosure_le_of_isMacaulayClosed hV hp

private lemma monomial_mul_mem_macaulaySpace_of_mem {F : Set (MvPolynomial σ K)}
    {d : ℕ} {h : MvPolynomial σ K} (hh : h ∈ macaulaySpace F d) (α : σ →₀ ℕ) (c : K) :
    monomial α c * h ∈ macaulaySpace F (α.degree + d) := by
  induction hh using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨β, f, hf, hdeg, rfl⟩ := hq
    have hmul : monomial α c * (monomial β 1 * f) = c • (monomial (α + β) 1 * f) := by
      rw [← mul_assoc, monomial_mul_monomial, mul_one, ← smul_mul_assoc, smul_monomial,
        smul_eq_mul, mul_one]
    rw [hmul]
    refine Submodule.smul_mem _ c (monomial_mul_mem_macaulaySpace hf ?_)
    rw [map_add, add_assoc]
    exact Nat.add_le_add_left hdeg _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

/-- Every polynomial in `Ideal.span F` lies in `macaulaySpace F M` for some sufficiently large
degree `M`. -/
theorem exists_mem_macaulaySpace_of_mem_span {F : Set (MvPolynomial σ K)}
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span F) :
    ∃ M : ℕ, p ∈ macaulaySpace F M := by
  classical
  induction hp using Submodule.span_induction with
  | mem f hf => exact ⟨f.totalDegree, mem_macaulaySpace_of_mem hf le_rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨M₁, hM₁⟩ := hx
    obtain ⟨M₂, hM₂⟩ := hy
    exact ⟨max M₁ M₂, Submodule.add_mem _
      (macaulaySpace_mono_degree (le_max_left M₁ M₂) hM₁)
      (macaulaySpace_mono_degree (le_max_right M₁ M₂) hM₂)⟩
  | smul r x _ hx =>
    obtain ⟨M, hM⟩ := hx
    refine ⟨r.totalDegree + M, ?_⟩
    have hr : r • x = ∑ α ∈ r.support, monomial α (r.coeff α) * x := by
      rw [smul_eq_mul, ← Finset.sum_mul, ← r.as_sum]
    rw [hr]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    exact macaulaySpace_mono_degree (Nat.add_le_add_right (le_totalDegree hα) M)
      (monomial_mul_mem_macaulaySpace_of_mem hM α (r.coeff α))

/-- An ideal $I \subseteq K[x_i]_{i \in \sigma}$ is regular at degree $d$ if $I \cap R_{\sigma, d}
= R_{\sigma, d}$, i.e., $I$ contains every homogeneous polynomial of total degree $d$. -/
def IsRegularAtDegree (I : Ideal (MvPolynomial σ K)) (d : ℕ) : Prop :=
  ∀ p : MvPolynomial σ K, p.IsHomogeneous d → p ∈ I

theorem isRegularAtDegree_iff {I : Ideal (MvPolynomial σ K)} {d : ℕ} :
    IsRegularAtDegree I d ↔ ∀ p : MvPolynomial σ K, p.IsHomogeneous d → p ∈ I := Iff.rfl

theorem IsRegularAtDegree.mono_ideal {I J : Ideal (MvPolynomial σ K)} {d : ℕ}
    (h : IsRegularAtDegree I d) (hIJ : I ≤ J) :
    IsRegularAtDegree J d :=
  fun p hp ↦ hIJ (h p hp)

/-- Every exponent $\delta : \sigma \to_0 \mathbb{N}$ of total degree $\ge d_0$ decomposes as
$\delta = \alpha + \gamma$ with $\gamma.\mathrm{degree} = d_0$. -/
theorem exists_add_eq_of_degree_ge {δ : σ →₀ ℕ} {d₀ : ℕ} (h : d₀ ≤ δ.degree) :
    ∃ α γ : σ →₀ ℕ, δ = α + γ ∧ γ.degree = d₀ := by
  classical
  induction d₀ generalizing δ with
  | zero => exact ⟨δ, 0, by simp, by simp⟩
  | succ d ih =>
    have hpos : 0 < δ.degree := Nat.lt_of_lt_of_le (Nat.succ_pos d) h
    have hne : δ ≠ 0 := by rintro rfl; simp at hpos
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hδi : 1 ≤ δ i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hle : Finsupp.single i 1 ≤ δ := Finsupp.single_le_iff.mpr hδi
    set δ' := δ - Finsupp.single i 1
    have hsplit : δ = δ' + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hdeg' : d ≤ δ'.degree := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add] at this
      simp only [Finsupp.degree_single] at this
      omega
    obtain ⟨α, γ', hδ', hγ'⟩ := ih hdeg'
    refine ⟨α, γ' + Finsupp.single i 1, ?_, ?_⟩
    · rw [hsplit, hδ', add_assoc]
    · rw [map_add, hγ']; simp

private lemma weight_one_eq_degree (α : σ →₀ ℕ) :
    (Finsupp.weight fun _ : σ ↦ (1 : ℕ)) α = α.degree := by
  rw [Finsupp.degree_eq_weight_one]

/-- If $I$ contains all homogeneous polynomials of degree $d_0$, then $I$ contains all homogeneous
polynomials of any degree $d \ge d_0$. -/
theorem IsRegularAtDegree.mono_degree {I : Ideal (MvPolynomial σ K)} {d₀ d : ℕ}
    (hd₀ : IsRegularAtDegree I d₀) (hle : d₀ ≤ d) :
    IsRegularAtDegree I d := by
  intro p hp
  classical
  rw [p.as_sum]
  refine Ideal.sum_mem I fun δ hδ ↦ ?_
  have hdeg : δ.degree = d := by
    rw [← weight_one_eq_degree]
    exact hp (mem_support_iff.mp hδ)
  obtain ⟨α, γ, rfl, hγ⟩ := exists_add_eq_of_degree_ge (hdeg ▸ hle)
  have hmul : monomial (α + γ) (p.coeff (α + γ)) =
      monomial α (p.coeff (α + γ)) * monomial γ 1 := by
    rw [monomial_mul_monomial, mul_one]
  rw [hmul]
  exact Ideal.mul_mem_left I _ (hd₀ _ (isHomogeneous_monomial 1 hγ))

/-- The degree of regularity $d_{\mathrm{reg}}(I) = \min\{d \in \mathbb{N} \mid I \cap R_{\sigma, d}
= R_{\sigma, d}\}$ of an ideal $I \subseteq K[x_i]_{i \in \sigma}$. -/
def idealRegularityDegree (I : Ideal (MvPolynomial σ K)) : ℕ :=
  sInf {d : ℕ | IsRegularAtDegree I d}

/-- The degree of regularity $d_{\mathrm{reg}}(F) = \min\{d \in \mathbb{N} \mid (F^{\mathrm{top}})
\cap R_{\sigma, d} = R_{\sigma, d}\}$ of a polynomial system $F \subseteq K[x_i]_{i \in \sigma}$.
-/
def regularityDegree (F : Set (MvPolynomial σ K)) : ℕ :=
  idealRegularityDegree (Ideal.span (topComponentSet F))

theorem idealRegularityDegree_def (I : Ideal (MvPolynomial σ K)) :
    idealRegularityDegree I = sInf {d : ℕ | IsRegularAtDegree I d} := by rfl

theorem regularityDegree_def (F : Set (MvPolynomial σ K)) :
    regularityDegree F = idealRegularityDegree (Ideal.span (topComponentSet F)) := by rfl

theorem idealRegularityDegree_le {I : Ideal (MvPolynomial σ K)} {d : ℕ}
    (hd : IsRegularAtDegree I d) :
    idealRegularityDegree I ≤ d :=
  Nat.sInf_le hd

theorem regularityDegree_le {F : Set (MvPolynomial σ K)} {d : ℕ}
    (hd : IsRegularAtDegree (Ideal.span (topComponentSet F)) d) :
    regularityDegree F ≤ d :=
  Nat.sInf_le hd

theorem isRegularAtDegree_idealRegularityDegree {I : Ideal (MvPolynomial σ K)}
    (h : ∃ d, IsRegularAtDegree I d) :
    IsRegularAtDegree I (idealRegularityDegree I) := by
  obtain ⟨d, hd⟩ := h
  exact Nat.sInf_mem (s := {d : ℕ | IsRegularAtDegree I d}) ⟨d, hd⟩

theorem isRegularAtDegree_regularityDegree {F : Set (MvPolynomial σ K)}
    (h : ∃ d, IsRegularAtDegree (Ideal.span (topComponentSet F)) d) :
    IsRegularAtDegree (Ideal.span (topComponentSet F)) (regularityDegree F) :=
  isRegularAtDegree_idealRegularityDegree h

theorem le_idealRegularityDegree_iff {I : Ideal (MvPolynomial σ K)}
    (h : ∃ d, IsRegularAtDegree I d) {k : ℕ} :
    k ≤ idealRegularityDegree I ↔ ∀ d < k, ¬ IsRegularAtDegree I d := by
  constructor
  · intro hk d hd hreg
    exact not_le_of_gt hd (hk.trans (idealRegularityDegree_le hreg))
  · intro hk
    by_contra! hlt
    exact hk _ hlt (isRegularAtDegree_idealRegularityDegree h)

theorem idealRegularityDegree_eq_iff {I : Ideal (MvPolynomial σ K)} {d : ℕ} :
    idealRegularityDegree I = d ∧ IsRegularAtDegree I d ↔
      IsRegularAtDegree I d ∧ ∀ k < d, ¬ IsRegularAtDegree I k := by
  constructor
  · rintro ⟨rfl, hd⟩
    exact ⟨hd, (le_idealRegularityDegree_iff ⟨_, hd⟩).mp le_rfl⟩
  · rintro ⟨hd, hmin⟩
    refine ⟨le_antisymm (idealRegularityDegree_le hd) ?_, hd⟩
    exact (le_idealRegularityDegree_iff ⟨d, hd⟩).mpr hmin

/-- Larger ideals have smaller or equal degree of regularity. -/
theorem idealRegularityDegree_anti {I J : Ideal (MvPolynomial σ K)}
    (hIJ : I ≤ J) (hI : ∃ d, IsRegularAtDegree I d) :
    idealRegularityDegree J ≤ idealRegularityDegree I :=
  idealRegularityDegree_le ((isRegularAtDegree_idealRegularityDegree hI).mono_ideal hIJ)

/-- Enlarging a polynomial system does not increase its degree of regularity. -/
theorem regularityDegree_anti {F G : Set (MvPolynomial σ K)}
    (hFG : F ⊆ G) (hF : ∃ d, IsRegularAtDegree (Ideal.span (topComponentSet F)) d) :
    regularityDegree G ≤ regularityDegree F :=
  idealRegularityDegree_anti (Ideal.span_mono (topComponentSet_mono hFG)) hF

/-- For a set $F$ of homogeneous polynomials, $d_{\mathrm{reg}}(F) = d_{\mathrm{reg}}((F))$. -/
theorem regularityDegree_eq_idealRegularityDegree_of_isHomogeneous
    {F : Set (MvPolynomial σ K)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d) :
    regularityDegree F = idealRegularityDegree (Ideal.span F) := by
  have htop : topComponentSet F = F := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨d, hd⟩ := hF f hf
      rwa [topComponent_eq_self_of_isHomogeneous hd]
    · intro hg
      obtain ⟨d, hd⟩ := hF g hg
      exact ⟨g, hg, topComponent_eq_self_of_isHomogeneous hd⟩
  rw [regularityDegree, htop]

/-- For every polynomial $p \in (F^{\mathrm{top}})$ and every degree $d \in \mathbb{N}$, the
degree-$d$ homogeneous component of $p$ is the degree-$d$ homogeneous component of some polynomial
$h \in \mathrm{macaulaySpace}(F, d)$. -/
theorem exists_mem_macaulaySpace_homogeneousComponent_eq {F : Set (MvPolynomial σ K)}
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span (topComponentSet F)) :
    ∀ d : ℕ, ∃ h ∈ macaulaySpace F d,
      homogeneousComponent d h = homogeneousComponent d p := by
  classical
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨f, hf, rfl⟩ := hg
    intro d
    by_cases hd : d = f.totalDegree
    · subst hd
      refine ⟨f, mem_macaulaySpace_of_mem hf le_rfl, ?_⟩
      rw [← topComponent_def,
        homogeneousComponent_of_mem
          ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_topComponent f))]
      simp
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero,
        homogeneousComponent_of_mem
          ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_topComponent f))]
      simp [hd]
  | zero =>
    intro d
    exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    intro d
    obtain ⟨hx', hmemx, heqx⟩ := hx d
    obtain ⟨hy', hmemy, heqy⟩ := hy d
    exact ⟨hx' + hy', Submodule.add_mem _ hmemx hmemy, by rw [map_add, map_add, heqx, heqy]⟩
  | smul r x _ hx =>
    intro d
    rw [smul_eq_mul, r.as_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ α ∈ r.support, ∃ hα ∈ macaulaySpace F d,
        homogeneousComponent d hα =
          homogeneousComponent d (monomial α (r.coeff α) * x) := by
      intro α _
      have hhom : (monomial α (r.coeff α)).IsHomogeneous α.degree :=
        isHomogeneous_monomial (r.coeff α) rfl
      by_cases hαd : α.degree ≤ d
      · obtain ⟨h', hmem', heq'⟩ := hx (d - α.degree)
        refine ⟨monomial α (r.coeff α) * h',
          macaulaySpace_mono_degree (Nat.add_sub_of_le hαd).le
            (monomial_mul_mem_macaulaySpace_of_mem hmem' α (r.coeff α)), ?_⟩
        rw [mul_comm (monomial α _) h', hhom.homogeneousComponent_mul_right h' d,
          mul_comm (monomial α _) x, hhom.homogeneousComponent_mul_right x d]
        simp [hαd, heq', mul_comm]
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero, mul_comm, hhom.homogeneousComponent_mul_right x d]
        simp [hαd]
    choose hfun hmem heq using hterm
    refine ⟨∑ α ∈ r.support, if h : α ∈ r.support then hfun α h else 0,
      Submodule.sum_mem _ fun α hα ↦ by simp [hα, hmem α hα], ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp [hα, heq α hα]

end MacaulayAndRegularity

end MvPolynomial

/-! ### Degree-Compatible Orders, Solving Degree, and Salizzoni's Theorem -/

namespace MonomialOrder

section SolvingDegree

variable {σ K : Type*} [Field K]

/-- The graded reverse lexicographic order `TauCeti.MonomialOrder.degRevLex` is
degree-compatible. -/
theorem isDegreeCompatible_degRevLex [LinearOrder σ] [WellFoundedGT σ] :
    (TauCeti.MonomialOrder.degRevLex : MonomialOrder σ).IsDegreeCompatible := by
  intro a b h
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
  exact Or.inl (by simpa using h)

/-- Under a degree-compatible monomial order `m`, the `m`-leading monomial of `f` coincides with
the `m`-leading monomial of its top homogeneous component `f.topComponent`. -/
theorem degree_eq_degree_topComponent {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    (f : MvPolynomial σ K) :
    m.degree f = m.degree (topComponent f) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have htop0 : topComponent f ≠ 0 := topComponent_ne_zero hf
  have hmem_top : m.degree (topComponent f) ∈ (topComponent f).support :=
    m.degree_mem_support htop0
  have hdeg_top : (m.degree (topComponent f)).degree = f.totalDegree := by
    rw [← hm.totalDegree_eq_degree (topComponent f), totalDegree_topComponent]
  have hsupp_sub : ∀ a ∈ (topComponent f).support, a ∈ f.support := by
    intro a ha
    rw [mem_support_iff, coeff_topComponent] at ha
    split_ifs at ha with h
    · exact mem_support_iff.mpr ha
    · exact False.elim (ha rfl)
  apply m.toSyn.injective
  refine le_antisymm ?_ (m.le_degree (hsupp_sub _ hmem_top))
  rw [m.degree_le_iff]
  intro a ha
  have hadef : a.degree ≤ f.totalDegree := le_totalDegree ha
  rcases lt_or_eq_of_le hadef with hlt | heq
  · exact (hm a (m.degree (topComponent f)) (by omega)).le
  · apply m.le_degree
    rw [mem_support_iff, coeff_topComponent]
    simp [heq, mem_support_iff.mp ha]

/-- If $(F^{\mathrm{top}})$ is regular at degree $d_0$ and $m$ is a degree-compatible monomial
order, then every monomial $x^\gamma$ of degree $d_0$ is the $m$-leading monomial of a nonzero
polynomial $h \in \mathrm{macaulaySpace}(F, d_0)$. -/
theorem exists_mem_macaulaySpace_degree_eq {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {F : Set (MvPolynomial σ K)} {d₀ : ℕ}
    (hreg : IsRegularAtDegree (Ideal.span (topComponentSet F)) d₀)
    {γ : σ →₀ ℕ} (hγ : γ.degree = d₀) :
    ∃ h ∈ macaulaySpace F d₀, h ≠ 0 ∧ m.degree h = γ := by
  classical
  have hmon : (monomial γ (1 : K)).IsHomogeneous d₀ := isHomogeneous_monomial 1 hγ
  obtain ⟨h, hmem, hcomp⟩ :=
    exists_mem_macaulaySpace_homogeneousComponent_eq (hreg _ hmon) d₀
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hmon)] at hcomp
  simp only [↓reduceIte] at hcomp
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : ((0 : MvPolynomial σ K)).coeff γ = (monomial γ (1 : K)).coeff γ := by
      simpa using congrArg (fun q ↦ q.coeff γ) hcomp
    simp at this
  have hdeg : h.totalDegree = d₀ := by
    apply le_antisymm (totalDegree_le_of_mem_macaulaySpace hmem)
    have hsupp : γ ∈ h.support := by
      have hc1 : (homogeneousComponent d₀ h).coeff γ = 1 := by
        rw [hcomp, coeff_monomial]; simp
      rw [coeff_homogeneousComponent] at hc1
      simp only [hγ, ite_true] at hc1
      exact mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero)
    rw [← hγ]
    exact le_totalDegree hsupp
  refine ⟨h, hmem, hh0, ?_⟩
  rw [degree_eq_degree_topComponent hm h, topComponent, hdeg, hcomp, m.degree_monomial]
  simp

/-- A polynomial system $F$ is *solved at degree $d$* with respect to a monomial order $m$ if the
iterated degree-$\le d$ Macaulay closure `macaulayClosure F d` is an $m$-Gröbner basis of
`Ideal.span F`. -/
def IsSolvedAtDegree (m : MonomialOrder σ) (F : Set (MvPolynomial σ K)) (d : ℕ) : Prop :=
  m.IsGroebnerBasis (macaulayClosure F d : Set (MvPolynomial σ K)) (Ideal.span F)

theorem isSolvedAtDegree_iff {m : MonomialOrder σ} {F : Set (MvPolynomial σ K)} {d : ℕ} :
    IsSolvedAtDegree m F d ↔
      m.IsGroebnerBasis (macaulayClosure F d : Set (MvPolynomial σ K)) (Ideal.span F) := Iff.rfl

/-- The solving degree $d_{\mathrm{sol}}(F)$ of a polynomial system $F$ with respect to a monomial
order $m$: the least degree $d$ at which `macaulayClosure F d` is an $m$-Gröbner basis of
`Ideal.span F`. -/
def solvingDegree (m : MonomialOrder σ) (F : Set (MvPolynomial σ K)) : ℕ :=
  sInf {d : ℕ | IsSolvedAtDegree m F d}

theorem solvingDegree_def (m : MonomialOrder σ) (F : Set (MvPolynomial σ K)) :
    solvingDegree m F = sInf {d : ℕ | IsSolvedAtDegree m F d} := by rfl

theorem solvingDegree_le {m : MonomialOrder σ} {F : Set (MvPolynomial σ K)} {d : ℕ}
    (hd : IsSolvedAtDegree m F d) :
    solvingDegree m F ≤ d :=
  Nat.sInf_le hd

theorem isSolvedAtDegree_mono {m : MonomialOrder σ} {F : Set (MvPolynomial σ K)} {d₁ d₂ : ℕ}
    (hle : d₁ ≤ d₂) (h : IsSolvedAtDegree m F d₁) :
    IsSolvedAtDegree m F d₂ := by
  rw [isSolvedAtDegree_iff, m.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg)] at h ⊢
  refine ⟨macaulayClosure_le_ideal_span F d₂, fun p hp hp0 ↦ ?_⟩
  obtain ⟨g, hg, hg0, hdeg⟩ := h.2 p hp hp0
  exact ⟨g, macaulayClosure_mono_degree hle hg, hg0, hdeg⟩

/-! #### Degree-Drop Lemma and Proof of Salizzoni's Theorem -/

private lemma totalDegree_le_of_coeff_eq_zero {p : MvPolynomial σ K} {d : ℕ}
    (h : ∀ α : σ →₀ ℕ, d < α.degree → p.coeff α = 0) :
    p.totalDegree ≤ d := by
  rw [totalDegree]
  refine Finset.sup_le fun α hα ↦ ?_
  by_contra! hgt
  exact (mem_support_iff.mp hα) (h α hgt)

private lemma degree_le_totalDegree_of_mem_support {p : MvPolynomial σ K} {α : σ →₀ ℕ}
    (hα : α ∈ p.support) : α.degree ≤ p.totalDegree :=
  le_totalDegree hα

private lemma homogeneousComponent_monomial_mul (α : σ →₀ ℕ) (p : MvPolynomial σ K) (d : ℕ) :
    homogeneousComponent (α.degree + d) (monomial α (1 : K) * p) =
      monomial α (1 : K) * homogeneousComponent d p := by
  have hhom : (monomial α (1 : K)).IsHomogeneous α.degree := isHomogeneous_monomial 1 rfl
  rw [mul_comm, hhom.homogeneousComponent_mul_right p (α.degree + d)]
  simp [mul_comm]

/-- If `γ, γ'` have the same degree and `γ ≠ γ'`, then there exist coordinates `a, b` with
`γ a < γ' a` and `γ' b < γ b`. -/
private lemma exists_lt_and_gt_of_degree_eq_ne {γ γ' : σ →₀ ℕ}
    (hdeg : γ.degree = γ'.degree) (hne : γ ≠ γ') :
    ∃ a b : σ, γ a < γ' a ∧ γ' b < γ b := by
  classical
  have hzero_of_le : ∀ u v : σ →₀ ℕ, u.degree = v.degree → u ≤ v → u = v := fun u v huv hle ↦ by
    have hsub : (v - u).degree = 0 := by
      have hadd := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
      rw [map_add, huv] at hadd; omega
    have hzero : v - u = 0 := by
      ext i; by_contra hi
      have hle' : (v - u) i ≤ (v - u).degree :=
        Finset.single_le_sum (f := fun j ↦ (v - u) j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
      have := Nat.pos_of_ne_zero hi; omega
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hzero)
  have hnotle : ¬ γ ≤ γ' := fun hle ↦ hne (hzero_of_le γ γ' hdeg hle)
  have hnotge : ¬ γ' ≤ γ := fun hle ↦ hne (hzero_of_le γ' γ hdeg.symm hle).symm
  rw [Finsupp.le_def] at hnotle hnotge; push Not at hnotle hnotge
  obtain ⟨b, hb⟩ := hnotle; obtain ⟨a, ha⟩ := hnotge; exact ⟨a, b, ha, hb⟩

/-- Walking between any two degree-`d₀` submonomials `γ, γ' ≤ μ` of a degree-`(M + 1)` monomial `μ`
shows that the difference of their shifted Macaulay lifts lies in `macaulayClosure F M`. -/
private lemma monomial_shift_sub_mem_macaulayClosure {F : Set (MvPolynomial σ K)}
    {d₀ M : ℕ} (hdM : d₀ + 1 ≤ M)
    {h : (γ : σ →₀ ℕ) → γ.degree = d₀ → MvPolynomial σ K}
    (hh_mem : ∀ γ hγ, h γ hγ ∈ macaulayClosure F d₀)
    (hh_top : ∀ γ hγ, homogeneousComponent d₀ (h γ hγ) = monomial γ 1)
    {μ γ γ' : σ →₀ ℕ} (hμ : μ.degree = M + 1)
    (hγ : γ.degree = d₀) (hγ' : γ'.degree = d₀) (hγμ : γ ≤ μ) (hγ'μ : γ' ≤ μ) :
    monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ') (1 : K) * h γ' hγ' ∈
      macaulayClosure F M := by
  classical
  suffices key : ∀ n : ℕ, ∀ γ : σ →₀ ℕ, ∀ hγ : γ.degree = d₀,
      γ ≤ μ → (γ - γ').degree = n →
      monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ') (1 : K) * h γ' hγ' ∈
        macaulayClosure F M from key (γ - γ').degree γ hγ hγμ rfl
  intro n; induction n with
  | zero =>
    intro γ hγ _ hdist
    have hle : γ ≤ γ' := by
      rw [Finsupp.le_def]; intro i; by_contra hlt; push Not at hlt
      have hpos : 0 < (γ - γ') i := Nat.sub_pos_of_lt hlt
      have hle' : (γ - γ') i ≤ (γ - γ').degree :=
        Finset.single_le_sum (f := fun j ↦ (γ - γ') j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos))
      omega
    have heq : γ = γ' := by
      by_contra hne
      obtain ⟨_, b, _, hb⟩ := exists_lt_and_gt_of_degree_eq_ne (hγ.trans hγ'.symm) hne
      exact not_lt_of_ge (hle b) hb
    subst heq; simp
  | succ n ih =>
    intro γ hγ hγμ hdist
    have hne : γ ≠ γ' := by rintro rfl; simp at hdist
    obtain ⟨a, b, ha, hb⟩ := exists_lt_and_gt_of_degree_eq_ne (hγ.trans hγ'.symm) hne
    have hab : a ≠ b := by rintro rfl; omega
    have hb_le : Finsupp.single b 1 ≤ γ := Finsupp.single_le_iff.mpr (by omega)
    set γ₁ : σ →₀ ℕ := γ - Finsupp.single b 1 + Finsupp.single a 1
    have hγ₁_deg : γ₁.degree = d₀ := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hb_le)
      rw [map_add, Finsupp.degree_single, hγ] at this
      rw [map_add, Finsupp.degree_single]; exact this
    have hγ₁μ : γ₁ ≤ μ := by
      rw [Finsupp.le_def]; intro i
      by_cases hia : i = a
      · subst i; have : γ₁ a = γ a + 1 := (by simp [γ₁, hab.symm]); have := hγ'μ a; omega
      · by_cases hib : i = b
        · subst i; have : γ₁ b = γ b - 1 := (by simp [γ₁, hab]); have := hγμ b; omega
        · have : γ₁ i = γ i := (by simp [γ₁, Ne.symm hia, Ne.symm hib]); have := hγμ i; omega
    have hjoin : γ + Finsupp.single a 1 = γ₁ + Finsupp.single b 1 := by
      ext i
      by_cases hia : i = a
      · subst i; simp [γ₁, hab.symm]
      · by_cases hib : i = b
        · subst i; simp [γ₁, hab]; omega
        · simp [γ₁, Ne.symm hia, Ne.symm hib]
    have hjoin_le : γ + Finsupp.single a 1 ≤ μ := by
      rw [Finsupp.le_def]; intro i
      by_cases hia : i = a
      · subst i; have := hγ'μ a; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (Ne.symm hia), add_zero]; exact hγμ i
    set α : σ →₀ ℕ := μ - (γ + Finsupp.single a 1)
    have hα_deg : α.degree = M - d₀ := by
      have hadd := congrArg Finsupp.degree (tsub_add_cancel_of_le hjoin_le)
      rw [map_add, map_add, Finsupp.degree_single, hγ, hμ] at hadd
      change α.degree + (d₀ + 1) = M + 1 at hadd; omega
    have hμγ : μ - γ = α + Finsupp.single a 1 := by
      ext i
      have hle_i : (γ + Finsupp.single a 1 : σ →₀ ℕ) i ≤ μ i := hjoin_le i
      rw [Finsupp.add_apply] at hle_i
      simp only [α, Finsupp.tsub_apply, Finsupp.add_apply]; omega
    have hμγ₁ : μ - γ₁ = α + Finsupp.single b 1 := by
      ext i
      have hle_i : (γ + Finsupp.single a 1 : σ →₀ ℕ) i ≤ μ i := hjoin_le i
      have hje_i : (γ + Finsupp.single a 1 : σ →₀ ℕ) i = (γ₁ + Finsupp.single b 1 : σ →₀ ℕ) i :=
        congrArg (fun f : σ →₀ ℕ ↦ f i) hjoin
      rw [Finsupp.add_apply] at hle_i hje_i
      rw [Finsupp.add_apply] at hje_i
      simp only [α, Finsupp.tsub_apply, Finsupp.add_apply]; omega
    set w : MvPolynomial σ K :=
      monomial (Finsupp.single a 1) 1 * h γ hγ - monomial (Finsupp.single b 1) 1 * h γ₁ hγ₁_deg
    have hw_mem : w ∈ macaulayClosure F M := by
      have h1 : monomial (Finsupp.single a 1) (1 : K) * h γ hγ ∈ macaulayClosure F M := by
        refine monomial_mul_mem_macaulayClosure
          (macaulayClosure_mono_degree (by omega) (hh_mem γ hγ)) ?_
        have hdeg_h := totalDegree_le_of_mem_macaulayClosure (hh_mem γ hγ)
        rw [Finsupp.degree_single]; omega
      have h2 : monomial (Finsupp.single b 1) (1 : K) * h γ₁ hγ₁_deg ∈ macaulayClosure F M := by
        refine monomial_mul_mem_macaulayClosure
          (macaulayClosure_mono_degree (by omega) (hh_mem γ₁ hγ₁_deg)) ?_
        have hdeg_h := totalDegree_le_of_mem_macaulayClosure (hh_mem γ₁ hγ₁_deg)
        rw [Finsupp.degree_single]; omega
      exact Submodule.sub_mem _ h1 h2
    have hw_deg : w.totalDegree ≤ d₀ := by
      have hdeg1 : (monomial (Finsupp.single a 1) (1 : K) * h γ hγ).totalDegree ≤ d₀ + 1 := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (monomial (Finsupp.single a 1) (1 : K)).totalDegree ≤ 1 := by simp
        have h2 := totalDegree_le_of_mem_macaulayClosure (hh_mem γ hγ); omega
      have hdeg2 : (monomial (Finsupp.single b 1) (1 : K) * h γ₁ hγ₁_deg).totalDegree ≤ d₀ + 1 := by
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (monomial (Finsupp.single b 1) (1 : K)).totalDegree ≤ 1 := by simp
        have h2 := totalDegree_le_of_mem_macaulayClosure (hh_mem γ₁ hγ₁_deg); omega
      have hw_le : w.totalDegree ≤ d₀ + 1 := (totalDegree_sub _ _).trans (max_le hdeg1 hdeg2)
      refine totalDegree_le_of_coeff_eq_zero fun β hβ ↦ ?_
      by_cases hβeq : β.degree = d₀ + 1
      · have hcomp : homogeneousComponent (d₀ + 1) w = 0 := by
          rw [map_sub]
          have hha := homogeneousComponent_monomial_mul (Finsupp.single a 1) (h γ hγ) d₀
          have hhb := homogeneousComponent_monomial_mul (Finsupp.single b 1) (h γ₁ hγ₁_deg) d₀
          rw [Finsupp.degree_single, add_comm 1 d₀] at hha hhb
          rw [hha, hhb, hh_top γ hγ, hh_top γ₁ hγ₁_deg, monomial_mul_monomial,
            monomial_mul_monomial, add_comm (Finsupp.single a 1) γ,
            add_comm (Finsupp.single b 1) γ₁, hjoin, sub_self]
        have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff β) hcomp
        simp only [coeff_homogeneousComponent, hβeq, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
        exact hc
      · exact notMem_support_iff.mp fun hsupp ↦ by
          have := degree_le_totalDegree_of_mem_support hsupp; omega
    have hstep : monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ₁) (1 : K) * h γ₁ hγ₁_deg ∈
        macaulayClosure F M := by
      have heq : monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ₁) (1 : K) * h γ₁ hγ₁_deg =
          monomial α 1 * w := by
        rw [hμγ, hμγ₁]
        simp only [w, mul_sub, ← mul_assoc, monomial_mul_monomial, mul_one]
      rw [heq]
      exact monomial_mul_mem_macaulayClosure hw_mem (by omega)
    have hdist₁ : (γ₁ - γ').degree = n := by
      have hrel : γ₁ - γ' + Finsupp.single b 1 = γ - γ' := by
        ext i
        by_cases hia : i = a
        · subst i; simp [γ₁, hab.symm]; omega
        · by_cases hib : i = b
          · subst i; simp [γ₁, hab]; omega
          · simp [γ₁, Ne.symm hia, Ne.symm hib]
      have := congrArg Finsupp.degree hrel
      rw [map_add, Finsupp.degree_single, hdist] at this; omega
    have htail := ih γ₁ hγ₁_deg hγ₁μ hdist₁
    have hdecomp :
        monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ') (1 : K) * h γ' hγ' =
        (monomial (μ - γ) (1 : K) * h γ hγ - monomial (μ - γ₁) (1 : K) * h γ₁ hγ₁_deg) +
        (monomial (μ - γ₁) (1 : K) * h γ₁ hγ₁_deg - monomial (μ - γ') (1 : K) * h γ' hγ') := by
      ring
    rw [hdecomp]
    exact Submodule.add_mem _ hstep htail

/-- **Degree-drop lemma for `macaulayClosure`**: if $(F^{\mathrm{top}})$ is regular at degree
$d_0 \ge 1$, every $f \in F$ has degree $\le M$, and $d_0 + 1 \le M$, then every polynomial in
`macaulayClosure F (M + 1)` of total degree $\le M$ already belongs to `macaulayClosure F M`. -/
theorem mem_macaulayClosure_of_mem_succ_of_totalDegree_le {F : Set (MvPolynomial σ K)}
    {d₀ M : ℕ} (hd₀ : 1 ≤ d₀) (hdM : d₀ + 1 ≤ M)
    (hreg : IsRegularAtDegree (Ideal.span (topComponentSet F)) d₀)
    (hdeg : ∀ f ∈ F, f.totalDegree ≤ M)
    {p : MvPolynomial σ K} (hp : p ∈ macaulayClosure F (M + 1)) (hpM : p.totalDegree ≤ M) :
    p ∈ macaulayClosure F M := by
  classical
  have hlift : ∀ γ : σ →₀ ℕ, γ.degree = d₀ →
      ∃ q ∈ macaulayClosure F d₀, homogeneousComponent d₀ q = monomial γ (1 : K) := by
    intro γ hγ
    have hmon : (monomial γ (1 : K)).IsHomogeneous d₀ := isHomogeneous_monomial 1 hγ
    obtain ⟨q, hqmem, hqcomp⟩ :=
      exists_mem_macaulaySpace_homogeneousComponent_eq (hreg _ hmon) d₀
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hmon)] at hqcomp
    simp only [↓reduceIte] at hqcomp
    exact ⟨q, macaulaySpace_le_macaulayClosure F d₀ hqmem, hqcomp⟩
  choose h hh_mem hh_top using hlift
  let W : Submodule K (MvPolynomial σ K) := macaulayClosure F M
  let S : Set (MvPolynomial σ K) :=
    {q | ∃ k : σ, ∃ g ∈ W, q = monomial (Finsupp.single k 1) 1 * g}
  let V : Submodule K (MvPolynomial σ K) := W ⊔ Submodule.span K S
  have hspan_repr : ∀ u ∈ Submodule.span K S,
      ∃ (I : Finset (σ × MvPolynomial σ K)), (∀ x ∈ I, x.2 ∈ W) ∧
        u = ∑ x ∈ I, monomial (Finsupp.single x.1 1) (1 : K) * x.2 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, g, hg, rfl⟩ := hz
      refine ⟨{(k, g)}, fun x hx ↦ ?_, by simp⟩
      rw [Finset.mem_singleton.mp hx]; exact hg
    | zero => exact ⟨∅, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨Ia, hIa, rfl⟩ := ha
      obtain ⟨Ib, hIb, rfl⟩ := hb
      let ks : Finset σ := Ia.image Prod.fst ∪ Ib.image Prod.fst
      let gsum : σ → MvPolynomial σ K := fun k ↦
        (∑ x ∈ Ia.filter (fun x ↦ x.1 = k), x.2) + (∑ x ∈ Ib.filter (fun x ↦ x.1 = k), x.2)
      refine ⟨ks.image (fun k ↦ (k, gsum k)), ?_, ?_⟩
      · intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Submodule.add_mem W
          (Submodule.sum_mem W fun y hy ↦ hIa y (Finset.mem_filter.mp hy).1)
          (Submodule.sum_mem W fun y hy ↦ hIb y (Finset.mem_filter.mp hy).1)
      · rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ congrArg Prod.fst heq)]
        simp only [gsum, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := ks)
            (fun x hx ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]
        · rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := ks)
            (fun x hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2]
    | smul c a _ ha =>
      obtain ⟨Ia, hIa, rfl⟩ := ha
      let ks : Finset σ := Ia.image Prod.fst
      let gsum : σ → MvPolynomial σ K := fun k ↦ c • ∑ x ∈ Ia.filter (fun x ↦ x.1 = k), x.2
      refine ⟨ks.image (fun k ↦ (k, gsum k)), ?_, ?_⟩
      · intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Submodule.smul_mem W c
          (Submodule.sum_mem W fun y hy ↦ hIa y (Finset.mem_filter.mp hy).1)
      · rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ congrArg Prod.fst heq), Finset.smul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := ks)
          (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [gsum, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
  have hdropV : ∀ q ∈ V, q.totalDegree ≤ M → q ∈ W := by
    intro q hq hqM
    rw [Submodule.mem_sup] at hq
    obtain ⟨w, hw, u, hu, rfl⟩ := hq
    suffices huW : u ∈ W from Submodule.add_mem W hw huW
    have huM : u.totalDegree ≤ M := by
      have : u = (w + u) - w := by ring
      rw [this]
      exact (totalDegree_sub _ _).trans (max_le hqM (totalDegree_le_of_mem_macaulayClosure hw))
    obtain ⟨I, hI, hu_eq⟩ := hspan_repr u hu
    have hpickM : ∀ δ : σ →₀ ℕ, δ.degree = M → ∃ γ : σ →₀ ℕ, γ.degree = d₀ ∧ γ ≤ δ := by
      intro δ hδ
      obtain ⟨α, γ, hsplit, hγ⟩ := exists_add_eq_of_degree_ge (δ := δ) (d₀ := d₀) (by omega)
      exact ⟨γ, hγ, hsplit ▸ le_add_self⟩
    let H : (δ : σ →₀ ℕ) → δ.degree = M → MvPolynomial σ K := fun δ hδ ↦
      monomial (δ - (hpickM δ hδ).choose) (1 : K) *
        h (hpickM δ hδ).choose (hpickM δ hδ).choose_spec.1
    have hH_mem : ∀ δ hδ, H δ hδ ∈ W := fun δ hδ ↦ by
      have hspec := (hpickM δ hδ).choose_spec
      have hsub_deg : (δ - (hpickM δ hδ).choose).degree = M - d₀ := by
        have := congrArg Finsupp.degree (tsub_add_cancel_of_le hspec.2)
        rw [map_add, hspec.1, hδ] at this; omega
      have hh_deg := totalDegree_le_of_mem_macaulayClosure (hh_mem _ hspec.1)
      exact monomial_mul_mem_macaulayClosure
        (macaulayClosure_mono_degree (by omega) (hh_mem _ hspec.1)) (by omega)
    have hH_top : ∀ δ hδ, homogeneousComponent M (H δ hδ) = monomial δ (1 : K) := fun δ hδ ↦ by
      have hspec := (hpickM δ hδ).choose_spec
      have hsub_deg : (δ - (hpickM δ hδ).choose).degree = M - d₀ := by
        have := congrArg Finsupp.degree (tsub_add_cancel_of_le hspec.2)
        rw [map_add, hspec.1, hδ] at this; omega
      have hhom := homogeneousComponent_monomial_mul (δ - (hpickM δ hδ).choose)
        (h (hpickM δ hδ).choose hspec.1) d₀
      rw [hsub_deg, Nat.sub_add_cancel (by omega)] at hhom
      dsimp only [H]
      rw [hhom, hh_top _ hspec.1, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hspec.2]
    let topSupp : MvPolynomial σ K → Finset (σ →₀ ℕ) := fun g ↦
      g.support.filter fun δ ↦ δ.degree = M
    let P : MvPolynomial σ K → MvPolynomial σ K := fun g ↦
      ∑ δ ∈ topSupp g, if hδ : δ.degree = M then g.coeff δ • H δ hδ else 0
    have hP_mem : ∀ g, P g ∈ W := fun g ↦ Submodule.sum_mem W fun δ _ ↦ by
      split_ifs with hδ
      · exact Submodule.smul_mem W _ (hH_mem δ hδ)
      · exact Submodule.zero_mem W
    have hrem_mem : ∀ x ∈ I, monomial (Finsupp.single x.1 1) (1 : K) * (x.2 - P x.2) ∈ W := by
      intro x hx
      have hrW : x.2 - P x.2 ∈ W := Submodule.sub_mem W (hI x hx) (hP_mem x.2)
      have hr_le : (x.2 - P x.2).totalDegree ≤ M := totalDegree_le_of_mem_macaulayClosure hrW
      have hr_deg : (x.2 - P x.2).totalDegree ≤ M - 1 := by
        refine totalDegree_le_of_coeff_eq_zero fun β hβ ↦ ?_
        by_cases hβM : β.degree = M
        · have hcompP : homogeneousComponent M (P x.2) = homogeneousComponent M x.2 := by
            rw [map_sum]
            have hsum_eq : (∑ δ ∈ topSupp x.2, homogeneousComponent M
                (if hδ : δ.degree = M then x.2.coeff δ • H δ hδ else 0)) =
                ∑ δ ∈ topSupp x.2, monomial δ (x.2.coeff δ) := by
              refine Finset.sum_congr rfl fun δ hδ ↦ ?_
              have hδM : δ.degree = M := (Finset.mem_filter.mp hδ).2
              simp only [hδM, ↓reduceDIte, map_smul, hH_top δ hδM, smul_monomial, smul_eq_mul,
                mul_one]
            rw [hsum_eq]
            ext α
            rw [coeff_homogeneousComponent, coeff_sum]
            simp only [coeff_monomial]
            by_cases hαM : α.degree = M
            · simp only [hαM, ↓reduceIte]
              by_cases hαs : α ∈ x.2.support
              · rw [Finset.sum_eq_single α]
                · simp
                · intro δ _ hδα; simp [hδα]
                · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hαs, hαM⟩))
              · rw [Finset.sum_eq_zero, notMem_support_iff.mp hαs]
                intro δ hδ
                have hδα : δ ≠ α := by rintro rfl; exact hαs (Finset.mem_filter.mp hδ).1
                simp [hδα]
            · simp only [hαM, ↓reduceIte]
              refine Finset.sum_eq_zero fun δ hδ ↦ ?_
              have hδα : δ ≠ α := by rintro rfl; exact hαM (Finset.mem_filter.mp hδ).2
              simp [hδα]
          have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff β)
            (show homogeneousComponent M (x.2 - P x.2) = 0 by rw [map_sub, hcompP, sub_self])
          simp only [coeff_homogeneousComponent, hβM, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
          exact hc
        · exact notMem_support_iff.mp fun hsupp ↦ by
            have := degree_le_totalDegree_of_mem_support hsupp; omega
      refine monomial_mul_mem_macaulayClosure hrW ?_
      rw [Finsupp.degree_single]; omega
    let rem : MvPolynomial σ K := ∑ x ∈ I, monomial (Finsupp.single x.1 1) (1 : K) * (x.2 - P x.2)
    let main : MvPolynomial σ K := ∑ x ∈ I, monomial (Finsupp.single x.1 1) (1 : K) * P x.2
    have hremW : rem ∈ W := Submodule.sum_mem W hrem_mem
    have hu_split : u = rem + main := by
      rw [hu_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
    suffices hmainW : main ∈ W by rw [hu_split]; exact Submodule.add_mem W hremW hmainW
    have hmainM : main.totalDegree ≤ M := by
      have : main = u - rem := by rw [hu_split]; ring
      rw [this]
      exact (totalDegree_sub _ _).trans (max_le huM (totalDegree_le_of_mem_macaulayClosure hremW))
    let T : Finset ((σ × MvPolynomial σ K) × (σ →₀ ℕ)) :=
      I.biUnion fun x ↦ (topSupp x.2).image fun δ ↦ (x, δ)
    let term : (σ × MvPolynomial σ K) × (σ →₀ ℕ) → MvPolynomial σ K := fun p ↦
      if hδ : p.2.degree = M then
        p.1.2.coeff p.2 • (monomial (Finsupp.single p.1.1 1) (1 : K) * H p.2 hδ)
      else 0
    have hmain_eq : main = ∑ p ∈ T, term p := by
      simp only [main, P, Finset.mul_sum, T]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_image (fun δ₁ _ δ₂ _ heq ↦ congrArg Prod.snd heq)]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        dsimp only [term]
        split_ifs <;> simp
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨δ₁, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨δ₂, _, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (congrArg Prod.fst heq).symm
    let target : (σ × MvPolynomial σ K) × (σ →₀ ℕ) → (σ →₀ ℕ) :=
      fun p ↦ p.2 + Finsupp.single p.1.1 1
    let Ms : Finset (σ →₀ ℕ) := T.image target
    have hmain_fiber : main = ∑ μ ∈ Ms, ∑ p ∈ T.filter (fun p ↦ target p = μ), term p := by
      rw [hmain_eq, Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    rw [hmain_fiber]
    refine Submodule.sum_mem W fun μ hμ ↦ ?_
    obtain ⟨p₀, hp₀T, rfl⟩ := Finset.mem_image.mp hμ
    obtain ⟨x₀, _, hp₀img⟩ := Finset.mem_biUnion.mp hp₀T
    obtain ⟨δ₀, hδ₀_top, rfl⟩ := Finset.mem_image.mp hp₀img
    have hδ₀M : δ₀.degree = M := (Finset.mem_filter.mp hδ₀_top).2
    set μ₀ : σ →₀ ℕ := target (x₀, δ₀)
    have hμ₀_deg : μ₀.degree = M + 1 := by
      simp [μ₀, target, map_add, Finsupp.degree_single, hδ₀M]
    set γ₀ := (hpickM δ₀ hδ₀M).choose
    have hγ₀_deg : γ₀.degree = d₀ := (hpickM δ₀ hδ₀M).choose_spec.1
    have hγ₀μ₀ : γ₀ ≤ μ₀ := (hpickM δ₀ hδ₀M).choose_spec.2.trans le_self_add
    set K₀ : MvPolynomial σ K := monomial (μ₀ - γ₀) (1 : K) * h γ₀ hγ₀_deg
    have hcoeff_sum_zero :
        (∑ p ∈ T.filter (fun p ↦ target p = μ₀), p.1.2.coeff p.2) = 0 := by
      have hc0 : main.coeff μ₀ = 0 :=
        notMem_support_iff.mp fun hsupp ↦ by
          have := degree_le_totalDegree_of_mem_support hsupp; omega
      rw [hmain_eq, coeff_sum] at hc0
      have hterm_coeff : ∀ p ∈ T, (term p).coeff μ₀ =
          if target p = μ₀ then p.1.2.coeff p.2 else 0 := by
        intro p hpT
        obtain ⟨x, _, hpimg⟩ := Finset.mem_biUnion.mp hpT
        obtain ⟨δ, hδ_top, rfl⟩ := Finset.mem_image.mp hpimg
        have hδM : δ.degree = M := (Finset.mem_filter.mp hδ_top).2
        dsimp only [term]
        simp only [hδM, ↓reduceDIte, coeff_smul, smul_eq_mul]
        have hhom := homogeneousComponent_monomial_mul (Finsupp.single x.1 1) (H δ hδM) M
        rw [Finsupp.degree_single, add_comm 1 M] at hhom
        have hcoeff_H : (monomial (Finsupp.single x.1 1) (1 : K) * H δ hδM).coeff μ₀ =
            if target (x, δ) = μ₀ then 1 else 0 := by
          have hc_comp :
              (homogeneousComponent (M + 1)
                (monomial (Finsupp.single x.1 1) (1 : K) * H δ hδM)).coeff μ₀ =
              (monomial (Finsupp.single x.1 1) (1 : K) * H δ hδM).coeff μ₀ := by
            simp only [coeff_homogeneousComponent, hμ₀_deg, ↓reduceIte]
          rw [← hc_comp, hhom, hH_top δ hδM, monomial_mul_monomial, mul_one,
            add_comm (Finsupp.single x.1 1) δ, coeff_monomial]
        rw [hcoeff_H]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm_coeff, ← Finset.sum_filter] at hc0
      exact hc0
    have hfiber_eq :
        (∑ p ∈ T.filter (fun p ↦ target p = μ₀), term p) =
        ∑ p ∈ T.filter (fun p ↦ target p = μ₀),
          if hδ : p.2.degree = M then
            p.1.2.coeff p.2 • (monomial (Finsupp.single p.1.1 1) (1 : K) * H p.2 hδ - K₀)
          else 0 := by
      have hsub_zero :
          (∑ p ∈ T.filter (fun p ↦ target p = μ₀), p.1.2.coeff p.2 • K₀) = 0 := by
        rw [← Finset.sum_smul, hcoeff_sum_zero, zero_smul]
      rw [← sub_zero (∑ p ∈ T.filter (fun p ↦ target p = μ₀), term p), ← hsub_zero,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpT := (Finset.mem_filter.mp hp).1
      obtain ⟨x, _, hpimg⟩ := Finset.mem_biUnion.mp hpT
      obtain ⟨δ, hδ_top, rfl⟩ := Finset.mem_image.mp hpimg
      have hδM : δ.degree = M := (Finset.mem_filter.mp hδ_top).2
      simp only [term, hδM, ↓reduceDIte, smul_sub]
    rw [hfiber_eq]
    refine Submodule.sum_mem W fun p hp ↦ ?_
    have hpT := (Finset.mem_filter.mp hp).1
    have hptarg : target p = μ₀ := (Finset.mem_filter.mp hp).2
    obtain ⟨x, _, hpimg⟩ := Finset.mem_biUnion.mp hpT
    obtain ⟨δ, hδ_top, rfl⟩ := Finset.mem_image.mp hpimg
    have hδM : δ.degree = M := (Finset.mem_filter.mp hδ_top).2
    simp only [hδM, ↓reduceDIte]
    refine Submodule.smul_mem W _ ?_
    set γ := (hpickM δ hδM).choose
    have hγ_deg : γ.degree = d₀ := (hpickM δ hδM).choose_spec.1
    have hγδ : γ ≤ δ := (hpickM δ hδM).choose_spec.2
    have hγμ₀ : γ ≤ μ₀ := hptarg ▸ hγδ.trans le_self_add
    have hexp : Finsupp.single x.1 1 + (δ - γ) = μ₀ - γ := by
      ext i
      have hγδ_i : γ i ≤ δ i := hγδ i
      have hμ_i : δ i + Finsupp.single x.1 1 i = μ₀ i :=
        congrArg (fun f : σ →₀ ℕ ↦ f i) hptarg
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have hshift :
        monomial (Finsupp.single x.1 1) (1 : K) * H δ hδM =
          monomial (μ₀ - γ) (1 : K) * h γ hγ_deg := by
      dsimp only [H]
      rw [← mul_assoc, monomial_mul_monomial, mul_one, hexp]
    rw [hshift]
    exact monomial_shift_sub_mem_macaulayClosure hdM hh_mem hh_top hμ₀_deg hγ_deg hγ₀_deg hγμ₀ hγ₀μ₀
  have hV_closed : IsMacaulayClosed F (M + 1) V := by
    refine ⟨fun f hf _ ↦ Submodule.mem_sup_left (mem_macaulayClosure_of_mem hf (hdeg f hf)),
      fun g hg α hαg ↦ ?_⟩
    rcases eq_or_ne α 0 with rfl | hα0
    · simpa using hg
    · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hα0
      have hαk : 1 ≤ α k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
      have hle_k : Finsupp.single k 1 ≤ α := Finsupp.single_le_iff.mpr hαk
      set β : σ →₀ ℕ := α - Finsupp.single k 1
      have hα_split : α = Finsupp.single k 1 + β := by
        rw [add_comm]; exact (tsub_add_cancel_of_le hle_k).symm
      have hβ_deg : β.degree + 1 = α.degree := by
        have := congrArg Finsupp.degree hα_split
        rw [map_add, Finsupp.degree_single] at this; omega
      have hgM : g.totalDegree ≤ M := by omega
      have hgW : g ∈ W := hdropV g hg hgM
      have hβg : monomial β (1 : K) * g ∈ W :=
        monomial_mul_mem_macaulayClosure hgW (by omega)
      have hmul : monomial α (1 : K) * g =
          monomial (Finsupp.single k 1) (1 : K) * (monomial β (1 : K) * g) := by
        rw [hα_split, ← mul_assoc, monomial_mul_monomial, mul_one]
      rw [hmul]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, monomial β 1 * g, hβg, rfl⟩)
  exact hdropV p (macaulayClosure_le_of_isMacaulayClosed hV_closed hp) hpM

/-- Iterated degree drop: under the hypotheses of Salizzoni's Theorem (`d₀ ≥ 1`, `d₀ + 1 ≤ D`,
`∀ f ∈ F, deg f ≤ D`), every polynomial in `Ideal.span F` of total degree `≤ D` belongs to
`macaulayClosure F D`. -/
theorem mem_macaulayClosure_of_mem_span_of_totalDegree_le {F : Set (MvPolynomial σ K)}
    {d₀ D : ℕ} (hd₀ : 1 ≤ d₀) (hdD : d₀ + 1 ≤ D)
    (hreg : IsRegularAtDegree (Ideal.span (topComponentSet F)) d₀)
    (hdeg : ∀ f ∈ F, f.totalDegree ≤ D)
    {p : MvPolynomial σ K} (hp : p ∈ Ideal.span F) (hpD : p.totalDegree ≤ D) :
    p ∈ macaulayClosure F D := by
  obtain ⟨M, hM⟩ := exists_mem_macaulaySpace_of_mem_span hp
  have hMcl : p ∈ macaulayClosure F (D + (M - D)) :=
    macaulayClosure_mono_degree (by omega) (macaulaySpace_le_macaulayClosure F M hM)
  suffices step : ∀ k : ℕ, p ∈ macaulayClosure F (D + k) → p ∈ macaulayClosure F D from
    step (M - D) hMcl
  intro k
  induction k with
  | zero => exact id
  | succ k ih =>
    intro hpk
    refine ih (mem_macaulayClosure_of_mem_succ_of_totalDegree_le (M := D + k) hd₀ (by omega)
      hreg (fun f hf ↦ (hdeg f hf).trans (by omega)) hpk (by omega))

/-- If $(F^{\mathrm{top}})$ is regular at degree $d_0$, $m$ is degree-compatible, $d_0 + 1 \le D$,
and every $f \in F$ has total degree $\le D$, then `macaulayClosure F D` is an $m$-Gröbner basis
of `Ideal.span F`. -/
theorem isSolvedAtDegree_of_isRegularAtDegree {m : MonomialOrder σ} (hm : m.IsDegreeCompatible)
    {F : Set (MvPolynomial σ K)} {d₀ D : ℕ}
    (hreg : IsRegularAtDegree (Ideal.span (topComponentSet F)) d₀)
    (hd₀ : d₀ < D) (hdeg : ∀ f ∈ F, f.totalDegree ≤ D) :
    IsSolvedAtDegree m F D := by
  rw [isSolvedAtDegree_iff, m.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg)]
  refine ⟨macaulayClosure_le_ideal_span F D, fun p hp hp0 ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d₀ with rfl | hd₀pos
  · obtain ⟨h, hmem, hh0, hmdeg⟩ :=
      exists_mem_macaulaySpace_degree_eq hm hreg (γ := 0) (by simp)
    exact ⟨h, macaulayClosure_mono_degree hd₀.le (macaulaySpace_le_macaulayClosure F 0 hmem),
      hh0, by rw [hmdeg]; exact bot_le⟩
  · by_cases hpD : p.totalDegree ≤ D
    · exact ⟨p, mem_macaulayClosure_of_mem_span_of_totalDegree_le hd₀pos hd₀ hreg hdeg hp hpD,
        hp0, le_rfl⟩
    · push Not at hpD
      have hdeg_p : d₀ ≤ (m.degree p).degree := by
        rw [← hm.totalDegree_eq_degree p]; omega
      obtain ⟨α, γ, hsplit, hγ⟩ := exists_add_eq_of_degree_ge hdeg_p
      obtain ⟨h, hmem, hh0, hmdeg⟩ := exists_mem_macaulaySpace_degree_eq hm hreg hγ
      refine ⟨h, macaulayClosure_mono_degree hd₀.le (macaulaySpace_le_macaulayClosure F d₀ hmem),
        hh0, ?_⟩
      rw [hmdeg, hsplit]
      exact le_add_self

/-- **Salizzoni's Theorem**: for any family of polynomials $F$ over a field $K$ with finite degree
of regularity, bounded generator degrees ($\forall f \in F,\ \deg(f) \le B$), and any
degree-compatible monomial order $m$,
$$d_{\mathrm{sol}}(F) \le \max\{d_{\mathrm{reg}}(F) + 1, B\}.$$ -/
theorem solvingDegree_le_max_regularityDegree_add_one {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {F : Set (MvPolynomial σ K)}
    (hreg : ∃ d, IsRegularAtDegree (Ideal.span (topComponentSet F)) d)
    {B : ℕ} (hB : ∀ f ∈ F, f.totalDegree ≤ B) :
    solvingDegree m F ≤ max (regularityDegree F + 1) B :=
  solvingDegree_le <|
    isSolvedAtDegree_of_isRegularAtDegree hm (isRegularAtDegree_regularityDegree hreg)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      fun f hf ↦ (hB f hf).trans (le_max_right _ _)

/-- **Salizzoni's Theorem for finite polynomial systems**: for a finite set $F$ with finite degree
of regularity and any degree-compatible monomial order $m$,
$$d_{\mathrm{sol}}(F) \le \max\left\{d_{\mathrm{reg}}(F) + 1,\ \max_{f \in F} \deg(f)\right\}.$$ -/
theorem solvingDegree_finset_le_max_regularityDegree_add_one {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) (F : Finset (MvPolynomial σ K))
    (hreg : ∃ d, IsRegularAtDegree (Ideal.span (topComponentSet (F : Set (MvPolynomial σ K)))) d) :
    solvingDegree m (F : Set (MvPolynomial σ K)) ≤
      max (regularityDegree (F : Set (MvPolynomial σ K)) + 1) (F.sup totalDegree) :=
  solvingDegree_le_max_regularityDegree_add_one hm hreg fun _ hf ↦ Finset.le_sup hf

/-! #### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness on a positive-dimensional ideal: for $F = \{x_0\} \subset K[x_0, x_1]$ and
any monomial order $m$, $d_{\mathrm{sol}}(F) = 1$. -/
theorem solvingDegree_singleton_X (m : MonomialOrder (Fin 2)) :
    solvingDegree m ({(X (0 : Fin 2) : MvPolynomial (Fin 2) K)} : Set (MvPolynomial (Fin 2) K)) =
      1 := by
  set F : Set (MvPolynomial (Fin 2) K) := {X 0}
  have h1 : ¬ IsSolvedAtDegree m F 0 := by
    intro hsol
    rw [isSolvedAtDegree_iff, m.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg)] at hsol
    obtain ⟨g, hg, hg0, -⟩ := hsol.2 (X 0) (Ideal.subset_span rfl) (X_ne_zero 0)
    have hbot : macaulayClosure F 0 = ⊥ :=
      le_bot_iff.mp (macaulayClosure_le_of_isMacaulayClosed
        ⟨fun f hf hdeg ↦ by rcases Set.mem_singleton_iff.mp hf with rfl; simp at hdeg,
          fun g hg _ _ ↦ by rw [(Submodule.mem_bot K).mp hg, mul_zero]; exact Submodule.zero_mem _⟩)
    exact hg0 ((Submodule.mem_bot K).mp (hbot ▸ hg))
  have hsol1 : IsSolvedAtDegree m F 1 := by
    rw [isSolvedAtDegree_iff, m.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg ↦ m.isUnit_leadingCoeff.2 hg)]
    refine ⟨macaulayClosure_le_ideal_span F 1, fun p hp hp0 ↦ ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    refine ⟨X 0, mem_macaulayClosure_of_mem rfl (by simp), X_ne_zero 0, ?_⟩
    rw [m.degree_mul (X_ne_zero 0) (right_ne_zero_of_mul hp0)]; exact le_self_add
  refine le_antisymm (solvingDegree_le hsol1) ?_
  by_contra! hlt
  have hmem : IsSolvedAtDegree m F (solvingDegree m F) :=
    Nat.sInf_mem (s := {d | IsSolvedAtDegree m F d}) ⟨1, hsol1⟩
  rw [show solvingDegree m F = 0 by omega] at hmem; exact h1 hmem

private lemma witness_totalDegree_eq_two {g : MvPolynomial (Fin 2) ℚ} (hg0 : g ≠ 0)
    (hg : g ∈ Submodule.span ℚ ({X 0 ^ 2, X 1 ^ 2, X 0 * X 1 + 1} : Set (MvPolynomial (Fin 2) ℚ))) :
    g.totalDegree = 2 := by
  have hlin : ∀ u ∈ Submodule.span ℚ
      ({X 0 ^ 2, X 1 ^ 2, X 0 * X 1 + 1} : Set (MvPolynomial (Fin 2) ℚ)),
      ∃ a b c : ℚ, u = C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * (X 0 * X 1 + 1) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add _ _ _ _ hu hv =>
      obtain ⟨a₁, b₁, c₁, rfl⟩ := hu; obtain ⟨a₂, b₂, c₂, rfl⟩ := hv
      exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by simp only [map_add]; ring⟩
    | smul r _ _ hu =>
      obtain ⟨a, b, c, rfl⟩ := hu
      exact ⟨r * a, r * b, r * c, by
        rw [Algebra.smul_def, algebraMap_eq]; simp only [map_mul]; ring⟩
  obtain ⟨a, b, c, rfl⟩ := hlin g hg
  have h1 : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 = monomial (Finsupp.single 0 2) 1 :=
    X_pow_eq_monomial
  have h2 : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 = monomial (Finsupp.single 1 2) 1 :=
    X_pow_eq_monomial
  have h3 : (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  set p := C a * (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + C b * X 1 ^ 2 + C c * (X 0 * X 1 + 1)
  have hle2 : p.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp [totalDegree_C]))
      ((totalDegree_mul _ _).trans (by simp [totalDegree_C]))))
      ((totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  have hnotall : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    by_contra hall; push Not at hall; rcases hall with ⟨rfl, rfl, rfl⟩; exact hg0 (by simp [p])
  have he01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have he0m : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  have he1m : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have hez0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have hez1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  have hezm : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  apply le_antisymm hle2
  rcases hnotall with ha | hb | hc
  · have hcof : p.coeff (Finsupp.single 0 2) = a := by
      simp [p, h1, h2, h3, mul_add, C_mul_monomial, coeff_monomial, he01.symm, he0m.symm, hez0]
    have hdeg := degree_le_totalDegree_of_mem_support (mem_support_iff.mpr (hcof ▸ ha))
    rwa [Finsupp.degree_single] at hdeg
  · have hcof : p.coeff (Finsupp.single 1 2) = b := by
      simp [p, h1, h2, h3, mul_add, C_mul_monomial, coeff_monomial, he01, he1m.symm, hez1]
    have hdeg := degree_le_totalDegree_of_mem_support (mem_support_iff.mpr (hcof ▸ hb))
    rwa [Finsupp.degree_single] at hdeg
  · have hcof : p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = c := by
      simp [p, h1, h2, h3, mul_add, C_mul_monomial, coeff_monomial, he0m, he1m, hezm]
    have hdeg := degree_le_totalDegree_of_mem_support (mem_support_iff.mpr (hcof ▸ hc))
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hdeg; exact hdeg

/-- Sharpness witness for Salizzoni's Theorem and strictness of `macaulayClosure` over
`macaulaySpace`: for $F = \{x_0^2, x_1^2, x_0 x_1 + 1\} \subset \mathbb{Q}[x_0, x_1]$ and
`degRevLex`, $d_{\mathrm{reg}}(F) = 2$, $1 \in (F)$, yet `macaulayClosure F 2` is not a Gröbner
basis while `macaulayClosure F 3` contains `1`, so $d_{\mathrm{sol}}(F) = 3 = d_{\mathrm{reg}}(F)
+ 1$. -/
theorem solvingDegree_salizzoni_sharp_witness :
    let F : Set (MvPolynomial (Fin 2) ℚ) := {X 0 ^ 2, X 1 ^ 2, X 0 * X 1 + 1}
    regularityDegree F = 2 ∧
      solvingDegree (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)) F = 3 := by
  set F : Set (MvPolynomial (Fin 2) ℚ) := {X 0 ^ 2, X 1 ^ 2, X 0 * X 1 + 1}
  have htop_x0 : topComponent ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2) = X 0 ^ 2 :=
    topComponent_eq_self_of_isHomogeneous ((isHomogeneous_X ℚ 0).pow 2)
  have htop_x1 : topComponent ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 2) = X 1 ^ 2 :=
    topComponent_eq_self_of_isHomogeneous ((isHomogeneous_X ℚ 1).pow 2)
  have htop_xy : topComponent ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1 + 1) = X 0 * X 1 := by
    have hhom : ((X 0 : MvPolynomial (Fin 2) ℚ) * X 1).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
    have hdeg2 := hhom.totalDegree (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    rw [show (1 : MvPolynomial (Fin 2) ℚ) = C 1 from rfl, topComponent_add_C 1 (by omega),
      topComponent_eq_self_of_isHomogeneous hhom]
  have htopSet : topComponentSet F =
      {(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 2, X 0 * X 1} := by
    ext g; simp only [F, mem_topComponentSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨f, rfl | rfl | rfl, rfl⟩; exacts [Or.inl htop_x0, Or.inr (Or.inl htop_x1),
        Or.inr (Or.inr htop_xy)],
      by rintro (rfl | rfl | rfl); exacts [⟨X 0 ^ 2, Or.inl rfl, htop_x0⟩,
        ⟨X 1 ^ 2, Or.inr (Or.inl rfl), htop_x1⟩, ⟨X 0 * X 1 + 1, Or.inr (Or.inr rfl), htop_xy⟩]⟩
  have hreg2 : IsRegularAtDegree (Ideal.span (topComponentSet F)) 2 := by
    intro p hp; rw [p.as_sum]; refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hdegα : α.degree = 2 := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hα)
    have hsum : α 0 + α 1 = 2 := by
      have h1 : α.degree = ∑ i : Fin 2, α i := Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)
      rw [Fin.sum_univ_two] at h1; omega
    have hα_eq : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) := by
      ext i; fin_cases i <;> simp
    have hmon_eq : monomial α (p.coeff α) = C (p.coeff α) * (X 0 ^ α 0 * X 1 ^ α 1) := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
        mul_one, mul_one, ← hα_eq]
    rw [hmon_eq]; refine Ideal.mul_mem_left _ _ ?_; rw [htopSet]
    have h0le : α 0 ≤ 2 := by omega
    interval_cases h0 : α 0
    · rw [show α 1 = 2 by omega, pow_zero, one_mul]; exact Ideal.subset_span (Or.inr (Or.inl rfl))
    · rw [show α 1 = 1 by omega, pow_one, pow_one]; exact Ideal.subset_span (Or.inr (Or.inr rfl))
    · rw [show α 1 = 0 by omega, pow_zero, mul_one]; exact Ideal.subset_span (Or.inl rfl)
  have hnotreg : ∀ d < 2, ¬ IsRegularAtDegree (Ideal.span (topComponentSet F)) d := by
    intro d hd hregd
    have hgen : ∀ g ∈ topComponentSet F, ∀ α ∈ g.support, 2 ≤ α.degree := by
      rw [htopSet]; rintro g (rfl | rfl | rfl) α hα
      · rw [X_pow_eq_monomial] at hα; simp [Finset.mem_singleton.mp (support_monomial_subset hα)]
      · rw [X_pow_eq_monomial] at hα; simp [Finset.mem_singleton.mp (support_monomial_subset hα)]
      · rw [show (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
            rw [X, X, monomial_mul_monomial, mul_one]] at hα
        simp [Finset.mem_singleton.mp (support_monomial_subset hα)]
    have hIdeg : ∀ p ∈ Ideal.span (topComponentSet F), ∀ α ∈ p.support, 2 ≤ α.degree := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem g hg => exact hgen g hg
      | zero => simp
      | add _ _ _ _ hx hy =>
        intro α hα; rcases Finset.mem_union.mp (support_add hα) with h | h
        · exact hx α h
        · exact hy α h
      | smul r x _ hx =>
        intro α hα; rw [smul_eq_mul] at hα
        obtain ⟨β, _, γ, hγ, rfl⟩ := Finset.mem_add.mp (support_mul r x hα)
        rw [map_add]; have := hx γ hγ; omega
    have hmem : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ d ∈ Ideal.span (topComponentSet F) :=
      hregd _ (by simpa using (isHomogeneous_X ℚ (0 : Fin 2)).pow d)
    have hsupp : Finsupp.single (0 : Fin 2) d ∈ ((X 0 : MvPolynomial (Fin 2) ℚ) ^ d).support := by
      rw [X_pow_eq_monomial, support_monomial]; simp
    have := hIdeg _ hmem _ hsupp; simp at this; omega
  have hdreg_eq : regularityDegree F = 2 := ((idealRegularityDegree_eq_iff).mpr ⟨hreg2, hnotreg⟩).1
  have hdegF : ∀ f ∈ F, f.totalDegree ≤ 2 := by
    rintro f (rfl | rfl | rfl)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
  have hsol_le : solvingDegree (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)) F ≤ 3 := by
    have := solvingDegree_le_max_regularityDegree_add_one isDegreeCompatible_degRevLex
      ⟨2, hreg2⟩ hdegF
    rw [hdreg_eq] at this; simpa using this
  have hone_span : (1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span F := by
    have hx0sq : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 ∈ Ideal.span F := Ideal.subset_span (Or.inl rfl)
    have hxy1 : (X 0 : MvPolynomial (Fin 2) ℚ) * X 1 + 1 ∈ Ideal.span F :=
      Ideal.subset_span (Or.inr (Or.inr rfl))
    have hx0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span F := by
      rw [show (X 0 : MvPolynomial (Fin 2) ℚ) = X 0 * (X 0 * X 1 + 1) - X 1 * X 0 ^ 2 by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hxy1) (Ideal.mul_mem_left _ _ hx0sq)
    rw [show (1 : MvPolynomial (Fin 2) ℚ) = (X 0 * X 1 + 1) - X 1 * X 0 by ring]
    exact Ideal.sub_mem _ hxy1 (Ideal.mul_mem_left _ _ hx0)
  have hnot2 :
      ¬ IsSolvedAtDegree (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)) F 2 := by
    intro hsol2
    have hcl_le : macaulayClosure F 2 ≤ Submodule.span ℚ F := by
      refine macaulayClosure_le_of_isMacaulayClosed ⟨fun _ hf _ ↦ Submodule.subset_span hf, ?_⟩
      intro g hg α hαg; rcases eq_or_ne α 0 with rfl | hα0
      · simpa using hg
      · have hg_zero : g = 0 := by
          by_contra hg0; have := witness_totalDegree_eq_two hg0 hg
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα0
          have : 0 < α.degree := lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
          omega
        rw [hg_zero, mul_zero]; exact Submodule.zero_mem _
    rw [isSolvedAtDegree_iff, MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg ↦ MonomialOrder.isUnit_leadingCoeff.2 hg)] at hsol2
    obtain ⟨g, hg, hg0, hdegle⟩ := hsol2.2 1 hone_span one_ne_zero
    have hdeg0 : (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)).degree g = 0 :=
      le_antisymm (by simpa using hdegle) bot_le
    have hgtot0 : g.totalDegree = 0 := by
      rw [isDegreeCompatible_degRevLex.totalDegree_eq_degree g, hdeg0]; simp
    have := witness_totalDegree_eq_two hg0 (hcl_le hg); omega
  refine ⟨hdreg_eq, le_antisymm hsol_le ?_⟩
  by_contra! hlt
  have hmem : IsSolvedAtDegree (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)) F
      (solvingDegree (TauCeti.MonomialOrder.degRevLex : MonomialOrder (Fin 2)) F) :=
    Nat.sInf_mem (s := {d | IsSolvedAtDegree _ F d}) ⟨3,
      isSolvedAtDegree_of_isRegularAtDegree (D := 3) isDegreeCompatible_degRevLex
        hreg2 (by omega) (fun f hf ↦ (hdegF f hf).trans (by omega))⟩
  exact hnot2 (isSolvedAtDegree_mono (by omega) hmem)

end SolvingDegree

end MonomialOrder
