module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import Mathlib.RingTheory.Valuation.Basic

import PaperLib.Algebra.Tropical.Valuation
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Valued-Field Subspace Tropicalization, Kapranov Inclusion, and Circuit Reduction

This module develops rank-one valued-field tropicalization for algebraic torus subsets,
multivariate polynomials, homogeneous linear ideals, and linear subspaces over fields equipped with
an additive valuation `AddValuation K (WithTop ℝ)`, reusing `Submodule.dotOrthogonal` from
`PaperLib.Algebra.Tropical.Hypersurface`:

1. **Torus Valuation Maps and Bending Loci** (`namespace AddValuation`): algebraic torus membership
   `AddValuation.IsInFieldTorus`, coordinatewise real valuation `AddValuation.torusValMap` with
   explicit torus-guarded algebraic identities (`torusValMap_mul`, `torusValMap_inv`,
   `coe_torusValMap_eq`), torus valuation images `AddValuation.tropValImage`, topological
   valuation-closure tropicalizations `AddValuation.tropValClosure`, real value groups
   `AddValuation.realValueGroup`, finite minimum-attainment multiplicity
   `AddValuation.AttainsMinTwice`, and valued linear, polynomial, and ideal bending loci
   (`AddValuation.valuedLinearBendingLocus`, `AddValuation.polyMonomialVal`,
   `AddValuation.valuedPolyBendingLocus`, `AddValuation.valuedIdealTropLocus`).
2. **Homogeneous Linear Ideals and Subspace Circuits** (`namespace Submodule`): homogeneous linear
   forms `Submodule.linearForm` satisfying `MvPolynomial.aeval x (Submodule.linearForm r) =
   dotProduct r x`, generated homogeneous linear ideals `Submodule.linearIdeal` cutting out
   `Submodule.dotOrthogonal`, coordinate supports `Submodule.vecSupport`, and minimal-support
   circuits `Submodule.IsSubspaceCircuit` with coordinate-containment circuit elimination and
   scalar proportionality.
3. **Kapranov Inclusion and Valuation-Weighted Circuit Elimination**: polynomial, ideal, and
   orthogonal-subspace Kapranov inclusions
   (`AddValuation.torusValMap_mem_valuedPolyBendingLocus_of_aeval_eq_zero`,
   `AddValuation.tropValImage_dotOrthogonal_subset_valuedIdealTropLocus`), valuation-weighted
   circuit elimination (`AddValuation.exists_isSubspaceCircuit_notMem_valuedLinearBendingLocus`),
   reduction of linear bending intersections to circuits
   (`AddValuation.iInter_valuedLinearBendingLocus_eq_iInter_circuits`), and concrete witnesses over
   $\mathbb{Q}^2$ and $\mathbb{Q}^3$.

## Main declarations

* `AddValuation.IsInFieldTorus`, `AddValuation.torusValMap`, `AddValuation.coe_torusValMap_eq`,
  `AddValuation.torusValMap_mul`, `AddValuation.torusValMap_inv`, `AddValuation.tropValImage`,
  `AddValuation.tropValClosure`, `AddValuation.realValueGroup`: algebraic torus points, real torus
  valuation maps, valuation images and closures, and real value subgroups.
* `AddValuation.AttainsMinTwice`, `AddValuation.valuedLinearBendingLocus`,
  `AddValuation.polyMonomialVal`, `AddValuation.valuedPolyBendingLocus`,
  `AddValuation.valuedIdealTropLocus`: minimum-attainment multiplicity and valued linear,
  polynomial, and ideal tropical loci.
* `Submodule.vecSupport`, `Submodule.IsSubspaceCircuit`,
  `Submodule.exists_smul_eq_of_isSubspaceCircuit_eq_support`,
  `Submodule.exists_isSubspaceCircuit_subset_support`, `Submodule.linearForm`,
  `Submodule.aeval_linearForm`, `Submodule.linearIdeal`,
  `Submodule.mem_dotOrthogonal_iff_forall_mem_linearIdeal`: coordinate supports, subspace circuits,
  homogeneous linear forms and ideals, and vanishing characterization of `Submodule.dotOrthogonal`.
* `AddValuation.torusValMap_mem_valuedPolyBendingLocus_of_aeval_eq_zero`,
  `AddValuation.tropValImage_subset_valuedIdealTropLocus`,
  `AddValuation.tropValImage_dotOrthogonal_subset_valuedIdealTropLocus`,
  `AddValuation.valuedPolyBendingLocus_linearForm`,
  `AddValuation.exists_isSubspaceCircuit_notMem_valuedLinearBendingLocus`,
  `AddValuation.iInter_valuedLinearBendingLocus_eq_iInter_circuits`: Kapranov inclusions and
  valuation-weighted circuit reduction.
-/

@[expose] public section

namespace AddValuation

section TorusAndBendingLoci

variable {K : Type*} [Field K] {ι : Type*}

/-- A vector $x : \iota \to K$ belongs to the algebraic torus $(K^\times)^\iota$ if every
coordinate of $x$ is nonzero. -/
def IsInFieldTorus (x : ι → K) : Prop :=
  ∀ i : ι, x i ≠ 0

/-- Membership characterization for `AddValuation.IsInFieldTorus`. -/
@[simp, grind =] lemma isInFieldTorus_iff {x : ι → K} :
    IsInFieldTorus x ↔ ∀ i : ι, x i ≠ 0 := Iff.rfl

/-- Definitional unfolding of `AddValuation.IsInFieldTorus`. -/
lemma isInFieldTorus_def (x : ι → K) :
    IsInFieldTorus x = (∀ i : ι, x i ≠ 0) := rfl

/-- Coordinatewise products of torus vectors lie in the algebraic torus. -/
lemma IsInFieldTorus.mul {x y : ι → K} (hx : IsInFieldTorus x) (hy : IsInFieldTorus y) :
    IsInFieldTorus (x * y) := fun i ↦ mul_ne_zero (hx i) (hy i)

/-- Coordinatewise inverses of torus vectors lie in the algebraic torus. -/
lemma IsInFieldTorus.inv {x : ι → K} (hx : IsInFieldTorus x) :
    IsInFieldTorus x⁻¹ := fun i ↦ inv_ne_zero (hx i)

/-- Given an additive valuation $v : K \to \mathbb{R} \cup \{\infty\}$, the coordinatewise real
valuation map on $K^\iota$, extracting the finite real valuation via `WithTop.untopD 0`. -/
noncomputable def torusValMap (v : AddValuation K (WithTop ℝ)) (x : ι → K) : ι → ℝ :=
  fun i ↦ (v (x i)).untopD 0

/-- Coordinatewise evaluation of `AddValuation.torusValMap`. -/
@[simp, grind =] lemma torusValMap_apply (v : AddValuation K (WithTop ℝ)) (x : ι → K) (i : ι) :
    torusValMap v x i = (v (x i)).untopD 0 := rfl

/-- Explicit function formula for `AddValuation.torusValMap`. -/
lemma torusValMap_def (v : AddValuation K (WithTop ℝ)) (x : ι → K) :
    torusValMap v x = fun i ↦ (v (x i)).untopD 0 := rfl

/-- At any nonzero coordinate $x_i \ne 0$, casting `torusValMap v x i` back to `WithTop ℝ` recovers
$v(x_i)$. -/
lemma coe_torusValMap_of_ne_zero (v : AddValuation K (WithTop ℝ)) {x : ι → K} {i : ι}
    (hxi : x i ≠ 0) :
    ((torusValMap v x i : ℝ) : WithTop ℝ) = v (x i) := by
  have hne : v (x i) ≠ ⊤ := v.ne_top_iff.mpr hxi
  cases h : v (x i) with
  | top => exact (hne h).elim
  | coe a => simp [torusValMap, h]

/-- On torus points $x \in (K^\times)^\iota$, casting `torusValMap v x` back to `WithTop ℝ`
recovers the exact coordinatewise valuation $v(x_i)$. -/
theorem coe_torusValMap_eq (v : AddValuation K (WithTop ℝ)) {x : ι → K} (hx : IsInFieldTorus x)
    (i : ι) :
    ((torusValMap v x i : ℝ) : WithTop ℝ) = v (x i) :=
  coe_torusValMap_of_ne_zero v (hx i)

/-- Coordinatewise product formula for `torusValMap` on torus points:
$\mathrm{val}_v(x y) = \mathrm{val}_v(x) + \mathrm{val}_v(y)$. -/
theorem torusValMap_mul (v : AddValuation K (WithTop ℝ)) {x y : ι → K}
    (hx : IsInFieldTorus x) (hy : IsInFieldTorus y) :
    torusValMap v (x * y) = torusValMap v x + torusValMap v y := by
  ext i
  refine WithTop.coe_inj.mp ?_
  rw [coe_torusValMap_eq v (hx.mul hy) i, Pi.mul_apply, v.map_mul, Pi.add_apply, WithTop.coe_add,
    coe_torusValMap_eq v hx i, coe_torusValMap_eq v hy i]

/-- Coordinatewise inversion formula for `torusValMap` on torus points:
$\mathrm{val}_v(x^{-1}) = -\mathrm{val}_v(x)$. -/
theorem torusValMap_inv (v : AddValuation K (WithTop ℝ)) {x : ι → K} (hx : IsInFieldTorus x) :
    torusValMap v x⁻¹ = -torusValMap v x := by
  ext i
  refine WithTop.coe_inj.mp ?_
  have hneg : ((-torusValMap v x i : ℝ) : WithTop ℝ) = -(torusValMap v x i : WithTop ℝ) := rfl
  rw [coe_torusValMap_eq v hx.inv i, Pi.inv_apply, v.map_inv, Pi.neg_apply, hneg,
    coe_torusValMap_eq v hx i]

/-- The torus valuation image
$\{ (v(x_i))_{i \in \iota} \mid x \in S \cap (K^\times)^\iota \} \subseteq \mathbb{R}^\iota$ of a
subset $S \subseteq K^\iota$. -/
def tropValImage (v : AddValuation K (WithTop ℝ)) (S : Set (ι → K)) : Set (ι → ℝ) :=
  {w : ι → ℝ | ∃ x : ι → K, x ∈ S ∧ IsInFieldTorus x ∧ ∀ i : ι, v (x i) = (w i : WithTop ℝ)}

/-- Membership characterization for `AddValuation.tropValImage`. -/
@[simp, grind =]
lemma mem_tropValImage_iff {v : AddValuation K (WithTop ℝ)} {S : Set (ι → K)} {w : ι → ℝ} :
    w ∈ tropValImage v S ↔
      ∃ x : ι → K, x ∈ S ∧ IsInFieldTorus x ∧ ∀ i : ι, v (x i) = (w i : WithTop ℝ) := Iff.rfl

/-- Explicit set-builder formula for `AddValuation.tropValImage`. -/
lemma tropValImage_def (v : AddValuation K (WithTop ℝ)) (S : Set (ι → K)) :
    tropValImage v S =
      {w : ι → ℝ |
        ∃ x : ι → K, x ∈ S ∧ IsInFieldTorus x ∧ ∀ i : ι, v (x i) = (w i : WithTop ℝ)} := rfl

/-- Membership in `AddValuation.tropValImage` expressed via `AddValuation.torusValMap`. -/
lemma mem_tropValImage_iff_torusValMap {v : AddValuation K (WithTop ℝ)} {S : Set (ι → K)}
    {w : ι → ℝ} :
    w ∈ tropValImage v S ↔ ∃ x : ι → K, x ∈ S ∧ IsInFieldTorus x ∧ torusValMap v x = w := by
  rw [mem_tropValImage_iff]
  refine ⟨fun ⟨x, hxS, hxT, hvw⟩ ↦ ⟨x, hxS, hxT, funext fun i ↦ ?_⟩,
    fun ⟨x, hxS, hxT, hw⟩ ↦ ⟨x, hxS, hxT, fun i ↦ ?_⟩⟩
  · exact WithTop.coe_inj.mp ((coe_torusValMap_eq v hxT i).trans (hvw i))
  · rw [← hw, coe_torusValMap_eq v hxT i]

/-- The topological valuation-closure tropicalization
$\overline{\mathrm{trop}_v(S)} \subseteq \mathbb{R}^\iota$ of a subset $S \subseteq K^\iota$. -/
def tropValClosure (v : AddValuation K (WithTop ℝ)) (S : Set (ι → K)) : Set (ι → ℝ) :=
  closure (tropValImage v S)

/-- Membership characterization for `AddValuation.tropValClosure`. -/
@[simp, grind =]
lemma mem_tropValClosure_iff {v : AddValuation K (WithTop ℝ)} {S : Set (ι → K)} {w : ι → ℝ} :
    w ∈ tropValClosure v S ↔ w ∈ closure (tropValImage v S) := Iff.rfl

/-- Definitional unfolding of `AddValuation.tropValClosure` as `closure (tropValImage v S)`. -/
lemma tropValClosure_def (v : AddValuation K (WithTop ℝ)) (S : Set (ι → K)) :
    tropValClosure v S = closure (tropValImage v S) := rfl

/-- The real additive value subgroup
$\Gamma_v = \{ a \in \mathbb{R} \mid \exists t \in K^\times,\, v(t) = a \} \le \mathbb{R}$ of an
additive field valuation $v : K \to \mathbb{R} \cup \{\infty\}$. -/
def realValueGroup (v : AddValuation K (WithTop ℝ)) : AddSubgroup ℝ where
  carrier := {a : ℝ | ∃ t : K, t ≠ 0 ∧ v t = (a : WithTop ℝ)}
  add_mem' {a b} := by
    rintro ⟨t₁, ht₁, hv₁⟩ ⟨t₂, ht₂, hv₂⟩
    exact ⟨t₁ * t₂, mul_ne_zero ht₁ ht₂, by rw [v.map_mul, hv₁, hv₂, ← WithTop.coe_add]⟩
  zero_mem' := ⟨1, one_ne_zero, v.map_one⟩
  neg_mem' {a} := by
    rintro ⟨t, ht, hv⟩
    exact ⟨t⁻¹, inv_ne_zero ht, by rw [v.map_inv, hv]; rfl⟩

/-- Membership characterization for `AddValuation.realValueGroup`. -/
@[simp, grind =] lemma mem_realValueGroup_iff {v : AddValuation K (WithTop ℝ)} {a : ℝ} :
    a ∈ realValueGroup v ↔ ∃ t : K, t ≠ 0 ∧ v t = (a : WithTop ℝ) := Iff.rfl

/-- Carrier set of `AddValuation.realValueGroup`. -/
lemma realValueGroup_def (v : AddValuation K (WithTop ℝ)) :
    (realValueGroup v : Set ℝ) = {a : ℝ | ∃ t : K, t ≠ 0 ∧ v t = (a : WithTop ℝ)} := rfl

/-- A function $f : \iota \to \mathbb{R} \cup \{\infty\}$ attains its finite minimum at least twice
if there exist distinct indices $i_1 \ne i_2$ with $f(i_1) \ne \infty$, $f(i_1) = f(i_2)$, and
$f(i_1) \le f(i)$ for all $i \in \iota$. -/
def AttainsMinTwice (f : ι → WithTop ℝ) : Prop :=
  ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ f i₁ ≠ ⊤ ∧ f i₁ = f i₂ ∧ ∀ i : ι, f i₁ ≤ f i

/-- Characterization of `AddValuation.AttainsMinTwice`. -/
@[simp, grind =] lemma attainsMinTwice_iff {f : ι → WithTop ℝ} :
    AttainsMinTwice f ↔
      ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ f i₁ ≠ ⊤ ∧ f i₁ = f i₂ ∧ ∀ i : ι, f i₁ ≤ f i := Iff.rfl

/-- Definitional unfolding of `AddValuation.AttainsMinTwice`. -/
lemma attainsMinTwice_def (f : ι → WithTop ℝ) :
    AttainsMinTwice f =
      (∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ f i₁ ≠ ⊤ ∧ f i₁ = f i₂ ∧ ∀ i : ι, f i₁ ≤ f i) := rfl

/-- The valued tropical linear bending locus $V(\mathrm{trop}_v(c)) \subseteq \mathbb{R}^\iota$ of
a vector $c : \iota \to K$, consisting of all $w : \iota \to \mathbb{R}$ at which
$i \mapsto v(c_i) + w_i$ attains its finite minimum at least twice. -/
def valuedLinearBendingLocus (v : AddValuation K (WithTop ℝ)) (c : ι → K) : Set (ι → ℝ) :=
  {w : ι → ℝ | AttainsMinTwice (fun i : ι ↦ v (c i) + (w i : WithTop ℝ))}

/-- Membership characterization for `AddValuation.valuedLinearBendingLocus`. -/
@[simp, grind =] lemma mem_valuedLinearBendingLocus_iff {v : AddValuation K (WithTop ℝ)} {c : ι → K}
    {w : ι → ℝ} :
    w ∈ valuedLinearBendingLocus v c ↔
      AttainsMinTwice (fun i : ι ↦ v (c i) + (w i : WithTop ℝ)) := Iff.rfl

/-- Explicit set-builder formula for `AddValuation.valuedLinearBendingLocus`. -/
lemma valuedLinearBendingLocus_def (v : AddValuation K (WithTop ℝ)) (c : ι → K) :
    valuedLinearBendingLocus v c =
      {w : ι → ℝ | AttainsMinTwice (fun i : ι ↦ v (c i) + (w i : WithTop ℝ))} := rfl

/-- Tropical monomial valuation $v(g_\alpha) + \sum_{i \in \mathrm{supp}(\alpha)} \alpha_i w_i \in
\mathbb{R} \cup \{\infty\}$ of a multivariate polynomial $g \in K[X_i \mid i \in \iota]$ at
exponent $\alpha : \iota \to_0 \mathbb{N}$ and weight $w : \iota \to \mathbb{R}$. -/
noncomputable def polyMonomialVal (v : AddValuation K (WithTop ℝ)) (g : MvPolynomial ι K)
    (w : ι → ℝ) (α : ι →₀ ℕ) : WithTop ℝ :=
  v (g.coeff α) + ((α.sum fun i n ↦ (n : ℝ) * w i : ℝ) : WithTop ℝ)

/-- Evaluation of `AddValuation.polyMonomialVal` at an exponent `α`. -/
@[simp, grind =] lemma polyMonomialVal_apply (v : AddValuation K (WithTop ℝ)) (g : MvPolynomial ι K)
    (w : ι → ℝ) (α : ι →₀ ℕ) :
    polyMonomialVal v g w α =
      v (g.coeff α) + ((α.sum fun i n ↦ (n : ℝ) * w i : ℝ) : WithTop ℝ) := rfl

/-- Explicit function formula for `AddValuation.polyMonomialVal`. -/
lemma polyMonomialVal_def (v : AddValuation K (WithTop ℝ)) (g : MvPolynomial ι K) (w : ι → ℝ) :
    polyMonomialVal v g w =
      fun α ↦ v (g.coeff α) + ((α.sum fun i n ↦ (n : ℝ) * w i : ℝ) : WithTop ℝ) := rfl

/-- Over a finite index type $\iota$, `AddValuation.polyMonomialVal` evaluates the exponent inner
product as a `Fintype` sum over all $i \in \iota$. -/
lemma polyMonomialVal_eq_fintype_sum [Fintype ι] (v : AddValuation K (WithTop ℝ))
    (g : MvPolynomial ι K) (w : ι → ℝ) (α : ι →₀ ℕ) :
    polyMonomialVal v g w α =
      v (g.coeff α) + ((∑ i : ι, (α i : ℝ) * w i : ℝ) : WithTop ℝ) := by
  rw [polyMonomialVal_apply, Finsupp.sum_fintype _ _ (fun i ↦ by simp)]

/-- The valued tropical polynomial bending locus $V(\mathrm{trop}_v(g)) \subseteq \mathbb{R}^\iota$
of a multivariate polynomial $g \in K[X_i \mid i \in \iota]$, consisting of all weights
$w : \iota \to \mathbb{R}$ at which $\min_{\alpha \in \mathrm{supp}(g)} (v(g_\alpha) + \langle
\alpha, w \rangle)$ is attained at two or more distinct exponents in $\mathrm{supp}(g)$. -/
def valuedPolyBendingLocus (v : AddValuation K (WithTop ℝ)) (g : MvPolynomial ι K) :
    Set (ι → ℝ) :=
  {w : ι → ℝ | ∃ α₁ ∈ g.support, ∃ α₂ ∈ g.support, α₁ ≠ α₂ ∧
    polyMonomialVal v g w α₁ = polyMonomialVal v g w α₂ ∧
    ∀ α ∈ g.support, polyMonomialVal v g w α₁ ≤ polyMonomialVal v g w α}

/-- Membership characterization for `AddValuation.valuedPolyBendingLocus`. -/
@[simp, grind =]
lemma mem_valuedPolyBendingLocus_iff {v : AddValuation K (WithTop ℝ)} {g : MvPolynomial ι K}
    {w : ι → ℝ} :
    w ∈ valuedPolyBendingLocus v g ↔
      ∃ α₁ ∈ g.support, ∃ α₂ ∈ g.support, α₁ ≠ α₂ ∧
        polyMonomialVal v g w α₁ = polyMonomialVal v g w α₂ ∧
        ∀ α ∈ g.support, polyMonomialVal v g w α₁ ≤ polyMonomialVal v g w α := Iff.rfl

/-- Explicit set-builder formula for `AddValuation.valuedPolyBendingLocus`. -/
lemma valuedPolyBendingLocus_def (v : AddValuation K (WithTop ℝ)) (g : MvPolynomial ι K) :
    valuedPolyBendingLocus v g =
      {w : ι → ℝ | ∃ α₁ ∈ g.support, ∃ α₂ ∈ g.support, α₁ ≠ α₂ ∧
        polyMonomialVal v g w α₁ = polyMonomialVal v g w α₂ ∧
        ∀ α ∈ g.support, polyMonomialVal v g w α₁ ≤ polyMonomialVal v g w α} := rfl

/-- The valued ideal tropicalization
$\mathcal{T}_v(I) = \bigcap_{g \in I \setminus \{0\}} V(\mathrm{trop}_v(g)) \subseteq
\mathbb{R}^\iota$ of an ideal $I \subseteq K[X_i \mid i \in \iota]$. -/
def valuedIdealTropLocus (v : AddValuation K (WithTop ℝ)) (I : Ideal (MvPolynomial ι K)) :
    Set (ι → ℝ) :=
  ⋂ (g ∈ I) (_ : g ≠ 0), valuedPolyBendingLocus v g

/-- Membership characterization for `AddValuation.valuedIdealTropLocus`. -/
@[simp, grind =] lemma mem_valuedIdealTropLocus_iff {v : AddValuation K (WithTop ℝ)}
    {I : Ideal (MvPolynomial ι K)} {w : ι → ℝ} :
    w ∈ valuedIdealTropLocus v I ↔ ∀ g ∈ I, g ≠ 0 → w ∈ valuedPolyBendingLocus v g := by
  simp [valuedIdealTropLocus]

/-- Explicit indexed-intersection formula for `AddValuation.valuedIdealTropLocus`. -/
lemma valuedIdealTropLocus_def (v : AddValuation K (WithTop ℝ)) (I : Ideal (MvPolynomial ι K)) :
    valuedIdealTropLocus v I = ⋂ (g ∈ I) (_ : g ≠ 0), valuedPolyBendingLocus v g := rfl

end TorusAndBendingLoci

end AddValuation

namespace Submodule

section LinearFormsOrthogonalAndCircuits

variable {K : Type*} [Field K] {ι : Type*}

/-- The coordinate support $\{ i \in \iota \mid r_i \ne 0 \} \subseteq \iota$ of a vector
$r : \iota \to K$. -/
def vecSupport (r : ι → K) : Set ι :=
  {i : ι | r i ≠ 0}

/-- Membership characterization for `Submodule.vecSupport`. -/
@[simp, grind =] lemma mem_vecSupport_iff {r : ι → K} {i : ι} :
    i ∈ vecSupport r ↔ r i ≠ 0 := Iff.rfl

/-- Explicit set-builder formula for `Submodule.vecSupport`. -/
lemma vecSupport_def (r : ι → K) :
    vecSupport r = {i : ι | r i ≠ 0} := rfl

/-- A vector has empty coordinate support if and only if it is the zero vector. -/
@[simp, grind =] lemma vecSupport_eq_empty_iff {r : ι → K} :
    vecSupport r = ∅ ↔ r = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hr i hi ↦ hi (by simp [hr])⟩
  by_contra hri
  exact h i hri

/-- A vector has nonempty coordinate support if and only if it is nonzero. -/
lemma vecSupport_nonempty_iff {r : ι → K} :
    (vecSupport r).Nonempty ↔ r ≠ 0 :=
  Set.nonempty_iff_ne_empty.trans vecSupport_eq_empty_iff.not

/-- Nonzero scalar multiplication preserves coordinate support. -/
lemma vecSupport_smul_of_ne_zero {a : K} (ha : a ≠ 0) (r : ι → K) :
    vecSupport (a • r) = vecSupport r := by
  ext i
  simp [ha]

/-- The coordinate support of a difference is contained in the union of the supports. -/
lemma vecSupport_sub_subset (r s : ι → K) :
    vecSupport (r - s) ⊆ vecSupport r ∪ vecSupport s := fun i hi ↦ by
  rw [Set.mem_union, mem_vecSupport_iff, mem_vecSupport_iff]
  rw [mem_vecSupport_iff, Pi.sub_apply, sub_ne_zero] at hi
  by_contra! h
  exact hi (h.1.trans h.2.symm)

/-- A vector $c : \iota \to K$ is a circuit of a submodule $R \le K^\iota$ if $c \in R$, $c \ne 0$,
and $c$ has inclusion-minimal coordinate support among nonzero elements of $R$. -/
def IsSubspaceCircuit (R : Submodule K (ι → K)) (c : ι → K) : Prop :=
  c ∈ R ∧ c ≠ 0 ∧
    ∀ ⦃d : ι → K⦄, d ∈ R → d ≠ 0 → vecSupport d ⊆ vecSupport c → vecSupport d = vecSupport c

/-- Characterization of `Submodule.IsSubspaceCircuit`. -/
@[simp, grind =] lemma isSubspaceCircuit_iff {R : Submodule K (ι → K)} {c : ι → K} :
    R.IsSubspaceCircuit c ↔ c ∈ R ∧ c ≠ 0 ∧
      ∀ ⦃d : ι → K⦄, d ∈ R → d ≠ 0 →
        vecSupport d ⊆ vecSupport c → vecSupport d = vecSupport c := Iff.rfl

/-- Scalar proportionality of circuits sharing coordinate support: if $c_1, c_2$ are circuits of
$R \le K^\iota$ with equal support, then $c_1 = a \cdot c_2$ for some $a \in K^\times$. -/
theorem exists_smul_eq_of_isSubspaceCircuit_eq_support {R : Submodule K (ι → K)} {c₁ c₂ : ι → K}
    (hc₁ : R.IsSubspaceCircuit c₁) (hc₂ : R.IsSubspaceCircuit c₂)
    (hsupp : vecSupport c₁ = vecSupport c₂) :
    ∃ a : K, a ≠ 0 ∧ c₁ = a • c₂ := by
  obtain ⟨j, hj₁⟩ := vecSupport_nonempty_iff.mpr hc₁.2.1
  have hj₂ : j ∈ vecSupport c₂ := hsupp ▸ hj₁
  let a : K := c₁ j / c₂ j
  have ha : a ≠ 0 := div_ne_zero hj₁ hj₂
  refine ⟨a, ha, ?_⟩
  by_contra hne
  have hsub_ne : c₁ - a • c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_mem : c₁ - a • c₂ ∈ R := R.sub_mem hc₁.1 (R.smul_mem a hc₂.1)
  have hsub_supp : vecSupport (c₁ - a • c₂) ⊆ vecSupport c₁ := fun i hi ↦ by
    rcases vecSupport_sub_subset c₁ (a • c₂) hi with hi1 | hi2
    · exact hi1
    · rwa [vecSupport_smul_of_ne_zero ha, ← hsupp] at hi2
  have heq_supp := hc₁.2.2 hsub_mem hsub_ne hsub_supp
  have hj_sub : j ∈ vecSupport (c₁ - a • c₂) := heq_supp.symm ▸ hj₁
  rw [mem_vecSupport_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ hj₂, sub_self] at hj_sub
  exact hj_sub rfl

/-- Coordinate-containment circuit elimination: for any $r \in R \le K^\iota$ on a finite index
type $\iota$ and any $i \in \mathrm{supp}(r)$, there exists a circuit $c$ of $R$ with
$\mathrm{supp}(c) \subseteq \mathrm{supp}(r)$ and $i \in \mathrm{supp}(c)$. -/
theorem exists_isSubspaceCircuit_subset_support [Finite ι] {R : Submodule K (ι → K)} {r : ι → K}
    (hr : r ∈ R) {i : ι} (hi : i ∈ vecSupport r) :
    ∃ c : ι → K, R.IsSubspaceCircuit c ∧ vecSupport c ⊆ vecSupport r ∧ i ∈ vecSupport c := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let fsupp : (ι → K) → Finset ι := fun v ↦ Finset.univ.filter (fun k ↦ v k ≠ 0)
  have hmem_fsupp : ∀ (v : ι → K) (k : ι), k ∈ fsupp v ↔ k ∈ vecSupport v := fun v k ↦ by
    simp [fsupp]
  have hsub_fsupp : ∀ u v : ι → K, fsupp u ⊆ fsupp v ↔ vecSupport u ⊆ vecSupport v :=
    fun u v ↦ by simp [Finset.subset_iff, Set.subset_def, hmem_fsupp]
  have heq_fsupp : ∀ u v : ι → K, fsupp u = fsupp v ↔ vecSupport u = vecSupport v := fun u v ↦
    ⟨fun h ↦ Set.Subset.antisymm ((hsub_fsupp u v).mp h.le) ((hsub_fsupp v u).mp h.ge),
     fun h ↦ le_antisymm ((hsub_fsupp u v).mpr h.le) ((hsub_fsupp v u).mpr h.ge)⟩
  suffices ∀ (n : ℕ) (r : ι → K), (fsupp r).card = n → r ∈ R → i ∈ vecSupport r →
      ∃ c : ι → K, R.IsSubspaceCircuit c ∧ vecSupport c ⊆ vecSupport r ∧ i ∈ vecSupport c from
    this (fsupp r).card r rfl hr hi
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hcard hr hi
    have hr0 : r ≠ 0 := vecSupport_nonempty_iff.mp ⟨i, hi⟩
    by_cases hcirc : R.IsSubspaceCircuit r
    · exact ⟨r, hcirc, Set.Subset.rfl, hi⟩
    · have hnot : ∃ s : ι → K, s ∈ R ∧ s ≠ 0 ∧
          vecSupport s ⊆ vecSupport r ∧ vecSupport s ≠ vecSupport r := by
        by_contra hall
        push Not at hall
        exact hcirc ⟨hr, hr0, hall⟩
      rcases hnot with ⟨s, hs, hs0, hs_sub, hs_ne⟩
      by_cases his : i ∈ vecSupport s
      · have hlt : (fsupp s).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨(hsub_fsupp s r).mpr hs_sub, (heq_fsupp s r).not.mpr hs_ne⟩)
        rcases ih (fsupp s).card hlt s rfl hs his with ⟨c, hc, hc_sub, hic⟩
        exact ⟨c, hc, hc_sub.trans hs_sub, hic⟩
      · obtain ⟨j, hj⟩ := vecSupport_nonempty_iff.mpr hs0
        let r' : ι → K := r - (r j / s j) • s
        have hr'_mem : r' ∈ R := R.sub_mem hr (R.smul_mem _ hs)
        have hr'_sub : vecSupport r' ⊆ vecSupport r := fun k hk ↦ by
          rcases vecSupport_sub_subset r ((r j / s j) • s) hk with hkr | hks
          · exact hkr
          · by_cases hcoef : r j / s j = 0
            · simp [hcoef] at hks
            · rw [vecSupport_smul_of_ne_zero hcoef] at hks
              exact hs_sub hks
        have hj_not : j ∉ vecSupport r' := by
          rw [mem_vecSupport_iff, not_not]
          simp [r', div_mul_cancel₀ _ hj]
        have hr'_ne : vecSupport r' ≠ vecSupport r :=
          fun heq ↦ hj_not (heq ▸ hs_sub hj)
        have hir' : i ∈ vecSupport r' := by
          have hsi0 : s i = 0 := not_not.mp his
          simpa [r', hsi0] using hi
        have hlt : (fsupp r').card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨(hsub_fsupp r' r).mpr hr'_sub, (heq_fsupp r' r).not.mpr hr'_ne⟩)
        rcases ih (fsupp r').card hlt r' rfl hr'_mem hir' with ⟨c, hc, hc_sub, hic⟩
        exact ⟨c, hc, hc_sub.trans hr'_sub, hic⟩

section FiniteIndex

variable [Fintype ι]

/-- The $K$-linear map sending a coefficient vector $r : \iota \to K$ on a finite index type
$\iota$ to the homogeneous linear polynomial $\sum_{i \in \iota} r_i X_i \in K[X_i \mid i \in
\iota]$. -/
noncomputable def linearForm : (ι → K) →ₗ[K] MvPolynomial ι K where
  toFun r := ∑ i : ι, MvPolynomial.C (r i) * MvPolynomial.X i
  map_add' r s := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c r := by simp [MvPolynomial.smul_eq_C_mul, mul_assoc, Finset.mul_sum]

/-- Evaluation of `Submodule.linearForm` as $\sum_{i \in \iota} r_i X_i$. -/
@[simp, grind =] lemma linearForm_apply (r : ι → K) :
    linearForm r = ∑ i : ι, MvPolynomial.C (r i) * MvPolynomial.X i := rfl

/-- Explicit function formula for `Submodule.linearForm`. -/
lemma linearForm_def :
    (linearForm : (ι → K) → MvPolynomial ι K) =
      fun r ↦ ∑ i : ι, MvPolynomial.C (r i) * MvPolynomial.X i := rfl

/-- Evaluating the homogeneous linear form `Submodule.linearForm r` at a point $x : \iota \to K$
computes the standard dot product $r \cdot x$. -/
theorem aeval_linearForm (x r : ι → K) :
    MvPolynomial.aeval x (linearForm r) = dotProduct r x := by
  simp [linearForm_apply, dotProduct]

/-- The homogeneous linear ideal $I(R) \subseteq K[X_i \mid i \in \iota]$ generated by the linear
forms of a submodule $R \le K^\iota$ on a finite index type $\iota$. -/
noncomputable def linearIdeal (R : Submodule K (ι → K)) : Ideal (MvPolynomial ι K) :=
  Ideal.span (linearForm '' (R : Set (ι → K)))

/-- Explicit ideal-span formula for `Submodule.linearIdeal`. -/
lemma linearIdeal_def (R : Submodule K (ι → K)) :
    linearIdeal R = Ideal.span (linearForm '' (R : Set (ι → K))) := rfl

/-- Inclusion characterization for `Submodule.linearIdeal`. -/
@[simp, grind =] lemma linearIdeal_le_iff {R : Submodule K (ι → K)} {I : Ideal (MvPolynomial ι K)} :
    linearIdeal R ≤ I ↔ ∀ r ∈ R, linearForm r ∈ I := by
  rw [linearIdeal, Ideal.span_le, Set.image_subset_iff]
  rfl

/-- Every vector $r \in R$ induces a homogeneous linear form in `Submodule.linearIdeal R`. -/
lemma linearForm_mem_linearIdeal {R : Submodule K (ι → K)} {r : ι → K} (hr : r ∈ R) :
    linearForm r ∈ linearIdeal R :=
  Ideal.subset_span ⟨r, hr, rfl⟩

/-- A point $x \in K^\iota$ belongs to `R.dotOrthogonal` if and only if $x$ vanishes on every
polynomial in `linearIdeal R`. -/
theorem mem_dotOrthogonal_iff_forall_mem_linearIdeal {R : Submodule K (ι → K)} {x : ι → K} :
    x ∈ R.dotOrthogonal ↔ ∀ g ∈ linearIdeal R, MvPolynomial.aeval x g = 0 := by
  rw [mem_dotOrthogonal_iff]
  constructor
  · intro hx
    have hle : linearIdeal R ≤ RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom := by
      rw [linearIdeal_le_iff]
      intro r hr
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_linearForm]
      exact hx r hr
    intro g hg
    exact hle hg
  · intro hg r hr
    rw [← aeval_linearForm]
    exact hg (linearForm r) (linearForm_mem_linearIdeal hr)

end FiniteIndex

end LinearFormsOrthogonalAndCircuits

end Submodule

namespace AddValuation

section KapranovAndCircuitReduction

variable {K : Type*} [Field K] {ι : Type*}

/-- Kapranov's polynomial tropicalization inclusion: if $x \in (K^\times)^\iota$ satisfies
$g(x) = 0$ for a nonzero $g \in K[X_i \mid i \in \iota]$, then the coordinatewise valuation
`torusValMap v x` belongs to the valued polynomial bending locus $V(\mathrm{trop}_v(g))$. -/
theorem torusValMap_mem_valuedPolyBendingLocus_of_aeval_eq_zero (v : AddValuation K (WithTop ℝ))
    {x : ι → K} (hx : IsInFieldTorus x) {g : MvPolynomial ι K} (hg0 : g ≠ 0)
    (hzero : MvPolynomial.aeval x g = 0) :
    torusValMap v x ∈ valuedPolyBendingLocus v g := by
  classical
  rw [mem_valuedPolyBendingLocus_iff]
  let w := torusValMap v x
  have hval_term : ∀ α : ι →₀ ℕ,
      v (MvPolynomial.aeval x (MvPolynomial.monomial α (g.coeff α))) =
        polyMonomialVal v g w α := fun α ↦ by
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one,
      v.map_mul, polyMonomialVal_apply]
    congr 1
    rw [Finsupp.prod, Finsupp.sum, v.map_prod, WithTop.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [v.map_pow, ← coe_torusValMap_eq v hx i, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum_zero : ∑ α ∈ g.support, MvPolynomial.aeval x (MvPolynomial.monomial α (g.coeff α)) =
      0 := by
    rw [← _root_.map_sum, ← MvPolynomial.as_sum g, hzero]
  obtain ⟨α₁, hα₁, hmin_supp⟩ :=
    Finset.exists_min_image g.support (polyMonomialVal v g w)
      (MvPolynomial.support_nonempty.mpr hg0)
  have hne_top : polyMonomialVal v g w α₁ ≠ ⊤ :=
    WithTop.add_ne_top.mpr
      ⟨v.ne_top_iff.mpr (MvPolynomial.mem_support_iff.mp hα₁), WithTop.coe_ne_top⟩
  have hnot_unique : ¬ ∀ α ∈ g.support, α ≠ α₁ →
      polyMonomialVal v g w α₁ < polyMonomialVal v g w α := fun huniq ↦ by
    have hsum_eq := v.map_sum_eq_of_lt
      (f := fun α ↦ MvPolynomial.aeval x (MvPolynomial.monomial α (g.coeff α))) hα₁
      fun α hα hne ↦ by
        rw [hval_term, hval_term]
        exact huniq α hα hne
    rw [hsum_zero, v.map_zero, hval_term] at hsum_eq
    exact hne_top hsum_eq.symm
  push Not at hnot_unique
  rcases hnot_unique with ⟨α₂, hα₂, hα21, hle21⟩
  exact ⟨α₁, hα₁, α₂, hα₂, hα21.symm, le_antisymm (hmin_supp α₂ hα₂) hle21, hmin_supp⟩

/-- Kapranov's ideal tropicalization inclusion: the torus valuation image of the common zero locus
of an ideal $I \subseteq K[X_i \mid i \in \iota]$ is contained in $\mathcal{T}_v(I)$. -/
theorem tropValImage_subset_valuedIdealTropLocus (v : AddValuation K (WithTop ℝ))
    (I : Ideal (MvPolynomial ι K)) :
    tropValImage v {x : ι → K | ∀ g ∈ I, MvPolynomial.aeval x g = 0} ⊆
      valuedIdealTropLocus v I := by
  intro w hw
  rcases mem_tropValImage_iff_torusValMap.mp hw with ⟨x, hxI, hxT, rfl⟩
  rw [mem_valuedIdealTropLocus_iff]
  intro g hgI hg0
  exact torusValMap_mem_valuedPolyBendingLocus_of_aeval_eq_zero v hxT hg0 (hxI g hgI)

section FiniteIndex

variable [Fintype ι]

/-- **Kapranov Inclusion for Orthogonal Linear Subspaces**: for every submodule $R \le K^\iota$ on
a finite index type $\iota$, the torus valuation image of `R.dotOrthogonal` is contained
in the valued ideal tropicalization of `Submodule.linearIdeal R`. -/
theorem tropValImage_dotOrthogonal_subset_valuedIdealTropLocus (v : AddValuation K (WithTop ℝ))
    (R : Submodule K (ι → K)) :
    tropValImage v (R.dotOrthogonal : Set (ι → K)) ⊆
      valuedIdealTropLocus v (Submodule.linearIdeal R) := by
  have heq : (R.dotOrthogonal : Set (ι → K)) =
      {x : ι → K | ∀ g ∈ Submodule.linearIdeal R, MvPolynomial.aeval x g = 0} := by
    ext x
    exact Submodule.mem_dotOrthogonal_iff_forall_mem_linearIdeal
  rw [heq]
  exact tropValImage_subset_valuedIdealTropLocus v (Submodule.linearIdeal R)

/-- The coefficient of $X_i$ in `Submodule.linearForm r` equals $r_i$. -/
lemma coeff_linearForm_single (r : ι → K) (i : ι) :
    (Submodule.linearForm r).coeff (Finsupp.single i 1) = r i := by
  classical
  rw [Submodule.linearForm_apply, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
    Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), mul_ite, mul_one, mul_zero]
  simp

/-- Every non-linear monomial exponent has coefficient $0$ in `Submodule.linearForm r`. -/
lemma coeff_linearForm_of_notMem_range_single (r : ι → K) {α : ι →₀ ℕ}
    (hα : ∀ i : ι, α ≠ Finsupp.single i 1) :
    (Submodule.linearForm r).coeff α = 0 := by
  classical
  rw [Submodule.linearForm_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr fun h ↦ (hα i h.symm).elim, mul_zero]

/-- Characterization of the monomial support of `Submodule.linearForm r` in terms of
`Submodule.vecSupport r`. -/
lemma mem_support_linearForm_iff (r : ι → K) (α : ι →₀ ℕ) :
    α ∈ (Submodule.linearForm r).support ↔
      ∃ i ∈ Submodule.vecSupport r, α = Finsupp.single i 1 := by
  rw [MvPolynomial.mem_support_iff]
  constructor
  · intro hα
    by_cases hex : ∃ i : ι, α = Finsupp.single i 1
    · rcases hex with ⟨i, rfl⟩
      rw [coeff_linearForm_single] at hα
      exact ⟨i, hα, rfl⟩
    · push Not at hex
      exact (hα (coeff_linearForm_of_notMem_range_single r hex)).elim
  · rintro ⟨i, hi, rfl⟩
    rwa [coeff_linearForm_single]

/-- The homogeneous linear form map `Submodule.linearForm` is injective. -/
theorem linearForm_injective :
    Function.Injective (Submodule.linearForm (K := K) (ι := ι)) := by
  intro r s hrs
  ext i
  simpa only [coeff_linearForm_single] using
    congr_arg (fun p : MvPolynomial ι K ↦ p.coeff (Finsupp.single i 1)) hrs

/-- `Submodule.linearForm r` vanishes if and only if $r = 0$. -/
lemma linearForm_eq_zero_iff {r : ι → K} :
    Submodule.linearForm r = 0 ↔ r = 0 :=
  ⟨fun h ↦ linearForm_injective (h.trans Submodule.linearForm.map_zero.symm),
   fun h ↦ h.symm ▸ Submodule.linearForm.map_zero⟩

/-- Tropical monomial valuation of `Submodule.linearForm r` at the degree-one exponent
`Finsupp.single i 1`. -/
lemma polyMonomialVal_linearForm_single (v : AddValuation K (WithTop ℝ)) (r : ι → K)
    (w : ι → ℝ) (i : ι) :
    polyMonomialVal v (Submodule.linearForm r) w (Finsupp.single i 1) =
      v (r i) + (w i : WithTop ℝ) := by
  classical
  rw [polyMonomialVal_eq_fintype_sum, coeff_linearForm_single]
  have hsum : (∑ j : ι, ((Finsupp.single i (1 : ℕ) : ι →₀ ℕ) j : ℝ) * w j) = w i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finsupp.single_eq_of_ne hji]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum]

/-- The valued polynomial bending locus of the homogeneous linear form
$\ell_r = \sum_{i \in \iota} r_i X_i$ coincides with the valued linear bending locus of $r$. -/
theorem valuedPolyBendingLocus_linearForm (v : AddValuation K (WithTop ℝ)) (r : ι → K) :
    valuedPolyBendingLocus v (Submodule.linearForm r) = valuedLinearBendingLocus v r := by
  ext w
  rw [mem_valuedPolyBendingLocus_iff, mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff]
  constructor
  · rintro ⟨α₁, hα₁, α₂, hα₂, hne, heq, hmin⟩
    rcases (mem_support_linearForm_iff r α₁).mp hα₁ with ⟨i₁, hi₁, rfl⟩
    rcases (mem_support_linearForm_iff r α₂).mp hα₂ with ⟨i₂, _, rfl⟩
    have hi12 : i₁ ≠ i₂ := fun h ↦ hne (congr_arg (fun i ↦ Finsupp.single i 1) h)
    rw [polyMonomialVal_linearForm_single, polyMonomialVal_linearForm_single] at heq
    have hne_top : v (r i₁) + (w i₁ : WithTop ℝ) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hi₁, WithTop.coe_ne_top⟩
    refine ⟨i₁, i₂, hi12, hne_top, heq, fun i ↦ ?_⟩
    by_cases hri : r i = 0
    · simp [hri]
    · have hmem : Finsupp.single i 1 ∈ (Submodule.linearForm r).support :=
        (mem_support_linearForm_iff r _).mpr ⟨i, hri, rfl⟩
      simpa only [polyMonomialVal_linearForm_single] using hmin (Finsupp.single i 1) hmem
  · rintro ⟨i₁, i₂, hi12, hne_top, heq, hmin⟩
    have hne_top₂ : v (r i₂) + (w i₂ : WithTop ℝ) ≠ ⊤ := heq ▸ hne_top
    have hr1 : r i₁ ≠ 0 := fun h0 ↦ hne_top (by simp [h0])
    have hr2 : r i₂ ≠ 0 := fun h0 ↦ hne_top₂ (by simp [h0])
    have hm1 : Finsupp.single i₁ 1 ∈ (Submodule.linearForm r).support :=
      (mem_support_linearForm_iff r _).mpr ⟨i₁, hr1, rfl⟩
    have hm2 : Finsupp.single i₂ 1 ∈ (Submodule.linearForm r).support :=
      (mem_support_linearForm_iff r _).mpr ⟨i₂, hr2, rfl⟩
    have hne_single : (Finsupp.single i₁ 1 : ι →₀ ℕ) ≠ Finsupp.single i₂ 1 :=
      (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0)).ne hi12
    refine ⟨Finsupp.single i₁ 1, hm1, Finsupp.single i₂ 1, hm2, hne_single, ?_, fun α hα ↦ ?_⟩
    · rwa [polyMonomialVal_linearForm_single, polyMonomialVal_linearForm_single]
    · rcases (mem_support_linearForm_iff r α).mp hα with ⟨i, _, rfl⟩
      rw [polyMonomialVal_linearForm_single, polyMonomialVal_linearForm_single]
      exact hmin i

end FiniteIndex

section FiniteCircuitReduction

variable [Finite ι]

private lemma exists_unique_min_of_notMem_valuedLinearBendingLocus (v : AddValuation K (WithTop ℝ))
    {r : ι → K} (hr0 : r ≠ 0) {w : ι → ℝ} (hw : w ∉ valuedLinearBendingLocus v r) :
    ∃ i₀ ∈ Submodule.vecSupport r, ∀ i : ι, i ≠ i₀ →
      v (r i₀) + (w i₀ : WithTop ℝ) < v (r i) + (w i : WithTop ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.filter (fun i ↦ r i ≠ 0)
  have hs_ne : s.Nonempty := by
    rcases Submodule.vecSupport_nonempty_iff.mpr hr0 with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s (fun i ↦ v (r i) + (w i : WithTop ℝ)) hs_ne
  have hri₀ : r i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  have hne_top : v (r i₀) + (w i₀ : WithTop ℝ) ≠ ⊤ :=
    WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hri₀, WithTop.coe_ne_top⟩
  have hall_le : ∀ i : ι, v (r i₀) + (w i₀ : WithTop ℝ) ≤ v (r i) + (w i : WithTop ℝ) :=
    fun i ↦ by
      by_cases hi : r i = 0
      · simp [hi]
      · exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  refine ⟨i₀, hri₀, fun i hne ↦ lt_of_le_of_ne (hall_le i) fun heq ↦ hw ?_⟩
  exact ⟨i₀, i, hne.symm, hne_top, heq, hall_le⟩

private lemma val_lt_mul_div_of_lt_of_le (v : AddValuation K (WithTop ℝ))
    {a b c d : K} {w₁ w₂ w₃ : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hlt : v a + (w₁ : WithTop ℝ) < v b + (w₂ : WithTop ℝ))
    (hle : v c + (w₂ : WithTop ℝ) ≤ v d + (w₃ : WithTop ℝ)) :
    v a + (w₁ : WithTop ℝ) < v ((b / c) * d) + (w₃ : WithTop ℝ) := by
  by_cases hb0 : b = 0
  · simp only [hb0, zero_div, zero_mul, v.map_zero, WithTop.top_add]
    exact lt_top_iff_ne_top.mpr (WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr ha, WithTop.coe_ne_top⟩)
  · rw [v.map_mul, v.map_div]
    cases hva : v a with
    | top => exact (v.ne_top_iff.mpr ha hva).elim
    | coe va =>
      cases hvb : v b with
      | top => exact (v.ne_top_iff.mpr hb0 hvb).elim
      | coe vb =>
        cases hvc : v c with
        | top => exact (v.ne_top_iff.mpr hc hvc).elim
        | coe vc =>
          cases hvd : v d with
          | top =>
            rw [← WithTop.coe_add]
            simp
          | coe vd =>
            rw [hva, hvb, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
            rw [hvc, hvd, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
            have hgoal : (va + w₁ : ℝ) < vb - vc + vd + w₃ := by linarith
            calc (va : WithTop ℝ) + (w₁ : WithTop ℝ)
              _ = ((va + w₁ : ℝ) : WithTop ℝ) := (WithTop.coe_add va w₁).symm
              _ < ((vb - vc + vd + w₃ : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.mpr hgoal
              _ = (vb : WithTop ℝ) - (vc : WithTop ℝ) + (vd : WithTop ℝ) + (w₃ : WithTop ℝ) := by
                simp

/-- Valuation-weighted circuit elimination: if $w \notin V(\mathrm{trop}_v(r))$ for some nonzero
$r \in R \le K^\iota$ on a finite index type $\iota$, then there exists a circuit $c$ of $R$ with
$\mathrm{supp}(c) \subseteq \mathrm{supp}(r)$ and $w \notin V(\mathrm{trop}_v(c))$. -/
theorem exists_isSubspaceCircuit_notMem_valuedLinearBendingLocus (v : AddValuation K (WithTop ℝ))
    {R : Submodule K (ι → K)} {r : ι → K} (hr : r ∈ R) (hr0 : r ≠ 0)
    {w : ι → ℝ} (hw : w ∉ valuedLinearBendingLocus v r) :
    ∃ c : ι → K, R.IsSubspaceCircuit c ∧ Submodule.vecSupport c ⊆ Submodule.vecSupport r ∧
      w ∉ valuedLinearBendingLocus v c := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let fsupp : (ι → K) → Finset ι := fun u ↦ Finset.univ.filter (fun k ↦ u k ≠ 0)
  have hsub_fsupp : ∀ u₁ u₂ : ι → K,
      fsupp u₁ ⊆ fsupp u₂ ↔ Submodule.vecSupport u₁ ⊆ Submodule.vecSupport u₂ :=
    fun u₁ u₂ ↦ by simp [fsupp, Finset.subset_iff, Set.subset_def]
  have heq_fsupp : ∀ u₁ u₂ : ι → K,
      fsupp u₁ = fsupp u₂ ↔ Submodule.vecSupport u₁ = Submodule.vecSupport u₂ := fun u₁ u₂ ↦
    ⟨fun h ↦ Set.Subset.antisymm ((hsub_fsupp u₁ u₂).mp h.le) ((hsub_fsupp u₂ u₁).mp h.ge),
     fun h ↦ le_antisymm ((hsub_fsupp u₁ u₂).mpr h.le) ((hsub_fsupp u₂ u₁).mpr h.ge)⟩
  suffices ∀ (n : ℕ) (r : ι → K), (fsupp r).card = n → r ∈ R → r ≠ 0 →
      w ∉ valuedLinearBendingLocus v r →
      ∃ c : ι → K, R.IsSubspaceCircuit c ∧ Submodule.vecSupport c ⊆ Submodule.vecSupport r ∧
        w ∉ valuedLinearBendingLocus v c from
    this (fsupp r).card r rfl hr hr0 hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hcard hr hr0 hw
    by_cases hcirc : R.IsSubspaceCircuit r
    · exact ⟨r, hcirc, Set.Subset.rfl, hw⟩
    · have hnot : ∃ g : ι → K, g ∈ R ∧ g ≠ 0 ∧
          Submodule.vecSupport g ⊆ Submodule.vecSupport r ∧
          Submodule.vecSupport g ≠ Submodule.vecSupport r := by
        by_contra hall
        push Not at hall
        exact hcirc ⟨hr, hr0, hall⟩
      rcases hnot with ⟨g, hg, hg0, hg_sub, hg_ne⟩
      by_cases hwg : w ∉ valuedLinearBendingLocus v g
      · have hlt : (fsupp g).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨(hsub_fsupp g r).mpr hg_sub, (heq_fsupp g r).not.mpr hg_ne⟩)
        rcases ih (fsupp g).card hlt g rfl hg hg0 hwg with ⟨c, hc, hc_sub, hwc⟩
        exact ⟨c, hc, hc_sub.trans hg_sub, hwc⟩
      · rw [not_not, mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hwg
        rcases hwg with ⟨j₁, j₂, hj12, hj1_top, hj_eq, hj_min⟩
        obtain ⟨i₁, hi₁, huniq⟩ := exists_unique_min_of_notMem_valuedLinearBendingLocus v hr0 hw
        obtain ⟨k, hk_ne_i₁, hk_top, hk_min⟩ :
            ∃ k : ι, k ≠ i₁ ∧ v (g k) + (w k : WithTop ℝ) ≠ ⊤ ∧
              ∀ i : ι, v (g k) + (w k : WithTop ℝ) ≤ v (g i) + (w i : WithTop ℝ) := by
          by_cases hji : j₁ = i₁
          · exact ⟨j₂, hj12.symm.trans_eq hji, hj_eq ▸ hj1_top, fun i ↦ hj_eq ▸ hj_min i⟩
          · exact ⟨j₁, hji, hj1_top, hj_min⟩
        have hgk : g k ≠ 0 := fun h0 ↦ hk_top (by simp [h0])
        let r' : ι → K := r - (r k / g k) • g
        have hr'_mem : r' ∈ R := R.sub_mem hr (R.smul_mem _ hg)
        have hr'_sub : Submodule.vecSupport r' ⊆ Submodule.vecSupport r := fun i hi ↦ by
          rcases Submodule.vecSupport_sub_subset r ((r k / g k) • g) hi with hir | hig
          · exact hir
          · by_cases hcoef : r k / g k = 0
            · simp [hcoef] at hig
            · rw [Submodule.vecSupport_smul_of_ne_zero hcoef] at hig
              exact hg_sub hig
        have hk_not : k ∉ Submodule.vecSupport r' := by
          rw [Submodule.mem_vecSupport_iff, not_not]
          simp [r', div_mul_cancel₀ _ hgk]
        have hr'_ne_supp : Submodule.vecSupport r' ≠ Submodule.vecSupport r :=
          fun heq ↦ hk_not (heq ▸ hg_sub hgk)
        have hval_i₁ : v (r' i₁) + (w i₁ : WithTop ℝ) = v (r i₁) + (w i₁ : WithTop ℝ) := by
          have hlt_sub_w := val_lt_mul_div_of_lt_of_le v hi₁ hgk (huniq k hk_ne_i₁) (hk_min i₁)
          have hlt_sub : v (r i₁) < v ((r k / g k) * g i₁) :=
            (WithTop.add_lt_add_iff_right WithTop.coe_ne_top).mp hlt_sub_w
          dsimp [r']
          rw [v.map_sub_eq_of_lt_left hlt_sub]
        have hr'0 : r' ≠ 0 := by
          intro h0
          have hi₁0 : r' i₁ = 0 := congr_fun h0 i₁
          rw [hi₁0, v.map_zero, WithTop.top_add] at hval_i₁
          exact WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hi₁, WithTop.coe_ne_top⟩ hval_i₁.symm
        have hgt_other : ∀ i : ι, i ≠ i₁ →
            v (r' i₁) + (w i₁ : WithTop ℝ) < v (r' i) + (w i : WithTop ℝ) := fun i hne ↦ by
          rw [hval_i₁]
          have hri := huniq i hne
          have hgi := val_lt_mul_div_of_lt_of_le v hi₁ hgk (huniq k hk_ne_i₁) (hk_min i)
          have hmin_le : min (v (r i)) (v ((r k / g k) * g i)) ≤ v (r' i) :=
            v.map_sub (r i) ((r k / g k) * g i)
          have hadd_le : min (v (r i) + (w i : WithTop ℝ))
              (v ((r k / g k) * g i) + (w i : WithTop ℝ)) ≤ v (r' i) + (w i : WithTop ℝ) := by
            rcases le_total (v (r i)) (v ((r k / g k) * g i)) with h1 | h2
            · rw [min_eq_left h1] at hmin_le
              exact le_trans (min_le_left _ _) (add_le_add_left hmin_le _)
            · rw [min_eq_right h2] at hmin_le
              exact le_trans (min_le_right _ _) (add_le_add_left hmin_le _)
          exact lt_of_lt_of_le (lt_min hri hgi) hadd_le
        have hwr' : w ∉ valuedLinearBendingLocus v r' := by
          rintro ⟨a, b, hab, _, hab_eq, hab_min⟩
          by_cases ha : a = i₁
          · subst ha
            exact (ne_of_lt (hgt_other b hab.symm)) hab_eq
          · exact not_lt_of_ge (hab_min i₁) (hgt_other a ha)
        have hlt : (fsupp r').card < n := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨(hsub_fsupp r' r).mpr hr'_sub, (heq_fsupp r' r).not.mpr hr'_ne_supp⟩)
        rcases ih (fsupp r').card hlt r' rfl hr'_mem hr'0 hwr' with ⟨c, hc, hc_sub, hwc⟩
        exact ⟨c, hc, hc_sub.trans hr'_sub, hwc⟩

/-- For any submodule $R \le K^\iota$ on a finite index type $\iota$, the intersection of the
valued linear bending loci over all nonzero vectors in $R$ coincides with the intersection over
all circuits of $R$. -/
theorem iInter_valuedLinearBendingLocus_eq_iInter_circuits (v : AddValuation K (WithTop ℝ))
    (R : Submodule K (ι → K)) :
    (⋂ (r ∈ R) (_ : r ≠ 0), valuedLinearBendingLocus v r) =
      ⋂ (c : ι → K) (_ : R.IsSubspaceCircuit c), valuedLinearBendingLocus v c := by
  ext w
  simp only [Set.mem_iInter]
  refine ⟨fun h c hc ↦ h c hc.1 hc.2.1, fun h r hr hr0 ↦ ?_⟩
  by_contra hnot
  rcases exists_isSubspaceCircuit_notMem_valuedLinearBendingLocus v hr hr0 hnot with
    ⟨c, hc, _, hwc⟩
  exact hwc (h c hc)

end FiniteCircuitReduction

end KapranovAndCircuitReduction

end AddValuation


section ConcreteWitnesses

/-- The anti-diagonal relation vector $(1, -1) \in \mathbb{Q}^2$ annihilating the diagonal line
$\{(x, x) \mid x \in \mathbb{Q}\}$. -/
def Submodule.diagOrthVec : Fin 2 → ℚ := ![1, -1]

/-- The anti-diagonal vector `Submodule.diagOrthVec` is a circuit of its spanned $1$-dimensional
submodule in $\mathbb{Q}^2$. -/
theorem Submodule.isSubspaceCircuit_diagOrthVec :
    (Submodule.span ℚ {Submodule.diagOrthVec}).IsSubspaceCircuit Submodule.diagOrthVec := by
  have hr0 : Submodule.diagOrthVec ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  refine ⟨Submodule.subset_span (Set.mem_singleton _), hr0, fun d hd hd0 _ ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hd
  rcases hd with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc ↦ hd0 (by simp [hc])
  exact Submodule.vecSupport_smul_of_ne_zero hc0 Submodule.diagOrthVec

/-- Positive non-vacuity witness for `Submodule.IsSubspaceCircuit` on $\mathbb{Q}^2$. -/
theorem Submodule.exists_isSubspaceCircuit_fin2 :
    ∃ (R : Submodule ℚ (Fin 2 → ℚ)) (c : Fin 2 → ℚ), R.IsSubspaceCircuit c :=
  ⟨Submodule.span ℚ {Submodule.diagOrthVec}, Submodule.diagOrthVec,
    Submodule.isSubspaceCircuit_diagOrthVec⟩

/-- Negative non-tautology witness for `Submodule.IsSubspaceCircuit` on $\mathbb{Q}^3$: the vector
$(1, 1, 0)$ is nonzero in $\top \le \mathbb{Q}^3$ yet fails minimal support against $(1, 0, 0)$. -/
theorem Submodule.exists_not_isSubspaceCircuit_fin3 :
    ∃ (R : Submodule ℚ (Fin 3 → ℚ)) (c : Fin 3 → ℚ), c ∈ R ∧ c ≠ 0 ∧ ¬ R.IsSubspaceCircuit c := by
  refine ⟨⊤, ![1, 1, 0], trivial, fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
  intro hcirc
  let d : Fin 3 → ℚ := ![1, 0, 0]
  have hd0 : d ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  have hsub : Submodule.vecSupport d ⊆ Submodule.vecSupport (![1, 1, 0] : Fin 3 → ℚ) := by
    intro i hi
    fin_cases i
    · simp
    · simp [d] at hi
    · simp [d] at hi
  have heq := hcirc.2.2 trivial hd0 hsub
  have hmem1 : (1 : Fin 3) ∈ Submodule.vecSupport d := by
    rw [heq]
    simp
  exact hmem1 rfl

namespace AddValuation

/-- Positive non-vacuity witness for `AddValuation.IsInFieldTorus` on $\mathbb{Q}^2$. -/
theorem exists_isInFieldTorus_fin2 : ∃ x : Fin 2 → ℚ, IsInFieldTorus x :=
  ⟨![1, 2], fun i ↦ by fin_cases i <;> decide⟩

/-- Negative non-tautology witness for `AddValuation.IsInFieldTorus` on $\mathbb{Q}^2$. -/
theorem exists_not_isInFieldTorus_fin2 : ∃ x : Fin 2 → ℚ, ¬ IsInFieldTorus x :=
  ⟨![1, 0], fun h ↦ h 1 rfl⟩

/-- Positive non-vacuity witness for `AddValuation.AttainsMinTwice` on `Fin 3`. -/
theorem exists_attainsMinTwice_fin3 : ∃ f : Fin 3 → WithTop ℝ, AttainsMinTwice f := by
  refine ⟨![((0 : ℝ) : WithTop ℝ), ((0 : ℝ) : WithTop ℝ), ((1 : ℝ) : WithTop ℝ)],
    0, 1, by decide, WithTop.coe_ne_top, rfl, fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- Negative non-tautology witness for `AddValuation.AttainsMinTwice` on `Fin 3`. -/
theorem exists_not_attainsMinTwice_fin3 : ∃ f : Fin 3 → WithTop ℝ, ¬ AttainsMinTwice f := by
  refine ⟨![((0 : ℝ) : WithTop ℝ), ((1 : ℝ) : WithTop ℝ), ((2 : ℝ) : WithTop ℝ)], ?_⟩
  rintro ⟨i₁, i₂, hne, _, heq, hmin⟩
  have h0 := hmin 0
  fin_cases i₁ <;> fin_cases i₂ <;> simp at hne heq h0

/-- Under the trivial valuation on $\mathbb{Q}$, the zero weight vector $(0, 0, 0) \in
\mathbb{R}^3$ lies in the valued tropical locus of the homogeneous linear ideal generated by
$X_0 + X_1 + X_2$, realized by the torus point $(1, 1, -2)$ in the orthogonal subspace. -/
theorem zero_mem_valuedIdealTropLocus_diagPlane :
    let v0 : AddValuation ℚ (WithTop ℝ) :=
      AddValuation.ofValuation (1 : Valuation ℚ (Multiplicative (WithTop ℝ)ᵒᵈ))
    let R : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {![1, 1, 1]}
    (0 : Fin 3 → ℝ) ∈ valuedIdealTropLocus v0 (Submodule.linearIdeal R) := by
  intro v0 R
  apply tropValImage_dotOrthogonal_subset_valuedIdealTropLocus v0 R
  refine ⟨![1, 1, -2], ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_dotOrthogonal_iff]
    intro r hr
    rw [Submodule.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    simp [dotProduct, Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i <;> decide
  · intro i
    have hxi : (![1, 1, -2] : Fin 3 → ℚ) i ≠ 0 := by fin_cases i <;> decide
    simp [v0, Valuation.one_apply_of_ne_zero hxi]

end AddValuation

end ConcreteWitnesses
