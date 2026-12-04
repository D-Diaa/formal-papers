module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.LogDiscrepancy
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Localization
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Divisor Global Sections and Graded Section Rings

For a normal, integral, locally Noetherian scheme $X$ over a field $k$, a Weil divisor
$D \in \mathrm{Div}(X)$ determines the $k$-vector space of global sections
$H^0(X, \mathcal{O}_X(D)) \subseteq K(X)$ consisting of zero together with all rational functions
$f \in K(X)^\times$ satisfying $\mathrm{ord}_x(f) \ge -D(x)$ at every codimension-one point
$x \in X^{(1)}$. For an $\mathbb{R}$-Weil divisor $D \in \mathrm{Div}_{\mathbb{R}}(X)$,
superadditivity of the coefficientwise floor $\lfloor m D \rfloor + \lfloor n D \rfloor \le
\lfloor (m + n) D \rfloor$ makes the graded section ring
$$
  R(X, D) = \bigoplus_{m \ge 0} H^0\bigl(X, \mathcal{O}_X(\lfloor m D \rfloor)\bigr)
$$
a $k$-subalgebra of the polynomial ring $K(X)[T]$.

On the projective line $\mathbb{P}^1_k$, we identify the codimension-one point at infinity
$\infty \in (\mathbb{P}^1_k)^{(1)}$ with the place $P_\infty$ of $k(X) \cong K(\mathbb{P}^1_k)$,
recover the exact polynomial description of $H^0(\mathbb{P}^1_k, \mathcal{O}(n[\infty]))$, and
establish finite generation of $R(\mathbb{P}^1_k, \theta[\infty])$ for every negative real
$\theta < 0$, for $\theta = 0$ (as $k[T]$), and for every nonnegative rational $\theta = p/q$.
Conversely, a valuation-slope obstruction proves that $R(X, D)$ is not a finitely generated
$k$-algebra whenever $D(v)$ is irrational at a codimension-one point $v \in X^{(1)}$ and the
extremal pole order $-\mathrm{ord}_v(f) = \lfloor m D(v) \rfloor$ is attained for all sufficiently
large $m$. In particular, $R(\mathbb{P}^1_k, \theta[\infty])$ fails to be finitely generated for
every irrational $\theta > 0$ (including $\theta = \sqrt{2}$ over $\mathbb{Q}$), showing sharpness
of the rationality hypothesis in finite generation of section rings.

## Main declarations

- `TauCeti.AlgebraicGeometry.divisorGlobalSections`,
  `TauCeti.AlgebraicGeometry.mem_divisorGlobalSections_iff`,
  `TauCeti.AlgebraicGeometry.divisorGlobalSections_mono`,
  `TauCeti.AlgebraicGeometry.one_mem_divisorGlobalSections_of_nonneg`,
  `TauCeti.AlgebraicGeometry.mul_mem_divisorGlobalSections`,
  `TauCeti.AlgebraicGeometry.divisorGlobalSectionsEquivSections`: global sections
  $H^0(X, \mathcal{O}_X(D)) \subseteq K(X)$ and their $k$-linear identification with global
  sections of `SchemeWeilDivisor.sheaf D`.
- `TauCeti.AlgebraicGeometry.divisorSectionRing`,
  `TauCeti.AlgebraicGeometry.mem_divisorSectionRing_iff`,
  `TauCeti.AlgebraicGeometry.monomial_mem_divisorSectionRing_iff`,
  `TauCeti.AlgebraicGeometry.divisorSectionRing_mono`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingZeroAlgEquivPolynomial`,
  `TauCeti.AlgebraicGeometry.finiteType_divisorSectionRing_of_forall_pos_eq_bot`: the graded
  section ring $R(X, D) \subseteq K(X)[T]$ of an $\mathbb{R}$-Weil divisor and its basic
  finiteness criteria.
- `TauCeti.AlgebraicGeometry.projectiveLineInfinityCodimOne`,
  `TauCeti.AlgebraicGeometry.divisorGlobalSections_zsmul_ofPoint_infinity_eq_bot_of_neg`,
  `TauCeti.AlgebraicGeometry.mem_divisorGlobalSections_zsmul_ofPoint_infinity_iff_of_nonneg`,
  `TauCeti.AlgebraicGeometry.finiteType_divisorSectionRing_neg_projectiveLine`,
  `TauCeti.AlgebraicGeometry.divisorSectionRingZeroProjectiveLineAlgEquivPolynomial`,
  `TauCeti.AlgebraicGeometry.finiteType_divisorSectionRing_zero_projectiveLine`,
  `TauCeti.AlgebraicGeometry.finiteType_divisorSectionRing_rat_projectiveLine`: exact section
  spaces and finite-generation base cases on $\mathbb{P}^1_k$.
- `TauCeti.AlgebraicGeometry.not_finiteType_divisorSectionRing_of_irrational_slope`,
  `TauCeti.AlgebraicGeometry.exists_ne_zero_ord_eq_of_relativeDegree_nonneg`,
  `TauCeti.AlgebraicGeometry.not_finiteType_divisorSectionRing_of_irrational_deg_nonneg`,
  `TauCeti.AlgebraicGeometry.not_finiteType_divisorSectionRing_irrational_projectiveLine`,
  `TauCeti.AlgebraicGeometry.not_finiteType_divisorSectionRing_sqrtTwo_projectiveLine_rat`:
  valuation-slope obstruction and irrational sharpness counterexamples on $\mathbb{P}^1_k$.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order Polynomial TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Divisor Global Sections and Graded Section Rings -/

private lemma floor_smul_add_floor_smul_le {P : Type*} (D : RealWeilDivisor P) (m n : ℕ) :
    RealWeilDivisor.floor ((m : ℝ) • D) + RealWeilDivisor.floor ((n : ℝ) • D) ≤
      RealWeilDivisor.floor (((m + n : ℕ) : ℝ) • D) := by
  intro x
  simp only [Finsupp.coe_add, Pi.add_apply, RealWeilDivisor.floor_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul]
  exact Int.le_floor.mpr (by push_cast; exact add_le_add (Int.floor_le _) (Int.floor_le _))

private lemma ord_algebraMap_base_eq_zero (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsLocallyNoetherian X] {c : k} (hc : c ≠ 0) (x : X) :
    X.ord (algebraMap k X.functionField c) x = 0 := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  have hunit : IsUnit (Scheme.Modules.baseRingToGlobalSections k X c) :=
    (IsUnit.mk0 c hc).map (Scheme.Modules.baseRingToGlobalSections k X)
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply]
  exact X.ord_of_isUnit (U := ⊤) hunit (Opens.mem_top x)

section GeneralScheme

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNormalScheme X] [IsLocallyNoetherian X]

/-- The $k$-vector space $H^0(X, \mathcal{O}_X(D)) \subseteq K(X)$ of global sections of a Weil
divisor $D$ on a normal, integral, locally Noetherian scheme $X$ over a field $k$: zero together
with all rational functions $f \in K(X)$ satisfying $\mathrm{ord}_x(f) \ge -D(x)$ at every
codimension-one point $x \in X^{(1)}$. -/
def divisorGlobalSections (D : SchemeWeilDivisor X) : Submodule k X.functionField where
  carrier := { f : X.functionField |
    f = 0 ∨ ∀ x : CodimensionOnePoint X, -D x ≤ X.ord f x }
  zero_mem' := Or.inl rfl
  add_mem' {f g} hf hg := by
    rcases hf with rfl | hf
    · simpa using hg
    · rcases hg with rfl | hg
      · simpa using Or.inr hf
      · by_cases hfg : f + g = 0
        · exact Or.inl hfg
        · refine Or.inr fun x ↦ ?_
          have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme x
          exact (le_min (hf x) (hg x)).trans (Scheme.ord_add hfg)
  smul_mem' c {f} hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (zero_smul k f)
    · rcases hf with rfl | hf
      · exact Or.inl (smul_zero c)
      · by_cases hcf : c • f = 0
        · exact Or.inl hcf
        · have hf0 : f ≠ 0 := fun h0 ↦ hcf (by simp [h0])
          have hc0 : algebraMap k X.functionField c ≠ 0 :=
            (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
          refine Or.inr fun x ↦ ?_
          rw [Algebra.smul_def, X.ord_mul hc0 hf0, ord_algebraMap_base_eq_zero k hc (x : X),
            zero_add]
          exact hf x

/-- Carrier-set unfolding of `divisorGlobalSections k D`. -/
lemma divisorGlobalSections_def (D : SchemeWeilDivisor X) :
    (divisorGlobalSections k D : Set X.functionField) =
      { f : X.functionField | f = 0 ∨ ∀ x : CodimensionOnePoint X, -D x ≤ X.ord f x } := rfl

/-- Membership characterization for `divisorGlobalSections k D`. -/
@[grind =]
lemma mem_divisorGlobalSections_iff {D : SchemeWeilDivisor X} {f : X.functionField} :
    f ∈ divisorGlobalSections k D ↔
      f = 0 ∨ ∀ x : CodimensionOnePoint X, -D x ≤ X.ord f x := Iff.rfl

/-- A nonzero rational function $f \in K(X)^\times$ lies in $H^0(X, \mathcal{O}_X(D))$ if and only
if $\mathrm{ord}_x(f) \ge -D(x)$ for every codimension-one point $x \in X^{(1)}$. -/
lemma mem_divisorGlobalSections_iff_of_ne_zero {D : SchemeWeilDivisor X} {f : X.functionField}
    (hf : f ≠ 0) :
    f ∈ divisorGlobalSections k D ↔ ∀ x : CodimensionOnePoint X, -D x ≤ X.ord f x := by
  simp [mem_divisorGlobalSections_iff, hf]

/-- Monotonicity of divisor global sections: $D \le E \implies H^0(X, \mathcal{O}_X(D)) \le
H^0(X, \mathcal{O}_X(E))$. -/
theorem divisorGlobalSections_mono {D E : SchemeWeilDivisor X} (hDE : D ≤ E) :
    divisorGlobalSections k D ≤ divisorGlobalSections k E := fun _ hf ↦
  hf.imp id fun h x ↦ (neg_le_neg (hDE x)).trans (h x)

/-- The constant rational function $1$ lies in $H^0(X, \mathcal{O}_X(D))$ if and only if $D$ is
effective ($0 \le D$). -/
theorem one_mem_divisorGlobalSections_iff {D : SchemeWeilDivisor X} :
    (1 : X.functionField) ∈ divisorGlobalSections k D ↔ 0 ≤ D := by
  rw [mem_divisorGlobalSections_iff_of_ne_zero k one_ne_zero]
  exact ⟨fun h x ↦ neg_nonpos.mp (by simpa [Scheme.ord_one] using h x),
    fun h x ↦ by rw [Scheme.ord_one]; exact neg_nonpos.mpr (h x)⟩

/-- If $D \ge 0$ is an effective Weil divisor, then $1 \in H^0(X, \mathcal{O}_X(D))$. -/
theorem one_mem_divisorGlobalSections_of_nonneg {D : SchemeWeilDivisor X} (hD : 0 ≤ D) :
    (1 : X.functionField) ∈ divisorGlobalSections k D :=
  (one_mem_divisorGlobalSections_iff k).mpr hD

/-- Multiplication pairs global sections of $D$ and $E$ into global sections of $D + E$. -/
theorem mul_mem_divisorGlobalSections {D E : SchemeWeilDivisor X} {f g : X.functionField}
    (hf : f ∈ divisorGlobalSections k D) (hg : g ∈ divisorGlobalSections k E) :
    f * g ∈ divisorGlobalSections k (D + E) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · rcases eq_or_ne g 0 with rfl | hg0
    · simp
    · refine (mem_divisorGlobalSections_iff_of_ne_zero k (mul_ne_zero hf0 hg0)).mpr fun x ↦ ?_
      rw [X.ord_mul hf0 hg0, Finsupp.coe_add, Pi.add_apply, neg_add]
      exact add_le_add ((mem_divisorGlobalSections_iff_of_ne_zero k hf0).mp hf x)
        ((mem_divisorGlobalSections_iff_of_ne_zero k hg0).mp hg x)

/-- Canonical $k$-linear equivalence identifying `divisorGlobalSections k D` with the global
sections $\Gamma(X, \mathcal{O}_X(D))$ of the divisor sheaf `SchemeWeilDivisor.sheaf D`. -/
def divisorGlobalSectionsEquivSections (D : SchemeWeilDivisor X) :
    divisorGlobalSections k D ≃ₗ[k] Γ(SchemeWeilDivisor.sheaf D, ⊤) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  let e := Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)
  have hmem : ∀ f : X.functionField,
      f ∈ divisorGlobalSections k D ↔ e.symm f ∈ SchemeWeilDivisor.sections D ⊤ := by
    intro f
    rw [mem_divisorGlobalSections_iff, SchemeWeilDivisor.mem_sections_iff]
    have hval : Scheme.rationalFunctionsEquiv (⊤ : X.Opens) (e.symm f) = f := by
      rw [← Scheme.globalRationalFunctionsEquivFunctionField_apply (k := k) (X := X)]
      exact e.apply_symm_apply f
    rw [hval]; simp [WeilDivisor.coeff]
  refine
    { toFun := fun f ↦ SchemeWeilDivisor.sectionMk (e.symm f.1) ((hmem f.1).mp f.2)
      invFun := fun s ↦ ⟨e ((SchemeWeilDivisor.sheafι D).app ⊤ s), by
        rw [hmem, e.symm_apply_apply]; exact SchemeWeilDivisor.sheafι_app_mem D ⊤ s⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [SchemeWeilDivisor.sheafι_app_sectionMk])
      right_inv := fun _ ↦ SchemeWeilDivisor.sheafι_app_injective D ⊤ (by
        simp [SchemeWeilDivisor.sheafι_app_sectionMk])
      map_add' := fun _ _ ↦ SchemeWeilDivisor.sheafι_app_injective D ⊤ (by
        simp [map_add, SchemeWeilDivisor.sheafι_app_sectionMk])
      map_smul' := fun _ _ ↦ SchemeWeilDivisor.sheafι_app_injective D ⊤ (by
        rw [RingHom.id_apply, SchemeWeilDivisor.sheafι_app_sectionMk,
          Scheme.Modules.base_smul_globalSections, Scheme.Modules.Hom.app_smul,
          ← Scheme.Modules.base_smul_globalSections, SchemeWeilDivisor.sheafι_app_sectionMk,
          Submodule.coe_smul_of_tower, map_smul]) }

/-- Evaluating `divisorGlobalSectionsEquivSections k D` and mapping back via `sheafι` recovers the
underlying rational function. -/
lemma sheafι_divisorGlobalSectionsEquivSections_apply (D : SchemeWeilDivisor X)
    (f : divisorGlobalSections k D) :
    Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)
      ((SchemeWeilDivisor.sheafι D).app ⊤ (divisorGlobalSectionsEquivSections k D f)) = f.1 := by
  simp [divisorGlobalSectionsEquivSections]

/-- The inverse of `divisorGlobalSectionsEquivSections k D` sends a global section of
`SchemeWeilDivisor.sheaf D` to its image in $K(X)$ via `sheafι`. -/
@[simp]
lemma coe_divisorGlobalSectionsEquivSections_symm_apply (D : SchemeWeilDivisor X)
    (s : Γ(SchemeWeilDivisor.sheaf D, ⊤)) :
    ((divisorGlobalSectionsEquivSections k D).symm s : X.functionField) =
      Scheme.globalRationalFunctionsEquivFunctionField (k := k) (X := X)
        ((SchemeWeilDivisor.sheafι D).app ⊤ s) := rfl

/-- The graded section ring $R(X, D) = \bigoplus_{m \ge 0} H^0(X, \mathcal{O}_X(\lfloor m D
\rfloor))$ of an $\mathbb{R}$-Weil divisor $D$ on a normal, integral, locally Noetherian scheme
$X$ over a field $k$, realized as a $k$-subalgebra of $K(X)[T]$. -/
def divisorSectionRing (D : SchemeRealWeilDivisor X) :
    Subalgebra k (Polynomial X.functionField) where
  carrier := { P : Polynomial X.functionField |
    ∀ m : ℕ, P.coeff m ∈ divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) }
  mul_mem' {P Q} hP hQ m := by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun ij hij ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hij]
    exact divisorGlobalSections_mono k (floor_smul_add_floor_smul_le D ij.1 ij.2)
      (mul_mem_divisorGlobalSections k (hP ij.1) (hQ ij.2))
  add_mem' hP hQ m := by rw [coeff_add]; exact add_mem (hP m) (hQ m)
  algebraMap_mem' c m := by
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with hm
    · subst hm
      rw [Nat.cast_zero, zero_smul, RealWeilDivisor.floor_zero, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (one_mem_divisorGlobalSections_of_nonneg k le_rfl)
    · exact zero_mem _

/-- Carrier-set unfolding of `divisorSectionRing k D`. -/
lemma divisorSectionRing_def (D : SchemeRealWeilDivisor X) :
    (divisorSectionRing k D : Set (Polynomial X.functionField)) =
      { P : Polynomial X.functionField |
        ∀ m : ℕ, P.coeff m ∈
          divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) } := rfl

/-- Membership characterization for the graded section ring `divisorSectionRing k D`. -/
@[grind =]
lemma mem_divisorSectionRing_iff {D : SchemeRealWeilDivisor X} {P : Polynomial X.functionField} :
    P ∈ divisorSectionRing k D ↔
      ∀ m : ℕ, P.coeff m ∈
        divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) := Iff.rfl

/-- A monomial $f T^m$ belongs to $R(X, D)$ if and only if $f \in H^0(X, \mathcal{O}_X(\lfloor m D
\rfloor))$. -/
lemma monomial_mem_divisorSectionRing_iff {D : SchemeRealWeilDivisor X} {m : ℕ}
    {f : X.functionField} :
    Polynomial.monomial m f ∈ divisorSectionRing k D ↔
      f ∈ divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) := by
  refine ⟨fun h ↦ by simpa using h m, fun hf n ↦ ?_⟩
  rw [coeff_monomial_apply]; split_ifs with h
  · exact h ▸ hf
  · exact zero_mem _

/-- Monotonicity of graded section rings: $D \le E \implies R(X, D) \le R(X, E)$. -/
theorem divisorSectionRing_mono {D E : SchemeRealWeilDivisor X} (hDE : D ≤ E) :
    divisorSectionRing k D ≤ divisorSectionRing k E := fun _ hP m ↦
  divisorGlobalSections_mono k (RealWeilDivisor.floor_mono
    (smul_le_smul_of_nonneg_left hDE (Nat.cast_nonneg m))) (hP m)

/-- When $H^0(X, \mathcal{O}_X) = k$, the section ring $R(X, 0)$ of the zero divisor is
canonically isomorphic as a $k$-algebra to the univariate polynomial ring $k[T]$. -/
def divisorSectionRingZeroAlgEquivPolynomial
    (h0 : divisorGlobalSections k (0 : SchemeWeilDivisor X) = Submodule.span k {1}) :
    divisorSectionRing k (0 : SchemeRealWeilDivisor X) ≃ₐ[k] Polynomial k := by
  have hmem : ∀ f : X.functionField,
      f ∈ divisorGlobalSections k (0 : SchemeWeilDivisor X) ↔
        f ∈ Set.range (algebraMap k X.functionField) := fun f ↦ by
    rw [h0, Submodule.mem_span_singleton]
    exact exists_congr fun c ↦ by rw [Algebra.smul_def, mul_one]
  let ι := Polynomial.mapAlgHom (Algebra.ofId k X.functionField)
  have hinj : Function.Injective ι :=
    Polynomial.map_injective (algebraMap k X.functionField) (RingHom.injective _)
  have hrange : ι.range = divisorSectionRing k (0 : SchemeRealWeilDivisor X) := by
    ext P
    simp only [AlgHom.mem_range, mem_divisorSectionRing_iff, smul_zero,
      RealWeilDivisor.floor_zero, hmem]
    refine ⟨fun ⟨p, hp⟩ m ↦ ⟨p.coeff m, by rw [← hp]; simp [ι]⟩, fun hP ↦ ?_⟩
    classical
    let c : ℕ → k := fun m ↦ if hm : m ∈ P.support then (hP m).choose else 0
    refine ⟨∑ m ∈ P.support, Polynomial.monomial m (c m),
      AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)⟩
    change ((∑ n ∈ P.support, Polynomial.monomial n (c n)).map
      (algebraMap k X.functionField)).coeff m = P.coeff m
    rw [coeff_map, ← Polynomial.lcoeff_apply (R := k) m, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq']
    split_ifs with hm
    · simp only [c, dite_eq_left hm]; exact (hP m).choose_spec
    · rw [map_zero, Polynomial.notMem_support_iff.mp hm]
  exact ((AlgEquiv.ofInjective ι hinj).trans (Subalgebra.equivOfEq _ _ hrange)).symm

/-- The inverse of `divisorSectionRingZeroAlgEquivPolynomial k h0` embeds $k[T]$ into $K(X)[T]$
by mapping coefficients along $k \to K(X)$. -/
@[simp]
lemma coe_divisorSectionRingZeroAlgEquivPolynomial_symm
    (h0 : divisorGlobalSections k (0 : SchemeWeilDivisor X) = Submodule.span k {1})
    (p : Polynomial k) :
    ((divisorSectionRingZeroAlgEquivPolynomial k h0).symm p : Polynomial X.functionField) =
      p.map (algebraMap k X.functionField) := rfl

/-- When $H^0(X, \mathcal{O}_X) = k$, the section ring $R(X, 0)$ is of finite type over $k$. -/
theorem finiteType_divisorSectionRing_zero
    (h0 : divisorGlobalSections k (0 : SchemeWeilDivisor X) = Submodule.span k {1}) :
    Algebra.FiniteType k (divisorSectionRing k (0 : SchemeRealWeilDivisor X)) :=
  Algebra.FiniteType.equiv ⟨⟨{Polynomial.X}, by simp⟩⟩
    (divisorSectionRingZeroAlgEquivPolynomial k h0).symm

/-- If every positive multiple $\lfloor m D \rfloor$ ($m > 0$) has no nonzero global sections and
$H^0(X, \mathcal{O}_X) = k$, then $R(X, D) = k$ inside $K(X)[T]$. -/
theorem divisorSectionRing_eq_bot_of_forall_pos_eq_bot {D : SchemeRealWeilDivisor X}
    (h0 : divisorGlobalSections k (0 : SchemeWeilDivisor X) = Submodule.span k {1})
    (hpos : ∀ m : ℕ, 0 < m →
      divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) = ⊥) :
    divisorSectionRing k D = ⊥ := by
  refine le_antisymm (fun P hP ↦ ?_) bot_le
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (by simpa [h0] using hP 0 : P.coeff 0 ∈ Submodule.span k {(1 : X.functionField)})
  rw [Algebra.mem_bot]
  refine ⟨c, AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)⟩
  rw [Polynomial.algebraMap_apply, coeff_C]
  split_ifs with hm
  · subst hm; simpa [Algebra.smul_def] using hc
  · have hPm := hP m
    rw [hpos m (Nat.pos_of_ne_zero hm), Submodule.mem_bot] at hPm; exact hPm.symm

/-- If $H^0(X, \mathcal{O}_X)$ is finite-dimensional over $k$ and every positive multiple
$\lfloor m D \rfloor$ ($m > 0$) has no nonzero global sections, then $R(X, D)$ is of finite type
over $k$. -/
theorem finiteType_divisorSectionRing_of_forall_pos_eq_bot {D : SchemeRealWeilDivisor X}
    (h0 : Module.Finite k (divisorGlobalSections k (0 : SchemeWeilDivisor X)))
    (hpos : ∀ m : ℕ, 0 < m →
      divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) = ⊥) :
    Algebra.FiniteType k (divisorSectionRing k D) := by
  let e : divisorSectionRing k D ≃ₗ[k] divisorGlobalSections k (0 : SchemeWeilDivisor X) :=
    { toFun := fun P ↦ ⟨P.1.coeff 0, by simpa using P.2 0⟩
      invFun := fun f ↦ ⟨Polynomial.C f.1, fun m ↦ by
        rw [coeff_C]; split_ifs with hm
        · subst hm; simp
        · exact zero_mem _⟩
      left_inv := fun P ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ by
        rw [coeff_C]; split_ifs with hm
        · subst hm; rfl
        · have hPm := P.2 m
          rw [hpos m (Nat.pos_of_ne_zero hm), Submodule.mem_bot] at hPm; exact hPm.symm))
      right_inv := fun _ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have : Module.Finite k (divisorSectionRing k D) := Module.Finite.equiv e.symm
  exact Module.Finite.finiteType (divisorSectionRing k D)

end GeneralScheme

/-! ### Part 2: Exact Section Spaces and Base Cases (under standard Lean axioms) on $\mathbb{P}^1_k$
-/

namespace projectiveLine

variable (k : Type u) [Field k]

/-- The projective line $\mathbb{P}^1_k$ over a field $k$ is locally Noetherian. -/
instance instIsLocallyNoetherian : IsLocallyNoetherian (projectiveLine k) :=
  (Scheme.IsCurveOver.isNoetherian k (projectiveLine k)).toIsLocallyNoetherian

/-- The projective line $\mathbb{P}^1_k$ over a field $k$ is a normal scheme, since its two
standard affine charts are spectra of the principal ideal domain $k[X]$. -/
instance instIsNormalScheme : IsNormalScheme (projectiveLine k) := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦ ?_
  have hx : x ∈ Set.range (polynomialChartι k 0) ∪ Set.range (polynomialChartι k 1) := by
    rw [range_polynomialChartι_union_range_polynomialChartι]; trivial
  rcases hx with hx0 | hx1
  · exact ⟨Spec (.of k[X]), polynomialChartι k 0, inferInstance, inferInstance, hx0⟩
  · exact ⟨Spec (.of k[X]), polynomialChartι k 1, inferInstance, inferInstance, hx1⟩

end projectiveLine

section ProjectiveLineSections

variable (k : Type u) [Field k]

/-- The point at infinity $[0 : 1] \in \mathbb{P}^1_k$ viewed as a codimension-one point. -/
def projectiveLineInfinityCodimOne : CodimensionOnePoint (projectiveLine k) :=
  ⟨projectiveLine.infinity k, by
    rw [Scheme.coheight_eq_one_iff_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k).le]
    intro h
    have hopen : IsOpen (Set.range (projectiveLine.polynomialChartι k 0)) :=
      (projectiveLine.polynomialChartι k 0).isOpenEmbedding.isOpen_range
    have hmem : genericPoint (projectiveLine k) ∈
        Set.range (projectiveLine.polynomialChartι k 0) :=
      (genericPoint_specializes (projectiveLine.polynomialChartι k 0
        (genericPoint (Spec (.of k[X]))))).mem_open hopen ⟨genericPoint _, rfl⟩
    exact projectiveLine.infinity_notMem_range_polynomialChartι k (h ▸ hmem)⟩

/-- Coercing `projectiveLineInfinityCodimOne k` to $\mathbb{P}^1_k$ yields
`projectiveLine.infinity k`. -/
@[simp]
lemma coe_projectiveLineInfinityCodimOne :
    (projectiveLineInfinityCodimOne k : projectiveLine k) = projectiveLine.infinity k := rfl

/-- Canonical bijection between codimension-one points of $\mathbb{P}^1_k$ and normalized places
of $k(X)$, induced by `CodimensionOnePoint.equivPlace` and `projectiveLine.functionFieldEquiv`. -/
def projectiveLineCodimOneEquivPlace :
    CodimensionOnePoint (projectiveLine k) ≃ Place k (RatFunc k) :=
  (CodimensionOnePoint.equivPlace (k := k)
    (Scheme.IsCurveOver.valuativeCriterion_existence k (projectiveLine k))
    (Scheme.IsCurveOver.coheight_le_one (k := k))).trans
    (Place.mapEquiv (projectiveLine.functionFieldEquiv k))

/-- Under `projectiveLineCodimOneEquivPlace k`, the valuation of a rational function at a place of
$k(X)$ equals its scheme-theoretic order of vanishing on $\mathbb{P}^1_k$. -/
lemma projectiveLineCodimOneEquivPlace_ord (x : CodimensionOnePoint (projectiveLine k))
    (f : (projectiveLine k).functionField) :
    (projectiveLineCodimOneEquivPlace k x).ord (projectiveLine.functionFieldEquiv k f) =
      (projectiveLine k).ord f x := by
  simp [projectiveLineCodimOneEquivPlace, CodimensionOnePoint.equivPlace_apply,
    CodimensionOnePoint.toPlace_ord]

/-- The degree of a place of $k(X)$ attached to a codimension-one point of $\mathbb{P}^1_k$ equals
the degree of the corresponding scheme-theoretic place on $\mathbb{P}^1_k$. -/
@[simp]
theorem projectiveLineCodimOneEquivPlace_degree (x : CodimensionOnePoint (projectiveLine k)) :
    (projectiveLineCodimOneEquivPlace k x).degree =
      ((projectiveLine k).toPlace (k := k) (x : projectiveLine k)).degree := by
  simp [projectiveLineCodimOneEquivPlace, CodimensionOnePoint.equivPlace_apply]

/-- Under the canonical identification $K(\mathbb{P}^1_k) \simeq_k k(X)$, the codimension-one point
at infinity corresponds to the place at infinity `Place.infty k`. -/
@[simp]
theorem projectiveLineCodimOneEquivPlace_infinity :
    projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k) = Place.infty k := by
  set φ := projectiveLineCodimOneEquivPlace k
  set y := φ.symm (Place.infty k)
  suffices hy : y = projectiveLineInfinityCodimOne k by
    rw [← hy]; exact φ.apply_symm_apply (Place.infty k)
  by_contra hne
  have hval : (y : projectiveLine k) ≠ projectiveLine.infinity k := fun h ↦ hne (Subtype.ext h)
  have hmem : (y : projectiveLine k) ∈ Set.range (projectiveLine.polynomialChartι k 0) := by
    by_contra hnot
    exact hval ((projectiveLine.compl_range_polynomialChartι k).subset hnot)
  have hmem' : (y : projectiveLine k) ∈ projectiveLine.awayι k 0 ''ᵁ ⊤ := by
    have h1 : (y : projectiveLine k) ∈ (projectiveLine.polynomialChartι k 0).opensRange := hmem
    rwa [projectiveLine.opensRange_polynomialChartι, ← projectiveLine.image_awayι_top] at h1
  have hnonneg : 0 ≤ (projectiveLine k).ord
      ((projectiveLine.functionFieldEquiv k).symm RatFunc.X) (y : projectiveLine k) := by
    rw [projectiveLine.functionFieldEquiv_symm_X]
    exact Scheme.ord_germToFunctionField_nonneg _ hmem'
  have hneg : (projectiveLine k).ord
      ((projectiveLine.functionFieldEquiv k).symm RatFunc.X) (y : projectiveLine k) = -1 := by
    rw [← projectiveLineCodimOneEquivPlace_ord k y]
    change (φ y).ord (projectiveLine.functionFieldEquiv k
      ((projectiveLine.functionFieldEquiv k).symm RatFunc.X)) = -1
    rw [AlgEquiv.apply_symm_apply, show φ y = Place.infty k from φ.apply_symm_apply _,
      Place.ord_infty, RatFunc.intDegree_X]
  omega

/-- Transport of a Weil divisor on $\mathbb{P}^1_k$ to a divisor of $k(X)$. -/
private def projectiveLineDivisorEquiv :
    SchemeWeilDivisor (projectiveLine k) ≃+ Divisor k (RatFunc k) :=
  Finsupp.domCongr (projectiveLineCodimOneEquivPlace k)

private lemma mem_divisorGlobalSections_projectiveLine_iff
    (D : SchemeWeilDivisor (projectiveLine k)) (f : (projectiveLine k).functionField) :
    f ∈ divisorGlobalSections k D ↔
      projectiveLine.functionFieldEquiv k f ∈
        riemannRochSpace (projectiveLineDivisorEquiv k D) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hef : projectiveLine.functionFieldEquiv k f ≠ 0 :=
    (map_ne_zero_iff _ (projectiveLine.functionFieldEquiv k).injective).mpr hf
  rw [mem_divisorGlobalSections_iff_of_ne_zero k hf, mem_riemannRochSpace_iff_neg_le_ord hef,
    ← (projectiveLineCodimOneEquivPlace k).forall_congr_right]
  refine forall_congr' fun x ↦ ?_
  rw [projectiveLineCodimOneEquivPlace_ord]
  simp [projectiveLineDivisorEquiv, WeilDivisor.coeff]

private lemma projectiveLineDivisorEquiv_zsmul_ofPoint_infinity (n : ℤ) :
    projectiveLineDivisorEquiv k (n • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)) =
      n • WeilDivisor.ofPoint (Place.infty k) := by
  rw [map_zsmul, projectiveLineDivisorEquiv, WeilDivisor.domCongr_ofPoint,
    projectiveLineCodimOneEquivPlace_infinity]

/-- For every negative integer $n < 0$, $H^0(\mathbb{P}^1_k, \mathcal{O}(n[\infty])) = 0$. -/
theorem divisorGlobalSections_zsmul_ofPoint_infinity_eq_bot_of_neg {n : ℤ} (hn : n < 0) :
    divisorGlobalSections k
      (n • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [mem_divisorGlobalSections_projectiveLine_iff,
    projectiveLineDivisorEquiv_zsmul_ofPoint_infinity,
    riemannRochSpace_eq_bot_of_lt_zero (IsFunctionField.ratFunc k)
      (WeilDivisor.zsmul_ofPoint_lt_zero (Place.infty k) hn),
    Submodule.mem_bot] at hf
  exact (Submodule.mem_bot k).mpr
    ((projectiveLine.functionFieldEquiv k).injective (by simpa using hf))

/-- For every nonnegative integer $n \ge 0$, a rational function on $\mathbb{P}^1_k$ lies in
$H^0(\mathbb{P}^1_k, \mathcal{O}(n[\infty]))$ if and only if its image in $k(X)$ is a polynomial
of degree at most $n$. -/
theorem mem_divisorGlobalSections_zsmul_ofPoint_infinity_iff_of_nonneg {n : ℤ} (hn : 0 ≤ n)
    {f : (projectiveLine k).functionField} :
    f ∈ divisorGlobalSections k (n • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)) ↔
      ∃ p : Polynomial k,
        projectiveLine.functionFieldEquiv k f = algebraMap k[X] (RatFunc k) p ∧
          p.natDegree ≤ n.toNat := by
  rw [mem_divisorGlobalSections_projectiveLine_iff,
    projectiveLineDivisorEquiv_zsmul_ofPoint_infinity]
  conv_lhs => rw [← Int.toNat_of_nonneg hn]
  rw [mem_riemannRochSpace_zsmul_ofPoint_infty_iff]
  refine exists_congr fun p ↦ ?_
  rw [natDegree_le_iff_degree_le, eq_comm, and_comm]

/-- On $\mathbb{P}^1_k$, the global regular functions $H^0(\mathbb{P}^1_k, \mathcal{O})$ are the
constants $k$. -/
theorem divisorGlobalSections_zero_projectiveLine :
    divisorGlobalSections k (0 : SchemeWeilDivisor (projectiveLine k)) = Submodule.span k {1} := by
  ext f
  have h0 : (0 : SchemeWeilDivisor (projectiveLine k)) =
      (0 : ℤ) • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k) := by simp
  rw [h0, mem_divisorGlobalSections_zsmul_ofPoint_infinity_iff_of_nonneg k le_rfl,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨p, hp, hdeg⟩
    rw [Int.toNat_zero, Nat.le_zero] at hdeg
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    refine ⟨c, (projectiveLine.functionFieldEquiv k).injective ?_⟩
    rw [Algebra.smul_def, mul_one, AlgEquiv.commutes, hp, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c]
  · rintro ⟨c, rfl⟩
    refine ⟨Polynomial.C c, ?_, by simp⟩
    rw [Algebra.smul_def, mul_one, AlgEquiv.commutes, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c]

/-- **Base Case (under standard Lean axioms) 1 ($\kappa = -\infty$ on $\mathbb{P}^1_k$).** For any
negative real
coefficient $\theta < 0$ (including $\theta = -2$), the section ring
$R(\mathbb{P}^1_k, \theta[\infty])$ is of finite type over $k$. -/
theorem finiteType_divisorSectionRing_neg_projectiveLine {θ : ℝ} (hθ : θ < 0) :
    Algebra.FiniteType k
      (divisorSectionRing k (Finsupp.single (projectiveLineInfinityCodimOne k) θ)) := by
  have hfin : Module.Finite k
      (divisorGlobalSections k (0 : SchemeWeilDivisor (projectiveLine k))) := by
    rw [divisorGlobalSections_zero_projectiveLine]
    exact Module.Finite.span_of_finite k (Set.finite_singleton _)
  refine finiteType_divisorSectionRing_of_forall_pos_eq_bot k hfin fun m hm ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, RealWeilDivisor.floor_single,
    WeilDivisor.single_eq_zsmul_ofPoint]
  have hfl : ⌊(m : ℝ) * θ⌋ < 0 :=
    Int.floor_lt.mpr (by exact_mod_cast mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) hθ)
  exact divisorGlobalSections_zsmul_ofPoint_infinity_eq_bot_of_neg k hfl

/-- **Base Case (under standard Lean axioms) 2 ($\kappa = 0$ on $\mathbb{P}^1_k$).** The section
  ring
$R(\mathbb{P}^1_k, 0)$ is canonically isomorphic to $k[T]$. -/
def divisorSectionRingZeroProjectiveLineAlgEquivPolynomial :
    divisorSectionRing k (0 : SchemeRealWeilDivisor (projectiveLine k)) ≃ₐ[k] Polynomial k :=
  divisorSectionRingZeroAlgEquivPolynomial k (divisorGlobalSections_zero_projectiveLine k)

/-- The section ring $R(\mathbb{P}^1_k, 0)$ is of finite type over $k$. -/
theorem finiteType_divisorSectionRing_zero_projectiveLine :
    Algebra.FiniteType k
      (divisorSectionRing k (0 : SchemeRealWeilDivisor (projectiveLine k))) :=
  finiteType_divisorSectionRing_zero k (divisorGlobalSections_zero_projectiveLine k)

private lemma floor_mul_nat_div (m p q : ℕ) (hq : 0 < q) :
    ⌊(m : ℝ) * ((p : ℝ) / (q : ℝ))⌋ = (((m * p) / q : ℕ) : ℤ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Int.floor_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hqR]
    exact_mod_cast Nat.div_mul_le_self (m * p) q
  · rw [← mul_div_assoc, div_lt_iff₀ hqR]
    have hlt : m * p < ((m * p) / q + 1) * q := by
      have hdiv := Nat.div_add_mod (m * p) q
      have hmod := Nat.mod_lt (m * p) hq
      rw [add_mul, one_mul, mul_comm ((m * p) / q) q]
      omega
    exact_mod_cast hlt

/-- **Base Case (under standard Lean axioms) 3 (Positive rational multiples on $\mathbb{P}^1_k$).**
For every pair of
natural numbers $p, q$ with $q > 0$, the section ring $R(\mathbb{P}^1_k, (p/q)[\infty])$ is of
finite type over $k$. -/
theorem finiteType_divisorSectionRing_rat_projectiveLine (p q : ℕ) (hq : 0 < q) :
    Algebra.FiniteType k
      (divisorSectionRing k
        (Finsupp.single (projectiveLineInfinityCodimOne k) ((p : ℝ) / (q : ℝ)))) := by
  classical
  set D : SchemeRealWeilDivisor (projectiveLine k) :=
    Finsupp.single (projectiveLineInfinityCodimOne k) ((p : ℝ) / (q : ℝ))
  set e := projectiveLine.functionFieldEquiv k
  set x : (projectiveLine k).functionField := e.symm RatFunc.X
  have hfloor : ∀ m : ℕ, RealWeilDivisor.floor ((m : ℝ) • D) =
      (((m * p) / q : ℕ) : ℤ) • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k) := by
    intro m
    rw [Finsupp.smul_single, smul_eq_mul, RealWeilDivisor.floor_single,
      floor_mul_nat_div m p q hq, WeilDivisor.single_eq_zsmul_ofPoint]
  have hmon_mem : ∀ m j : ℕ, j ≤ (m * p) / q →
      Polynomial.monomial m (x ^ j) ∈ divisorSectionRing k D := by
    intro m j hj
    rw [monomial_mem_divisorSectionRing_iff, hfloor m,
      mem_divisorGlobalSections_zsmul_ofPoint_infinity_iff_of_nonneg k (Nat.cast_nonneg _),
      Int.toNat_natCast]
    refine ⟨Polynomial.X ^ j, ?_, by simpa using hj⟩
    rw [map_pow, AlgEquiv.apply_symm_apply, map_pow, RatFunc.algebraMap_X]
  let g : ∀ m j : ℕ, j ≤ (m * p) / q → divisorSectionRing k D :=
    fun m j hj ↦ ⟨Polynomial.monomial m (x ^ j), hmon_mem m j hj⟩
  let idx : Finset (Σ r : ℕ, ℕ) :=
    (Finset.range (q + 1)).sigma fun r ↦ Finset.range ((r * p) / q + 1)
  let S : Finset (divisorSectionRing k D) :=
    idx.attach.image fun ij ↦
      g ij.1.1 ij.1.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp ij.2).2))
  have hg_mem_S : ∀ r j : ℕ, r ≤ q → (hj : j ≤ (r * p) / q) → g r j hj ∈ S :=
    fun r j hr hj ↦
      Finset.mem_image.mpr ⟨⟨⟨r, j⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hg_adjoin : ∀ m j : ℕ, (hj : j ≤ (m * p) / q) →
      g m j hj ∈ Algebra.adjoin k (S : Set (divisorSectionRing k D)) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro j hj
      by_cases hmq : m ≤ q
      · exact Algebra.subset_adjoin (hg_mem_S m j hmq hj)
      · have hqm : q < m := Nat.lt_of_not_ge hmq
        have hm'lt : m - q < m := Nat.sub_lt (Nat.lt_trans hq hqm) hq
        have hdiv : (m * p) / q = ((m - q) * p) / q + p := by
          have hm_eq : m * p = (m - q) * p + q * p := by
            rw [← add_mul, Nat.sub_add_cancel hqm.le]
          rw [hm_eq, mul_comm q p, Nat.add_mul_div_right _ _ hq]
        have hi_le : min j p ≤ (q * p) / q := by
          rw [Nat.mul_div_right p hq]; exact min_le_right j p
        have hj'_le : j - min j p ≤ ((m - q) * p) / q := by
          have hjp : j ≤ ((m - q) * p) / q + p := hdiv ▸ hj
          rcases le_total j p with hle | hle
          · simp [hle]
          · rw [min_eq_right hle]; omega
        have hmul : g m j hj = g (m - q) (j - min j p) hj'_le * g q (min j p) hi_le := by
          apply Subtype.ext
          simp only [g, Subalgebra.coe_mul, Polynomial.monomial_mul_monomial, ← pow_add]
          rw [Nat.sub_add_cancel hqm.le, Nat.sub_add_cancel (min_le_left j p)]
        rw [hmul]
        exact mul_mem (ih (m - q) hm'lt (j - min j p) hj'_le)
          (Algebra.subset_adjoin (hg_mem_S q (min j p) le_rfl hi_le))
  refine ⟨⟨S, eq_top_iff.mpr fun P _ ↦ ?_⟩⟩
  have hP_sum : P = ∑ m ∈ P.1.support, ⟨Polynomial.monomial m (P.1.coeff m),
      (monomial_mem_divisorSectionRing_iff k).mpr ((mem_divisorSectionRing_iff k).mp P.2 m)⟩ := by
    apply Subtype.ext
    change (divisorSectionRing k D).val P = (divisorSectionRing k D).val (∑ m ∈ P.1.support, _)
    rw [map_sum]; exact P.1.as_sum_support
  rw [hP_sum]
  refine sum_mem fun m _ ↦ ?_
  have hPm := (mem_divisorSectionRing_iff k).mp P.2 m
  rw [hfloor m, mem_divisorGlobalSections_zsmul_ofPoint_infinity_iff_of_nonneg k
    (Nat.cast_nonneg _), Int.toNat_natCast] at hPm
  obtain ⟨f, hf, hdeg⟩ := hPm
  have hterm : (⟨Polynomial.monomial m (P.1.coeff m),
      (monomial_mem_divisorSectionRing_iff k).mpr ((mem_divisorSectionRing_iff k).mp P.2 m)⟩ :
        divisorSectionRing k D) =
      ∑ j ∈ f.support.attach,
        (f.coeff j.1) • g m j.1 ((Polynomial.le_natDegree_of_mem_supp j.1 j.2).trans hdeg) := by
    apply Subtype.ext
    change Polynomial.monomial m (P.1.coeff m) =
      (divisorSectionRing k D).val (∑ j ∈ f.support.attach, _)
    rw [map_sum]
    simp only [Subalgebra.coe_val, SetLike.val_smul, g, Polynomial.smul_monomial]
    rw [← map_sum]
    congr 1
    apply e.injective
    rw [hf, map_sum]
    conv_lhs => rw [f.as_sum_support]
    rw [map_sum, ← Finset.sum_attach f.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_pow, AlgEquiv.apply_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Algebra.smul_def]
  rw [hterm]
  exact sum_mem fun j _ ↦ Subalgebra.smul_mem _
    (hg_adjoin m j.1 ((Polynomial.le_natDegree_of_mem_supp j.1 j.2).trans hdeg)) _

end ProjectiveLineSections

/-! ### Part 3: Valuation-Slope Obstruction and Irrational Sharpness Counterexample -/

section SlopeObstruction

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNormalScheme X] [IsLocallyNoetherian X]

private lemma ord_add_slope_le (v : CodimensionOnePoint X) {B : ℝ} {a b : X.functionField}
    (ha : a = 0 ∨ ((-X.ord a v : ℤ) : ℝ) ≤ B)
    (hb : b = 0 ∨ ((-X.ord b v : ℤ) : ℝ) ≤ B) :
    a + b = 0 ∨ ((-X.ord (a + b) v : ℤ) : ℝ) ≤ B := by
  rcases ha with rfl | ha
  · simpa using hb
  · rcases hb with rfl | hb
    · simpa using Or.inr ha
    · by_cases hab : a + b = 0
      · exact Or.inl hab
      · right
        have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme v
        have hmin : min (X.ord a v) (X.ord b v) ≤ X.ord (a + b) v := Scheme.ord_add hab
        have hneg : (-X.ord (a + b) v : ℤ) ≤ max (-X.ord a v) (-X.ord b v) := by omega
        calc ((-X.ord (a + b) v : ℤ) : ℝ)
            ≤ ((max (-X.ord a v) (-X.ord b v) : ℤ) : ℝ) := by exact_mod_cast hneg
          _ = max ((-X.ord a v : ℤ) : ℝ) ((-X.ord b v : ℤ) : ℝ) := by push_cast; rfl
          _ ≤ B := max_le ha hb

/-- Subalgebra of $K(X)[T]$ consisting of polynomials whose $m$-th coefficient satisfies the
valuation-slope bound $-\mathrm{ord}_v(P_m) \le \mu m$ for all $m \ge 0$. -/
private def slopeBoundSubalgebra (v : CodimensionOnePoint X) (μ : ℝ) :
    Subalgebra k (Polynomial X.functionField) where
  carrier := { P : Polynomial X.functionField |
    ∀ m : ℕ, P.coeff m = 0 ∨ ((-X.ord (P.coeff m) v : ℤ) : ℝ) ≤ μ * (m : ℝ) }
  mul_mem' {P Q} hP hQ m := by
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → X.functionField),
        (∀ x ∈ s, f x = 0 ∨ ((-X.ord (f x) v : ℤ) : ℝ) ≤ μ * (m : ℝ)) →
        ∑ x ∈ s, f x = 0 ∨
          ((-X.ord (∑ x ∈ s, f x) v : ℤ) : ℝ) ≤ μ * (m : ℝ) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => exact Or.inl (by simp)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ord_add_slope_le v (hf a (Finset.mem_insert_self a s))
          (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
    rw [coeff_mul]
    refine hsum (Finset.antidiagonal m) _ fun ij hij ↦ ?_
    rcases hP ij.1 with h1 | h1
    · exact Or.inl (by simp [h1])
    · rcases hQ ij.2 with h2 | h2
      · exact Or.inl (by simp [h2])
      · by_cases hmul0 : P.coeff ij.1 * Q.coeff ij.2 = 0
        · exact Or.inl hmul0
        · right
          have hij_eq : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
          rw [X.ord_mul (left_ne_zero_of_mul hmul0) (right_ne_zero_of_mul hmul0),
            neg_add, Int.cast_add]
          calc ((-X.ord (P.coeff ij.1) v : ℤ) : ℝ) + ((-X.ord (Q.coeff ij.2) v : ℤ) : ℝ)
              ≤ μ * (ij.1 : ℝ) + μ * (ij.2 : ℝ) := add_le_add h1 h2
            _ = μ * (m : ℝ) := by rw [← hij_eq]; push_cast; ring
  add_mem' {P Q} hP hQ m := by rw [coeff_add]; exact ord_add_slope_le v (hP m) (hQ m)
  algebraMap_mem' c m := by
    rw [Polynomial.algebraMap_apply, coeff_C]
    split_ifs with hm
    · subst hm
      rcases eq_or_ne c 0 with rfl | hc
      · exact Or.inl (map_zero _)
      · right; rw [ord_algebraMap_base_eq_zero k hc (v : X)]; simp
    · exact Or.inl rfl

private lemma floor_mul_lt_of_irrational {θ : ℝ} (hirr : Irrational θ) {d : ℕ} (hd : 0 < d) :
    (⌊(d : ℝ) * θ⌋ : ℝ) < (d : ℝ) * θ := by
  refine lt_of_le_of_ne (Int.floor_le _) fun heq ↦
    hirr ⟨(⌊(d : ℝ) * θ⌋ : ℚ) / (d : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)), mul_comm θ (d : ℝ)]
  exact heq

/-- **Abstract valuation-slope obstruction (limit form).** Let $D \in \mathrm{Div}_{\mathbb{R}}(X)$
have an irrational coefficient $D(v)$ at a codimension-one point $v \in X^{(1)}$. If for every
slope $\mu < D(v)$ there exists a nonzero section $f \in H^0(X, \mathcal{O}_X(\lfloor m D \rfloor))$
with $-\mathrm{ord}_v(f) > \mu m$, then the graded section ring $R(X, D)$ is not of finite type
over $k$. -/
theorem not_finiteType_divisorSectionRing_of_irrational_slope_lim
    {D : SchemeRealWeilDivisor X} (v : CodimensionOnePoint X) (hirr : Irrational (D v))
    (hach : ∀ μ < D v, ∃ (m : ℕ) (f : X.functionField),
      f ∈ divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) ∧
        f ≠ 0 ∧ μ * (m : ℝ) < ((-X.ord f v : ℤ) : ℝ)) :
    ¬ Algebra.FiniteType k (divisorSectionRing k D) := by
  classical
  intro hft
  obtain ⟨S, hS⟩ := hft.out
  let pairs : Finset (Σ _ : divisorSectionRing k D, ℕ) :=
    S.sigma fun s ↦ s.1.support.filter (0 < ·)
  let slopes : Finset ℝ :=
    pairs.image fun sd ↦ ((-X.ord (sd.1.1.coeff sd.2) v : ℤ) : ℝ) / (sd.2 : ℝ)
  let μ : ℝ := if hne : slopes.Nonempty then slopes.max' hne else D v - 1
  have hμ_lt : μ < D v := by
    by_cases hne : slopes.Nonempty
    · simp only [μ, dite_eq_left hne]
      refine (Finset.max'_lt_iff slopes hne).mpr fun r hr ↦ ?_
      obtain ⟨⟨s, d⟩, hsd, rfl⟩ := Finset.mem_image.mp hr
      have hsd' := Finset.mem_filter.mp (Finset.mem_sigma.mp hsd).2
      have hsupp : s.1.coeff d ≠ 0 := Polynomial.mem_support_iff.mp hsd'.1
      have hord : -((RealWeilDivisor.floor ((d : ℝ) • D)) v) ≤ X.ord (s.1.coeff d) v :=
        (mem_divisorGlobalSections_iff_of_ne_zero k hsupp).mp (s.2 d) v
      have hle_fl : (-X.ord (s.1.coeff d) v : ℤ) ≤ ⌊(d : ℝ) * D v⌋ := by
        rw [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hord
        omega
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hsd'.2), mul_comm (D v)]
      exact lt_of_le_of_lt (by exact_mod_cast hle_fl) (floor_mul_lt_of_irrational hirr hsd'.2)
    · simp only [μ, dite_eq_right hne]; linarith
  have hS_sub : ∀ s ∈ S, s.1 ∈ slopeBoundSubalgebra k v μ := fun s hs m ↦ by
    by_cases hm0 : s.1.coeff m = 0
    · exact Or.inl hm0
    · right
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hs0 := s.2 0
        rw [Nat.cast_zero, zero_smul, RealWeilDivisor.floor_zero,
          mem_divisorGlobalSections_iff_of_ne_zero k hm0] at hs0
        have hord0 : 0 ≤ X.ord (s.1.coeff 0) v := by simpa using hs0 v
        have : (-X.ord (s.1.coeff 0) v : ℤ) ≤ 0 := by omega
        simpa using (show ((-X.ord (s.1.coeff 0) v : ℤ) : ℝ) ≤ 0 by exact_mod_cast this)
      · have hmem_sl : ((-X.ord (s.1.coeff m) v : ℤ) : ℝ) / (m : ℝ) ∈ slopes :=
          Finset.mem_image.mpr ⟨⟨s, m⟩, Finset.mem_sigma.mpr ⟨hs, Finset.mem_filter.mpr
            ⟨Polynomial.mem_support_iff.mpr hm0, hmpos⟩⟩, rfl⟩
        have hne : slopes.Nonempty := ⟨_, hmem_sl⟩
        have hle_max : ((-X.ord (s.1.coeff m) v : ℤ) : ℝ) / (m : ℝ) ≤ μ := by
          simp only [μ, dite_eq_left hne]; exact Finset.le_max' slopes _ hmem_sl
        exact (div_le_iff₀ (Nat.cast_pos.mpr hmpos)).mp hle_max
  have hle_sub : divisorSectionRing k D ≤ slopeBoundSubalgebra k v μ := fun P hP ↦
    (Algebra.adjoin_le (S := (slopeBoundSubalgebra k v μ).comap (divisorSectionRing k D).val)
      fun s hs ↦ hS_sub s hs) (by rw [hS]; trivial : (⟨P, hP⟩ : divisorSectionRing k D) ∈ _)
  obtain ⟨m, f, hf, hf0, hlt⟩ := hach μ hμ_lt
  rcases hle_sub ((monomial_mem_divisorSectionRing_iff k).mpr hf) m with h0 | hle
  · exact hf0 (by rwa [Polynomial.coeff_monomial_same] at h0)
  · rw [Polynomial.coeff_monomial_same] at hle; exact not_lt_of_ge hle hlt

/-- **Abstract valuation-slope obstruction (exact attainment form).** If $D \in
\mathrm{Div}_{\mathbb{R}}(X)$ has an irrational coefficient $D(v)$ at a codimension-one point
$v \in X^{(1)}$ and for all sufficiently large $m$ there exists a nonzero section
$f \in H^0(X, \mathcal{O}_X(\lfloor m D \rfloor))$ achieving $-\mathrm{ord}_v(f) =
\lfloor m D(v) \rfloor$, then $R(X, D)$ is not of finite type over $k$. -/
theorem not_finiteType_divisorSectionRing_of_irrational_slope
    {D : SchemeRealWeilDivisor X} (v : CodimensionOnePoint X) (hirr : Irrational (D v))
    (hach : ∃ N : ℕ, ∀ m ≥ N, ∃ f : X.functionField,
      f ∈ divisorGlobalSections k (RealWeilDivisor.floor ((m : ℝ) • D)) ∧
        f ≠ 0 ∧ -X.ord f v = ⌊(m : ℝ) * D v⌋) :
    ¬ Algebra.FiniteType k (divisorSectionRing k D) := by
  refine not_finiteType_divisorSectionRing_of_irrational_slope_lim k v hirr fun μ hμ ↦ ?_
  obtain ⟨N, hN⟩ := hach
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (D v - μ))
  let m := max N m₀
  obtain ⟨f, hf, hf0, hord⟩ := hN m (le_max_left N m₀)
  refine ⟨m, f, hf, hf0, ?_⟩
  have hm_gt : 1 / (D v - μ) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right N m₀)
  have hmul_gt : 1 < (m : ℝ) * (D v - μ) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hμ)).mp hm_gt]
  rw [hord]; linarith [Int.sub_one_lt_floor ((m : ℝ) * D v)]

end SlopeObstruction

section ProjectiveLineIrrational

variable (k : Type u) [Field k]

/-- On $\mathbb{P}^1_k$, every Weil divisor $E$ of nonnegative relative degree admits, at every
codimension-one point $v \in (\mathbb{P}^1_k)^{(1)}$, a nonzero global section attaining the exact
pole order $-\mathrm{ord}_v(f) = E(v)$. -/
theorem exists_ne_zero_ord_eq_of_relativeDegree_nonneg
    {E : SchemeWeilDivisor (projectiveLine k)}
    (hdeg : 0 ≤ SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) E)
    (v : CodimensionOnePoint (projectiveLine k)) :
    ∃ f : (projectiveLine k).functionField,
      f ∈ divisorGlobalSections k E ∧ f ≠ 0 ∧ -(projectiveLine k).ord f v = E v := by
  let E' : SchemeWeilDivisor (projectiveLine k) := E - WeilDivisor.ofPoint v
  have hsub : divisorGlobalSections k E' ≤ divisorGlobalSections k E :=
    divisorGlobalSections_mono k fun x ↦ by
      simp only [E', Finsupp.coe_sub, Pi.sub_apply, sub_le_self_iff]
      exact WeilDivisor.ofPoint_nonneg v x
  let eL : ∀ D : SchemeWeilDivisor (projectiveLine k),
      divisorGlobalSections k D ≃ₗ[k] riemannRochSpace (projectiveLineDivisorEquiv k D) :=
    fun D ↦
      { toFun := fun f ↦ ⟨projectiveLine.functionFieldEquiv k f.1,
          (mem_divisorGlobalSections_projectiveLine_iff k D f.1).mp f.2⟩
        invFun := fun g ↦ ⟨(projectiveLine.functionFieldEquiv k).symm g.1,
          (mem_divisorGlobalSections_projectiveLine_iff k D _).mpr (by simp)⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp)
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hdeg_eq : ∀ D : SchemeWeilDivisor (projectiveLine k),
      Divisor.degree (projectiveLineDivisorEquiv k D) =
        SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D := fun D ↦ by
    rw [Divisor.degree_eq_weightedDegree, projectiveLineDivisorEquiv, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain, ← WeilDivisor.pushforward_apply,
      WeilDivisor.weightedDegree_pushforward, WeilDivisor.weightedDegree_apply,
      SchemeWeilDivisor.relativeDegree_apply]
    refine Finsupp.sum_congr fun x _ ↦ congrArg _ ?_
    simp [projectiveLineCodimOneEquivPlace, CodimensionOnePoint.equivPlace_apply,
      Scheme.toPlace_degree_eq_residueDegree]
  have hfin_eq : ∀ D : SchemeWeilDivisor (projectiveLine k),
      Module.finrank k (divisorGlobalSections k D) =
        (SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D + 1).toNat :=
    fun D ↦ by rw [(eL D).finrank_eq, ← Divisor.dim_def, Divisor.dim_ratFunc, hdeg_eq D]
  have hres_pos :
      1 ≤ (projectiveLine k ↘ Spec (.of k)).residueDegree (v : projectiveLine k) := by
    simpa [Scheme.toPlace_degree_eq_residueDegree] using
      Place.one_le_degree_of_isFunctionField ((projectiveLine k).toPlace (k := k) (v : _))
        (Scheme.IsCurveOver.isFunctionField (k := k))
  have hlt_fin : Module.finrank k (divisorGlobalSections k E') <
      Module.finrank k (divisorGlobalSections k E) := by
    rw [hfin_eq E', hfin_eq E, map_sub, SchemeWeilDivisor.relativeDegree_ofPoint]; omega
  obtain ⟨f, hfE, hfE'⟩ := Set.not_subset.mp fun hle' ↦
    ne_of_lt hlt_fin (by rw [le_antisymm hsub hle'])
  have hf0 : f ≠ 0 := fun h0 ↦ hfE' (h0 ▸ zero_mem _)
  refine ⟨f, hfE, hf0, ?_⟩
  have hge := (mem_divisorGlobalSections_iff_of_ne_zero k hf0).mp hfE v
  have hnot_ge : ¬ -(E' v) ≤ (projectiveLine k).ord f v := fun hle' ↦ hfE' <|
    (mem_divisorGlobalSections_iff_of_ne_zero k hf0).mpr fun x ↦ by
      by_cases hxv : x = v
      · subst hxv; exact hle'
      · have hEx : E' x = E x := by
          change E x - WeilDivisor.coeff (WeilDivisor.ofPoint v) x = E x
          rw [WeilDivisor.coeff_ofPoint_of_ne hxv, sub_zero]
        rw [hEx]; exact (mem_divisorGlobalSections_iff_of_ne_zero k hf0).mp hfE x
  have hE'v : E' v = E v - 1 := by
    change E v - WeilDivisor.coeff (WeilDivisor.ofPoint v) v = E v - 1
    rw [WeilDivisor.coeff_ofPoint_self]
  rw [hE'v] at hnot_ge; omega

/-- On $\mathbb{P}^1_k$, if an $\mathbb{R}$-Weil divisor $D$ has an irrational coefficient at some
codimension-one point $v$ and $\deg(\lfloor m D \rfloor) \ge 0$ for all sufficiently large $m$,
then $R(\mathbb{P}^1_k, D)$ is not of finite type over $k$. -/
theorem not_finiteType_divisorSectionRing_of_irrational_deg_nonneg
    {D : SchemeRealWeilDivisor (projectiveLine k)} (v : CodimensionOnePoint (projectiveLine k))
    (hirr : Irrational (D v))
    (hdeg : ∃ N : ℕ, ∀ m ≥ N,
      0 ≤ SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (RealWeilDivisor.floor ((m : ℝ) • D))) :
    ¬ Algebra.FiniteType k (divisorSectionRing k D) := by
  obtain ⟨N, hN⟩ := hdeg
  refine not_finiteType_divisorSectionRing_of_irrational_slope k v hirr ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨f, hf, hf0, hord⟩ := exists_ne_zero_ord_eq_of_relativeDegree_nonneg k (hN m hm) v
  exact ⟨f, hf, hf0, by simpa [RealWeilDivisor.floor_apply, smul_eq_mul] using hord⟩

/-- **Sharpness (under standard Lean axioms) Counterexample (Irrational coefficient on
$\mathbb{P}^1_k$).** For any
field $k$ and any positive irrational real number $\theta > 0$, the graded section ring
$R(\mathbb{P}^1_k, \theta[\infty])$ is not of finite type over $k$. -/
theorem not_finiteType_divisorSectionRing_irrational_projectiveLine {θ : ℝ} (hθ : 0 < θ)
    (hirr : Irrational θ) :
    ¬ Algebra.FiniteType k
      (divisorSectionRing k (Finsupp.single (projectiveLineInfinityCodimOne k) θ)) := by
  refine not_finiteType_divisorSectionRing_of_irrational_deg_nonneg k
    (projectiveLineInfinityCodimOne k) (by simpa using hirr) ⟨0, fun m _ ↦ ?_⟩
  rw [Finsupp.smul_single, smul_eq_mul, RealWeilDivisor.floor_single]
  refine SchemeWeilDivisor.relativeDegree_nonneg _ fun x ↦ ?_
  by_cases hx : x = projectiveLineInfinityCodimOne k
  · subst hx; rw [Finsupp.single_eq_same]
    exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg m) hθ.le)
  · simp [Finsupp.single_eq_of_ne hx]

/-- Concrete sharpness counterexample over $\mathbb{Q}$: $R(\mathbb{P}^1_{\mathbb{Q}},
\sqrt{2}\,[\infty])$ is not a finitely generated $\mathbb{Q}$-algebra. -/
theorem not_finiteType_divisorSectionRing_sqrtTwo_projectiveLine_rat :
    ¬ Algebra.FiniteType ℚ
      (divisorSectionRing ℚ
        (Finsupp.single (projectiveLineInfinityCodimOne ℚ) (Real.sqrt 2))) :=
  not_finiteType_divisorSectionRing_irrational_projectiveLine ℚ
    (Real.sqrt_pos.mpr (by norm_num)) irrational_sqrt_two

end ProjectiveLineIrrational

end

end TauCeti.AlgebraicGeometry
