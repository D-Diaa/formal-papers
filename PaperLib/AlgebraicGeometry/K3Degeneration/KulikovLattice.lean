module

public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.NegativityLemma
public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledLattice
public import PaperLib.AlgebraicGeometry.Surface.Blowup

/-!
# Kulikov Degeneration Types, Triple Point Formula, Blown-Up Ruled Lattices, and $A_n$ Chains

Lattice-theoretic and combinatorial foundations for semistable Kulikov degenerations of K3
surfaces:

1. **Kulikov classification by monodromy nilpotency**: `KulikovType`,
   `HasMonodromyNilpotencyIndex`, unique trichotomy for $N^3 = 0$, and nilpotent Jordan witnesses
   on $\mathrm{Fin}\,3 \to R$ over any nontrivial semiring $R$.
2. **Double curves, triple point formula, and $(*)$-curves**: `DoubleCurveKind`,
   `SatisfiesTriplePointFormula` ($d_1 + d_2 + t = 0$), `IsStarCurveSelfInt` ($d_1 + d_2 = -2$),
   and invariance under `elementaryModificationSelfInt` $(d_1, d_2) \mapsto (d_1 + 1, d_2 - 1)$.
3. **Blown-up ruled surface intersection lattices**: `blownUpRuledForm` as the orthogonal product
   of `AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm` and $-\sum_{i=1}^b x_i y_i$;
   section, fibre, exceptional, and elliptic/rational canonical classes ($K_V^2 = -b$,
   $K_V^2 = 8 - b$); Castelnuovo $(-1)$-curves; disjoint anticanonical section bounds;
   `HasHodgeIndexAt` and orthogonal nonpositivity; and the quadratic fibre-degree bound.
4. **$A_n$ chain intersection matrices**: `chainAIntersectionMatrix` ($n \times n$ over
   $\mathbb{Q}$), its sum-of-squares identity, global negative definiteness (`Matrix.IsNegDefOn`),
   invertibility, and entrywise strict negativity of the inverse.

## Main declarations

- `KulikovType`, `HasMonodromyNilpotencyIndex`, `existsUnique_kulikovType_of_pow_three_eq_zero`.
- `DoubleCurveKind`, `SatisfiesTriplePointFormula`, `IsStarCurveSelfInt`,
  `isStarCurveSelfInt_iff_satisfiesTriplePointFormula_two`, `elementaryModificationSelfInt`,
  `satisfiesTriplePointFormula_elementaryModificationSelfInt_iff`.
- `blownUpRuledForm`, `blownUpSectionClass`, `blownUpFibreClass`, `blownUpExcepClass`,
  `ellipticRuledCanonical`, `rationalRuledCanonical`, `blownUpRuledForm_ellipticCanonical_self`,
  `blownUpRuledForm_rationalCanonical_self`, `blownUpRuledForm_disjoint_anticanonical_sections`,
  `blownUpRuledForm_hasHodgeIndexAt`, `selfInt_nonpos_of_hasHodgeIndexAt_of_orth`,
  `blownUpRuledForm_effective_fibre_bound`.
- `chainAIntersectionMatrix`, `neg_finsuppBilin_chainAIntersectionMatrix_self`,
  `isNegDefOn_chainAIntersectionMatrix`, `inv_chainAIntersectionMatrix_apply_neg`.

## References

* V. S. Kulikov, *Degenerations of K3 surfaces and Enriques surfaces*, Math. USSR-Izv. **11**
  (1977), 957–989, doi:10.1070/im1977v011n05abeh001753.
* U. Persson and H. C. Pinkham, *Degeneration of surfaces with trivial canonical bundle*, Ann. of
  Math. **113** (1981), 45–66, doi:10.2307/1971133.
* R. Friedman and F. Scattone, *Type III degenerations of K3 surfaces*, Invent. Math. **83**
  (1986), 1–39, doi:10.1007/bf01388751.
* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press, 2016,
  doi:10.1017/cbo9781316594193.
* W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, *Compact Complex Surfaces*,
  Springer-Verlag, 2004, doi:10.1007/978-3-642-57739-0.
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.K3Degeneration

/-! ### Part 1: Kulikov Classification by Monodromy Nilpotency -/

section KulikovClassification

/-- The three Kulikov types of a semistable degeneration of K3 surfaces, classified by the
nilpotency index of the logarithm of monodromy $N$ on $H^2$: Type I ($N = 0$), Type II
($N \ne 0, N^2 = 0$), and Type III ($N^2 \ne 0, N^3 = 0$). -/
inductive KulikovType : Type
  | typeI | typeII | typeIII
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance enumerating the three Kulikov degeneration types. -/
instance : Fintype KulikovType where
  elems := {.typeI, .typeII, .typeIII}
  complete := fun x ↦ by cases x <;> simp

section MonodromyPredicate
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Monodromy nilpotency-index characterization of the three Kulikov types for an endomorphism
`N : Module.End R V`: Type I (`N = 0`), Type II (`N ≠ 0 ∧ N ^ 2 = 0`), and Type III
(`N ^ 2 ≠ 0 ∧ N ^ 3 = 0`). -/
def HasMonodromyNilpotencyIndex (N : Module.End R V) : KulikovType → Prop
  | .typeI => N = 0
  | .typeII => N ≠ 0 ∧ N ^ 2 = 0
  | .typeIII => N ^ 2 ≠ 0 ∧ N ^ 3 = 0

/-- Definitional unfolding of `HasMonodromyNilpotencyIndex`. -/
theorem hasMonodromyNilpotencyIndex_def (N : Module.End R V) (t : KulikovType) :
    HasMonodromyNilpotencyIndex N t =
      match t with
      | .typeI => N = 0
      | .typeII => N ≠ 0 ∧ N ^ 2 = 0
      | .typeIII => N ^ 2 ≠ 0 ∧ N ^ 3 = 0 := by
  cases t <;> dsimp [HasMonodromyNilpotencyIndex]

@[simp, grind =] theorem hasMonodromyNilpotencyIndex_typeI (N : Module.End R V) :
    HasMonodromyNilpotencyIndex N .typeI ↔ N = 0 := Iff.rfl

@[simp, grind =] theorem hasMonodromyNilpotencyIndex_typeII (N : Module.End R V) :
    HasMonodromyNilpotencyIndex N .typeII ↔ N ≠ 0 ∧ N ^ 2 = 0 := Iff.rfl

@[simp, grind =] theorem hasMonodromyNilpotencyIndex_typeIII (N : Module.End R V) :
    HasMonodromyNilpotencyIndex N .typeIII ↔ N ^ 2 ≠ 0 ∧ N ^ 3 = 0 := Iff.rfl

/-- Any endomorphism satisfying `HasMonodromyNilpotencyIndex N t` satisfies $N^3 = 0$. -/
theorem HasMonodromyNilpotencyIndex.pow_three_eq_zero {N : Module.End R V} {t : KulikovType}
    (hN : HasMonodromyNilpotencyIndex N t) : N ^ 3 = 0 := by
  cases t with
  | typeI => rw [hasMonodromyNilpotencyIndex_typeI] at hN; simp [hN]
  | typeII =>
    rw [hasMonodromyNilpotencyIndex_typeII] at hN
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hN.2, zero_mul]
  | typeIII => exact hN.2

/-- **Kulikov monodromy trichotomy**: every endomorphism `N : Module.End R V` with `N ^ 3 = 0`
realizes a unique `KulikovType`. -/
theorem existsUnique_kulikovType_of_pow_three_eq_zero {N : Module.End R V} (hN : N ^ 3 = 0) :
    ∃! t : KulikovType, HasMonodromyNilpotencyIndex N t := by
  by_cases h1 : N = 0
  · refine ⟨.typeI, h1, fun t ht ↦ ?_⟩
    cases t <;> first | rfl | exact (ht.1 h1).elim | exact (ht.1 (by simp [h1])).elim
  · by_cases h2 : N ^ 2 = 0
    · refine ⟨.typeII, ⟨h1, h2⟩, fun t ht ↦ ?_⟩
      cases t <;> first | rfl | exact (h1 ht).elim | exact (ht.1 h2).elim
    · refine ⟨.typeIII, ⟨h2, hN⟩, fun t ht ↦ ?_⟩
      cases t <;> first | rfl | exact (h1 ht).elim | exact (h2 ht.2).elim

end MonodromyPredicate

/-- Standard index-2 nilpotent Jordan endomorphism $(v_0, v_1, v_2) \mapsto (v_1, 0, 0)$ on
$\mathrm{Fin}\,3 \to R$. -/
def jordanTypeIIEnd (R : Type*) [Semiring R] : Module.End R (Fin 3 → R) where
  toFun v i := if i = 0 then v 1 else 0
  map_add' u v := by ext i; by_cases h : i = 0 <;> simp [h]
  map_smul' r v := by ext i; by_cases h : i = 0 <;> simp [h]

@[simp, grind =] theorem jordanTypeIIEnd_apply (R : Type*) [Semiring R] (v : Fin 3 → R)
    (i : Fin 3) : jordanTypeIIEnd R v i = if i = 0 then v 1 else 0 := by
  dsimp [jordanTypeIIEnd]

/-- Standard index-3 nilpotent Jordan endomorphism $(v_0, v_1, v_2) \mapsto (v_1, v_2, 0)$ on
$\mathrm{Fin}\,3 \to R$. -/
def jordanTypeIIIEnd (R : Type*) [Semiring R] : Module.End R (Fin 3 → R) where
  toFun v i := match i with | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 2 | ⟨2, _⟩ => 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `jordanTypeIIIEnd`. -/
theorem jordanTypeIIIEnd_def (R : Type*) [Semiring R] (v : Fin 3 → R) (i : Fin 3) :
    jordanTypeIIIEnd R v i = match i with | ⟨0, _⟩ => v 1 | ⟨1, _⟩ => v 2 | ⟨2, _⟩ => 0 := by
  dsimp [jordanTypeIIIEnd]; rfl

@[simp, grind =] theorem jordanTypeIIIEnd_apply_zero (R : Type*) [Semiring R] (v : Fin 3 → R) :
    jordanTypeIIIEnd R v 0 = v 1 := by dsimp [jordanTypeIIIEnd]

@[simp, grind =] theorem jordanTypeIIIEnd_apply_one (R : Type*) [Semiring R] (v : Fin 3 → R) :
    jordanTypeIIIEnd R v 1 = v 2 := by dsimp [jordanTypeIIIEnd]

@[simp, grind =] theorem jordanTypeIIIEnd_apply_two (R : Type*) [Semiring R] (v : Fin 3 → R) :
    jordanTypeIIIEnd R v 2 = 0 := by dsimp [jordanTypeIIIEnd]

/-- Over any nontrivial semiring `R`, `jordanTypeIIEnd R` has Kulikov Type II monodromy index. -/
theorem hasMonodromyNilpotencyIndex_jordanTypeIIEnd (R : Type*) [Semiring R] [Nontrivial R] :
    HasMonodromyNilpotencyIndex (jordanTypeIIEnd R) .typeII := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) 0; simp at h
  · ext v i; change jordanTypeIIEnd R (jordanTypeIIEnd R v) i = 0; fin_cases i <;> simp

/-- Over any nontrivial semiring `R`, `jordanTypeIIIEnd R` has Kulikov Type III monodromy index. -/
theorem hasMonodromyNilpotencyIndex_jordanTypeIIIEnd (R : Type*) [Semiring R] [Nontrivial R] :
    HasMonodromyNilpotencyIndex (jordanTypeIIIEnd R) .typeIII := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h := congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) 0
    change jordanTypeIIIEnd R (jordanTypeIIIEnd R (fun _ ↦ 1)) 0 = 0 at h; simp at h
  · ext v i
    change jordanTypeIIIEnd R (jordanTypeIIIEnd R (jordanTypeIIIEnd R v)) i = 0
    fin_cases i <;> simp
end KulikovClassification

/-! ### Part 2: Double Curves, Triple Point Formula, and `(*)`-Curves -/

section TriplePointFormula

/-- Geometric kind of a smooth double curve in a Kulikov degeneration of K3 surfaces: either
rational ($g = 0$) or elliptic ($g = 1$). -/
inductive DoubleCurveKind : Type
  | rational | elliptic
  deriving DecidableEq, Repr

/-- Canonical `Fintype` instance enumerating rational and elliptic double curves. -/
instance : Fintype DoubleCurveKind where
  elems := {.rational, .elliptic}
  complete := fun x ↦ by cases x <;> simp

/-- Persson's **triple point formula** $d_1 + d_2 + t = 0$ for a smooth double curve
$D = V_1 \cap V_2$ with self-intersections $d_1 = (D^2)_{V_1}$, $d_2 = (D^2)_{V_2}$ and $t$
triple points. -/
def SatisfiesTriplePointFormula (d₁ d₂ : ℤ) (t : ℕ) : Prop := d₁ + d₂ + (t : ℤ) = 0

theorem satisfiesTriplePointFormula_def (d₁ d₂ : ℤ) (t : ℕ) :
    SatisfiesTriplePointFormula d₁ d₂ t = (d₁ + d₂ + (t : ℤ) = 0) := by
  rw [SatisfiesTriplePointFormula]

@[simp, grind =] theorem satisfiesTriplePointFormula_iff {d₁ d₂ : ℤ} {t : ℕ} :
    SatisfiesTriplePointFormula d₁ d₂ t ↔ d₁ + d₂ + (t : ℤ) = 0 := Iff.rfl

/-- Symmetry of the triple point formula in the two component self-intersections. -/
theorem satisfiesTriplePointFormula_comm (d₁ d₂ : ℤ) (t : ℕ) :
    SatisfiesTriplePointFormula d₁ d₂ t ↔ SatisfiesTriplePointFormula d₂ d₁ t := by
  simp only [satisfiesTriplePointFormula_iff]; omega

/-- Directed symmetry of `SatisfiesTriplePointFormula`. -/
theorem SatisfiesTriplePointFormula.symm {d₁ d₂ : ℤ} {t : ℕ}
    (h : SatisfiesTriplePointFormula d₁ d₂ t) : SatisfiesTriplePointFormula d₂ d₁ t :=
  (satisfiesTriplePointFormula_comm d₁ d₂ t).mp h

/-- Without triple points ($t = 0$), the triple point formula reduces to $d_1 + d_2 = 0$. -/
theorem satisfiesTriplePointFormula_zero_iff (d₁ d₂ : ℤ) :
    SatisfiesTriplePointFormula d₁ d₂ 0 ↔ d₁ + d₂ = 0 := by
  simp only [satisfiesTriplePointFormula_iff]; omega

/-- The **$(*)$-curve self-intersection relation** $d_1 + d_2 = -2$, characterizing a smooth
rational double curve in a Type III Kulikov degeneration (incident to $t = 2$ triple points). -/
def IsStarCurveSelfInt (d₁ d₂ : ℤ) : Prop := d₁ + d₂ = -2

theorem isStarCurveSelfInt_def (d₁ d₂ : ℤ) : IsStarCurveSelfInt d₁ d₂ = (d₁ + d₂ = -2) := by
  rw [IsStarCurveSelfInt]

@[simp, grind =] theorem isStarCurveSelfInt_iff {d₁ d₂ : ℤ} :
    IsStarCurveSelfInt d₁ d₂ ↔ d₁ + d₂ = -2 := Iff.rfl

/-- A pair $(d_1, d_2)$ satisfies `IsStarCurveSelfInt` iff it satisfies Persson's triple point
formula with $t = 2$ triple points. -/
theorem isStarCurveSelfInt_iff_satisfiesTriplePointFormula_two (d₁ d₂ : ℤ) :
    IsStarCurveSelfInt d₁ d₂ ↔ SatisfiesTriplePointFormula d₁ d₂ 2 := by
  simp only [isStarCurveSelfInt_iff, satisfiesTriplePointFormula_iff]; omega

/-- Effect of an elementary modification on the pair of double-curve self-intersections:
$(d_1, d_2) \mapsto (d_1 + 1, d_2 - 1)$. -/
def elementaryModificationSelfInt (d₁ d₂ : ℤ) : ℤ × ℤ := (d₁ + 1, d₂ - 1)

theorem elementaryModificationSelfInt_def (d₁ d₂ : ℤ) :
    elementaryModificationSelfInt d₁ d₂ = (d₁ + 1, d₂ - 1) := by
  rw [elementaryModificationSelfInt]

@[simp, grind =] theorem elementaryModificationSelfInt_fst (d₁ d₂ : ℤ) :
    (elementaryModificationSelfInt d₁ d₂).1 = d₁ + 1 := by
  rw [elementaryModificationSelfInt_def]

@[simp, grind =] theorem elementaryModificationSelfInt_snd (d₁ d₂ : ℤ) :
    (elementaryModificationSelfInt d₁ d₂).2 = d₂ - 1 := by
  rw [elementaryModificationSelfInt_def]

/-- Elementary modification preserves the triple point formula for every triple-point count `t`. -/
theorem satisfiesTriplePointFormula_elementaryModificationSelfInt_iff (d₁ d₂ : ℤ) (t : ℕ) :
    SatisfiesTriplePointFormula (elementaryModificationSelfInt d₁ d₂).1
        (elementaryModificationSelfInt d₁ d₂).2 t ↔
      SatisfiesTriplePointFormula d₁ d₂ t := by
  simp only [satisfiesTriplePointFormula_iff, elementaryModificationSelfInt_fst,
    elementaryModificationSelfInt_snd]; omega

/-- Elementary modification preserves the $(*)$-curve self-intersection relation. -/
theorem isStarCurveSelfInt_elementaryModificationSelfInt_iff (d₁ d₂ : ℤ) :
    IsStarCurveSelfInt (elementaryModificationSelfInt d₁ d₂).1
        (elementaryModificationSelfInt d₁ d₂).2 ↔
      IsStarCurveSelfInt d₁ d₂ := by
  simp only [isStarCurveSelfInt_iff, elementaryModificationSelfInt_fst,
    elementaryModificationSelfInt_snd]; omega
end TriplePointFormula

/-! ### Part 3: Blown-Up Ruled Surface Intersection Lattice -/

section BlownUpRuledLattice
variable {R : Type*} [CommRing R]

/-- Intersection bilinear form on a ruled surface with minimal self-intersection invariant `e₀`
blown up at `b` points, formed as the orthogonal direct sum of
`AlgebraicGeometry.ProjectiveBundle.ruledIntersectBilinForm e₀` on `R × R` and the negative
standard pairing $-\sum_{i=1}^b x_i y_i$ on `Fin b → R`. -/
def blownUpRuledForm (e₀ : R) (b : ℕ) : LinearMap.BilinForm R ((R × R) × (Fin b → R)) :=
  (ProjectiveBundle.ruledIntersectBilinForm e₀).prod
    (Matrix.toBilin' (-1 : Matrix (Fin b) (Fin b) R))

theorem blownUpRuledForm_def (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b =
      (ProjectiveBundle.ruledIntersectBilinForm e₀).prod
        (Matrix.toBilin' (-1 : Matrix (Fin b) (Fin b) R)) := by rw [blownUpRuledForm]

@[simp, grind =] theorem blownUpRuledForm_apply (e₀ : R) (b : ℕ) (x y : (R × R) × (Fin b → R)) :
    blownUpRuledForm e₀ b x y =
      ProjectiveBundle.ruledIntersectBilinForm e₀ x.1 y.1 - ∑ i : Fin b, x.2 i * y.2 i := by
  rw [blownUpRuledForm_def, LinearMap.BilinForm.prod_apply, Matrix.toBilin'_apply',
    Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct, sub_eq_add_neg]

/-- The blown-up ruled surface intersection form `blownUpRuledForm e₀ b` is symmetric over every
commutative ring `R`. -/
theorem blownUpRuledForm_isSymm (e₀ : R) (b : ℕ) : (blownUpRuledForm e₀ b).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [blownUpRuledForm_apply,
    (ProjectiveBundle.isSymm_ruledIntersectBilinForm e₀).eq y.1 x.1]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact quadratic self-intersection identity on a blown-up ruled surface: for
$H = ((a, c), m)$, $H^2 = a(2c - a e_0) - \sum_i m_i^2$. -/
theorem blownUpRuledForm_self_eq (e₀ : R) (b : ℕ) (a c : R) (m : Fin b → R) :
    blownUpRuledForm e₀ b ((a, c), m) ((a, c), m) =
      a * (2 * c - a * e₀) - ∑ i : Fin b, (m i) ^ 2 := by
  simp only [blownUpRuledForm_apply, ProjectiveBundle.ruledIntersectBilinForm_apply, sq]; ring

/-- Pullback of the minimal section class $C_0 = ((1, 0), 0)$ in the blown-up ruled lattice. -/
def blownUpSectionClass {b : ℕ} : (R × R) × (Fin b → R) := (ProjectiveBundle.ruledSectionClass, 0)

theorem blownUpSectionClass_def {b : ℕ} :
    (blownUpSectionClass : (R × R) × (Fin b → R)) =
      (ProjectiveBundle.ruledSectionClass, 0) := by
  rw [blownUpSectionClass]

@[simp, grind =] theorem blownUpSectionClass_fst {b : ℕ} :
    (blownUpSectionClass : (R × R) × (Fin b → R)).1 = ProjectiveBundle.ruledSectionClass := by
  rw [blownUpSectionClass_def]

@[simp, grind =] theorem blownUpSectionClass_snd {b : ℕ} :
    (blownUpSectionClass : (R × R) × (Fin b → R)).2 = 0 := by rw [blownUpSectionClass_def]

/-- Pullback of the ruling fibre class $f = ((0, 1), 0)$ in the blown-up ruled lattice. -/
def blownUpFibreClass {b : ℕ} : (R × R) × (Fin b → R) := (ProjectiveBundle.ruledFibreClass, 0)

theorem blownUpFibreClass_def {b : ℕ} :
    (blownUpFibreClass : (R × R) × (Fin b → R)) = (ProjectiveBundle.ruledFibreClass, 0) := by
  rw [blownUpFibreClass]

@[simp, grind =] theorem blownUpFibreClass_fst {b : ℕ} :
    (blownUpFibreClass : (R × R) × (Fin b → R)).1 = ProjectiveBundle.ruledFibreClass := by
  rw [blownUpFibreClass_def]

@[simp, grind =] theorem blownUpFibreClass_snd {b : ℕ} :
    (blownUpFibreClass : (R × R) × (Fin b → R)).2 = 0 := by rw [blownUpFibreClass_def]

/-- The `i`-th exceptional divisor class $E_i = ((0, 0), e_i)$ in the blown-up ruled lattice. -/
def blownUpExcepClass {b : ℕ} (i : Fin b) : (R × R) × (Fin b → R) := (0, Pi.single i 1)

theorem blownUpExcepClass_def {b : ℕ} (i : Fin b) :
    (blownUpExcepClass i : (R × R) × (Fin b → R)) = (0, Pi.single i 1) := by
  rw [blownUpExcepClass]

@[simp, grind =] theorem blownUpExcepClass_fst {b : ℕ} (i : Fin b) :
    (blownUpExcepClass i : (R × R) × (Fin b → R)).1 = 0 := by rw [blownUpExcepClass_def]

@[simp, grind =] theorem blownUpExcepClass_snd {b : ℕ} (i : Fin b) :
    (blownUpExcepClass i : (R × R) × (Fin b → R)).2 = Pi.single i 1 := by
  rw [blownUpExcepClass_def]

/-- Canonical class $K_V = -2 C_0 - e_0 f + \sum_{i=1}^b E_i$ of an elliptic ruled surface blown
up at `b` points. -/
def ellipticRuledCanonical (e₀ : R) (b : ℕ) : (R × R) × (Fin b → R) := ((-2, -e₀), fun _ ↦ 1)

theorem ellipticRuledCanonical_def (e₀ : R) (b : ℕ) :
    ellipticRuledCanonical e₀ b = ((-2, -e₀), fun _ ↦ 1) := by rw [ellipticRuledCanonical]

@[simp, grind =] theorem ellipticRuledCanonical_fst (e₀ : R) (b : ℕ) :
    (ellipticRuledCanonical e₀ b).1 = (-2, -e₀) := by rw [ellipticRuledCanonical_def]

@[simp, grind =] theorem ellipticRuledCanonical_snd (e₀ : R) (b : ℕ) :
    (ellipticRuledCanonical e₀ b).2 = fun _ ↦ 1 := by rw [ellipticRuledCanonical_def]

/-- Canonical class $K_V = -2 C_0 - (e_0 + 2) f + \sum_{i=1}^b E_i$ of a rational ruled surface
blown up at `b` points. -/
def rationalRuledCanonical (e₀ : R) (b : ℕ) : (R × R) × (Fin b → R) :=
  ((-2, -(e₀ + 2)), fun _ ↦ 1)

theorem rationalRuledCanonical_def (e₀ : R) (b : ℕ) :
    rationalRuledCanonical e₀ b = ((-2, -(e₀ + 2)), fun _ ↦ 1) := by rw [rationalRuledCanonical]

@[simp, grind =] theorem rationalRuledCanonical_fst (e₀ : R) (b : ℕ) :
    (rationalRuledCanonical e₀ b).1 = (-2, -(e₀ + 2)) := by rw [rationalRuledCanonical_def]

@[simp, grind =] theorem rationalRuledCanonical_snd (e₀ : R) (b : ℕ) :
    (rationalRuledCanonical e₀ b).2 = fun _ ↦ 1 := by rw [rationalRuledCanonical_def]

@[grind =] theorem blownUpRuledForm_excep_right (e₀ : R) {b : ℕ}
    (x : (R × R) × (Fin b → R)) (i : Fin b) :
    blownUpRuledForm e₀ b x (blownUpExcepClass i) = -x.2 i := by
  simp only [blownUpRuledForm_apply, blownUpExcepClass_fst, blownUpExcepClass_snd,
    ProjectiveBundle.ruledIntersectBilinForm_apply, Prod.fst_zero, Prod.snd_zero, mul_zero,
    add_zero, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The blown-up ruled surface intersection form `blownUpRuledForm e₀ b` is nondegenerate over
every commutative ring `R`. -/
theorem blownUpRuledForm_nondegenerate (e₀ : R) (b : ℕ) :
    (blownUpRuledForm e₀ b).Nondegenerate := by
  refine (blownUpRuledForm_isSymm e₀ b).isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ ?_
  have hx1 : x.1 = 0 :=
    (ProjectiveBundle.nondegenerate_ruledIntersectBilinForm e₀).1 x.1 fun y ↦ by
      simpa [blownUpRuledForm_apply] using hx (y, 0)
  have hx2 : x.2 = 0 := by
    ext i; have hi := hx (blownUpExcepClass i); rw [blownUpRuledForm_excep_right] at hi
    exact neg_eq_zero.mp hi
  exact Prod.ext hx1 hx2

@[grind =] theorem blownUpRuledForm_section_self (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b blownUpSectionClass blownUpSectionClass = -e₀ := by simp

@[grind =] theorem blownUpRuledForm_section_fibre (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b blownUpSectionClass blownUpFibreClass = 1 := by simp

@[grind =] theorem blownUpRuledForm_fibre_self (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b blownUpFibreClass blownUpFibreClass = 0 := by simp

@[grind =] theorem blownUpRuledForm_excep_self (e₀ : R) {b : ℕ} (i : Fin b) :
    blownUpRuledForm e₀ b (blownUpExcepClass i) (blownUpExcepClass i) = -1 := by
  rw [blownUpRuledForm_excep_right]; simp

/-- Distinct exceptional divisors are orthogonal: $E_i \cdot E_j = 0$ for $i \ne j$. -/
theorem blownUpRuledForm_excep_ne (e₀ : R) {b : ℕ} {i j : Fin b} (hij : i ≠ j) :
    blownUpRuledForm e₀ b (blownUpExcepClass i) (blownUpExcepClass j) = 0 := by
  rw [blownUpRuledForm_excep_right]; simp [Pi.single_eq_of_ne hij.symm]

@[grind =] theorem blownUpRuledForm_section_excep (e₀ : R) {b : ℕ} (i : Fin b) :
    blownUpRuledForm e₀ b blownUpSectionClass (blownUpExcepClass i) = 0 := by simp

@[grind =] theorem blownUpRuledForm_fibre_excep (e₀ : R) {b : ℕ} (i : Fin b) :
    blownUpRuledForm e₀ b blownUpFibreClass (blownUpExcepClass i) = 0 := by simp

@[grind =] theorem blownUpRuledForm_fibre_right (e₀ : R) (b : ℕ) (H : (R × R) × (Fin b → R)) :
    blownUpRuledForm e₀ b H blownUpFibreClass = H.1.1 := by simp

/-- Canonical self-intersection on a $b$-point blowup of an elliptic ruled surface:
$K_V^2 = -b$. -/
@[grind =] theorem blownUpRuledForm_ellipticCanonical_self (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (ellipticRuledCanonical e₀ b) (ellipticRuledCanonical e₀ b) =
      -(b : R) := by
  rw [ellipticRuledCanonical_def, blownUpRuledForm_self_eq]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Canonical pairing with the fibre on a blown-up elliptic ruled surface: $K_V \cdot f = -2$. -/
@[grind =] theorem blownUpRuledForm_ellipticCanonical_fibre (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (ellipticRuledCanonical e₀ b) blownUpFibreClass = -2 := by simp

/-- Canonical pairing with each exceptional curve on a blown-up elliptic ruled surface:
$K_V \cdot E_i = -1$. -/
@[grind =] theorem blownUpRuledForm_ellipticCanonical_excep (e₀ : R) {b : ℕ} (i : Fin b) :
    blownUpRuledForm e₀ b (ellipticRuledCanonical e₀ b) (blownUpExcepClass i) = -1 := by
  rw [blownUpRuledForm_excep_right]; simp

/-- Canonical pairing with the minimal section on a blown-up elliptic ruled surface:
$K_V \cdot C_0 = e_0$. -/
@[grind =] theorem blownUpRuledForm_ellipticCanonical_section (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (ellipticRuledCanonical e₀ b) blownUpSectionClass = e₀ := by
  simp only [blownUpRuledForm_apply, ellipticRuledCanonical_fst, ellipticRuledCanonical_snd,
    blownUpSectionClass_fst, blownUpSectionClass_snd,
    ProjectiveBundle.ruledIntersectBilinForm_apply, ProjectiveBundle.ruledSectionClass_fst,
    ProjectiveBundle.ruledSectionClass_snd, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    sub_zero]; ring

/-- Genus-$1$ adjunction for the minimal section on a blown-up elliptic ruled surface:
$(K_V + C_0) \cdot C_0 = 0$. -/
theorem blownUpRuledForm_ellipticCanonical_adjunction_section (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (ellipticRuledCanonical e₀ b + blownUpSectionClass)
      blownUpSectionClass = 0 := by
  simp only [map_add, LinearMap.add_apply, blownUpRuledForm_ellipticCanonical_section,
    blownUpRuledForm_section_self, add_neg_cancel]

/-- Each exceptional curve $E_i$ is a Castelnuovo $(-1)$-class on a blown-up elliptic ruled
surface. -/
theorem isMinusOneClass_blownUpExcepClass_elliptic (e₀ : R) {b : ℕ} (i : Fin b) :
    (blownUpRuledForm e₀ b).IsMinusOneClass (ellipticRuledCanonical e₀ b)
      (blownUpExcepClass i) :=
  LinearMap.BilinForm.isMinusOneClass_iff.mpr
    ⟨blownUpRuledForm_excep_self e₀ i, blownUpRuledForm_ellipticCanonical_excep e₀ i⟩

/-- Canonical self-intersection on a $b$-point blowup of a rational ruled surface:
$K_V^2 = 8 - b$. -/
@[grind =] theorem blownUpRuledForm_rationalCanonical_self (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (rationalRuledCanonical e₀ b) (rationalRuledCanonical e₀ b) =
      8 - (b : R) := by
  rw [rationalRuledCanonical_def, blownUpRuledForm_self_eq]
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

@[grind =] theorem blownUpRuledForm_rationalCanonical_fibre (e₀ : R) (b : ℕ) :
    blownUpRuledForm e₀ b (rationalRuledCanonical e₀ b) blownUpFibreClass = -2 := by simp

@[grind =] theorem blownUpRuledForm_rationalCanonical_excep (e₀ : R) {b : ℕ} (i : Fin b) :
    blownUpRuledForm e₀ b (rationalRuledCanonical e₀ b) (blownUpExcepClass i) = -1 := by
  rw [blownUpRuledForm_excep_right]; simp

/-- Each exceptional curve $E_i$ is a Castelnuovo $(-1)$-class on a blown-up rational ruled
surface. -/
theorem isMinusOneClass_blownUpExcepClass_rational (e₀ : R) {b : ℕ} (i : Fin b) :
    (blownUpRuledForm e₀ b).IsMinusOneClass (rationalRuledCanonical e₀ b)
      (blownUpExcepClass i) :=
  LinearMap.BilinForm.isMinusOneClass_iff.mpr
    ⟨blownUpRuledForm_excep_self e₀ i, blownUpRuledForm_rationalCanonical_excep e₀ i⟩

/-- **Disjoint anticanonical section identity**: on a $b$-point blowup of an elliptic ruled surface,
if $D' + D'' = -K_V$ and $D' \cdot D'' = 0$, then $(D')^2 + (D'')^2 = -b$. -/
theorem blownUpRuledForm_disjoint_anticanonical_sections (e₀ : R) (b : ℕ)
    {D' D'' : (R × R) × (Fin b → R)}
    (hsum : D' + D'' = -ellipticRuledCanonical e₀ b)
    (hdisj : blownUpRuledForm e₀ b D' D'' = 0) :
    blownUpRuledForm e₀ b D' D' + blownUpRuledForm e₀ b D'' D'' = -(b : R) := by
  have hsymm := blownUpRuledForm_isSymm e₀ b
  have hsq : blownUpRuledForm e₀ b (D' + D'') (D' + D'') = -(b : R) := by
    rw [hsum]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, blownUpRuledForm_ellipticCanonical_self]
  simp only [map_add, LinearMap.add_apply, hsymm.eq D'' D', hdisj] at hsq
  linear_combination hsq

end BlownUpRuledLattice

section OrderedRuledLattice

/-- General Hodge-index consequence on any bilinear form satisfying `B.HasHodgeIndexAt h`: any
vector `x` orthogonal to `h` satisfies `B x x ≤ 0` and `B x x = 0 ↔ x = 0`. -/
theorem selfInt_nonpos_of_hasHodgeIndexAt_of_orth {R N : Type*}
    [CommSemiring R] [PartialOrder R] [AddCommMonoid N] [Module R N]
    {B : LinearMap.BilinForm R N} {h x : N}
    (hH : B.HasHodgeIndexAt h) (hox : B h x = 0) :
    B x x ≤ 0 ∧ (B x x = 0 ↔ x = 0) :=
  have hmem : x ∈ B.primitiveSubmodule h := LinearMap.BilinForm.mem_primitiveSubmodule_iff.mpr hox
  ⟨hH.nonpos_of_mem hmem, ⟨hH.eq_zero_of_mem_of_norm_eq_zero hmem, fun hx ↦ by simp [hx]⟩⟩

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ordered consequence of `blownUpRuledForm_disjoint_anticanonical_sections`: if
$D' + D'' = -K_V$ and $D' \cdot D'' = 0$, then $(D')^2 + (D'')^2 \le 0$; at least one has
nonpositive self-intersection, and $(D')^2 > 0$ forces $(D'')^2 < 0$. -/
theorem blownUpRuledForm_disjoint_anticanonical_sections_neg_of_pos (e₀ : R) (b : ℕ)
    {D' D'' : (R × R) × (Fin b → R)}
    (hsum : D' + D'' = -ellipticRuledCanonical e₀ b)
    (hdisj : blownUpRuledForm e₀ b D' D'' = 0) :
    blownUpRuledForm e₀ b D' D' + blownUpRuledForm e₀ b D'' D'' ≤ 0 ∧
      (blownUpRuledForm e₀ b D' D' ≤ 0 ∨ blownUpRuledForm e₀ b D'' D'' ≤ 0) ∧
      (0 < blownUpRuledForm e₀ b D' D' → blownUpRuledForm e₀ b D'' D'' < 0) := by
  have h := blownUpRuledForm_disjoint_anticanonical_sections e₀ b hsum hdisj
  have hb : (0 : R) ≤ (b : R) := Nat.cast_nonneg b
  refine ⟨by linarith, ?_, fun hpos ↦ by linarith⟩
  by_cases h1 : blownUpRuledForm e₀ b D' D' ≤ 0
  · exact Or.inl h1
  · exact Or.inr (by linarith)

/-- **Hodge Index Condition on a blown-up ruled surface**: over any strictly ordered commutative
ring `R` (including $\mathbb{Z}$, $\mathbb{Q}$, and $\mathbb{R}$), the ample test class
$h = C_0 + (\max(e_0, 0) + 1) f$ satisfies `LinearMap.BilinForm.HasHodgeIndexAt` for
`blownUpRuledForm e₀ b`. -/
theorem blownUpRuledForm_hasHodgeIndexAt (e₀ : R) (b : ℕ) :
    (blownUpRuledForm e₀ b).HasHodgeIndexAt
      (blownUpSectionClass + (max e₀ 0 + 1) • blownUpFibreClass) := by
  set c : R := max e₀ 0 + 1
  have h2c : 0 < 2 * c - e₀ := by
    have : (0 : R) ≤ max e₀ 0 := le_max_right e₀ 0
    have : e₀ ≤ max e₀ 0 := le_max_left e₀ 0; linarith
  rw [LinearMap.BilinForm.hasHodgeIndexAt_iff]
  refine ⟨?_, fun ⟨⟨a, d⟩, m⟩ hv ↦ ?_⟩
  · have hh : blownUpRuledForm e₀ b (blownUpSectionClass + c • blownUpFibreClass)
        (blownUpSectionClass + c • blownUpFibreClass) = 2 * c - e₀ := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        blownUpRuledForm_section_self, blownUpRuledForm_section_fibre,
        (blownUpRuledForm_isSymm e₀ b).eq blownUpFibreClass, blownUpRuledForm_fibre_self]; ring
    rw [hh]; exact h2c
  · have hv0 : -e₀ * a + d + c * a = 0 := by
      simpa using LinearMap.BilinForm.mem_primitiveSubmodule_iff.mp hv
    have hd : d = -(c - e₀) * a := by linarith
    have hnorm : blownUpRuledForm e₀ b ((a, d), m) ((a, d), m) =
        -((2 * c - e₀) * a ^ 2 + ∑ i : Fin b, (m i) ^ 2) := by
      rw [blownUpRuledForm_self_eq, hd]; ring
    have hsum_nonneg : 0 ≤ ∑ i : Fin b, (m i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (m i)
    have hterm_nonneg : 0 ≤ (2 * c - e₀) * a ^ 2 := mul_nonneg h2c.le (sq_nonneg a)
    refine ⟨by rw [hnorm]; linarith, fun h0 ↦ ?_⟩
    rw [hnorm, neg_eq_zero] at h0
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp
      ((mul_eq_zero.mp (by linarith : (2 * c - e₀) * a ^ 2 = 0)).resolve_left h2c.ne')
    have hd0 : d = 0 := by rw [hd, ha, mul_zero]
    have hm : m = 0 := by
      ext i; exact (pow_eq_zero_iff two_ne_zero).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (m j))).mp
          (by linarith : ∑ j : Fin b, (m j) ^ 2 = 0) i (Finset.mem_univ i))
    rw [ha, hd0, hm]; rfl

/-- **Effective fibre-degree quadratic identity and positivity bound**: for any class
$H = ((a, c), m)$ on a blown-up ruled surface with $H^2 > 0$, we have
$H^2 = a(2c - a e_0) - \sum_i m_i^2$, $\sum_i m_i^2 < a(2c - a e_0)$, and $H \cdot f = a \ne 0$. -/
theorem blownUpRuledForm_effective_fibre_bound (e₀ : R) (b : ℕ)
    {H : (R × R) × (Fin b → R)} (hH : 0 < blownUpRuledForm e₀ b H H) :
    blownUpRuledForm e₀ b H H =
        H.1.1 * (2 * H.1.2 - H.1.1 * e₀) - ∑ i : Fin b, (H.2 i) ^ 2 ∧
      ∑ i : Fin b, (H.2 i) ^ 2 < H.1.1 * (2 * H.1.2 - H.1.1 * e₀) ∧
      blownUpRuledForm e₀ b H blownUpFibreClass ≠ 0 := by
  rcases H with ⟨⟨a, c⟩, m⟩
  have hq := blownUpRuledForm_self_eq e₀ b a c m
  refine ⟨hq, by linarith, fun ha ↦ ?_⟩
  rw [blownUpRuledForm_fibre_right] at ha; dsimp only at ha
  have hsum_nonneg : 0 ≤ ∑ i : Fin b, (m i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (m i)
  rw [hq, ha, zero_mul, zero_sub] at hH; linarith

end OrderedRuledLattice

/-! ### Part 4: $A_n$ Chain Intersection Matrix Negative-Definiteness -/

section ChainAIntersectionMatrix

/-- The $n \times n$ rational $A_n$ chain intersection matrix, with $-2$ on the diagonal, $1$ on
adjacent pairs $|i - j| = 1$, and $0$ elsewhere. -/
def chainAIntersectionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j ↦
    if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

theorem chainAIntersectionMatrix_def (n : ℕ) :
    chainAIntersectionMatrix n =
      Matrix.of fun i j ↦
        if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  rw [chainAIntersectionMatrix]

@[simp, grind =] theorem chainAIntersectionMatrix_diag (n : ℕ) (i : Fin n) :
    chainAIntersectionMatrix n i i = -2 := by simp [chainAIntersectionMatrix]

/-- Adjacent super-diagonal entries `i.val + 1 = j.val` of `chainAIntersectionMatrix n` equal `1`.
-/
theorem chainAIntersectionMatrix_of_add_one_eq {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    chainAIntersectionMatrix n i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by omega
  simp [chainAIntersectionMatrix, hne, h]

/-- Adjacent sub-diagonal entries `j.val + 1 = i.val` of `chainAIntersectionMatrix n` equal `1`. -/
theorem chainAIntersectionMatrix_of_eq_add_one {n : ℕ} {i j : Fin n} (h : j.val + 1 = i.val) :
    chainAIntersectionMatrix n i j = 1 := by
  have hne : i ≠ j := fun heq ↦ by omega
  simp [chainAIntersectionMatrix, hne, h]

/-- Non-adjacent distinct entries of `chainAIntersectionMatrix n` equal `0`. -/
theorem chainAIntersectionMatrix_of_not_adj {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    chainAIntersectionMatrix n i j = 0 := by simp [chainAIntersectionMatrix, hne, h1, h2]

/-- The $A_n$ chain intersection matrix is symmetric for every `n : ℕ`. -/
theorem isSymm_chainAIntersectionMatrix (n : ℕ) : (chainAIntersectionMatrix n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [chainAIntersectionMatrix, Matrix.of_apply, hij, hji, ↓reduceIte, or_comm]

/-- The $A_n$ chain intersection matrix is off-diagonally nonnegative for every `n : ℕ`. -/
theorem isOffDiagNonneg_chainAIntersectionMatrix (n : ℕ) :
    (chainAIntersectionMatrix n).IsOffDiagNonneg := by
  intro i j hij; simp only [chainAIntersectionMatrix, Matrix.of_apply, hij, ↓reduceIte]
  split_ifs <;> norm_num

/-- Every pair of vertices in the $A_n$ chain is intersection-connected in `Set.univ`. -/
theorem intersectionConnectedIn_chainAIntersectionMatrix (n : ℕ) (i j : Fin n) :
    (chainAIntersectionMatrix n).IntersectionConnectedIn Set.univ i j := by
  have hadj : ∀ {u v : Fin n}, (u.val + 1 = v.val ∨ v.val + 1 = u.val) →
      (chainAIntersectionMatrix n).IntersectionConnectedIn Set.univ u v := fun {u v} huv ↦
    ⟨Set.mem_univ _, Set.mem_univ _, Relation.ReflTransGen.single ⟨Set.mem_univ _, Set.mem_univ _,
      fun h ↦ by omega, by
        rcases huv with h | h
        · rw [chainAIntersectionMatrix_of_add_one_eq h]; norm_num
        · rw [chainAIntersectionMatrix_of_eq_add_one h]; norm_num⟩⟩
  have h0_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hto0 : ∀ a : Fin n,
      (chainAIntersectionMatrix n).IntersectionConnectedIn Set.univ a ⟨0, h0_pos⟩ := by
    intro ⟨a, ha⟩; induction a with
    | zero => exact Matrix.IntersectionConnectedIn.refl _ (Set.mem_univ _)
    | succ k ih => exact (hadj (Or.inr rfl)).trans (ih (by omega))
  have hfrom0 : ∀ b : Fin n,
      (chainAIntersectionMatrix n).IntersectionConnectedIn Set.univ ⟨0, h0_pos⟩ b := by
    intro ⟨b, hb⟩; induction b with
    | zero => exact Matrix.IntersectionConnectedIn.refl _ (Set.mem_univ _)
    | succ k ih => exact (ih (by omega)).trans (hadj (Or.inl rfl))
  exact (hto0 i).trans (hfrom0 j)

private lemma chainA_castSucc_castSucc (m : ℕ) (i j : Fin (m + 1)) :
    chainAIntersectionMatrix (m + 2) i.castSucc j.castSucc =
      chainAIntersectionMatrix (m + 1) i j := by
  simp only [chainAIntersectionMatrix, Matrix.of_apply, Fin.castSucc_inj, Fin.val_castSucc]

private lemma chainA_castSucc_last (m : ℕ) (i : Fin (m + 1)) :
    chainAIntersectionMatrix (m + 2) i.castSucc (Fin.last (m + 1)) =
      if i = Fin.last m then 1 else 0 := by
  have hne : i.castSucc ≠ Fin.last (m + 1) := by
    intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at hv; omega
  by_cases hi : i = Fin.last m
  · subst hi; simp only [↓reduceIte]; exact chainAIntersectionMatrix_of_add_one_eq (by simp)
  · simp only [hi, ↓reduceIte]
    refine chainAIntersectionMatrix_of_not_adj hne ?_
      (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
    simp only [Fin.val_castSucc, Fin.val_last]
    intro h; apply hi; ext; simp only [Fin.val_last]; omega

private lemma sum_chainA_last (m : ℕ) (g : Fin (m + 1) → ℚ) :
    (∑ i : Fin (m + 1), g i * chainAIntersectionMatrix (m + 2) i.castSucc (Fin.last (m + 1))) =
      g (Fin.last m) := by
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [chainA_castSucc_last]; simp
  · intro i _ hi; rw [chainA_castSucc_last]; simp [hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma neg_sum_chainA_eq : ∀ (m : ℕ) (f : Fin (m + 1) → ℚ),
    -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        f i * chainAIntersectionMatrix (m + 1) i j * f j) =
      f 0 ^ 2 + ∑ k : Fin m, (f k.castSucc - f k.succ) ^ 2 + f (Fin.last m) ^ 2
  | 0, f => by
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, chainAIntersectionMatrix_diag,
      Fin.last_zero]; ring
  | m + 1, f => by
    have ih := neg_sum_chainA_eq m (fun i ↦ f i.castSucc)
    have hinner (i : Fin (m + 1)) :
        (∑ j : Fin (m + 2), f i.castSucc * chainAIntersectionMatrix (m + 2) i.castSucc j * f j) =
          (∑ j : Fin (m + 1), f i.castSucc * chainAIntersectionMatrix (m + 1) i j * f j.castSucc) +
          (f i.castSucc * f (Fin.last (m + 1))) *
            chainAIntersectionMatrix (m + 2) i.castSucc (Fin.last (m + 1)) := by
      rw [Fin.sum_univ_castSucc]; simp_rw [chainA_castSucc_castSucc]; ring
    have hlast :
        (∑ j : Fin (m + 2),
            f (Fin.last (m + 1)) * chainAIntersectionMatrix (m + 2) (Fin.last (m + 1)) j * f j) =
          f (Fin.last (m + 1)) * f (Fin.last m).castSucc - 2 * f (Fin.last (m + 1)) ^ 2 := by
      rw [Fin.sum_univ_castSucc, chainAIntersectionMatrix_diag]
      have hrow :
          (∑ j : Fin (m + 1), f (Fin.last (m + 1)) *
              chainAIntersectionMatrix (m + 2) (Fin.last (m + 1)) j.castSucc * f j.castSucc) =
            ∑ j : Fin (m + 1), (f (Fin.last (m + 1)) * f j.castSucc) *
              chainAIntersectionMatrix (m + 2) j.castSucc (Fin.last (m + 1)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [(isSymm_chainAIntersectionMatrix (m + 2)).apply]; ring
      rw [hrow, sum_chainA_last]; ring
    have hsplit :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            f i * chainAIntersectionMatrix (m + 2) i j * f j) =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            f i.castSucc * chainAIntersectionMatrix (m + 1) i j * f j.castSucc) +
          2 * f (Fin.last m).castSucc * f (Fin.last (m + 1)) -
          2 * f (Fin.last (m + 1)) ^ 2 := by
      rw [Fin.sum_univ_castSucc]; simp_rw [hinner, Finset.sum_add_distrib]
      rw [sum_chainA_last, hlast]; ring
    have hsum_step :
        (∑ k : Fin (m + 1), (f k.castSucc - f k.succ) ^ 2) =
          (∑ k : Fin m, (f k.castSucc.castSucc - f k.succ.castSucc) ^ 2) +
          (f (Fin.last m).castSucc - f (Fin.last (m + 1))) ^ 2 := by
      rw [Fin.sum_univ_castSucc]; rfl
    have h0 : f (0 : Fin (m + 1)).castSucc = f 0 := rfl
    rw [hsplit, hsum_step]; rw [h0] at ih; linarith

/-- **Exact sum-of-squares identity for the $A_{m+1}$ chain intersection form**:
$-\langle x, x \rangle_{A_{m+1}} = x_0^2 + \sum_{k=0}^{m-1} (x_k - x_{k+1})^2 + x_m^2$. -/
theorem neg_finsuppBilin_chainAIntersectionMatrix_self (m : ℕ) (x : Fin (m + 1) →₀ ℚ) :
    -(chainAIntersectionMatrix (m + 1)).finsuppBilin x x =
      x 0 ^ 2 + ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 + x (Fin.last m) ^ 2 := by
  have heq : (chainAIntersectionMatrix (m + 1)).finsuppBilin x x =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        x i * chainAIntersectionMatrix (m + 1) i j * x j := by
    rw [Matrix.finsuppBilin_apply, Finsupp.sum_fintype _ _ (by intro; simp)]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (by intro; simp)
  rw [heq]; exact neg_sum_chainA_eq m (fun i ↦ x i)

/-- **Negative definiteness of the $A_n$ chain intersection matrix**: for every $n \in \mathbb{N}$,
`chainAIntersectionMatrix n` is globally negative definite (`Matrix.IsNegDefOn _ ⊤`). -/
theorem isNegDefOn_chainAIntersectionMatrix (n : ℕ) :
    (chainAIntersectionMatrix n).IsNegDefOn ⊤ := by
  refine ⟨fun i _ j _ ↦ (isSymm_chainAIntersectionMatrix n).apply j i, fun x _ hx ↦ ?_⟩
  cases n with
  | zero => exact (hx (Finsupp.ext fun i ↦ Fin.elim0 i)).elim
  | succ m =>
    have hneg := neg_finsuppBilin_chainAIntersectionMatrix_self m x
    have hmid_nonneg : 0 ≤ ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hnonneg : 0 ≤ -(chainAIntersectionMatrix (m + 1)).finsuppBilin x x := by
      rw [hneg]; linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]
    refine neg_pos.mp (lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_)
    have hx0 : x 0 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))])
    have hmid0 : ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 = 0 := by
      linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]
    have hstep : ∀ k : Fin m, x k.castSucc = x k.succ := fun k ↦ sub_eq_zero.mp
      ((pow_eq_zero_iff two_ne_zero).mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sq_nonneg _)).mp hmid0 k (Finset.mem_univ k)))
    ext i; simp only [Finsupp.coe_zero, Pi.zero_apply]
    refine Fin.induction hx0 (fun k hk ↦ ?_) i; rw [← hstep k, hk]

/-- For every `n : ℕ`, `chainAIntersectionMatrix n` is invertible in `Matrix (Fin n) (Fin n) ℚ`. -/
theorem isUnit_chainAIntersectionMatrix (n : ℕ) : IsUnit (chainAIntersectionMatrix n) :=
  (isNegDefOn_chainAIntersectionMatrix n).isUnit

/-- For every `n : ℕ`, `chainAIntersectionMatrix n` has nonzero determinant. -/
theorem det_chainAIntersectionMatrix_ne_zero (n : ℕ) : (chainAIntersectionMatrix n).det ≠ 0 :=
  (isNegDefOn_chainAIntersectionMatrix n).det_ne_zero

/-- By Kollár–Mori inverse nonpositivity and chain connectedness, every entry of the inverse
`(chainAIntersectionMatrix n)⁻¹` is strictly negative. -/
theorem inv_chainAIntersectionMatrix_apply_neg (n : ℕ) (i j : Fin n) :
    (chainAIntersectionMatrix n)⁻¹ i j < 0 :=
  (isNegDefOn_chainAIntersectionMatrix n).inv_apply_neg_of_intersectionConnectedIn
    (isOffDiagNonneg_chainAIntersectionMatrix n)
    (intersectionConnectedIn_chainAIntersectionMatrix n i j)

end ChainAIntersectionMatrix

end PaperLib.AlgebraicGeometry.K3Degeneration
