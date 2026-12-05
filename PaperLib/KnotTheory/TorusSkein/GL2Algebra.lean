module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Queffelec–Wedrich $\mathfrak{gl}_2$-Skein Algebra of the Torus

This module formalizes the Queffelec–Wedrich $\mathfrak{gl}_2$-skein algebra $G_t(\mathbb{T})$ of
the thickened two-torus over an arbitrary commutative ring $R$ at a unit $t \in R^\times$
(Queffelec–Wedrich, *Quantum Topology* 12 (2021), 129–209).

The algebra is constructed as the free $R$-module on the canonical positive-slope $T$-basis
$\{\wedge^{(r, s)}\} \cup \{(m, n)_T \cdot \wedge^{(r, s)} \mid (m, n) > 0\}$, equipped with its
associative unital $R$-algebra structure governed by the five Queffelec–Wedrich relations, its
universal property for $R$-algebra homomorphisms, the $\mathrm{SL}_2(\mathbb{Z})$ mapping class
group action by $R$-algebra automorphisms, the $\det = -1$ anti-automorphism action, and the
Chebyshev recursion for collinear $T$-basis curves.

## Main declarations

- `KnotTheory.IsPositiveSlope`, `KnotTheory.GL2TorusBasis`, `KnotTheory.GL2TorusSkein`,
  `KnotTheory.GL2TorusSkein.ofFinsupp`, `KnotTheory.GL2TorusSkein.basis`,
  `KnotTheory.GL2TorusSkein.wedge`, `KnotTheory.GL2TorusSkein.curveWedge`,
  `KnotTheory.GL2TorusSkein.curve`, `KnotTheory.GL2TorusSkein.liftLinear`,
  `KnotTheory.GL2TorusSkein.linearMap_ext`, `KnotTheory.GL2TorusSkein.linearMap_ext_generators`,
  `KnotTheory.GL2TorusSkein.instNontrivial`
- `KnotTheory.GL2TorusSkein.mulBilin`, `KnotTheory.GL2TorusSkein.mulBilin_assoc`,
  `KnotTheory.GL2TorusSkein.instRing`, `KnotTheory.GL2TorusSkein.instAlgebra`,
  `KnotTheory.GL2TorusSkein.curve_mul_curve`, `KnotTheory.GL2TorusSkein.curve_mul_wedge`,
  `KnotTheory.GL2TorusSkein.wedge_mul_curve`, `KnotTheory.GL2TorusSkein.curve_mul_wedge_neg`,
  `KnotTheory.GL2TorusSkein.wedge_mul_wedge`, `KnotTheory.GL2TorusSkein.curve_zero_zero_eq`,
  `KnotTheory.GL2TorusSkein.wedge_zero_zero`,
  `KnotTheory.GL2TorusSkein.curveWedge_eq_curve_mul_wedge`,
  `KnotTheory.GL2TorusSkein.wedge_isUnit`
- `KnotTheory.GL2TorusSkein.algHom_ext`, `KnotTheory.GL2TorusSkein.liftAlgHom`,
  `KnotTheory.GL2TorusSkein.sl2AlgHom`, `KnotTheory.GL2TorusSkein.sl2Act`,
  `KnotTheory.GL2TorusSkein.antiAlgHom`, `KnotTheory.GL2TorusSkein.antiAct`,
  `KnotTheory.GL2TorusSkein.antiMap`, `KnotTheory.GL2TorusSkein.antiMapLinear`
- `KnotTheory.GL2TorusSkein.stdCurve`, `KnotTheory.GL2TorusSkein.curve_two_smul`,
  `KnotTheory.GL2TorusSkein.curve_add_two_smul`, `KnotTheory.GL2TorusSkein.curve_succ_mul`,
  `KnotTheory.GL2TorusSkein.curve_comm_wedge_self`, `KnotTheory.GL2TorusSkein.curve_smul_comm`
-/

public section

namespace KnotTheory

/-! ### 1. Carrier and Canonical $T$-Basis -/

section Carrier

/-- Lexicographic positivity predicate on $\mathbb{Z}^2$: a slope $(m, n)$ is positive if $m > 0$,
or $m = 0$ and $n > 0$. -/
@[expose] def IsPositiveSlope (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)

/-- Definitional formula for `KnotTheory.IsPositiveSlope`. -/
theorem isPositiveSlope_def (p : ℤ × ℤ) :
    IsPositiveSlope p = (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)) := rfl

@[simp, grind =] theorem isPositiveSlope_iff (m n : ℤ) :
    IsPositiveSlope (m, n) ↔ 0 < m ∨ (m = 0 ∧ 0 < n) := Iff.rfl

/-- Decidability of `IsPositiveSlope`. -/
instance instDecidablePredIsPositiveSlope : DecidablePred IsPositiveSlope :=
  fun p ↦ inferInstanceAs (Decidable (0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)))

/-- The zero pair `(0, 0)` does not have positive slope. -/
theorem not_isPositiveSlope_zero : ¬ IsPositiveSlope (0, 0) := by simp [IsPositiveSlope]

/-- Any positive slope is nonzero. -/
theorem isPositiveSlope_ne_zero {p : ℤ × ℤ} (hp : IsPositiveSlope p) : p ≠ (0, 0) := by
  rintro rfl; exact not_isPositiveSlope_zero hp

/-- Negating a nonzero slope flips `IsPositiveSlope`. -/
theorem isPositiveSlope_neg_iff {m n : ℤ} (h : ¬ (m = 0 ∧ n = 0)) :
    IsPositiveSlope (-m, -n) ↔ ¬ IsPositiveSlope (m, n) := by
  simp only [isPositiveSlope_iff]; omega

/-- Index type for the canonical Queffelec–Wedrich $T$-basis of $G_t(\mathbb{T})$.
`Sum.inl (r, s)` indexes $\wedge^{(r, s)}$, and `Sum.inr (⟨(m, n), _⟩, (r, s))` indexes
$(m, n)_T \cdot \wedge^{(r, s)}$ for a positive slope $(m, n)$. -/
abbrev GL2TorusBasis : Type :=
  (ℤ × ℤ) ⊕ ({p : ℤ × ℤ // IsPositiveSlope p} × (ℤ × ℤ))

/-- The Queffelec–Wedrich $\mathfrak{gl}_2$-skein algebra $G_t(\mathbb{T})$ of the thickened
two-torus over a commutative ring `R` at a unit `t : Rˣ`, realized as the free `R`-module on
`GL2TorusBasis`. -/
@[ext]
structure GL2TorusSkein (R : Type*) [CommRing R] (_t : Rˣ) where
  /-- Underlying coordinate representation in `GL2TorusBasis →₀ R`. -/
  toFinsupp : GL2TorusBasis →₀ R

end Carrier

namespace GL2TorusSkein

section ModuleStructure
variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Zero element of `GL2TorusSkein R t`. -/
noncomputable instance instZero : Zero (GL2TorusSkein R t) := ⟨⟨0⟩⟩

/-- Addition on `GL2TorusSkein R t`. -/
noncomputable instance instAdd : Add (GL2TorusSkein R t) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Negation on `GL2TorusSkein R t`. -/
noncomputable instance instNeg : Neg (GL2TorusSkein R t) := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Subtraction on `GL2TorusSkein R t`. -/
noncomputable instance instSub : Sub (GL2TorusSkein R t) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

/-- Scalar multiplication on `GL2TorusSkein R t` inherited from `GL2TorusBasis →₀ R`. -/
noncomputable instance instSMul {S : Type*} [SMul S (GL2TorusBasis →₀ R)] :
    SMul S (GL2TorusSkein R t) := ⟨fun s x ↦ ⟨s • x.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : GL2TorusSkein R t).toFinsupp = 0 := rfl

@[simp, grind =] theorem toFinsupp_add (x y : GL2TorusSkein R t) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_neg (x : GL2TorusSkein R t) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_sub (x y : GL2TorusSkein R t) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =] theorem toFinsupp_smul {S : Type*} [SMul S (GL2TorusBasis →₀ R)]
    (s : S) (x : GL2TorusSkein R t) : (s • x).toFinsupp = s • x.toFinsupp := rfl

/-- Additive abelian group structure on `GL2TorusSkein R t`. -/
noncomputable instance instAddCommGroup : AddCommGroup (GL2TorusSkein R t) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ ↦ GL2TorusSkein.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `GL2TorusSkein R t`. -/
noncomputable instance instModule : Module R (GL2TorusSkein R t) :=
  Function.Injective.module R ⟨⟨toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ GL2TorusSkein.ext) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear isomorphism `(GL2TorusBasis →₀ R) ≃ₗ[R] GL2TorusSkein R t`. -/
noncomputable def ofFinsupp : (GL2TorusBasis →₀ R) ≃ₗ[R] GL2TorusSkein R t :=
  ⟨⟨⟨fun f ↦ ⟨f⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `GL2TorusSkein.ofFinsupp`. -/
theorem ofFinsupp_def (f : GL2TorusBasis →₀ R) : ofFinsupp R t f = ⟨f⟩ := by rfl

@[simp, grind =] theorem toFinsupp_ofFinsupp (f : GL2TorusBasis →₀ R) :
    (ofFinsupp R t f).toFinsupp = f := by rfl

@[simp, grind =] theorem ofFinsupp_symm_apply (x : GL2TorusSkein R t) :
    (ofFinsupp R t).symm x = x.toFinsupp := by rfl

/-- The canonical Queffelec–Wedrich $T$-basis of `GL2TorusSkein R t`. -/
noncomputable def basis : Module.Basis GL2TorusBasis R (GL2TorusSkein R t) :=
  Module.Basis.ofRepr (ofFinsupp R t).symm

/-- Definitional formula for `GL2TorusSkein.basis`. -/
theorem basis_def : basis R t = Module.Basis.ofRepr (ofFinsupp R t).symm := by rfl

@[simp, grind =] theorem basis_apply (b : GL2TorusBasis) :
    basis R t b = ofFinsupp R t (Finsupp.single b (1 : R)) := by simp [basis]

@[simp, grind =] theorem basis_repr (x : GL2TorusSkein R t) :
    (basis R t).repr x = x.toFinsupp := by simp [basis]

/-- The exterior (2-labeled) torus generator $\wedge^{(r, s)} \in G_t(\mathbb{T})$. -/
noncomputable def wedge (r s : ℤ) : GL2TorusSkein R t :=
  ofFinsupp R t (Finsupp.single (Sum.inl (r, s)) (1 : R))

/-- Definitional formula for `GL2TorusSkein.wedge`. -/
theorem wedge_def (r s : ℤ) :
    wedge R t r s = ofFinsupp R t (Finsupp.single (Sum.inl (r, s)) (1 : R)) := by rfl

@[simp, grind =] theorem toFinsupp_wedge (r s : ℤ) :
    (wedge R t r s).toFinsupp = Finsupp.single (Sum.inl (r, s)) (1 : R) := by
  rw [wedge_def, toFinsupp_ofFinsupp]

/-- The product element $(m, n)_T \cdot \wedge^{(r, s)} \in G_t(\mathbb{T})$ for arbitrary
integers $m, n, r, s \in \mathbb{Z}$, normalized into the positive-slope $T$-basis. -/
noncomputable def curveWedge (m n r s : ℤ) : GL2TorusSkein R t :=
  if h0 : m = 0 ∧ n = 0 then (2 : R) • wedge R t r s
  else if hpos : IsPositiveSlope (m, n) then
    ofFinsupp R t (Finsupp.single (Sum.inr (⟨(m, n), hpos⟩, (r, s))) (1 : R))
  else
    let p : {p : ℤ × ℤ // IsPositiveSlope p} := ⟨(-m, -n), (isPositiveSlope_neg_iff h0).mpr hpos⟩
    (t ^ (2 * (m * s - n * r)) : Rˣ) •
      ofFinsupp R t (Finsupp.single (Sum.inr (p, (m + r, n + s))) (1 : R))

/-- Value of `curveWedge` at `(0, 0)`: $(0, 0)_T \cdot \wedge^{(r, s)} = 2 \wedge^{(r, s)}$. -/
@[simp, grind =] theorem curveWedge_zero_zero (r s : ℤ) :
    curveWedge R t 0 0 r s = (2 : R) • wedge R t r s := by simp [curveWedge]

/-- Value of `curveWedge` on a positive slope as a canonical basis vector. -/
theorem curveWedge_of_pos {m n : ℤ} (hpos : IsPositiveSlope (m, n)) (r s : ℤ) :
    curveWedge R t m n r s =
      ofFinsupp R t (Finsupp.single (Sum.inr (⟨(m, n), hpos⟩, (r, s))) (1 : R)) := by
  have h0 : ¬ (m = 0 ∧ n = 0) := by rintro ⟨rfl, rfl⟩; exact not_isPositiveSlope_zero hpos
  simp [curveWedge, h0, hpos]

/-- Value of `curveWedge` on a negative slope as a scaled positive-slope basis vector. -/
theorem curveWedge_of_neg {m n : ℤ} (h0 : ¬ (m = 0 ∧ n = 0))
    (hneg : ¬ IsPositiveSlope (m, n)) (r s : ℤ) :
    curveWedge R t m n r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • curveWedge R t (-m) (-n) (m + r) (n + s) := by
  have hpos' : IsPositiveSlope (-m, -n) := (isPositiveSlope_neg_iff h0).mpr hneg
  rw [curveWedge_of_pos R t hpos']; simp [curveWedge, h0, hneg]

/-- Orientation-reversal identity for `curveWedge` on arbitrary integer slopes:
$(m, n)_T \cdot \wedge^{(r, s)} = t^{2(ms - nr)} (-m, -n)_T \cdot \wedge^{(m + r, n + s)}$. -/
theorem curveWedge_eq_smul_neg (m n r s : ℤ) :
    curveWedge R t m n r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • curveWedge R t (-m) (-n) (m + r) (n + s) := by
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0; simp
  · by_cases hpos : IsPositiveSlope (m, n)
    · have h0' : ¬ (-m = 0 ∧ -n = 0) := by omega
      have hneg' : ¬ IsPositiveSlope (-m, -n) := by
        rw [isPositiveSlope_neg_iff h0]; exact not_not.mpr hpos
      rw [curveWedge_of_neg R t h0' hneg', smul_smul, ← zpow_add,
        show 2 * (m * s - n * r) + 2 * (-m * (n + s) - -n * (m + r)) = 0 by ring,
        zpow_zero, one_smul]
      congr 1 <;> ring
    · exact curveWedge_of_neg R t h0 hpos r s

/-- Orientation-reversal identity for `curveWedge` with negated slope on the left-hand side:
$(-m, -n)_T \cdot \wedge^{(r, s)} = t^{2(nr - ms)} (m, n)_T \cdot \wedge^{(r - m, s - n)}$. -/
theorem curveWedge_neg (m n r s : ℤ) :
    curveWedge R t (-m) (-n) r s =
      (t ^ (2 * (n * r - m * s)) : Rˣ) • curveWedge R t m n (r - m) (s - n) := by
  rw [curveWedge_eq_smul_neg R t (-m) (-n) r s,
    show 2 * (-m * s - -n * r) = 2 * (n * r - m * s) by ring,
    neg_neg, neg_neg, show -m + r = r - m by ring, show -n + s = s - n by ring]

/-- The Queffelec–Wedrich $T$-basis curve element $(m, n)_T \in G_t(\mathbb{T})$. -/
noncomputable def curve (m n : ℤ) : GL2TorusSkein R t := curveWedge R t m n 0 0

/-- Definitional formula for `GL2TorusSkein.curve`. -/
theorem curve_def (m n : ℤ) : curve R t m n = curveWedge R t m n 0 0 := by rfl

/-- Degree-zero normalization $(0, 0)_T = 2 \wedge^{(0, 0)}$ in `GL2TorusSkein R t`. -/
theorem curve_zero_zero : curve R t 0 0 = (2 : R) • wedge R t 0 0 :=
  curveWedge_zero_zero R t 0 0

variable {R t} in
/-- Universal `R`-linear map out of `GL2TorusSkein R t` determined on `GL2TorusBasis`. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module R M]
    (f : GL2TorusBasis → M) : GL2TorusSkein R t →ₗ[R] M :=
  Finsupp.linearCombination R f ∘ₗ (ofFinsupp R t).symm.toLinearMap

variable {R t} in
/-- Definitional factorization of `liftLinear`. -/
theorem liftLinear_def {M : Type*} [AddCommMonoid M] [Module R M] (f : GL2TorusBasis → M) :
    liftLinear (R := R) (t := t) f =
      Finsupp.linearCombination R f ∘ₗ (ofFinsupp R t).symm.toLinearMap := by rfl

variable {R t} in
/-- Evaluation of `liftLinear` on a canonical basis element `basis R t b`. -/
@[grind =] theorem liftLinear_basis {M : Type*} [AddCommMonoid M] [Module R M]
    (f : GL2TorusBasis → M) (b : GL2TorusBasis) :
    liftLinear (R := R) (t := t) f (basis R t b) = f b := by simp [liftLinear, basis_apply]

variable {R t} in
@[simp, grind =] theorem liftLinear_wedge {M : Type*} [AddCommMonoid M] [Module R M]
    (f : GL2TorusBasis → M) (r s : ℤ) :
    liftLinear (R := R) (t := t) f (wedge R t r s) = f (Sum.inl (r, s)) := by
  simp [liftLinear, wedge]

variable {R t} in
@[simp, grind =] theorem liftLinear_curveWedge_pos {M : Type*} [AddCommMonoid M] [Module R M]
    (f : GL2TorusBasis → M) {m n : ℤ} (hpos : IsPositiveSlope (m, n)) (r s : ℤ) :
    liftLinear (R := R) (t := t) f (curveWedge R t m n r s) =
      f (Sum.inr (⟨(m, n), hpos⟩, (r, s))) := by
  rw [curveWedge_of_pos R t hpos]; simp [liftLinear]

variable {R t} in
/-- Two `R`-linear maps out of `GL2TorusSkein R t` coincide whenever they agree on every canonical
basis element `basis R t b`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : GL2TorusSkein R t →ₗ[R] M}
    (hb : ∀ b : GL2TorusBasis, f (basis R t b) = g (basis R t b)) : f = g :=
  (basis R t).ext hb

variable {R t} in
/-- Two `R`-linear maps out of `GL2TorusSkein R t` coincide whenever they agree on all exterior
elements `wedge R t r s` and all products `curveWedge R t m n r s`. -/
theorem linearMap_ext_generators {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : GL2TorusSkein R t →ₗ[R] M}
    (hw : ∀ r s : ℤ, f (wedge R t r s) = g (wedge R t r s))
    (hcw : ∀ m n r s : ℤ, f (curveWedge R t m n r s) = g (curveWedge R t m n r s)) : f = g := by
  refine linearMap_ext fun b ↦ ?_
  rcases b with ⟨r, s⟩ | ⟨⟨⟨m, n⟩, hpos⟩, ⟨r, s⟩⟩
  · simpa [basis_apply, wedge] using hw r s
  · simpa [basis_apply, curveWedge_of_pos R t hpos] using hcw m n r s

/-- Over any nontrivial commutative ring `R`, `GL2TorusSkein R t` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (GL2TorusSkein R t) :=
  ⟨⟨wedge R t 0 0, 0, fun h ↦ by
    have h0 := congrArg (fun x : GL2TorusSkein R t ↦ x.toFinsupp (Sum.inl (0, 0))) h
    simp [wedge] at h0⟩⟩

end ModuleStructure

/-! ### 2. Associative `R`-Algebra Structure and Queffelec–Wedrich Relations -/

section AlgebraStructure
variable (R : Type*) [CommRing R] (t : Rˣ)

private noncomputable def mulBasis : GL2TorusBasis → GL2TorusBasis → GL2TorusSkein R t
  | Sum.inl (r, s), Sum.inl (c, d) =>
      (t ^ (2 * (r * d - s * c)) : Rˣ) • wedge R t (r + c) (s + d)
  | Sum.inr (⟨(m, n), _⟩, (r, s)), Sum.inl (c, d) =>
      (t ^ (2 * (r * d - s * c)) : Rˣ) • curveWedge R t m n (r + c) (s + d)
  | Sum.inl (r, s), Sum.inr (⟨(a, b), _⟩, (c, d)) =>
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r)) : Rˣ) •
        curveWedge R t a b (r + c) (s + d)
  | Sum.inr (⟨(m, n), _⟩, (r, s)), Sum.inr (⟨(a, b), _⟩, (c, d)) =>
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r)) : Rˣ) •
        curveWedge R t (m + a) (n + b) (r + c) (s + d) +
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r) +
          2 * (a * (s + d) - b * (r + c))) : Rˣ) •
        curveWedge R t (m - a) (n - b) (a + r + c) (b + s + d)

/-- The `R`-bilinear Queffelec–Wedrich multiplication map on `GL2TorusSkein R t`. -/
noncomputable def mulBilin :
    GL2TorusSkein R t →ₗ[R] GL2TorusSkein R t →ₗ[R] GL2TorusSkein R t :=
  liftLinear (fun b₁ ↦ liftLinear (fun b₂ ↦ mulBasis R t b₁ b₂))

private lemma mulBilin_smul_left (u : Rˣ) (x y : GL2TorusSkein R t) :
    mulBilin R t (u • x) y = u • mulBilin R t x y := by
  rw [Units.smul_def, Units.smul_def, map_smul, LinearMap.smul_apply]

private lemma mulBilin_smul_right (u : Rˣ) (x y : GL2TorusSkein R t) :
    mulBilin R t x (u • y) = u • mulBilin R t x y := by
  rw [Units.smul_def, Units.smul_def, map_smul]

/-- Bilinear product of two exterior generators $\wedge^{(r, s)}$ and $\wedge^{(c, d)}$. -/
theorem mulBilin_wedge_wedge (r s c d : ℤ) :
    mulBilin R t (wedge R t r s) (wedge R t c d) =
      (t ^ (2 * (r * d - s * c)) : Rˣ) • wedge R t (r + c) (s + d) := by
  simp [mulBilin, mulBasis]

/-- Bilinear product of `curveWedge m n r s` with `wedge c d` for arbitrary integers. -/
theorem mulBilin_curveWedge_wedge (m n r s c d : ℤ) :
    mulBilin R t (curveWedge R t m n r s) (wedge R t c d) =
      (t ^ (2 * (r * d - s * c)) : Rˣ) • curveWedge R t m n (r + c) (s + d) := by
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [curveWedge_zero_zero, curveWedge_zero_zero, map_smul, LinearMap.smul_apply,
      mulBilin_wedge_wedge, Units.smul_def, Units.smul_def, smul_comm]
  · by_cases hpos : IsPositiveSlope (m, n)
    · simp [mulBilin, mulBasis, hpos]
    · have hpos' : IsPositiveSlope (-m, -n) := (isPositiveSlope_neg_iff h0).mpr hpos
      rw [curveWedge_of_neg R t h0 hpos, mulBilin_smul_left]
      simp only [mulBilin, liftLinear_curveWedge_pos _ hpos', liftLinear_wedge, mulBasis]
      rw [curveWedge_of_neg R t h0 hpos (r + c) (s + d)]
      simp only [smul_smul, ← zpow_add]
      rw [show 2 * (m * s - n * r) + 2 * ((m + r) * d - (n + s) * c) =
            2 * (r * d - s * c) + 2 * (m * (s + d) - n * (r + c)) by ring]
      congr 2 <;> ring

/-- Bilinear product of `wedge r s` with `curveWedge a b c d` for arbitrary integers. -/
theorem mulBilin_wedge_curveWedge (r s a b c d : ℤ) :
    mulBilin R t (wedge R t r s) (curveWedge R t a b c d) =
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r)) : Rˣ) •
        curveWedge R t a b (r + c) (s + d) := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [curveWedge_zero_zero, curveWedge_zero_zero, map_smul, mulBilin_wedge_wedge,
      Units.smul_def, Units.smul_def, smul_comm,
      show 2 * (r * d - s * c) - 2 * (0 * s - 0 * r) = 2 * (r * d - s * c) by ring]
  · by_cases hpos : IsPositiveSlope (a, b)
    · simp [mulBilin, mulBasis, hpos]
    · have hpos' : IsPositiveSlope (-a, -b) := (isPositiveSlope_neg_iff h0).mpr hpos
      rw [curveWedge_of_neg R t h0 hpos, mulBilin_smul_right]
      simp only [mulBilin, liftLinear_wedge, liftLinear_curveWedge_pos _ hpos', mulBasis]
      rw [curveWedge_of_neg R t h0 hpos (r + c) (s + d)]
      simp only [smul_smul, ← zpow_add]
      rw [show 2 * (a * d - b * c) +
              (2 * (r * (b + d) - s * (a + c)) - 2 * (-a * s - -b * r)) =
            (2 * (r * d - s * c) - 2 * (a * s - b * r)) +
              2 * (a * (s + d) - b * (r + c)) by ring]
      congr 2 <;> ring

private lemma mulBilin_curveWedge_curveWedge_pos {m n : ℤ} (hpos : IsPositiveSlope (m, n))
    (r s a b c d : ℤ) :
    mulBilin R t (curveWedge R t m n r s) (curveWedge R t a b c d) =
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r)) : Rˣ) •
        curveWedge R t (m + a) (n + b) (r + c) (s + d) +
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r) +
          2 * (a * (s + d) - b * (r + c))) : Rˣ) •
        curveWedge R t (m - a) (n - b) (a + r + c) (b + s + d) := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [curveWedge_zero_zero, map_smul, mulBilin_curveWedge_wedge]
    simp only [add_zero, sub_zero, zero_mul, sub_self, mul_zero, zero_add]
    rw [two_smul]
  · by_cases hposa : IsPositiveSlope (a, b)
    · simp [mulBilin, mulBasis, hpos, hposa]
    · have hposa' : IsPositiveSlope (-a, -b) := (isPositiveSlope_neg_iff h0).mpr hposa
      rw [curveWedge_of_neg R t h0 hposa, mulBilin_smul_right]
      simp only [mulBilin, liftLinear_curveWedge_pos _ hpos,
        liftLinear_curveWedge_pos _ hposa', mulBasis, smul_add, smul_smul, ← zpow_add]
      rw [add_comm]
      congr 1
      · rw [show 2 * (a * d - b * c) +
              (2 * (r * (b + d) - s * (a + c)) - 2 * (-a * s - -b * r) +
                2 * (-a * (s + (b + d)) - -b * (r + (a + c)))) =
              2 * (r * d - s * c) - 2 * (a * s - b * r) by ring]
        congr 2 <;> ring
      · rw [show 2 * (a * d - b * c) +
              (2 * (r * (b + d) - s * (a + c)) - 2 * (-a * s - -b * r)) =
              2 * (r * d - s * c) - 2 * (a * s - b * r) +
                2 * (a * (s + d) - b * (r + c)) by ring]
        congr 2 <;> ring

/-- Bilinear product of two arbitrary `curveWedge` elements in `GL2TorusSkein R t`. -/
theorem mulBilin_curveWedge_curveWedge (m n r s a b c d : ℤ) :
    mulBilin R t (curveWedge R t m n r s) (curveWedge R t a b c d) =
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r)) : Rˣ) •
        curveWedge R t (m + a) (n + b) (r + c) (s + d) +
      (t ^ (2 * (r * d - s * c) - 2 * (a * s - b * r) +
          2 * (a * (s + d) - b * (r + c))) : Rˣ) •
        curveWedge R t (m - a) (n - b) (a + r + c) (b + s + d) := by
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [curveWedge_zero_zero, map_smul, LinearMap.smul_apply, mulBilin_wedge_curveWedge]
    simp only [zero_add, zero_sub]
    rw [curveWedge_neg R t a b (a + r + c) (b + s + d), smul_smul, ← zpow_add,
      show 2 * (r * d - s * c) - 2 * (a * s - b * r) + 2 * (a * (s + d) - b * (r + c)) +
        2 * (b * (a + r + c) - a * (b + s + d)) =
        2 * (r * d - s * c) - 2 * (a * s - b * r) by ring,
      show a + r + c - a = r + c by ring, show b + s + d - b = s + d by ring, two_smul]
  · by_cases hpos : IsPositiveSlope (m, n)
    · exact mulBilin_curveWedge_curveWedge_pos R t hpos r s a b c d
    · have hpos' : IsPositiveSlope (-m, -n) := (isPositiveSlope_neg_iff h0).mpr hpos
      rw [curveWedge_of_neg R t h0 hpos, mulBilin_smul_left,
        mulBilin_curveWedge_curveWedge_pos R t hpos']
      simp only [smul_add, smul_smul, ← zpow_add]
      rw [curveWedge_eq_smul_neg R t (-m + a) (-n + b) (m + r + c) (n + s + d),
        curveWedge_eq_smul_neg R t (-m - a) (-n - b) (a + (m + r) + c) (b + (n + s) + d)]
      simp only [smul_smul, ← zpow_add]
      rw [add_comm]
      congr 1
      · rw [show 2 * (m * s - n * r) +
              (2 * ((m + r) * d - (n + s) * c) - 2 * (a * (n + s) - b * (m + r)) +
                2 * (a * (n + s + d) - b * (m + r + c))) +
              2 * ((-m - a) * (b + (n + s) + d) - (-n - b) * (a + (m + r) + c)) =
              2 * (r * d - s * c) - 2 * (a * s - b * r) by ring]
        congr 2 <;> ring
      · rw [show 2 * (m * s - n * r) +
              (2 * ((m + r) * d - (n + s) * c) - 2 * (a * (n + s) - b * (m + r))) +
              2 * ((-m + a) * (n + s + d) - (-n + b) * (m + r + c)) =
              2 * (r * d - s * c) - 2 * (a * s - b * r) +
                2 * (a * (s + d) - b * (r + c)) by ring]
        congr 2 <;> ring

private lemma mulBilin_assoc_ccc (m₁ n₁ r₁ s₁ m₂ n₂ r₂ s₂ m₃ n₃ r₃ s₃ : ℤ) :
    mulBilin R t (mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁) (curveWedge R t m₂ n₂ r₂ s₂))
        (curveWedge R t m₃ n₃ r₃ s₃) =
      mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁)
        (mulBilin R t (curveWedge R t m₂ n₂ r₂ s₂) (curveWedge R t m₃ n₃ r₃ s₃)) := by
  rw [mulBilin_curveWedge_curveWedge, map_add, LinearMap.add_apply, mulBilin_smul_left,
    mulBilin_smul_left, mulBilin_curveWedge_curveWedge, mulBilin_curveWedge_curveWedge,
    mulBilin_curveWedge_curveWedge R t m₂ n₂, map_add, mulBilin_smul_right, mulBilin_smul_right,
    mulBilin_curveWedge_curveWedge, mulBilin_curveWedge_curveWedge]
  simp only [smul_add, smul_smul, ← zpow_add]
  rw [show (2 * (r₁ * s₂ - s₁ * r₂) - 2 * (m₂ * s₁ - n₂ * r₁)) +
        (2 * ((r₁ + r₂) * s₃ - (s₁ + s₂) * r₃) - 2 * (m₃ * (s₁ + s₂) - n₃ * (r₁ + r₂))) =
        (2 * (r₂ * s₃ - s₂ * r₃) - 2 * (m₃ * s₂ - n₃ * r₂)) +
        (2 * (r₁ * (s₂ + s₃) - s₁ * (r₂ + r₃)) - 2 * ((m₂ + m₃) * s₁ - (n₂ + n₃) * r₁)) by ring,
    show (2 * (r₁ * s₂ - s₁ * r₂) - 2 * (m₂ * s₁ - n₂ * r₁)) +
        (2 * ((r₁ + r₂) * s₃ - (s₁ + s₂) * r₃) - 2 * (m₃ * (s₁ + s₂) - n₃ * (r₁ + r₂)) +
          2 * (m₃ * (s₁ + s₂ + s₃) - n₃ * (r₁ + r₂ + r₃))) =
        (2 * (r₂ * s₃ - s₂ * r₃) - 2 * (m₃ * s₂ - n₃ * r₂) +
          2 * (m₃ * (s₂ + s₃) - n₃ * (r₂ + r₃))) +
        (2 * (r₁ * (n₃ + s₂ + s₃) - s₁ * (m₃ + r₂ + r₃)) -
          2 * ((m₂ - m₃) * s₁ - (n₂ - n₃) * r₁)) by ring,
    show (2 * (r₁ * s₂ - s₁ * r₂) - 2 * (m₂ * s₁ - n₂ * r₁) +
          2 * (m₂ * (s₁ + s₂) - n₂ * (r₁ + r₂))) +
        (2 * ((m₂ + r₁ + r₂) * s₃ - (n₂ + s₁ + s₂) * r₃) -
          2 * (m₃ * (n₂ + s₁ + s₂) - n₃ * (m₂ + r₁ + r₂))) =
        (2 * (r₂ * s₃ - s₂ * r₃) - 2 * (m₃ * s₂ - n₃ * r₂) +
          2 * (m₃ * (s₂ + s₃) - n₃ * (r₂ + r₃))) +
        (2 * (r₁ * (n₃ + s₂ + s₃) - s₁ * (m₃ + r₂ + r₃)) -
          2 * ((m₂ - m₃) * s₁ - (n₂ - n₃) * r₁) +
          2 * ((m₂ - m₃) * (s₁ + (n₃ + s₂ + s₃)) - (n₂ - n₃) * (r₁ + (m₃ + r₂ + r₃)))) by ring,
    show (2 * (r₁ * s₂ - s₁ * r₂) - 2 * (m₂ * s₁ - n₂ * r₁) +
          2 * (m₂ * (s₁ + s₂) - n₂ * (r₁ + r₂))) +
        (2 * ((m₂ + r₁ + r₂) * s₃ - (n₂ + s₁ + s₂) * r₃) -
          2 * (m₃ * (n₂ + s₁ + s₂) - n₃ * (m₂ + r₁ + r₂)) +
          2 * (m₃ * (n₂ + s₁ + s₂ + s₃) - n₃ * (m₂ + r₁ + r₂ + r₃))) =
        (2 * (r₂ * s₃ - s₂ * r₃) - 2 * (m₃ * s₂ - n₃ * r₂)) +
        (2 * (r₁ * (s₂ + s₃) - s₁ * (r₂ + r₃)) - 2 * ((m₂ + m₃) * s₁ - (n₂ + n₃) * r₁) +
          2 * ((m₂ + m₃) * (s₁ + (s₂ + s₃)) - (n₂ + n₃) * (r₁ + (r₂ + r₃)))) by ring,
    show curveWedge R t (m₁ + m₂ + m₃) (n₁ + n₂ + n₃) (r₁ + r₂ + r₃) (s₁ + s₂ + s₃) =
        curveWedge R t (m₁ + (m₂ + m₃)) (n₁ + (n₂ + n₃)) (r₁ + (r₂ + r₃)) (s₁ + (s₂ + s₃))
          by congr 1 <;> ring,
    show curveWedge R t (m₁ + m₂ - m₃) (n₁ + n₂ - n₃) (m₃ + (r₁ + r₂) + r₃)
          (n₃ + (s₁ + s₂) + s₃) =
        curveWedge R t (m₁ + (m₂ - m₃)) (n₁ + (n₂ - n₃))
          (r₁ + (m₃ + r₂ + r₃)) (s₁ + (n₃ + s₂ + s₃)) by congr 1 <;> ring,
    show curveWedge R t (m₁ - m₂ + m₃) (n₁ - n₂ + n₃) (m₂ + r₁ + r₂ + r₃) (n₂ + s₁ + s₂ + s₃) =
        curveWedge R t (m₁ - (m₂ - m₃)) (n₁ - (n₂ - n₃))
          (m₂ - m₃ + r₁ + (m₃ + r₂ + r₃)) (n₂ - n₃ + s₁ + (n₃ + s₂ + s₃)) by congr 1 <;> ring,
    show curveWedge R t (m₁ - m₂ - m₃) (n₁ - n₂ - n₃) (m₃ + (m₂ + r₁ + r₂) + r₃)
          (n₃ + (n₂ + s₁ + s₂) + s₃) =
        curveWedge R t (m₁ - (m₂ + m₃)) (n₁ - (n₂ + n₃))
          (m₂ + m₃ + r₁ + (r₂ + r₃)) (n₂ + n₃ + s₁ + (s₂ + s₃)) by congr 1 <;> ring]
  abel

/-- Associativity of the Queffelec–Wedrich bilinear multiplication on `GL2TorusSkein R t`. -/
theorem mulBilin_assoc (x y z : GL2TorusSkein R t) :
    mulBilin R t (mulBilin R t x y) z = mulBilin R t x (mulBilin R t y z) := by
  let L := LinearMap.mk₂ R (fun a b ↦ mulBilin R t (mulBilin R t a b))
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
  let Rmap := LinearMap.mk₂ R (fun a b ↦ (mulBilin R t a) ∘ₗ (mulBilin R t b))
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
  suffices hLR : L = Rmap from
    DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hLR x) y) z
  refine linearMap_ext_generators
    (fun r₁ s₁ ↦ linearMap_ext_generators
      (fun r₂ s₂ ↦ linearMap_ext_generators (fun r₃ s₃ ↦ ?_) (fun m₃ n₃ r₃ s₃ ↦ ?_))
      (fun m₂ n₂ r₂ s₂ ↦ linearMap_ext_generators (fun r₃ s₃ ↦ ?_) (fun m₃ n₃ r₃ s₃ ↦ ?_)))
    (fun m₁ n₁ r₁ s₁ ↦ linearMap_ext_generators
      (fun r₂ s₂ ↦ linearMap_ext_generators (fun r₃ s₃ ↦ ?_) (fun m₃ n₃ r₃ s₃ ↦ ?_))
      (fun m₂ n₂ r₂ s₂ ↦ linearMap_ext_generators (fun r₃ s₃ ↦ ?_)
        (fun m₃ n₃ r₃ s₃ ↦ mulBilin_assoc_ccc R t m₁ n₁ r₁ s₁ m₂ n₂ r₂ s₂ m₃ n₃ r₃ s₃)))
  · change mulBilin R t (mulBilin R t (wedge R t r₁ s₁) (wedge R t r₂ s₂)) (wedge R t r₃ s₃) =
      mulBilin R t (wedge R t r₁ s₁) (mulBilin R t (wedge R t r₂ s₂) (wedge R t r₃ s₃))
    rw [mulBilin_wedge_wedge, mulBilin_smul_left, mulBilin_wedge_wedge,
      mulBilin_wedge_wedge, mulBilin_smul_right, mulBilin_wedge_wedge]
    simp only [smul_smul, ← zpow_add]; congr 1; · congr 1; ring
    · congr 1 <;> ring
  · change mulBilin R t (mulBilin R t (wedge R t r₁ s₁) (wedge R t r₂ s₂))
        (curveWedge R t m₃ n₃ r₃ s₃) =
      mulBilin R t (wedge R t r₁ s₁)
        (mulBilin R t (wedge R t r₂ s₂) (curveWedge R t m₃ n₃ r₃ s₃))
    rw [mulBilin_wedge_wedge, mulBilin_smul_left, mulBilin_wedge_curveWedge,
      mulBilin_wedge_curveWedge, mulBilin_smul_right, mulBilin_wedge_curveWedge]
    simp only [smul_smul, ← zpow_add]; congr 1; · congr 1; ring
    · congr 1 <;> ring
  · change mulBilin R t (mulBilin R t (wedge R t r₁ s₁) (curveWedge R t m₂ n₂ r₂ s₂))
        (wedge R t r₃ s₃) =
      mulBilin R t (wedge R t r₁ s₁)
        (mulBilin R t (curveWedge R t m₂ n₂ r₂ s₂) (wedge R t r₃ s₃))
    rw [mulBilin_wedge_curveWedge, mulBilin_smul_left, mulBilin_curveWedge_wedge,
      mulBilin_curveWedge_wedge, mulBilin_smul_right, mulBilin_wedge_curveWedge]
    simp only [smul_smul, ← zpow_add]; congr 1; · congr 1; ring
    · congr 1 <;> ring
  · change mulBilin R t (mulBilin R t (wedge R t r₁ s₁) (curveWedge R t m₂ n₂ r₂ s₂))
        (curveWedge R t m₃ n₃ r₃ s₃) =
      mulBilin R t (wedge R t r₁ s₁)
        (mulBilin R t (curveWedge R t m₂ n₂ r₂ s₂) (curveWedge R t m₃ n₃ r₃ s₃))
    rw [mulBilin_wedge_curveWedge, mulBilin_smul_left, mulBilin_curveWedge_curveWedge,
      mulBilin_curveWedge_curveWedge, map_add, mulBilin_smul_right, mulBilin_smul_right,
      mulBilin_wedge_curveWedge, mulBilin_wedge_curveWedge]
    simp only [smul_add, smul_smul, ← zpow_add]
    congr 1 <;> (congr 1; · congr 1; ring
                 · congr 1 <;> ring)
  · change mulBilin R t (mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁) (wedge R t r₂ s₂))
        (wedge R t r₃ s₃) =
      mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁)
        (mulBilin R t (wedge R t r₂ s₂) (wedge R t r₃ s₃))
    rw [mulBilin_curveWedge_wedge, mulBilin_smul_left, mulBilin_curveWedge_wedge,
      mulBilin_wedge_wedge, mulBilin_smul_right, mulBilin_curveWedge_wedge]
    simp only [smul_smul, ← zpow_add]; congr 1; · congr 1; ring
    · congr 1 <;> ring
  · change mulBilin R t (mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁) (wedge R t r₂ s₂))
        (curveWedge R t m₃ n₃ r₃ s₃) =
      mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁)
        (mulBilin R t (wedge R t r₂ s₂) (curveWedge R t m₃ n₃ r₃ s₃))
    rw [mulBilin_curveWedge_wedge, mulBilin_smul_left, mulBilin_curveWedge_curveWedge,
      mulBilin_wedge_curveWedge, mulBilin_smul_right, mulBilin_curveWedge_curveWedge]
    simp only [smul_add, smul_smul, ← zpow_add]
    congr 1 <;> (congr 1; · congr 1; ring
                 · congr 1 <;> ring)
  · change mulBilin R t (mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁) (curveWedge R t m₂ n₂ r₂ s₂))
        (wedge R t r₃ s₃) =
      mulBilin R t (curveWedge R t m₁ n₁ r₁ s₁)
        (mulBilin R t (curveWedge R t m₂ n₂ r₂ s₂) (wedge R t r₃ s₃))
    rw [mulBilin_curveWedge_curveWedge, map_add, LinearMap.add_apply, mulBilin_smul_left,
      mulBilin_smul_left, mulBilin_curveWedge_wedge, mulBilin_curveWedge_wedge,
      mulBilin_curveWedge_wedge, mulBilin_smul_right, mulBilin_curveWedge_curveWedge]
    simp only [smul_add, smul_smul, ← zpow_add]
    congr 1 <;> (congr 1; · congr 1; ring
                 · congr 1 <;> ring)

/-- Multiplicative identity `1 = wedge R t 0 0` on `GL2TorusSkein R t`. -/
noncomputable instance instOne : One (GL2TorusSkein R t) := ⟨wedge R t 0 0⟩

/-- Queffelec–Wedrich multiplication on `GL2TorusSkein R t`. -/
noncomputable instance instMul : Mul (GL2TorusSkein R t) := ⟨fun x y ↦ mulBilin R t x y⟩

/-- Definitional equality identifying `1 : GL2TorusSkein R t` with `wedge R t 0 0`. -/
theorem one_def : (1 : GL2TorusSkein R t) = wedge R t 0 0 := rfl

/-- Identification of the zero exterior generator $\wedge^{(0, 0)}$ with `1`. -/
@[simp, grind =] theorem wedge_zero_zero : wedge R t 0 0 = 1 := rfl

/-- Definitional equality relating multiplication on `GL2TorusSkein R t` to `mulBilin`. -/
theorem mul_def (x y : GL2TorusSkein R t) : x * y = mulBilin R t x y := rfl

@[simp, grind =] theorem mulBilin_one_left (x : GL2TorusSkein R t) : mulBilin R t 1 x = x :=
  DFunLike.congr_fun
    (linearMap_ext_generators (f := mulBilin R t 1) (g := LinearMap.id)
      (fun r s ↦ by rw [one_def, mulBilin_wedge_wedge]; simp)
      (fun m n r s ↦ by rw [one_def, mulBilin_wedge_curveWedge]; simp)) x

@[simp, grind =] theorem mulBilin_one_right (x : GL2TorusSkein R t) : mulBilin R t x 1 = x :=
  DFunLike.congr_fun
    (linearMap_ext_generators (f := (mulBilin R t).flip 1) (g := LinearMap.id)
      (fun r s ↦ by
        change mulBilin R t (wedge R t r s) 1 = wedge R t r s
        rw [one_def, mulBilin_wedge_wedge]; simp)
      (fun m n r s ↦ by
        change mulBilin R t (curveWedge R t m n r s) 1 = curveWedge R t m n r s
        rw [one_def, mulBilin_curveWedge_wedge]; simp)) x

/-- Associative unital ring structure on `GL2TorusSkein R t`. -/
noncomputable instance instRing : Ring (GL2TorusSkein R t) :=
  { (inferInstance : AddCommGroup (GL2TorusSkein R t)) with
    mul := (· * ·), one := 1
    zero_mul := fun x ↦ by change mulBilin R t 0 x = 0; simp
    mul_zero := fun x ↦ by change mulBilin R t x 0 = 0; simp
    one_mul := mulBilin_one_left R t, mul_one := mulBilin_one_right R t
    mul_assoc := mulBilin_assoc R t, left_distrib := fun a b c ↦ map_add (mulBilin R t a) b c
    right_distrib := fun a b c ↦ by simp [mul_def] }

/-- Associative `R`-algebra structure on `GL2TorusSkein R t`. -/
noncomputable instance instAlgebra : Algebra R (GL2TorusSkein R t) :=
  Algebra.ofModule
    (fun r x y ↦ by
      change mulBilin R t (r • x) y = r • mulBilin R t x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y ↦ map_smul (mulBilin R t x) r y)

/-- Factorization of `curveWedge` as the product $(m, n)_T \cdot \wedge^{(r, s)}$. -/
theorem curveWedge_eq_curve_mul_wedge (m n r s : ℤ) :
    curveWedge R t m n r s = curve R t m n * wedge R t r s := by
  change curveWedge R t m n r s = mulBilin R t (curveWedge R t m n 0 0) (wedge R t r s)
  rw [mulBilin_curveWedge_wedge]; simp

/-- Degree-zero normalization $(0, 0)_T = 2 \cdot 1$ in `GL2TorusSkein R t`. -/
@[simp, grind =] theorem curve_zero_zero_eq : curve R t 0 0 = (2 : R) • (1 : GL2TorusSkein R t) :=
  curve_zero_zero R t

/-- Queffelec–Wedrich wedge-combination relation:
$\wedge^{(m, n)} \cdot \wedge^{(r, s)} = t^{2(ms - nr)} \wedge^{(m + r, n + s)}$. -/
@[simp, grind =] theorem wedge_mul_wedge (m n r s : ℤ) :
    wedge R t m n * wedge R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • wedge R t (m + r) (n + s) :=
  mulBilin_wedge_wedge R t m n r s

/-- Queffelec–Wedrich curve-wedge commutation relation:
$(m, n)_T \cdot \wedge^{(r, s)} = t^{2(ms - nr)} (\wedge^{(r, s)} \cdot (m, n)_T)$. -/
theorem curve_mul_wedge (m n r s : ℤ) :
    curve R t m n * wedge R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • (wedge R t r s * curve R t m n) := by
  change mulBilin R t (curveWedge R t m n 0 0) (wedge R t r s) =
    (t ^ (2 * (m * s - n * r)) : Rˣ) • mulBilin R t (wedge R t r s) (curveWedge R t m n 0 0)
  rw [mulBilin_curveWedge_wedge, mulBilin_wedge_curveWedge, smul_smul, ← zpow_add]; simp

/-- Queffelec–Wedrich wedge-curve commutation relation:
$\wedge^{(r, s)} \cdot (m, n)_T = t^{2(nr - ms)} ((m, n)_T \cdot \wedge^{(r, s)})$. -/
theorem wedge_mul_curve (r s m n : ℤ) :
    wedge R t r s * curve R t m n =
      (t ^ (2 * (n * r - m * s)) : Rˣ) • (curve R t m n * wedge R t r s) := by
  rw [curve_mul_wedge, smul_smul, ← zpow_add,
    show 2 * (n * r - m * s) + 2 * (m * s - n * r) = 0 by ring, zpow_zero, one_smul]

/-- Queffelec–Wedrich orientation-reversal relation:
$(m, n)_T \cdot \wedge^{(-m, -n)} = (-m, -n)_T$. -/
theorem curve_mul_wedge_neg (m n : ℤ) :
    curve R t m n * wedge R t (-m) (-n) = curve R t (-m) (-n) := by
  rw [← curveWedge_eq_curve_mul_wedge, curve_def, curveWedge_neg]; simp

/-- Queffelec–Wedrich Frohman–Gelca product-to-sum relation:
$(m, n)_T \cdot (r, s)_T = (m + r, n + s)_T + (m - r, n - s)_T \cdot \wedge^{(r, s)}$. -/
theorem curve_mul_curve (m n r s : ℤ) :
    curve R t m n * curve R t r s =
      curve R t (m + r) (n + s) + curve R t (m - r) (n - s) * wedge R t r s := by
  change mulBilin R t (curveWedge R t m n 0 0) (curveWedge R t r s 0 0) = _
  rw [mulBilin_curveWedge_curveWedge, ← curveWedge_eq_curve_mul_wedge, curve_def]; simp

/-- Right inverse identity $\wedge^{(r, s)} \cdot \wedge^{(-r, -s)} = 1$. -/
theorem wedge_mul_wedge_neg (r s : ℤ) : wedge R t r s * wedge R t (-r) (-s) = 1 := by
  rw [wedge_mul_wedge, show 2 * (r * -s - s * -r) = 0 by ring, zpow_zero, one_smul,
    add_neg_cancel, add_neg_cancel, wedge_zero_zero]

/-- Left inverse identity $\wedge^{(-r, -s)} \cdot \wedge^{(r, s)} = 1$. -/
theorem wedge_neg_mul_wedge (r s : ℤ) : wedge R t (-r) (-s) * wedge R t r s = 1 := by
  simpa using wedge_mul_wedge_neg R t (-r) (-s)

/-- Every exterior generator $\wedge^{(r, s)}$ is a unit in `GL2TorusSkein R t`, with inverse
$\wedge^{(-r, -s)}$. -/
theorem wedge_isUnit (r s : ℤ) : IsUnit (wedge R t r s) :=
  ⟨⟨wedge R t r s, wedge R t (-r) (-s), wedge_mul_wedge_neg R t r s,
    wedge_neg_mul_wedge R t r s⟩, rfl⟩

end AlgebraStructure

/-! ### 3. Universal Property and $\mathrm{GL}_2(\mathbb{Z})$ Actions -/

section UniversalAndActions
variable (R : Type*) [CommRing R] (t : Rˣ)

variable {R t} in
/-- Two `R`-algebra homomorphisms out of `GL2TorusSkein R t` coincide whenever they agree on all
curve generators `curve R t m n` and all exterior generators `wedge R t r s`. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {f g : GL2TorusSkein R t →ₐ[R] A}
    (hc : ∀ m n : ℤ, f (curve R t m n) = g (curve R t m n))
    (hw : ∀ r s : ℤ, f (wedge R t r s) = g (wedge R t r s)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linearMap_ext_generators hw fun m n r s ↦ ?_
  change f (curveWedge R t m n r s) = g (curveWedge R t m n r s)
  rw [curveWedge_eq_curve_mul_wedge, map_mul, map_mul, hc, hw]

private lemma smul_units_mul {A : Type*} [Ring A] [Algebra R A] (u : Rˣ) (a b : A) :
    (u • a) * b = u • (a * b) := by rw [Units.smul_def, Units.smul_def, Algebra.smul_mul_assoc]

private lemma mul_smul_units {A : Type*} [Ring A] [Algebra R A] (u : Rˣ) (a b : A) :
    a * (u • b) = u • (a * b) := by rw [Units.smul_def, Units.smul_def, Algebra.mul_smul_comm]

private noncomputable def liftAlgLinear {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A) : GL2TorusSkein R t →ₗ[R] A :=
  liftLinear (Sum.elim (fun p ↦ w p.1 p.2) (fun q ↦ c q.1.1.1 q.1.1.2 * w q.2.1 q.2.2))

private lemma liftAlgLinear_curveWedge {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A)
    (hrev : ∀ m n : ℤ, c m n * w (-m) (-n) = c (-m) (-n))
    (hwedge : ∀ m n r s : ℤ,
      w m n * w r s = (t ^ (2 * (m * s - n * r)) : Rˣ) • w (m + r) (n + s))
    (hc0 : c 0 0 = (2 : R) • (1 : A)) (m n r s : ℤ) :
    liftAlgLinear R t c w (curveWedge R t m n r s) = c m n * w r s := by
  by_cases h0 : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [curveWedge_zero_zero, map_smul, liftAlgLinear, liftLinear_wedge]
    simp [hc0, Algebra.smul_mul_assoc]
  · by_cases hpos : IsPositiveSlope (m, n)
    · rw [liftAlgLinear, liftLinear_curveWedge_pos _ hpos]; rfl
    · have hpos' : IsPositiveSlope (-m, -n) := (isPositiveSlope_neg_iff h0).mpr hpos
      rw [curveWedge_of_neg R t h0 hpos, Units.smul_def, map_smul, ← Units.smul_def,
        liftAlgLinear, liftLinear_curveWedge_pos _ hpos']
      change (t ^ (2 * (m * s - n * r)) : Rˣ) • (c (-m) (-n) * w (m + r) (n + s)) = c m n * w r s
      rw [← hrev m n, mul_assoc, hwedge (-m) (-n) (m + r) (n + s), mul_smul_units, smul_smul,
        ← zpow_add, show 2 * (m * s - n * r) + 2 * (-m * (n + s) - -n * (m + r)) = 0 by ring,
        zpow_zero, one_smul, show -m + (m + r) = r by ring, show -n + (n + s) = s by ring]

/-- Universal property of `GL2TorusSkein R t`: any families `c, w : ℤ → ℤ → A` in an `R`-algebra
`A` satisfying the five Queffelec–Wedrich relations induce a unique `R`-algebra homomorphism
`GL2TorusSkein R t →ₐ[R] A` sending `curve m n ↦ c m n` and `wedge r s ↦ w r s`. -/
noncomputable def liftAlgHom {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A)
    (hfg : ∀ m n r s : ℤ, c m n * c r s = c (m + r) (n + s) + c (m - r) (n - s) * w r s)
    (hswitch : ∀ m n r s : ℤ,
      c m n * w r s = (t ^ (2 * (m * s - n * r)) : Rˣ) • (w r s * c m n))
    (hrev : ∀ m n : ℤ, c m n * w (-m) (-n) = c (-m) (-n))
    (hwedge : ∀ m n r s : ℤ,
      w m n * w r s = (t ^ (2 * (m * s - n * r)) : Rˣ) • w (m + r) (n + s))
    (hc0 : c 0 0 = (2 : R) • (1 : A)) (hw0 : w 0 0 = 1) : GL2TorusSkein R t →ₐ[R] A :=
  AlgHom.ofLinearMap (liftAlgLinear R t c w)
    (by rw [one_def, liftAlgLinear, liftLinear_wedge]; exact hw0)
    (by
      have hwc : ∀ r s a b : ℤ,
          w r s * c a b = (t ^ (-(2 * (a * s - b * r))) : Rˣ) • (c a b * w r s) := fun r s a b ↦ by
        rw [hswitch a b r s, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      let f := liftAlgLinear R t c w
      have hfw : ∀ r s : ℤ, f (wedge R t r s) = w r s := fun r s ↦ by simp [f, liftAlgLinear]
      have hfcw : ∀ m n r s : ℤ, f (curveWedge R t m n r s) = c m n * w r s :=
        liftAlgLinear_curveWedge R t c w hrev hwedge hc0
      have hsmul : ∀ (u : Rˣ) (x : GL2TorusSkein R t), f (u • x) = u • f x := fun u x ↦ by
        rw [Units.smul_def, Units.smul_def, map_smul]
      let L : GL2TorusSkein R t →ₗ[R] GL2TorusSkein R t →ₗ[R] A :=
        LinearMap.mk₂ R (fun x y ↦ f (mulBilin R t x y))
          (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
          (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      let Rmap : GL2TorusSkein R t →ₗ[R] GL2TorusSkein R t →ₗ[R] A :=
        LinearMap.mk₂ R (fun x y ↦ f x * f y)
          (fun _ _ _ ↦ by simp [map_add, add_mul])
          (fun _ _ _ ↦ by simp [map_smul, Algebra.smul_mul_assoc])
          (fun _ _ _ ↦ by simp [map_add, mul_add])
          (fun _ _ _ ↦ by simp [map_smul, Algebra.mul_smul_comm])
      have hLR : L = Rmap := by
        refine linearMap_ext_generators
          (fun r s ↦ linearMap_ext_generators (fun a b ↦ ?_) (fun a b c' d' ↦ ?_))
          (fun m n r s ↦ linearMap_ext_generators (fun a b ↦ ?_) (fun a b c' d' ↦ ?_))
        · change f (mulBilin R t (wedge R t r s) (wedge R t a b)) =
            f (wedge R t r s) * f (wedge R t a b)
          rw [mulBilin_wedge_wedge, hsmul, hfw, hfw, hfw, hwedge]
        · change f (mulBilin R t (wedge R t r s) (curveWedge R t a b c' d')) =
            f (wedge R t r s) * f (curveWedge R t a b c' d')
          rw [mulBilin_wedge_curveWedge, hsmul, hfcw, hfw, hfcw, ← mul_assoc, hwc r s a b,
            smul_units_mul, mul_assoc, hwedge r s c' d', mul_smul_units, smul_smul, ← zpow_add,
            show -(2 * (a * s - b * r)) + 2 * (r * d' - s * c') =
              2 * (r * d' - s * c') - 2 * (a * s - b * r) by ring]
        · change f (mulBilin R t (curveWedge R t m n r s) (wedge R t a b)) =
            f (curveWedge R t m n r s) * f (wedge R t a b)
          rw [mulBilin_curveWedge_wedge, hsmul, hfcw, hfcw, hfw, mul_assoc, hwedge r s a b,
            mul_smul_units]
        · change f (mulBilin R t (curveWedge R t m n r s) (curveWedge R t a b c' d')) =
            f (curveWedge R t m n r s) * f (curveWedge R t a b c' d')
          rw [mulBilin_curveWedge_curveWedge, map_add, hsmul, hsmul, hfcw, hfcw, hfcw, hfcw,
            mul_assoc, ← mul_assoc (w r s) (c a b) (w c' d'), hwc r s a b, smul_units_mul,
            mul_assoc (c a b), hwedge r s c' d', mul_smul_units, mul_smul_units,
            mul_smul_units, smul_smul, ← zpow_add, ← mul_assoc (c m n) (c a b),
            hfg m n a b, add_mul, smul_add, mul_assoc (c (m - a) (n - b)),
            hwedge a b (r + c') (s + d'), mul_smul_units, smul_smul, ← zpow_add]
          congr 1
          · rw [show -(2 * (a * s - b * r)) + 2 * (r * d' - s * c') =
                  2 * (r * d' - s * c') - 2 * (a * s - b * r) by ring]
          · rw [show -(2 * (a * s - b * r)) + 2 * (r * d' - s * c') +
                  2 * (a * (s + d') - b * (r + c')) =
                  2 * (r * d' - s * c') - 2 * (a * s - b * r) +
                    2 * (a * (s + d') - b * (r + c')) by ring,
              add_assoc a r c', add_assoc b s d']
      exact fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hLR x) y)

@[simp, grind =] theorem liftAlgHom_wedge {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A) (hfg hswitch hrev hwedge hc0 hw0) (r s : ℤ) :
    liftAlgHom R t c w hfg hswitch hrev hwedge hc0 hw0 (wedge R t r s) = w r s := by
  change liftAlgLinear R t c w (wedge R t r s) = w r s; simp [liftAlgLinear]

@[simp, grind =] theorem liftAlgHom_curveWedge {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A) (hfg hswitch hrev hwedge hc0 hw0) (m n r s : ℤ) :
    liftAlgHom R t c w hfg hswitch hrev hwedge hc0 hw0 (curveWedge R t m n r s) =
      c m n * w r s :=
  liftAlgLinear_curveWedge R t c w hrev hwedge hc0 m n r s

@[simp, grind =] theorem liftAlgHom_curve {A : Type*} [Ring A] [Algebra R A]
    (c w : ℤ → ℤ → A) (hfg hswitch hrev hwedge hc0 hw0) (m n : ℤ) :
    liftAlgHom R t c w hfg hswitch hrev hwedge hc0 hw0 (curve R t m n) = c m n := by
  rw [curve_def, liftAlgHom_curveWedge, hw0, mul_one]

private lemma det_cross_mul (γ : Matrix (Fin 2) (Fin 2) ℤ) (m n r s : ℤ) :
    (γ 0 0 * m + γ 0 1 * n) * (γ 1 0 * r + γ 1 1 * s) -
      (γ 1 0 * m + γ 1 1 * n) * (γ 0 0 * r + γ 0 1 * s) = γ.det * (m * s - n * r) := by
  rw [Matrix.det_fin_two]; ring

/-- `R`-algebra endomorphism of `GL2TorusSkein R t` induced by `γ ∈ SL(2, ℤ)`. -/
noncomputable def sl2AlgHom (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    GL2TorusSkein R t →ₐ[R] GL2TorusSkein R t :=
  liftAlgHom R t
    (fun m n ↦ curve R t
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * n)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * n))
    (fun r s ↦ wedge R t
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s))
    (fun m n r s ↦ by
      rw [curve_mul_curve]; congr 1
      · congr 1 <;> ring
      · congr 2 <;> ring)
    (fun m n r s ↦ by
      rw [curve_mul_wedge, det_cross_mul (γ : Matrix (Fin 2) (Fin 2) ℤ), γ.prop, one_mul])
    (fun m n ↦ by
      rw [show (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * -m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * -n =
            -((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * n)
            by ring,
        show (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * -m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * -n =
            -((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * n)
            by ring]
      exact curve_mul_wedge_neg R t _ _)
    (fun m n r s ↦ by
      rw [wedge_mul_wedge, det_cross_mul (γ : Matrix (Fin 2) (Fin 2) ℤ), γ.prop, one_mul]
      congr 2 <;> ring)
    (by simp) (by simp)

@[simp, grind =] theorem sl2AlgHom_curve (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m n : ℤ) :
    sl2AlgHom R t γ (curve R t m n) =
      curve R t
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * n)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * n) :=
  liftAlgHom_curve R t _ _ _ _ _ _ _ _ m n

@[simp, grind =] theorem sl2AlgHom_wedge (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (r s : ℤ) :
    sl2AlgHom R t γ (wedge R t r s) =
      wedge R t
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s) :=
  liftAlgHom_wedge R t _ _ _ _ _ _ _ _ r s

@[simp, grind =] theorem sl2AlgHom_one : sl2AlgHom R t 1 = AlgHom.id R (GL2TorusSkein R t) :=
  algHom_ext (fun m n ↦ by simp) (fun r s ↦ by simp)

@[simp, grind =] theorem sl2AlgHom_mul (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2AlgHom R t (γ₁ * γ₂) = (sl2AlgHom R t γ₁).comp (sl2AlgHom R t γ₂) := by
  refine algHom_ext (fun m n ↦ ?_) (fun r s ↦ ?_)
  · simp only [AlgHom.comp_apply, sl2AlgHom_curve, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; congr 1 <;> ring
  · simp only [AlgHom.comp_apply, sl2AlgHom_wedge, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; congr 1 <;> ring

/-- Mapping class group action homomorphism
`SL(2, ℤ) →* (GL2TorusSkein R t ≃ₐ[R] GL2TorusSkein R t)`. -/
noncomputable def sl2Act :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* (GL2TorusSkein R t ≃ₐ[R] GL2TorusSkein R t) where
  toFun γ :=
    AlgEquiv.ofAlgHom (sl2AlgHom R t γ) (sl2AlgHom R t γ⁻¹)
      (by rw [← sl2AlgHom_mul, mul_inv_cancel, sl2AlgHom_one])
      (by rw [← sl2AlgHom_mul, inv_mul_cancel, sl2AlgHom_one])
  map_one' := AlgEquiv.ext fun x ↦ by simp
  map_mul' γ₁ γ₂ := AlgEquiv.ext fun x ↦ by
    change sl2AlgHom R t (γ₁ * γ₂) x = sl2AlgHom R t γ₁ (sl2AlgHom R t γ₂ x)
    rw [sl2AlgHom_mul, AlgHom.comp_apply]

/-- Underlying `R`-algebra endomorphism of `sl2Act R t γ`. -/
theorem sl2Act_def (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (sl2Act R t γ : GL2TorusSkein R t →ₐ[R] GL2TorusSkein R t) = sl2AlgHom R t γ := by rfl

@[simp, grind =] theorem sl2Act_curve (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m n : ℤ) :
    sl2Act R t γ (curve R t m n) =
      curve R t
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * n)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * m + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * n) :=
  sl2AlgHom_curve R t γ m n

@[simp, grind =] theorem sl2Act_wedge (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (r s : ℤ) :
    sl2Act R t γ (wedge R t r s) =
      wedge R t
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s) :=
  sl2AlgHom_wedge R t γ r s

private lemma curve_sub_mul_wedge_eq (u₁ u₂ v₁ v₂ : ℤ) :
    curve R t (v₁ - u₁) (v₂ - u₂) * wedge R t u₁ u₂ =
      wedge R t v₁ v₂ * curve R t (u₁ - v₁) (u₂ - v₂) := by
  have hrev : curve R t (v₁ - u₁) (v₂ - u₂) =
      curve R t (u₁ - v₁) (u₂ - v₂) * wedge R t (v₁ - u₁) (v₂ - u₂) := by
    simpa [neg_sub] using (curve_mul_wedge_neg R t (u₁ - v₁) (u₂ - v₂)).symm
  rw [hrev, mul_assoc, wedge_mul_wedge, mul_smul_units, curve_mul_wedge, smul_smul, ← zpow_add,
    show v₁ - u₁ + u₁ = v₁ by ring, show v₂ - u₂ + u₂ = v₂ by ring,
    show 2 * ((v₁ - u₁) * u₂ - (v₂ - u₂) * u₁) + 2 * ((u₁ - v₁) * v₂ - (u₂ - v₂) * v₁) = 0 by ring,
    zpow_zero, one_smul]

/-- `R`-algebra homomorphism `GL2TorusSkein R t →ₐ[R] (GL2TorusSkein R t)ᵐᵒᵖ` induced by an
orientation-reversing integer matrix `γ` with `γ.det = -1`. -/
noncomputable def antiAlgHom (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    GL2TorusSkein R t →ₐ[R] (GL2TorusSkein R t)ᵐᵒᵖ :=
  liftAlgHom R t
    (fun m n ↦ MulOpposite.op (curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)))
    (fun r s ↦ MulOpposite.op (wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s)))
    (fun m n r s ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add, curve_mul_curve]
      congr 1; rw [curve_sub_mul_wedge_eq]; congr 1
      · congr 1 <;> ring
      · congr 2 <;> ring)
    (fun m n r s ↦ by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, Units.smul_def, ← MulOpposite.op_smul,
        ← Units.smul_def]
      congr 1; rw [wedge_mul_curve]
      have h : (γ 1 0 * m + γ 1 1 * n) * (γ 0 0 * r + γ 0 1 * s) -
          (γ 0 0 * m + γ 0 1 * n) * (γ 1 0 * r + γ 1 1 * s) =
          -(γ.det * (m * s - n * r)) := by rw [Matrix.det_fin_two]; ring
      rw [h, hdet, neg_mul, one_mul, neg_neg])
    (fun m n ↦ by
      rw [← MulOpposite.op_mul]; congr 1
      rw [show γ 0 0 * -m + γ 0 1 * -n = -(γ 0 0 * m + γ 0 1 * n) by ring,
        show γ 1 0 * -m + γ 1 1 * -n = -(γ 1 0 * m + γ 1 1 * n) by ring, wedge_mul_curve,
        show 2 * ((γ 1 0 * m + γ 1 1 * n) * -(γ 0 0 * m + γ 0 1 * n) -
            (γ 0 0 * m + γ 0 1 * n) * -(γ 1 0 * m + γ 1 1 * n)) = 0 by ring,
        zpow_zero, one_smul]
      exact curve_mul_wedge_neg R t _ _)
    (fun m n r s ↦ by
      rw [← MulOpposite.op_mul, Units.smul_def, ← MulOpposite.op_smul, ← Units.smul_def]
      congr 1; rw [wedge_mul_wedge]
      have h : (γ 0 0 * r + γ 0 1 * s) * (γ 1 0 * m + γ 1 1 * n) -
          (γ 1 0 * r + γ 1 1 * s) * (γ 0 0 * m + γ 0 1 * n) =
          -(γ.det * (m * s - n * r)) := by rw [Matrix.det_fin_two]; ring
      rw [h, hdet, neg_mul, one_mul, neg_neg]; congr 2 <;> ring)
    (by rw [← MulOpposite.op_one, ← MulOpposite.op_smul]; simp) (by simp)

@[simp, grind =] theorem antiAlgHom_curve (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (m n : ℤ) : antiAlgHom R t γ hdet (curve R t m n) =
      MulOpposite.op (curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)) :=
  liftAlgHom_curve R t _ _ _ _ _ _ _ _ m n

@[simp, grind =] theorem antiAlgHom_wedge (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (r s : ℤ) : antiAlgHom R t γ hdet (wedge R t r s) =
      MulOpposite.op (wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s)) :=
  liftAlgHom_wedge R t _ _ _ _ _ _ _ _ r s

private lemma neg_adjugate_det (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    (-Matrix.adjugate γ).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.neg_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Matrix.det_fin_two] at hdet; linarith

private noncomputable def antiAlgHomUnop (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    (GL2TorusSkein R t)ᵐᵒᵖ →ₐ[R] GL2TorusSkein R t where
  toFun x := MulOpposite.unop (antiAlgHom R t γ hdet (MulOpposite.unop x))
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' _ := by simp

private lemma antiAlgHomUnop_comp_antiAlgHom (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    (antiAlgHomUnop R t (-Matrix.adjugate γ) (neg_adjugate_det γ hdet)).comp
      (antiAlgHom R t γ hdet) = AlgHom.id R (GL2TorusSkein R t) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = -1 := by rw [← Matrix.det_fin_two]; exact hdet
  refine algHom_ext (fun m n ↦ ?_) (fun r s ↦ ?_)
  · simp only [AlgHom.comp_apply, antiAlgHom_curve, antiAlgHomUnop, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op, AlgHom.id_apply,
      Matrix.neg_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    · rw [show -γ 1 1 * (γ 0 0 * m + γ 0 1 * n) + - -γ 0 1 * (γ 1 0 * m + γ 1 1 * n) =
            -(γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * m by ring, hd]; ring
    · rw [show - -γ 1 0 * (γ 0 0 * m + γ 0 1 * n) + -γ 0 0 * (γ 1 0 * m + γ 1 1 * n) =
            -(γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * n by ring, hd]; ring
  · simp only [AlgHom.comp_apply, antiAlgHom_wedge, antiAlgHomUnop, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op, AlgHom.id_apply,
      Matrix.neg_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    · rw [show -γ 1 1 * (γ 0 0 * r + γ 0 1 * s) + - -γ 0 1 * (γ 1 0 * r + γ 1 1 * s) =
            -(γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * r by ring, hd]; ring
    · rw [show - -γ 1 0 * (γ 0 0 * r + γ 0 1 * s) + -γ 0 0 * (γ 1 0 * r + γ 1 1 * s) =
            -(γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * s by ring, hd]; ring

/-- Orientation-reversing `R`-algebra anti-automorphism
`GL2TorusSkein R t ≃ₐ[R] (GL2TorusSkein R t)ᵐᵒᵖ` induced by `γ ∈ M₂(ℤ)` with `γ.det = -1`. -/
noncomputable def antiAct (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    GL2TorusSkein R t ≃ₐ[R] (GL2TorusSkein R t)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (antiAlgHom R t γ hdet)
    (antiAlgHomUnop R t (-Matrix.adjugate γ) (neg_adjugate_det γ hdet))
    (by
      ext x
      have h := DFunLike.congr_fun
        (antiAlgHomUnop_comp_antiAlgHom R t (-Matrix.adjugate γ) (neg_adjugate_det γ hdet))
        (MulOpposite.unop x)
      have hneg : -Matrix.adjugate (-Matrix.adjugate γ) = γ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, antiAlgHomUnop, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h ⊢
      have h' : MulOpposite.unop (antiAlgHom R t γ hdet
          (MulOpposite.unop (antiAlgHom R t (-Matrix.adjugate γ) (neg_adjugate_det γ hdet)
            (MulOpposite.unop x)))) = MulOpposite.unop x := by simpa [hneg] using h
      exact MulOpposite.unop_injective (by simpa using h'))
    (antiAlgHomUnop_comp_antiAlgHom R t γ hdet)

/-- Underlying `R`-algebra homomorphism of `antiAct R t γ hdet`. -/
theorem antiAct_def (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    (antiAct R t γ hdet : GL2TorusSkein R t →ₐ[R] (GL2TorusSkein R t)ᵐᵒᵖ) =
      antiAlgHom R t γ hdet := by rfl

@[simp, grind =] theorem antiAct_curve (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (m n : ℤ) : antiAct R t γ hdet (curve R t m n) =
      MulOpposite.op (curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)) :=
  antiAlgHom_curve R t γ hdet m n

@[simp, grind =] theorem antiAct_wedge (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (r s : ℤ) : antiAct R t γ hdet (wedge R t r s) =
      MulOpposite.op (wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s)) :=
  antiAlgHom_wedge R t γ hdet r s

/-- The `R`-linear anti-automorphism `GL2TorusSkein R t → GL2TorusSkein R t` obtained by
unwrapping `MulOpposite` from `antiAct R t γ hdet`. -/
noncomputable def antiMap (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (x : GL2TorusSkein R t) : GL2TorusSkein R t :=
  MulOpposite.unop (antiAct R t γ hdet x)

/-- Definitional formula for `GL2TorusSkein.antiMap`. -/
theorem antiMap_def (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (x : GL2TorusSkein R t) :
    antiMap R t γ hdet x = MulOpposite.unop (antiAct R t γ hdet x) := by rfl

/-- `antiMap R t γ hdet` packaged as an `R`-linear map. -/
noncomputable def antiMapLinear (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    GL2TorusSkein R t →ₗ[R] GL2TorusSkein R t where
  toFun := antiMap R t γ hdet
  map_add' _ _ := by simp [antiMap]
  map_smul' _ _ := by simp [antiMap]

@[simp, grind =] theorem antiMapLinear_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (x : GL2TorusSkein R t) : antiMapLinear R t γ hdet x = antiMap R t γ hdet x := by rfl

@[simp, grind =] theorem antiMap_mul (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (x y : GL2TorusSkein R t) :
    antiMap R t γ hdet (x * y) = antiMap R t γ hdet y * antiMap R t γ hdet x := by simp [antiMap]

@[simp, grind =] theorem antiMap_one (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    antiMap R t γ hdet 1 = 1 := by simp [antiMap]

@[simp, grind =] theorem antiMap_zero (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    antiMap R t γ hdet 0 = 0 := by simp [antiMap]

@[simp, grind =] theorem antiMap_add (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (x y : GL2TorusSkein R t) :
    antiMap R t γ hdet (x + y) = antiMap R t γ hdet x + antiMap R t γ hdet y := by simp [antiMap]

@[simp, grind =] theorem antiMap_smul (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (r : R) (x : GL2TorusSkein R t) :
    antiMap R t γ hdet (r • x) = r • antiMap R t γ hdet x := by simp [antiMap]

@[simp, grind =] theorem antiMap_curve (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (m n : ℤ) : antiMap R t γ hdet (curve R t m n) =
      curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n) := by simp [antiMap]

@[simp, grind =] theorem antiMap_wedge (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (r s : ℤ) : antiMap R t γ hdet (wedge R t r s) =
      wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s) := by simp [antiMap]

/-- Composing two orientation-reversing anti-automorphisms recovers the `SL(2, ℤ)` action of
their matrix product. -/
theorem antiMap_comp_antiMap (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₁ : γ₁.det = -1) (h₂ : γ₂.det = -1) (x : GL2TorusSkein R t) :
    antiMap R t γ₁ h₁ (antiMap R t γ₂ h₂ x) =
      sl2Act R t ⟨γ₁ * γ₂, by rw [Matrix.det_mul, h₁, h₂]; norm_num⟩ x := by
  let γ₁₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨γ₁ * γ₂, by rw [Matrix.det_mul, h₁, h₂]; norm_num⟩
  let f : GL2TorusSkein R t →ₐ[R] GL2TorusSkein R t :=
    (antiAlgHomUnop R t γ₁ h₁).comp (antiAlgHom R t γ₂ h₂)
  have hf : f = sl2AlgHom R t γ₁₂ := by
    refine algHom_ext (fun m n ↦ ?_) (fun r s ↦ ?_)
    · rw [sl2AlgHom_curve]
      simp only [f, γ₁₂, AlgHom.comp_apply, antiAlgHom_curve, antiAlgHomUnop, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; congr 1 <;> ring
    · rw [sl2AlgHom_wedge]
      simp only [f, γ₁₂, AlgHom.comp_apply, antiAlgHom_wedge, antiAlgHomUnop, AlgHom.coe_mk,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; congr 1 <;> ring
  exact DFunLike.congr_fun hf x

end UniversalAndActions

/-! ### 4. Standard Curves and Chebyshev Recursion for Collinear $T$-Basis Curves -/

section ChebyshevRecursion
variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Standard (parallel-cabled, non-$T$) curve element $(m, n) \in G_t(\mathbb{T})$, defined as the
$d$-th power of the primitive curve $(m/d, n/d)_T$ where $d = \gcd(m, n)$ (and equal to $1$ at
$(0, 0)$). -/
noncomputable def stdCurve (m n : ℤ) : GL2TorusSkein R t :=
  curve R t (m / (Int.gcd m n : ℤ)) (n / (Int.gcd m n : ℤ)) ^ Int.gcd m n

/-- Definitional formula for `GL2TorusSkein.stdCurve`. -/
theorem stdCurve_def (m n : ℤ) :
    stdCurve R t m n =
      curve R t (m / (Int.gcd m n : ℤ)) (n / (Int.gcd m n : ℤ)) ^ Int.gcd m n := by rfl

@[simp, grind =] theorem stdCurve_zero_zero : stdCurve R t 0 0 = 1 := by simp [stdCurve]

/-- On any primitive slope $\gcd(a, b) = 1$, the standard curve agrees with the $T$-basis curve. -/
theorem stdCurve_of_gcd_one {a b : ℤ} (h : Int.gcd a b = 1) :
    stdCurve R t a b = curve R t a b := by simp [stdCurve, h]

/-- For a primitive slope $(a, b)$ and $d \in \mathbb{N}$, the standard curve $(da, db)$ is the
$d$-th power of $(a, b)_T$. -/
theorem stdCurve_smul_of_gcd_one (d : ℕ) {a b : ℤ} (h : Int.gcd a b = 1) :
    stdCurve R t ((d : ℤ) * a) ((d : ℤ) * b) = curve R t a b ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hgcd : Int.gcd ((d : ℤ) * a) ((d : ℤ) * b) = d := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast, h, mul_one]
    have hdZ : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [stdCurve, hgcd, Int.mul_ediv_cancel_left a hdZ, Int.mul_ediv_cancel_left b hdZ]

/-- Degree-2 Chebyshev relation: $(2a, 2b)_T = (a, b)_T^2 - 2 \wedge^{(a, b)}$. -/
theorem curve_two_smul (a b : ℤ) :
    curve R t (2 * a) (2 * b) = curve R t a b * curve R t a b - (2 : R) • wedge R t a b := by
  have h := curve_mul_curve R t a b a b
  rw [show a + a = 2 * a by ring, show b + b = 2 * b by ring, sub_self, sub_self,
    curve_zero_zero_eq, Algebra.smul_mul_assoc, one_mul] at h
  exact eq_sub_of_add_eq h.symm

/-- General integer Chebyshev recursion for collinear $T$-basis curves:
$((d + 2)a, (d + 2)b)_T = ((d + 1)a, (d + 1)b)_T (a, b)_T - (da, db)_T \wedge^{(a, b)}$. -/
theorem curve_add_two_smul (d a b : ℤ) :
    curve R t ((d + 2) * a) ((d + 2) * b) =
      curve R t ((d + 1) * a) ((d + 1) * b) * curve R t a b -
        curve R t (d * a) (d * b) * wedge R t a b := by
  have h := curve_mul_curve R t ((d + 1) * a) ((d + 1) * b) a b
  rw [show (d + 1) * a + a = (d + 2) * a by ring, show (d + 1) * b + b = (d + 2) * b by ring,
    show (d + 1) * a - a = d * a by ring, show (d + 1) * b - b = d * b by ring] at h
  exact eq_sub_of_add_eq h.symm

/-- Natural-number Chebyshev recursion for collinear $T$-basis curves:
$((d + 2)a, (d + 2)b)_T = ((d + 1)a, (d + 1)b)_T (a, b)_T - (da, db)_T \wedge^{(a, b)}$. -/
theorem curve_succ_mul (d : ℕ) (a b : ℤ) :
    curve R t (((d : ℤ) + 2) * a) (((d : ℤ) + 2) * b) =
      curve R t (((d : ℤ) + 1) * a) (((d : ℤ) + 1) * b) * curve R t a b -
        curve R t ((d : ℤ) * a) ((d : ℤ) * b) * wedge R t a b :=
  curve_add_two_smul R t (d : ℤ) a b

/-- Every curve generator $(a, b)_T$ commutes with the parallel exterior generator
$\wedge^{(a, b)}$. -/
theorem curve_comm_wedge_self (a b : ℤ) :
    curve R t a b * wedge R t a b = wedge R t a b * curve R t a b := by
  rw [curve_mul_wedge, show 2 * (a * b - b * a) = 0 by ring, zpow_zero, one_smul]

/-- Collinear $T$-basis curve elements commute in `GL2TorusSkein R t`. -/
theorem curve_smul_comm (d₁ d₂ a b : ℤ) :
    curve R t (d₁ * a) (d₁ * b) * curve R t (d₂ * a) (d₂ * b) =
      curve R t (d₂ * a) (d₂ * b) * curve R t (d₁ * a) (d₁ * b) := by
  rw [curve_mul_curve, curve_mul_curve,
    show d₁ * a + d₂ * a = d₂ * a + d₁ * a by ring,
    show d₁ * b + d₂ * b = d₂ * b + d₁ * b by ring]
  congr 1
  have hrev : curve R t (d₁ * a - d₂ * a) (d₁ * b - d₂ * b) =
      curve R t (d₂ * a - d₁ * a) (d₂ * b - d₁ * b) *
        wedge R t (d₁ * a - d₂ * a) (d₁ * b - d₂ * b) := by
    simpa [neg_sub] using (curve_mul_wedge_neg R t (d₂ * a - d₁ * a) (d₂ * b - d₁ * b)).symm
  rw [hrev, mul_assoc, wedge_mul_wedge,
    show 2 * ((d₁ * a - d₂ * a) * (d₂ * b) - (d₁ * b - d₂ * b) * (d₂ * a)) = 0 by ring,
    zpow_zero, one_smul, show d₁ * a - d₂ * a + d₂ * a = d₁ * a by ring,
    show d₁ * b - d₂ * b + d₂ * b = d₁ * b by ring]

end ChebyshevRecursion

end GL2TorusSkein

end KnotTheory
