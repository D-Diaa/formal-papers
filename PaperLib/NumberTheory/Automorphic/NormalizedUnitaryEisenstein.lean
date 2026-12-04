module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

/-!
# Kudla--Rallis--Tan Normalization of Unitary Siegel Eisenstein Series

Local and global normalization of degenerate principal series intertwining operators and Siegel
Eisenstein series on quasi-split unitary groups $U(m, m)$ attached to CM extensions $E/F$ of
number fields, following Kudla and Sweet (1997), Tan (1999), and Ichino (2007):

1. Siegel parabolic block matrices $p(a, b) = \mathrm{diag}(a, (a^*)^{-1}) u(b)$ in $U(m, m)(E)$,
   Weyl conjugation, CM norm-unit character invariance, and $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-3})$
   ground instances in ranks $2$ and $3$.
2. Local Dirichlet--Hecke normalizing products $b_{m, v}(s, \chi_v)$ and Gindikin--Karpelevich
   numerators $a_{m, v}(s, \chi_v)$ for $q_v \ge 2$, nonvanishing, and differentiability.
3. Unramified intertwining normalization $M_v^*(s) = \gamma_{m, v}(s, \chi_v) M_v(s)$, spherical
   preservation, pointwise involutivity, linear equivalences, and $K_v$-isotypic realizations.
4. Global reflection reindexing $j \mapsto m - 1 - j$ transforming $a_m^*(s, \chi)$ into
   $\varepsilon_m(s, \chi) b_m^*(-s, \chi^\vee)$ and $E^*(h, s, f) = E^*(h, -s, M^*(s) f)$.
5. Half-integer pole-locus control $2s \in \{1, \dots, m\}$, simple-pole bounds, holomorphy for
   nontrivial twists, punctured Laurent limits, and sharpness counterexamples.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Automorphic.NormalizedUnitaryEisenstein
open Complex Filter Finset
open scoped Matrix Topology

/-! ### 1. Concrete Siegel Parabolic and Levi Embeddings in Split Unitary Matrices -/
/-- Equivalence identifying $\mathrm{Fin}\,m \oplus \mathrm{Fin}\,m$ with $\mathrm{Fin}\,(2m)$. -/
def finDoubleEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (two_mul m).symm)
/-- Left-block index projection of the canonical bijection onto $\{0, \dots, m - 1\}$. -/
@[scoped simp] theorem finDoubleEquiv_inl {m : ℕ} (i : Fin m) :
    (finDoubleEquiv m (Sum.inl i) : ℕ) = i := rfl
/-- Bundled Siegel parabolic matrix pair $(a, b)$ of rank $m$ over $E$. -/
structure SiegelParabolic (m : ℕ) (E : Type*) where
  /-- Upper-left $m \times m$ Levi block $a$. -/
  levi : Matrix (Fin m) (Fin m) E
  /-- Upper-right $m \times m$ Hermitian translation block $b$. -/
  unip : Matrix (Fin m) (Fin m) E
/-- Extensionality for $m \times m$ Siegel parabolic pairs. -/
@[scoped ext] theorem SiegelParabolic.ext {m : ℕ} {E : Type*} {P Q : SiegelParabolic m E}
    (hlevi : P.levi = Q.levi) (hunip : P.unip = Q.unip) : P = Q :=
  match P, Q, hlevi, hunip with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Identity Siegel parabolic element $(I_m, 0)$. -/
scoped instance instOneSiegel (m : ℕ) (E : Type*) [DecidableEq (Fin m)] [Zero E] [One E] :
    One (SiegelParabolic m E) := ⟨⟨1, 0⟩⟩
/-- Levi projection of $(I_m, 0)$. -/
@[scoped simp] theorem one_levi (m : ℕ) (E : Type*) [DecidableEq (Fin m)] [Zero E] [One E] :
    (1 : SiegelParabolic m E).levi = 1 := rfl
/-- Unipotent projection of $(I_m, 0)$. -/
@[scoped simp] theorem one_unip (m : ℕ) (E : Type*) [DecidableEq (Fin m)] [Zero E] [One E] :
    (1 : SiegelParabolic m E).unip = 0 := rfl
/-- Siegel parabolic membership in rank $m \ge 1$: invertible Levi $\det(a)$ and $b^* = b$. -/
def IsSiegelElem {m : ℕ} {E : Type*} [CommRing E] [StarRing E] (P : SiegelParabolic m E) : Prop :=
  1 ≤ m ∧ IsUnit P.levi.det ∧ P.unipᴴ = P.unip
/-- Split skew-Hermitian $2m \times 2m$ Weyl matrix $J_m$ defining $U(m, m)$. -/
def splitSkewForm (m : ℕ) (E : Type*) [CommRing E] : Matrix (Fin (2 * m)) (Fin (2 * m)) E :=
  Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m)
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) E) 1 (-1) 0)
/-- Quasi-split unitary group predicate $g^* J_m g = J_m$ on $2m \times 2m$ matrices. -/
def IsSplitUnitary {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (g : Matrix (Fin (2 * m)) (Fin (2 * m)) E) : Prop :=
  gᴴ * splitSkewForm m E * g = splitSkewForm m E
/-- Contragredient conjugate transpose $(a^*)^{-1}$ of an $m \times m$ matrix $a$. -/
def hermitianDual {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : Matrix (Fin m) (Fin m) E) : Matrix (Fin m) (Fin m) E := (aᴴ)⁻¹
/-- Concrete Siegel Levi block-diagonal embedding $\mathrm{diag}(a, (a^*)^{-1})$. -/
def siegelLevi {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : Matrix (Fin m) (Fin m) E) : Matrix (Fin (2 * m)) (Fin (2 * m)) E :=
  Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) (Matrix.fromBlocks a 0 0 (hermitianDual a))
/-- Concrete Siegel unipotent upper-triangular embedding $u(b)$. -/
def siegelUnip {m : ℕ} {E : Type*} [CommRing E]
    (b : Matrix (Fin m) (Fin m) E) : Matrix (Fin (2 * m)) (Fin (2 * m)) E :=
  Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) (Matrix.fromBlocks 1 b 0 1)
/-- Full Siegel parabolic matrix embedding $p(a, b) = \mathrm{diag}(a, (a^*)^{-1}) u(b)$. -/
def siegelEmbed {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (P : SiegelParabolic m E) : Matrix (Fin (2 * m)) (Fin (2 * m)) E :=
  siegelLevi P.levi * siegelUnip P.unip
private theorem reindex_mul_double {m : ℕ} {E : Type*} [CommRing E]
    (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) A *
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) B =
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) (A * B) := by
  simpa only [Matrix.coe_reindexRingEquiv] using
    ((Matrix.reindexRingEquiv E (finDoubleEquiv m)).map_mul A B).symm
private theorem reindex_conjTranspose_double {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    (Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) A)ᴴ =
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) Aᴴ := by
  ext i j
  rfl
private theorem reindex_one_double (m : ℕ) (E : Type*) [CommRing E] :
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m)
    (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) = 1 := by
  simpa only [Matrix.coe_reindexRingEquiv] using
    (Matrix.reindexRingEquiv E (finDoubleEquiv m)).map_one
private theorem reindex_neg_double {m : ℕ} {E : Type*} [CommRing E]
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    -Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) A =
    Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m) (-A) := by
  ext i j
  rfl
private theorem isUnit_det_conjTranspose {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) : IsUnit aᴴ.det := by
  rw [Matrix.det_conjTranspose]
  exact ha.star
/-- Skew-Hermitian symmetry $J_m^* = -J_m$ and complex-structure square $J_m^2 = -I_{2m}$. -/
theorem splitSkewForm_conj_and_sq (m : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    (splitSkewForm m E)ᴴ = -splitSkewForm m E ∧ splitSkewForm m E * splitSkewForm m E = -1 := by
  constructor
  · rw [splitSkewForm, reindex_conjTranspose_double, reindex_neg_double]
    congr 1
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  · rw [splitSkewForm, reindex_mul_double, Matrix.fromBlocks_multiply]
    simp only [mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_zero]
    have hblk : Matrix.fromBlocks (-1 : Matrix (Fin m) (Fin m) E) 0 0 (-1) =
        -(1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) := by
      symm
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
      simp
    rw [hblk, ← reindex_neg_double, reindex_one_double]
/-- The Siegel Levi embedding sends $I_m$ to $I_{2m}$. -/
@[scoped simp] theorem siegelLevi_one (m : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    siegelLevi (1 : Matrix (Fin m) (Fin m) E) = 1 := by
  rw [siegelLevi, hermitianDual, Matrix.conjTranspose_one, inv_one, Matrix.fromBlocks_one]
  exact reindex_one_double m E
/-- The Siegel unipotent embedding sends $0$ to $I_{2m}$. -/
@[scoped simp] theorem siegelUnip_zero (m : ℕ) (E : Type*) [CommRing E] :
    siegelUnip (0 : Matrix (Fin m) (Fin m) E) = 1 := by
  rw [siegelUnip, Matrix.fromBlocks_one]
  exact reindex_one_double m E
/-- The full Siegel parabolic embedding sends $(I_m, 0)$ to $I_{2m}$. -/
@[scoped simp] theorem siegelEmbed_one (m : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    siegelEmbed (1 : SiegelParabolic m E) = 1 := by
  rw [siegelEmbed, one_levi, one_unip, siegelLevi_one, siegelUnip_zero, mul_one]
/-- Multiplicative homomorphism law $\mathrm{siegelLevi}(a_1 a_2) = \mathrm{siegelLevi}(a_1)
\mathrm{siegelLevi}(a_2)$ for invertible $m \times m$ Levi blocks. -/
theorem siegelLevi_mul {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a₁ a₂ : Matrix (Fin m) (Fin m) E} (ha₁ : IsUnit a₁.det) (ha₂ : IsUnit a₂.det) :
    siegelLevi (a₁ * a₂) = siegelLevi a₁ * siegelLevi a₂ := by
  have hd : hermitianDual (a₁ * a₂) = hermitianDual a₁ * hermitianDual a₂ := by
    rw [hermitianDual, hermitianDual, hermitianDual, Matrix.conjTranspose_mul]
    refine Matrix.inv_eq_right_inv ?_
    calc
      a₂ᴴ * a₁ᴴ * ((a₁ᴴ)⁻¹ * (a₂ᴴ)⁻¹) = a₂ᴴ * (a₁ᴴ * (a₁ᴴ)⁻¹) * (a₂ᴴ)⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = a₂ᴴ * 1 * (a₂ᴴ)⁻¹ := by rw [Matrix.mul_nonsing_inv a₁ᴴ (isUnit_det_conjTranspose ha₁)]
      _ = 1 := by rw [mul_one, Matrix.mul_nonsing_inv a₂ᴴ (isUnit_det_conjTranspose ha₂)]
  rw [siegelLevi, siegelLevi, siegelLevi, reindex_mul_double, Matrix.fromBlocks_multiply, hd]
  simp
/-- Additive-to-multiplicative law $u(b_1 + b_2) = u(b_1) u(b_2)$ on the unipotent radical. -/
theorem siegelUnip_add {m : ℕ} {E : Type*} [CommRing E] (b₁ b₂ : Matrix (Fin m) (Fin m) E) :
    siegelUnip (b₁ + b₂) = siegelUnip b₁ * siegelUnip b₂ := by
  rw [siegelUnip, siegelUnip, siegelUnip, reindex_mul_double, Matrix.fromBlocks_multiply]
  simp [add_comm]
/-- Every invertible Levi block $a \in \mathrm{GL}_m(E)$ embeds into $U(m, m)(E)$. -/
theorem isSplitUnitary_siegelLevi {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) : IsSplitUnitary (siegelLevi a) := by
  have hmul₁ : aᴴ * (aᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv aᴴ (isUnit_det_conjTranspose ha)
  have hinvH : ((aᴴ)⁻¹)ᴴ = a⁻¹ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (Matrix.conjTranspose_nonsing_inv a).symm
  have hmul₂ : ((aᴴ)⁻¹)ᴴ * a = 1 := by rw [hinvH, Matrix.nonsing_inv_mul a ha]
  rw [IsSplitUnitary, siegelLevi, splitSkewForm, reindex_conjTranspose_double]
  rw [reindex_mul_double, reindex_mul_double]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hermitianDual, hmul₁, hmul₂]
/-- A Siegel unipotent matrix $u(b)$ lies in $U(m, m)(E)$ if and only if $b^* = b$. -/
theorem isSplitUnitary_siegelUnip_iff {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (b : Matrix (Fin m) (Fin m) E) : IsSplitUnitary (siegelUnip b) ↔ bᴴ = b := by
  rw [IsSplitUnitary, siegelUnip, splitSkewForm, reindex_conjTranspose_double]
  rw [reindex_mul_double, reindex_mul_double]
  rw [(Matrix.reindex (finDoubleEquiv m) (finDoubleEquiv m)).injective.eq_iff]
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj,
    neg_add_eq_zero, eq_comm]
/-- Every Siegel parabolic element $P = (a, b)$ embeds into $U(m, m)(E)$. -/
theorem isSplitUnitary_siegelEmbed {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {P : SiegelParabolic m E} (hP : IsSiegelElem P) : IsSplitUnitary (siegelEmbed P) := by
  have hL : IsSplitUnitary (siegelLevi P.levi) := isSplitUnitary_siegelLevi hP.2.1
  have hU : IsSplitUnitary (siegelUnip P.unip) := (isSplitUnitary_siegelUnip_iff P.unip).mpr hP.2.2
  rw [IsSplitUnitary, siegelEmbed, Matrix.conjTranspose_mul]
  calc
    (siegelUnip P.unip)ᴴ * (siegelLevi P.levi)ᴴ * splitSkewForm m E *
        (siegelLevi P.levi * siegelUnip P.unip)
      = (siegelUnip P.unip)ᴴ * ((siegelLevi P.levi)ᴴ * splitSkewForm m E * siegelLevi P.levi) *
          siegelUnip P.unip := by simp only [Matrix.mul_assoc]
    _ = (siegelUnip P.unip)ᴴ * splitSkewForm m E * siegelUnip P.unip := by rw [hL]
    _ = splitSkewForm m E := hU
/-- Determinant formula $\det(\mathrm{diag}(a, (a^*)^{-1})) = \det(a) (\overline{\det a})^{-1}$
and nonvanishing over a field $E$ with involution. -/
theorem det_siegelLevi {m : ℕ} {E : Type*} [Field E] [StarRing E]
    {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) :
    (siegelLevi a).det = a.det * (star a.det)⁻¹ ∧ (siegelLevi a).det ≠ 0 := by
  have heq : (siegelLevi a).det = a.det * (star a.det)⁻¹ := by
    rw [siegelLevi, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
    rw [hermitianDual, Matrix.det_nonsing_inv, Matrix.det_conjTranspose, Ring.inverse_eq_inv']
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero ha.ne_zero (inv_ne_zero (star_ne_zero.mpr ha.ne_zero))
/-- Determinant of $p(a, b)$ equals $\det(a) (\overline{\det a})^{-1} \ne 0$ over a field $E$. -/
theorem det_siegelEmbed {m : ℕ} {E : Type*} [Field E] [StarRing E]
    {P : SiegelParabolic m E} (hP : IsSiegelElem P) :
    (siegelEmbed P).det = P.levi.det * (star P.levi.det)⁻¹ ∧ (siegelEmbed P).det ≠ 0 := by
  have hU_det : (siegelUnip P.unip).det = 1 := by
    rw [siegelUnip, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [siegelEmbed, Matrix.det_mul, hU_det, mul_one]
  exact det_siegelLevi hP.2.1
/-- Weyl conjugation $(-J_m) \mathrm{diag}(a, (a^*)^{-1}) J_m = \mathrm{diag}((a^*)^{-1}, a)$. -/
theorem weyl_conj_siegelLevi {m : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) :
    (-splitSkewForm m E) * siegelLevi a * splitSkewForm m E = siegelLevi (hermitianDual a) := by
  have hdouble : hermitianDual (hermitianDual a) = a := by
    rw [hermitianDual, hermitianDual]
    have h2 : ((aᴴ)⁻¹)ᴴ = a⁻¹ := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose (Matrix.conjTranspose_nonsing_inv a).symm
    rw [h2]
    exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul a ha)
  rw [splitSkewForm, siegelLevi, siegelLevi, reindex_neg_double, reindex_mul_double,
    reindex_mul_double]
  congr 1
  rw [Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hdouble]
  simp
/-- Over CM number fields $E / F$, any character $\chi : E^\times \to \mathbb{C}^\times$ trivial on
$F^\times$-norms $u \cdot \bar{u}$ agrees on $\det((a^*)^{-1})$ and $\det(a)$. -/
theorem cm_levi_char_hermitianDual {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [StarRing E] {m : ℕ} (χ : Eˣ →* ℂˣ)
    (hcm : ∀ x : E, ∃ c : F, x * star x = algebraMap F E c)
    (htriv : ∀ c : F, ∀ hc : IsUnit (algebraMap F E c), χ hc.unit = 1)
    {a : Matrix (Fin m) (Fin m) E} (ha : IsUnit a.det) :
    0 < Module.finrank F E ∧ ∃ u dualU : Eˣ, (u : E) = a.det ∧
      (dualU : E) = (hermitianDual a).det ∧ χ dualU = χ u := by
  let u : Eˣ := ha.unit
  have hsu : IsUnit (star (u : E)) := ha.star
  obtain ⟨c, hc_eq⟩ := hcm (u : E)
  have hc_unit : IsUnit (algebraMap F E c) := hc_eq ▸ u.isUnit.mul hsu
  refine ⟨Module.finrank_pos, u, (hsu.unit)⁻¹, rfl, ?_, ?_⟩
  · change ((hsu.unit)⁻¹ : Eˣ) = ((aᴴ)⁻¹).det
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, Matrix.det_nonsing_inv,
      Matrix.det_conjTranspose, Ring.inverse_eq_inv']
    rfl
  · have hprod_eq : u * hsu.unit = hc_unit.unit := Units.ext hc_eq
    change χ (hsu.unit)⁻¹ = χ u
    rw [map_inv, inv_eq_iff_mul_eq_one, ← map_mul, mul_comm, hprod_eq]
    exact htriv c hc_unit
/-- Non-square witness for $-1$ in $\mathbb{Q}$, enabling $\mathbb{Q}(i)$ synthesis. -/
scoped instance instGaussFact : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
/-- Non-square witness for $-3$ in $\mathbb{Q}$, enabling $\mathbb{Q}(\sqrt{-3})$ synthesis. -/
scoped instance instEisenFact : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
/-- Rank-$2$ Siegel parabolic ground element over the CM field $\mathbb{Q}(i)$. -/
def gaussSiegelTwo : SiegelParabolic 2 (QuadraticAlgebra ℚ (-1 : ℚ) 0) where
  levi := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then ⟨2, 1⟩
    else if i = 0 ∧ j = 1 then ⟨1, 0⟩ else if i = 1 ∧ j = 0 then ⟨0, 0⟩ else ⟨1, -1⟩
  unip :=
    let u : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then ⟨2, 0⟩
        else if i = 0 ∧ j = 1 then ⟨1, 2⟩ else if i = 1 ∧ j = 1 then ⟨-1, 0⟩ else 0
    u + uᴴ
/-- Rank-$3$ Siegel parabolic ground element over the CM field $\mathbb{Q}(\sqrt{-3})$. -/
def eisenSiegelThree : SiegelParabolic 3 (QuadraticAlgebra ℚ (-3 : ℚ) 0) where
  levi := Matrix.of fun i j : Fin 3 ↦ if i = j then
      if (i : ℕ) = 0 then ⟨1, 1⟩ else if (i : ℕ) = 1 then ⟨2, 0⟩ else ⟨1, -1⟩
    else 0
  unip :=
    let u : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℚ (-3 : ℚ) 0) :=
      Matrix.of fun i j : Fin 3 ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then ⟨2, 1⟩
        else if i = j then ⟨(i : ℚ) + 1, 0⟩ else 0
    u + uᴴ

/-! ### 2. Local Dirichlet--Hecke $L$-Factors $b_{m, v}(s, \chi_v)$ and $a_{m, v}(s, \chi_v)$ -/
/-- Local unramified Euler parameters $(m, q_v, \alpha_v, \omega_v)$ at a finite place $v$. -/
structure LocalEulerParam where
  /-- Siegel rank $m$. -/
  rank : ℕ
  /-- Local residue field cardinality $q_v$. -/
  card : ℕ
  /-- Local Satake parameter $\alpha_v = \chi_v(\varpi_v) \in \mathbb{C}$. -/
  satake : ℂ
  /-- Local quadratic norm character sign $\omega_v \in \{\pm 1\} \subset \mathbb{C}$. -/
  quadSign : ℂ
/-- Extensionality for local Euler parameters. -/
@[scoped ext] theorem LocalEulerParam.ext {L₁ L₂ : LocalEulerParam} (hr : L₁.rank = L₂.rank)
    (hc : L₁.card = L₂.card) (hs : L₁.satake = L₂.satake) (hq : L₁.quadSign = L₂.quadSign) :
    L₁ = L₂ :=
  match L₁, L₂, hr, hc, hs, hq with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Unramified unitary conditions: $m \ge 1$, $q_v \ge 2$, $|\alpha_v| = 1$, $\omega_v^2 = 1$. -/
def IsUnramified (L : LocalEulerParam) : Prop :=
  1 ≤ L.rank ∧ 2 ≤ L.card ∧ ‖L.satake‖ = 1 ∧ L.quadSign ^ 2 = 1
/-- Contragredient local Euler parameter replacing $\alpha_v$ by $\overline{\alpha_v}$. -/
def dualLocal (L : LocalEulerParam) : LocalEulerParam :=
  ⟨L.rank, L.card, star L.satake, L.quadSign⟩
/-- Contragredient involution $(L^\vee)^\vee = L$ on local Euler parameters. -/
@[scoped simp] theorem dualLocal_dualLocal (L : LocalEulerParam) : dualLocal (dualLocal L) = L :=
  LocalEulerParam.ext rfl rfl (star_star L.satake) rfl
/-- Preservation of unramified unitary parameter conditions under contragredient duality. -/
theorem IsUnramified.dual {L : LocalEulerParam} (hL : IsUnramified L) :
    IsUnramified (dualLocal L) := by
  refine ⟨hL.1, hL.2.1, ?_, hL.2.2.2⟩
  change ‖star L.satake‖ = 1
  rw [norm_star]
  exact hL.2.2.1
/-- Local Euler denominator $1 - \alpha q^{-w}$. -/
def eulerDenom (α : ℂ) (q : ℕ) (w : ℂ) : ℂ := 1 - α * (q : ℂ) ^ (-w)
/-- Local Euler factor $(1 - \alpha q^{-w})^{-1}$. -/
def eulerFactor (α : ℂ) (q : ℕ) (w : ℂ) : ℂ := (eulerDenom α q w)⁻¹
/-- Local normalizing denominator $\prod_{j=0}^{m-1} (1 - \alpha_v \omega_v^{m - j}
q_v^{-(2s + m - j)})$. -/
def localNormDenom (L : LocalEulerParam) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range L.rank, eulerDenom (L.satake * L.quadSign ^ ((L.rank : ℤ) - (j : ℤ))) L.card
      (2 * s + (L.rank : ℂ) - (j : ℂ))
/-- Local Kudla--Rallis--Tan normalizing $L$-factor product $b_{m, v}(s, \chi_v)$. -/
def localNormFactor (L : LocalEulerParam) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range L.rank, eulerFactor (L.satake * L.quadSign ^ ((L.rank : ℤ) - (j : ℤ))) L.card
      (2 * s + (L.rank : ℂ) - (j : ℂ))
/-- Local Gindikin--Karpelevich denominator $\prod_{j=0}^{m-1} (1 - \alpha_v \omega_v^{j + 1}
q_v^{-(2s - j)})$. -/
def localGkDenom (L : LocalEulerParam) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range L.rank, eulerDenom (L.satake * L.quadSign ^ (j + 1)) L.card (2 * s - (j : ℂ))
/-- Local Gindikin--Karpelevich $L$-factor numerator $a_{m, v}(s, \chi_v)$. -/
def localGkNum (L : LocalEulerParam) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range L.rank, eulerFactor (L.satake * L.quadSign ^ (j + 1)) L.card (2 * s - (j : ℂ))
/-- Guarded natural-subtraction form of the $j$-th Euler factor of $b_{m, v}(s, \chi_v)$ for
$j \le m$. -/
theorem localNormFactor_term_eq_sub (L : LocalEulerParam) (s : ℂ) {j : ℕ} (hj : j ≤ L.rank) :
    eulerFactor (L.satake * L.quadSign ^ ((L.rank : ℤ) - (j : ℤ))) L.card
    (2 * s + (L.rank : ℂ) - (j : ℂ)) = (1 - L.satake * L.quadSign ^ (L.rank - j) *
    (L.card : ℂ) ^ (-(2 * s + ((L.rank - j : ℕ) : ℂ))))⁻¹ := by
  rw [eulerFactor, eulerDenom, (Int.ofNat_sub hj).symm, zpow_natCast, add_sub_assoc,
    (Nat.cast_sub hj).symm]
/-- Inverse-product identity $b_{m, v}(s, \chi_v) = \mathrm{localNormDenom}(L, s)^{-1}$ and
cancellation on the nonvanishing locus. -/
theorem localNormFactor_eq_inv_denom (L : LocalEulerParam) {s : ℂ}
    (hden : localNormDenom L s ≠ 0) : localNormFactor L s = (localNormDenom L s)⁻¹ ∧
    localNormDenom L s * localNormFactor L s = 1 := by
  have heq : localNormFactor L s = (localNormDenom L s)⁻¹ := by
    rw [localNormFactor, localNormDenom]
    simp only [eulerFactor, Finset.prod_inv_distrib]
  exact ⟨heq, heq ▸ mul_inv_cancel₀ hden⟩
/-- Inverse-product identity $a_{m, v}(s, \chi_v) = \mathrm{localGkDenom}(L, s)^{-1}$ and
cancellation on the nonvanishing locus. -/
theorem localGkNum_eq_inv_denom (L : LocalEulerParam) {s : ℂ} (hden : localGkDenom L s ≠ 0) :
    localGkNum L s = (localGkDenom L s)⁻¹ ∧ localGkDenom L s * localGkNum L s = 1 := by
  have heq : localGkNum L s = (localGkDenom L s)⁻¹ := by
    rw [localGkNum, localGkDenom]
    simp only [eulerFactor, Finset.prod_inv_distrib]
  exact ⟨heq, heq ▸ mul_inv_cancel₀ hden⟩
/-- Norm of the Dirichlet monomial $\alpha q^{-w}$ for $|\alpha| = 1$ and $q \ge 2$. -/
theorem norm_satake_mul_cpow_neg {α : ℂ} {q : ℕ} (hα : ‖α‖ = 1) (hq : 2 ≤ q) (w : ℂ) :
    ‖α * (q : ℂ) ^ (-w)‖ = (q : ℝ) ^ (-w.re) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  rw [norm_mul, hα, one_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-w), Complex.neg_re]
/-- Strict contraction $\|\alpha q^{-w}\| < 1$ on $\mathrm{Re}(w) > 0$ for $\|\alpha\| \le 1$ and
$q \ge 2$. -/
theorem norm_satake_mul_cpow_lt_one {α : ℂ} {q : ℕ} (hα : ‖α‖ ≤ 1) (hq : 2 ≤ q)
    {w : ℂ} (hw : 0 < w.re) : ‖α * (q : ℂ) ^ (-w)‖ < 1 := by
  have hq_gt : (1 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq_gt
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-w),
    Complex.neg_re]
  calc
    ‖α‖ * (q : ℝ) ^ (-w.re) ≤ 1 * (q : ℝ) ^ (-w.re) :=
      mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg hq_pos.le (-w.re))
    _ = (q : ℝ) ^ (-w.re) := one_mul _
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_gt (neg_lt_zero.mpr hw)
/-- Nonvanishing of $1 - \alpha q^{-w}$ and $(1 - \alpha q^{-w})^{-1}$ for $\|\alpha\| \le 1$,
$q \ge 2$, and $\mathrm{Re}(w) > 0$. -/
theorem eulerDenom_and_factor_ne_zero {α : ℂ} {q : ℕ} (hα : ‖α‖ ≤ 1) (hq : 2 ≤ q)
    {w : ℂ} (hw : 0 < w.re) : eulerDenom α q w ≠ 0 ∧ eulerFactor α q w ≠ 0 := by
  have hlt : ‖α * (q : ℂ) ^ (-w)‖ < 1 := norm_satake_mul_cpow_lt_one hα hq hw
  have hden : eulerDenom α q w ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨hden, inv_ne_zero hden⟩
/-- Reverse-triangle lower bound $1 - q^{-\mathrm{Re}(w)} \le \|1 - \alpha q^{-w}\|$ for
$\|\alpha\| = 1$ and $q \ge 2$. -/
theorem one_sub_rpow_le_norm_eulerDenom {α : ℂ} {q : ℕ} (hα : ‖α‖ = 1) (hq : 2 ≤ q) (w : ℂ) :
    1 - (q : ℝ) ^ (-w.re) ≤ ‖eulerDenom α q w‖ := by
  simpa only [eulerDenom, norm_one, norm_satake_mul_cpow_neg hα hq w] using
    norm_sub_norm_le (1 : ℂ) (α * (q : ℂ) ^ (-w))
private theorem norm_quadSign_zpow_eq_one {L : LocalEulerParam} (hL : IsUnramified L) (k : ℤ) :
    ‖L.satake * L.quadSign ^ k‖ = 1 := by
  have hsq : ‖L.quadSign‖ ^ 2 = 1 := by rw [← norm_pow, hL.2.2.2, norm_one]
  have hqnorm : ‖L.quadSign‖ = 1 := by nlinarith [norm_nonneg L.quadSign]
  rw [norm_mul, hL.2.2.1, one_mul, norm_zpow, hqnorm, one_zpow]
private theorem eulerDenom_ne_zero_of_re_ne {α : ℂ} {q : ℕ} (hα : ‖α‖ = 1) (hq : 2 ≤ q)
    {w : ℂ} (hw : w.re ≠ 0) : eulerDenom α q w ≠ 0 := by
  intro h0
  unfold eulerDenom at h0
  have heq1 : (q : ℝ) ^ (-w.re) = 1 := by
    rw [← norm_satake_mul_cpow_neg hα hq w, (sub_eq_zero.mp h0).symm, norm_one]
  have hq_gt : (1 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · linarith [Real.one_lt_rpow hq_gt (neg_pos.mpr hlt)]
  · linarith [Real.rpow_lt_one_of_one_lt_of_neg hq_gt (neg_lt_zero.mpr hgt)]
private theorem cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  refine left_ne_zero_of_mul_eq_one (b := z ^ (-w)) ?_
  rw [← Complex.cpow_add _ _ hz, add_neg_cancel, Complex.cpow_zero]
private theorem differentiable_eulerDenom (α : ℂ) {q : ℕ} (hq : 2 ≤ q) :
    Differentiable ℂ (eulerDenom α q) := fun w ↦ by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold eulerDenom
  exact (differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const α).mul (differentiableAt_id.neg.const_cpow (Or.inl hq0)))
private theorem differentiableAt_two_mul_shift (b c s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z + b - c) s :=
  (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).add
    (differentiableAt_const b)).sub (differentiableAt_const c)
private theorem differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (s : ℂ)
    (hF : ∀ i ∈ S, DifferentiableAt ℂ (F i) s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∏ i ∈ S, F i z) s := by
  induction S using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | cons a T ha ih =>
    have hhead : DifferentiableAt ℂ (F a) s := hF a (Finset.mem_cons_self a T)
    have htail : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ i ∈ T, F i z) s :=
      ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    simp only [Finset.prod_cons]
    exact hhead.mul htail
/-- Nonvanishing of $b_{m, v}(s, \chi_v)$ on $\mathrm{Re}(s) > -1 / 2$, covering $\mathrm{Re}(s) =
0$. -/
theorem localNormFactor_ne_zero_of_half_lt {L : LocalEulerParam} (hL : IsUnramified L)
    {s : ℂ} (hs : -((1 : ℝ) / 2) < s.re) : localNormDenom L s ≠ 0 ∧ localNormFactor L s ≠ 0 := by
  have hterm_ne : ∀ j ∈ Finset.range L.rank,
      eulerDenom (L.satake * L.quadSign ^ ((L.rank : ℤ) - (j : ℤ))) L.card
        (2 * s + (L.rank : ℂ) - (j : ℂ)) ≠ 0 := fun j hj ↦ by
    have hj_real : (j : ℝ) + 1 ≤ (L.rank : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hw_re : 0 < (2 * s + (L.rank : ℂ) - (j : ℂ)).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    exact (eulerDenom_and_factor_ne_zero (norm_quadSign_zpow_eq_one hL _).le hL.2.1 hw_re).1
  have hden_ne : localNormDenom L s ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm_ne
  exact ⟨hden_ne, (localNormFactor_eq_inv_denom L hden_ne).1 ▸ inv_ne_zero hden_ne⟩
/-- Nonvanishing and differentiability of $b_{m, v}(s, \chi_v)$ on $\mathrm{Re}(s) > 0$. -/
theorem localNormFactor_ne_zero_and_diffAt {L : LocalEulerParam} (hL : IsUnramified L)
    {s : ℂ} (hs : 0 < s.re) : localNormDenom L s ≠ 0 ∧ localNormFactor L s ≠ 0 ∧
    DifferentiableAt ℂ (localNormFactor L) s := by
  obtain ⟨hden_ne, hfac_ne⟩ := localNormFactor_ne_zero_of_half_lt hL (s := s) (by linarith)
  have hterm_ne := Finset.prod_ne_zero_iff.mp hden_ne
  refine ⟨hden_ne, hfac_ne, differentiableAt_finset_prod (Finset.range L.rank) _ s fun j hj ↦ ?_⟩
  exact ((differentiable_eulerDenom _ hL.2.1 _).comp s
    (differentiableAt_two_mul_shift (L.rank : ℂ) (j : ℂ) s)).inv (hterm_ne j hj)
/-- Nonvanishing and differentiability of $a_{m, v}(s, \chi_v)$ on $\mathrm{Re}(s) > m / 2$. -/
theorem localGkNum_ne_zero_and_diffAt {L : LocalEulerParam} (hL : IsUnramified L)
    {s : ℂ} (hs : (L.rank : ℝ) / 2 < s.re) : localGkDenom L s ≠ 0 ∧ localGkNum L s ≠ 0 ∧
    DifferentiableAt ℂ (localGkNum L) s := by
  have hterm_ne : ∀ j ∈ Finset.range L.rank,
      eulerDenom (L.satake * L.quadSign ^ (j + 1)) L.card (2 * s - (j : ℂ)) ≠ 0 := fun j hj ↦ by
    have hj_real : (j : ℝ) < (L.rank : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
    have hw_re : 0 < (2 * s - (j : ℂ)).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    have hnorm : ‖L.satake * L.quadSign ^ (j + 1)‖ ≤ 1 :=
      zpow_natCast L.quadSign (j + 1) ▸ (norm_quadSign_zpow_eq_one hL _).le
    exact (eulerDenom_and_factor_ne_zero hnorm hL.2.1 hw_re).1
  have hden_ne : localGkDenom L s ≠ 0 := Finset.prod_ne_zero_iff.mpr hterm_ne
  have hfac_ne : localGkNum L s ≠ 0 :=
    (localGkNum_eq_inv_denom L hden_ne).1 ▸ inv_ne_zero hden_ne
  refine ⟨hden_ne, hfac_ne, differentiableAt_finset_prod (Finset.range L.rank) _ s fun j hj ↦ ?_⟩
  have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z - (j : ℂ)) s := by
    simpa only [add_zero] using differentiableAt_two_mul_shift 0 (j : ℂ) s
  exact ((differentiable_eulerDenom _ hL.2.1 _).comp s hlin).inv (hterm_ne j hj)

/-! ### 3. Local Unramified Gindikin--Karpelevich Intertwining and Normalization -/
/-- Unramified Gindikin--Karpelevich scalar ratio $c_{m, v}(s, \chi_v) = a_{m, v} / b_{m, v}$. -/
def localGkRatio (L : LocalEulerParam) (s : ℂ) : ℂ := localGkNum L s / localNormFactor L s
/-- Unramified local normalizing factor $\gamma_{m, v}(s, \chi_v) = b_{m, v} / a_{m, v}$. -/
def localGamma (L : LocalEulerParam) (s : ℂ) : ℂ := localNormFactor L s / localGkNum L s
/-- Reciprocal cancellation $\gamma_{m, v}(s) c_{m, v}(s) = 1$ on the non-polar locus. -/
theorem localGamma_mul_localGkRatio (L : LocalEulerParam) {s : ℂ}
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0) :
    localGamma L s * localGkRatio L s = 1 := by
  rw [localGamma, localGkRatio, div_mul_div_comm, mul_comm (localNormFactor L s)]
  exact div_self (mul_ne_zero ha hb)
/-- Unconditional nonvanishing and reciprocal law on the Siegel half-plane $\mathrm{Re}(s) > m /
2$. -/
theorem localGamma_ne_zero_of_re_gt {L : LocalEulerParam} (hL : IsUnramified L)
    {s : ℂ} (hs : (L.rank : ℝ) / 2 < s.re) : localGamma L s ≠ 0 ∧ localGkRatio L s ≠ 0 ∧
    localGamma L s * localGkRatio L s = 1 := by
  have hs_pos : 0 < s.re := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg L.rank) (by norm_num)) hs
  have ha : localGkNum L s ≠ 0 := (localGkNum_ne_zero_and_diffAt hL hs).2.1
  have hb : localNormFactor L s ≠ 0 := (localNormFactor_ne_zero_and_diffAt hL hs_pos).2.1
  exact ⟨div_ne_zero hb ha, div_ne_zero ha hb, localGamma_mul_localGkRatio L ha hb⟩
/-- Normalized local intertwining operator $M_v^*(s) = \gamma_{m, v}(s, \chi_v) M_v(s)$. -/
def normLocalOp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) (s : ℂ) : V →ₗ[ℂ] V := localGamma L s • M s
/-- Pointwise evaluation of the normalized local intertwining operator $M_v^*(s)$. -/
@[scoped simp] theorem normLocalOp_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) (s : ℂ) (f : V) :
    normLocalOp L M s f = localGamma L s • M s f := rfl
/-- Exact spherical vector preservation $M_v^*(s) f_{v, s}^0 = f_{v, -s}^0$ on the non-polar
locus. -/
theorem normLocalOp_spherical {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) (sph : ℂ → V) {s : ℂ}
    (hsph : M s (sph s) = localGkRatio L s • sph (-s))
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0) :
    normLocalOp L M s (sph s) = sph (-s) := by
  rw [normLocalOp_apply, hsph, smul_smul, localGamma_mul_localGkRatio L ha hb, one_smul]
/-- Pointwise contragredient involutivity $M_{v, \chi^\vee}^*(-s)(M_{v, \chi}^*(s) f) = f$ under
the Plancherel scalar law. -/
theorem normLocalOp_comp_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L L' : LocalEulerParam) (M M' : ℂ → (V →ₗ[ℂ] V)) {s : ℂ}
    (hplan : ∀ f : V, M' (-s) (M s f) = (localGkRatio L s * localGkRatio L' (-s)) • f)
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0)
    (ha' : localGkNum L' (-s) ≠ 0) (hb' : localNormFactor L' (-s) ≠ 0) :
    ∀ f : V, normLocalOp L' M' (-s) (normLocalOp L M s f) = f := by
  intro f
  rw [normLocalOp_apply, normLocalOp_apply, map_smul, hplan f, smul_smul, smul_smul]
  have hprod : localGamma L' (-s) * localGamma L s *
      (localGkRatio L s * localGkRatio L' (-s)) = 1 := by
    calc
      localGamma L' (-s) * localGamma L s * (localGkRatio L s * localGkRatio L' (-s))
        = (localGamma L s * localGkRatio L s) * (localGamma L' (-s) * localGkRatio L' (-s)) := by
          ring
      _ = 1 := by rw [localGamma_mul_localGkRatio L ha hb,
        localGamma_mul_localGkRatio L' ha' hb', mul_one]
  rw [hprod, one_smul]
/-- Pointwise involutivity $\forall f, M_v^*(-s)(M_v^*(s) f) = f$ on the non-polar locus. -/
theorem normLocalOp_involutive {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) {s : ℂ}
    (hplan : ∀ f : V, M (-s) (M s f) = (localGkRatio L s * localGkRatio L (-s)) • f)
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0)
    (ha' : localGkNum L (-s) ≠ 0) (hb' : localNormFactor L (-s) ≠ 0) :
    ∀ f : V, normLocalOp L M (-s) (normLocalOp L M s f) = f :=
  normLocalOp_comp_dual L L M M hplan ha hb ha' hb'
/-- Bundled $\mathbb{C}$-linear equivalence $V \simeq_{\mathbb{C}} V$ induced by $(M_v^*(s),
M_v^*(-s))$ on the double non-polar locus. -/
def normLocalEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) {s : ℂ}
    (hplan_pos : ∀ f : V, M (-s) (M s f) = (localGkRatio L s * localGkRatio L (-s)) • f)
    (hplan_neg : ∀ f : V, M s (M (-s) f) = (localGkRatio L (-s) * localGkRatio L s) • f)
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0)
    (ha' : localGkNum L (-s) ≠ 0) (hb' : localNormFactor L (-s) ≠ 0) : V ≃ₗ[ℂ] V :=
  { normLocalOp L M s with
    invFun := normLocalOp L M (-s)
    left_inv := normLocalOp_involutive L M hplan_pos ha hb ha' hb'
    right_inv := fun f ↦ by
      have ha'' : localGkNum L (-(-s)) ≠ 0 := by simpa only [neg_neg] using ha
      have hb'' : localNormFactor L (-(-s)) ≠ 0 := by simpa only [neg_neg] using hb
      have hp' : ∀ g : V, M (-(-s)) (M (-s) g) =
          (localGkRatio L (-s) * localGkRatio L (-(-s))) • g := fun g ↦ by
        simpa only [neg_neg] using hplan_neg g
      change normLocalOp L M s (normLocalOp L M (-s) f) = f
      simpa only [neg_neg] using normLocalOp_involutive L M (s := -s) hp' ha' hb' ha'' hb'' f }
/-- Forward evaluation of the bundled local equivalence agrees with $M_v^*(s)$. -/
@[scoped simp] theorem normLocalEquiv_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : LocalEulerParam) (M : ℂ → (V →ₗ[ℂ] V)) {s : ℂ}
    (hplan_pos : ∀ f : V, M (-s) (M s f) = (localGkRatio L s * localGkRatio L (-s)) • f)
    (hplan_neg : ∀ f : V, M s (M (-s) f) = (localGkRatio L (-s) * localGkRatio L s) • f)
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0)
    (ha' : localGkNum L (-s) ≠ 0) (hb' : localNormFactor L (-s) ≠ 0) (f : V) :
    normLocalEquiv L M hplan_pos hplan_neg ha hb ha' hb' f = normLocalOp L M s f := rfl
/-- Concrete $s$-dependent spherical standard section $f_{v, s}^0 \in (\mathrm{Fin}\,m \to
\mathbb{C})$ supported on $i = 0$ with value $q_v^{-s}$. -/
def sphericalSec (L : LocalEulerParam) (s : ℂ) : Fin L.rank → ℂ :=
  fun i ↦ if (i : ℕ) = 0 then (L.card : ℂ) ^ (-s) else 0
/-- Concrete unnormalized $K_v$-isotypic local intertwining operator $M_v(s)$ on
$\mathrm{Fin}\,m \to \mathbb{C}$. -/
def unramifiedOp (L : LocalEulerParam) (s : ℂ) : (Fin L.rank → ℂ) →ₗ[ℂ] (Fin L.rank → ℂ) :=
  LinearMap.pi fun i ↦ (if (i : ℕ) = 0 then localGkRatio L s * (L.card : ℂ) ^ (2 * s)
    else localGkRatio L s * (-1 : ℂ) ^ (i : ℕ)) • LinearMap.proj i
private theorem unramifiedOp_plancherel {L : LocalEulerParam} (hL : IsUnramified L) (s : ℂ)
    (f : Fin L.rank → ℂ) : unramifiedOp L (-s) (unramifiedOp L s f) =
    (localGkRatio L s * localGkRatio L (-s)) • f := by
  have hq0 : (L.card : ℂ) ≠ 0 := by
    have h2 : 2 ≤ L.card := hL.2.1
    exact_mod_cast (show L.card ≠ 0 by omega)
  ext i
  by_cases hi : (i : ℕ) = 0
  · simp only [unramifiedOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, hi,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hp : (L.card : ℂ) ^ (2 * (-s)) * (L.card : ℂ) ^ (2 * s) = 1 := by
      rw [← Complex.cpow_add _ _ hq0, show 2 * (-s) + 2 * s = 0 by ring, Complex.cpow_zero]
    calc
      localGkRatio L (-s) * (L.card : ℂ) ^ (2 * -s) *
          (localGkRatio L s * (L.card : ℂ) ^ (2 * s) * f i)
        = (localGkRatio L s * localGkRatio L (-s)) *
            ((L.card : ℂ) ^ (2 * (-s)) * (L.card : ℂ) ^ (2 * s)) * f i := by ring
      _ = localGkRatio L s * localGkRatio L (-s) * f i := by rw [hp, mul_one]
  · simp only [unramifiedOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, hi,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have hsign : (-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      localGkRatio L (-s) * (-1 : ℂ) ^ (i : ℕ) * (localGkRatio L s * (-1 : ℂ) ^ (i : ℕ) * f i)
        = (localGkRatio L s * localGkRatio L (-s)) *
            ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (i : ℕ)) * f i := by ring
      _ = localGkRatio L s * localGkRatio L (-s) * f i := by rw [hsign, mul_one]
/-- Unramified Gindikin--Karpelevich action $M_v(s) f_{v, s}^0 = (a_{m, v}(s) / b_{m, v}(s))
f_{v, -s}^0$ on the concrete spherical section. -/
theorem unramifiedOp_sphericalSec {L : LocalEulerParam} (hL : IsUnramified L) (s : ℂ) :
    unramifiedOp L s (sphericalSec L s) = localGkRatio L s • sphericalSec L (-s) := by
  have hq0 : (L.card : ℂ) ≠ 0 := by
    have h2 : 2 ≤ L.card := hL.2.1
    exact_mod_cast (show L.card ≠ 0 by omega)
  ext i
  by_cases hi : (i : ℕ) = 0
  · simp only [unramifiedOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      sphericalSec, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, neg_neg]
    rw [mul_assoc, ← Complex.cpow_add _ _ hq0, show 2 * s + -s = s by ring]
  · simp [unramifiedOp, sphericalSec, hi]
/-- Concrete spherical preservation $M_v^*(s) f_{v, s}^0 = f_{v, -s}^0$ and pointwise involutivity
$\forall f, M_v^*(-s)(M_v^*(s) f) = f$ for the $K_v$-isotypic operator. -/
theorem normLocalOp_unramified_invol {L : LocalEulerParam} (hL : IsUnramified L) {s : ℂ}
    (ha : localGkNum L s ≠ 0) (hb : localNormFactor L s ≠ 0)
    (ha' : localGkNum L (-s) ≠ 0) (hb' : localNormFactor L (-s) ≠ 0) :
    normLocalOp L (unramifiedOp L) s (sphericalSec L s) = sphericalSec L (-s) ∧
    ∀ f : Fin L.rank → ℂ,
    normLocalOp L (unramifiedOp L) (-s) (normLocalOp L (unramifiedOp L) s f) = f :=
  ⟨normLocalOp_spherical L (unramifiedOp L) (sphericalSec L) (unramifiedOp_sphericalSec hL s) ha hb,
    normLocalOp_involutive L (unramifiedOp L) (unramifiedOp_plancherel hL s) ha hb ha' hb'⟩
/-- Inert rank-$2$ local Euler ground parameter ($m = 2$, $q_v = 3$, $\alpha_v = i$, $\omega_v =
-1$). -/
def inertLocalTwo : LocalEulerParam := ⟨2, 3, Complex.I, -1⟩
/-- Split rank-$3$ local Euler ground parameter ($m = 3$, $q_v = 5$, $\alpha_v = -1$, $\omega_v
= 1$). -/
def splitLocalThree : LocalEulerParam := ⟨3, 5, -1, 1⟩

/-! ### 4. Global Reflection Reindexing and Normalized Siegel Eisenstein Functional Equation -/
/-- Reflection reindexing identities for $j \mapsto m - 1 - j$ on $\mathrm{Finset.range}\,m$ with
explicit $1 \le m$ and $j + 1 \le m$ guards. -/
theorem refl_sub_and_arg {m j : ℕ} (hm : 1 ≤ m) (hj : j + 1 ≤ m) (s : ℂ) :
    m - 1 - j ∈ Finset.range m ∧ m - (m - 1 - j) = j + 1 ∧
    1 - (2 * s - (j : ℂ)) = 2 * (-s) + (m : ℂ) - ((m - 1 - j : ℕ) : ℂ) := by
  have hj1 : j ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hj)
  refine ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
  have hc2 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by simpa only [Nat.cast_one] using Nat.cast_sub hm
  rw [Nat.cast_sub hj1, hc2]
  ring
/-- Bundled global family of completed Hecke $L$-functions $\Lambda(w, \eta)$ and root numbers
$\varepsilon(w, \eta)$ with rank $m$, $\chi|_{F^\times}$, and $\omega_{E/F}$. -/
structure HeckeFamily (A : Type*) [CommMonoidWithZero A] where
  /-- Siegel rank $m$. -/
  rank : ℕ
  /-- Central character restriction $\chi|_{F^\times}$. -/
  centralChar : MulChar A ℂ
  /-- Quadratic CM character $\omega_{E/F}$. -/
  quadChar : MulChar A ℂ
  /-- Completed Hecke $L$-function $\Lambda(w, \eta)$. -/
  completedL : ℂ → MulChar A ℂ → ℂ
  /-- Global Hecke root number $\varepsilon(w, \eta)$. -/
  epsilon : ℂ → MulChar A ℂ → ℂ
/-- Extensionality for global completed Hecke families. -/
@[scoped ext] theorem HeckeFamily.ext {A : Type*} [CommMonoidWithZero A] {H₁ H₂ : HeckeFamily A}
    (hr : H₁.rank = H₂.rank) (hc : H₁.centralChar = H₂.centralChar)
    (hq : H₁.quadChar = H₂.quadChar) (hL : H₁.completedL = H₂.completedL)
    (he : H₁.epsilon = H₂.epsilon) : H₁ = H₂ :=
  match H₁, H₂, hr, hc, hq, hL, he with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Global completed Hecke reflection axioms: $m \ge 1$, $\omega_{E/F}^2 = 1$, functional equation
$\Lambda(w, \eta) = \varepsilon(w, \eta) \Lambda(1 - w, \eta^{-1})$, and root-number involution. -/
def IsHeckeRefl {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) : Prop :=
  1 ≤ H.rank ∧ H.quadChar ^ 2 = 1 ∧ ∀ (w : ℂ) (η : MulChar A ℂ),
      H.completedL w η = H.epsilon w η * H.completedL (1 - w) η⁻¹ ∧
        H.epsilon w η * H.epsilon (1 - w) η⁻¹ = 1
/-- Contragredient global Hecke family replacing $\chi|_{F^\times}$ by $\chi|_{F^\times}^{-1}$. -/
def dualHecke {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) : HeckeFamily A :=
  ⟨H.rank, H.centralChar⁻¹, H.quadChar, H.completedL, H.epsilon⟩
/-- Double contragredient involution $(H^\vee)^\vee = H$ on global Hecke families. -/
@[scoped simp] theorem dualHecke_dualHecke {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) :
    dualHecke (dualHecke H) = H :=
  HeckeFamily.ext rfl (inv_inv H.centralChar) rfl rfl rfl
/-- Preservation of completed Hecke reflection axioms under contragredient duality. -/
theorem IsHeckeRefl.dual {A : Type*} [CommMonoidWithZero A] {H : HeckeFamily A}
    (hH : IsHeckeRefl H) : IsHeckeRefl (dualHecke H) := ⟨hH.1, hH.2.1, hH.2.2⟩
/-- Completed global normalizing product $b_m^*(s, \chi) = \prod_{j=0}^{m-1} \Lambda(2s + m - j,
\chi|_{F^\times} \omega_{E/F}^{m - j})$. -/
def completedNorm {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range H.rank, H.completedL (2 * s + (H.rank : ℂ) - (j : ℂ))
      (H.centralChar * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ)))
/-- Completed global Gindikin--Karpelevich numerator $a_m^*(s, \chi) = \prod_{j=0}^{m-1}
\Lambda(2s - j, \chi|_{F^\times} \omega_{E/F}^{j + 1})$. -/
def completedGk {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range H.rank, H.completedL (2 * s - (j : ℂ)) (H.centralChar * H.quadChar ^ (j + 1))
/-- Global product of Hecke root numbers $\varepsilon_m(s, \chi) = \prod_{j=0}^{m-1}
\varepsilon(2s - j, \chi|_{F^\times} \omega_{E/F}^{j + 1})$. -/
def globalEpsilon {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range H.rank, H.epsilon (2 * s - (j : ℂ)) (H.centralChar * H.quadChar ^ (j + 1))
/-- Guarded natural-subtraction form of the $j$-th factor of $b_m^*(s, \chi)$ when $j \le m$. -/
theorem completedNorm_term_eq_sub {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A)
    (s : ℂ) {j : ℕ} (hj : j ≤ H.rank) : H.completedL (2 * s + (H.rank : ℂ) - (j : ℂ))
    (H.centralChar * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ))) =
    H.completedL (2 * s + ((H.rank - j : ℕ) : ℂ)) (H.centralChar * H.quadChar ^ (H.rank - j)) := by
  rw [(Int.ofNat_sub hj).symm, zpow_natCast, add_sub_assoc, (Nat.cast_sub hj).symm]
private theorem contragredient_char_refl_eq {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) {j : ℕ} (hj : j + 1 ≤ H.rank) :
    (H.centralChar * H.quadChar ^ (j + 1))⁻¹ =
    H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - ((H.rank - 1 - j : ℕ) : ℤ)) := by
  have hsub_le : H.rank - 1 - j ≤ H.rank := by omega
  have hz : (H.rank : ℤ) - ((H.rank - 1 - j : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := by
    rw [← Int.ofNat_sub hsub_le, (refl_sub_and_arg hH.1 hj 0).2.1]
  rw [hz, zpow_natCast, mul_inv, ← inv_pow, (MulChar.isQuadratic_iff_sq_eq_one.mpr hH.2.1).inv]
/-- Nonvanishing of every global root-number product $\varepsilon_m(s, \chi) \ne 0$. -/
theorem globalEpsilon_ne_zero {A : Type*} [CommMonoidWithZero A] {H : HeckeFamily A}
    (hH : IsHeckeRefl H) (s : ℂ) : globalEpsilon H s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ left_ne_zero_of_mul_eq_one
    (hH.2.2 (2 * s - (j : ℂ)) (H.centralChar * H.quadChar ^ (j + 1))).2
/-- **Global Reflection Reindexing Identity** (Tan 1999, Kudla--Sweet 1997): under $j \mapsto m -
1 - j$, $a_m^*(s, \chi) = \varepsilon_m(s, \chi) b_m^*(-s, \chi^\vee)$. -/
theorem completedGk_eq_refl_completedNorm {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) (s : ℂ) :
    completedGk H s = globalEpsilon H s * completedNorm (dualHecke H) (-s) := by
  have hstep : completedGk H s = globalEpsilon H s * ∏ j ∈ Finset.range H.rank,
        H.completedL (1 - (2 * s - (j : ℂ))) (H.centralChar * H.quadChar ^ (j + 1))⁻¹ := by
    rw [completedGk, globalEpsilon, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      (hH.2.2 (2 * s - (j : ℂ)) (H.centralChar * H.quadChar ^ (j + 1))).1
  rw [hstep]
  congr 1
  rw [completedNorm]
  conv_rhs => rw [← Finset.prod_range_reflect]
  dsimp only [dualHecke]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_succ : j + 1 ≤ H.rank := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  rw [(refl_sub_and_arg hH.1 hj_succ s).2.2, contragredient_char_refl_eq hH hj_succ]
/-- Global normalizing $\gamma$-factor $\gamma_m(s, \chi) = \varepsilon_m(s, \chi) b_m^*(s, \chi)
/ a_m^*(s, \chi)$. -/
def globalGamma {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℂ :=
  globalEpsilon H s * completedNorm H s / completedGk H s
/-- Global $\gamma$-factor simplification $\gamma_m(s, \chi) = b_m^*(s, \chi) / b_m^*(-s,
\chi^\vee)$ and reciprocal symmetry $\gamma_m(s, \chi) \gamma_m(-s, \chi^\vee) = 1$. -/
theorem globalGamma_eq_completedNorm_div {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) {s : ℂ} (hb_pos : completedNorm H s ≠ 0)
    (hb_neg : completedNorm (dualHecke H) (-s) ≠ 0) :
    globalGamma H s = completedNorm H s / completedNorm (dualHecke H) (-s) ∧
    globalGamma H s * globalGamma (dualHecke H) (-s) = 1 := by
  have h1 : globalGamma H s = completedNorm H s / completedNorm (dualHecke H) (-s) := by
    rw [globalGamma, completedGk_eq_refl_completedNorm hH s]
    exact mul_div_mul_left _ _ (globalEpsilon_ne_zero hH s)
  have h2 : globalGamma (dualHecke H) (-s) =
      completedNorm (dualHecke H) (-s) / completedNorm H s := by
    rw [globalGamma, completedGk_eq_refl_completedNorm hH.dual (-s), dualHecke_dualHecke, neg_neg]
    exact mul_div_mul_left _ _ (globalEpsilon_ne_zero hH.dual (-s))
  refine ⟨h1, ?_⟩
  rw [h1, h2, div_mul_div_comm, mul_comm (completedNorm H s)]
  exact div_self (mul_ne_zero hb_neg hb_pos)
/-- Euler-product factorization of local $\gamma$-factors across a finite place set $S$ with
archimedean/ramified completion factor $\gamma_{S^{\mathrm{c}}}(s)$. -/
theorem prod_localGamma_eq_globalGamma {A ι : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) (S : Finset ι) (L : ι → LocalEulerParam)
    (archGamma : ℂ) {s : ℂ} (hB : archGamma * (∏ v ∈ S, localNormFactor (L v) s) =
    globalGamma H s * ∏ v ∈ S, localGkNum (L v) s) (ha_loc : ∀ v ∈ S, localGkNum (L v) s ≠ 0)
    (hb_neg : completedNorm (dualHecke H) (-s) ≠ 0) : completedGk H s ≠ 0 ∧
    archGamma * (∏ v ∈ S, localGamma (L v) s) =
    completedNorm H s / completedNorm (dualHecke H) (-s) := by
  have heps_ne : globalEpsilon H s ≠ 0 := globalEpsilon_ne_zero hH s
  have hgk_ne : completedGk H s ≠ 0 :=
    (completedGk_eq_refl_completedNorm hH s) ▸ mul_ne_zero heps_ne hb_neg
  have hdiv : ∏ v ∈ S, localGamma (L v) s =
      (∏ v ∈ S, localNormFactor (L v) s) / (∏ v ∈ S, localGkNum (L v) s) := by
    simp only [localGamma, Finset.prod_div_distrib]
  refine ⟨hgk_ne, ?_⟩
  rw [hdiv, ← mul_div_assoc, hB, mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr ha_loc),
    globalGamma, completedGk_eq_refl_completedNorm hH s]
  exact mul_div_mul_left _ _ heps_ne
/-- Global normalized intertwining operator $M^*(s) = \gamma_m(s, \chi) M(s)$ on sections. -/
def normGlobalOp {A V : Type*} [CommMonoidWithZero A] [AddCommGroup V] [Module ℂ V]
    (H : HeckeFamily A) (M : ℂ → (V →ₗ[ℂ] V)) (s : ℂ) : V →ₗ[ℂ] V := globalGamma H s • M s
/-- Normalized Siegel Eisenstein series $E^*(h, s, f) = b_m^*(s, \chi) E(h, s, f)$. -/
def normEisenstein {A G V : Type*} [CommMonoidWithZero A] [AddCommGroup V] [Module ℂ V]
    (H : HeckeFamily A) (Eis : G → ℂ → (V →ₗ[ℂ] ℂ)) (h : G) (s : ℂ) (f : V) : ℂ :=
  completedNorm H s * Eis h s f
/-- Global spherical preservation $M^*(s) f_s^0 = f_{-s}^0$ when $\varepsilon_m(s, \chi) = 1$. -/
theorem normGlobalOp_spherical {A V : Type*} [CommMonoidWithZero A] [AddCommGroup V] [Module ℂ V]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) (M : ℂ → (V →ₗ[ℂ] V)) (sph : ℂ → V) {s : ℂ}
    (heps : globalEpsilon H s = 1)
    (hsph : M s (sph s) = (completedGk H s / completedNorm H s) • sph (-s))
    (hb_pos : completedNorm H s ≠ 0) (hb_neg : completedNorm (dualHecke H) (-s) ≠ 0) :
    normGlobalOp H M s (sph s) = sph (-s) := by
  have hgk_eq : completedGk H s = completedNorm (dualHecke H) (-s) := by
    rw [completedGk_eq_refl_completedNorm hH s, heps, one_mul]
  rw [normGlobalOp, LinearMap.smul_apply, hsph, smul_smul,
    (globalGamma_eq_completedNorm_div hH hb_pos hb_neg).1, hgk_eq, div_mul_div_comm,
    mul_comm (completedNorm H s), div_self (mul_ne_zero hb_neg hb_pos), one_smul]
/-- **Normalized Siegel Eisenstein Functional Equation**: $E^*(h, s, f) = E^*(h, -s, M^*(s) f)$ on
the punctured non-polar locus. -/
theorem normEisenstein_functional_eq {A G V : Type*} [CommMonoidWithZero A]
    [AddCommGroup V] [Module ℂ V] {H : HeckeFamily A} (hH : IsHeckeRefl H)
    (Eis Eis' : G → ℂ → (V →ₗ[ℂ] ℂ)) (M : ℂ → (V →ₗ[ℂ] V)) (h : G) {s : ℂ} (f : V)
    (hfe : Eis h s f = Eis' h (-s) (M s f)) (hb_pos : completedNorm H s ≠ 0)
    (hb_neg : completedNorm (dualHecke H) (-s) ≠ 0) : normEisenstein H Eis h s f =
    normEisenstein (dualHecke H) Eis' h (-s) (normGlobalOp H M s f) := by
  rw [normEisenstein, normEisenstein, normGlobalOp, LinearMap.smul_apply, map_smul, smul_eq_mul,
    (globalGamma_eq_completedNorm_div hH hb_pos hb_neg).1, ← mul_assoc, mul_div_cancel₀ _ hb_neg,
    hfe]
/-- Self-dual specialization $E^*(h, s, f) = E^*(h, -s, M^*(s) f)$ when $\chi|_{F^\times}^{-1} =
\chi|_{F^\times}$ (covering both $\mathbf{1}$ and $\omega_{E/F}$). -/
theorem normEisenstein_selfDual_fe {A G V : Type*} [CommMonoidWithZero A]
    [AddCommGroup V] [Module ℂ V] {H : HeckeFamily A} (hH : IsHeckeRefl H)
    (hself : H.centralChar⁻¹ = H.centralChar)
    (Eis : G → ℂ → (V →ₗ[ℂ] ℂ)) (M : ℂ → (V →ₗ[ℂ] V)) (h : G) {s : ℂ} (f : V)
    (hfe : Eis h s f = Eis h (-s) (M s f)) (hb_pos : completedNorm H s ≠ 0)
    (hb_neg : completedNorm H (-s) ≠ 0) : normEisenstein H Eis h s f =
    normEisenstein H Eis h (-s) (normGlobalOp H M s f) := by
  have hdual : dualHecke H = H := HeckeFamily.ext rfl hself rfl rfl rfl
  simpa only [hdual] using
    normEisenstein_functional_eq hH Eis Eis M h f hfe hb_pos (hdual.symm ▸ hb_neg)

/-! ### 5. Tan Pole-Order Control, Punctured Laurent Limits, and Sharpness Counterexamples -/
/-- Elementary Hecke pole-multiplicity bound at $(w, \eta)$: $1$ when $\eta = 1$ and $w \in \{0,
1\}$, and $0$ otherwise. -/
def heckePoleOrd {A : Type*} [CommMonoidWithZero A] (w : ℂ) (η : MulChar A ℂ) : ℕ := by
  classical
  exact if η = 1 ∧ (w = 0 ∨ w = 1) then 1 else 0
/-- Elementary Hecke pole-multiplicity bound $\mathrm{ord}_{\mathrm{pole}}(w, \eta) \le 1$. -/
theorem heckePoleOrd_le_one {A : Type*} [CommMonoidWithZero A] (w : ℂ) (η : MulChar A ℂ) :
    heckePoleOrd w η ≤ 1 := by
  unfold heckePoleOrd
  classical
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1
private theorem heckePoleOrd_ne_zero_iff {A : Type*} [CommMonoidWithZero A]
    {w : ℂ} {η : MulChar A ℂ} : heckePoleOrd w η ≠ 0 ↔ η = 1 ∧ (w = 0 ∨ w = 1) := by
  unfold heckePoleOrd
  classical
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (fun h0 ↦ h0 rfl) h
private theorem heckePoleOrd_eq_zero_of_one_lt_re {A : Type*} [CommMonoidWithZero A]
    {w : ℂ} (hw : 1 < w.re) (η : MulChar A ℂ) : heckePoleOrd w η = 0 := by
  refine not_ne_iff.mp (mt heckePoleOrd_ne_zero_iff.mp ?_)
  rintro ⟨_, rfl | rfl⟩
  · norm_num at hw
  · norm_num at hw
/-- Summed Hecke pole-multiplicity bound of $b_m^*(s, \chi)$. -/
def normPoleSum {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℕ :=
  ∑ j ∈ Finset.range H.rank, heckePoleOrd (2 * s + (H.rank : ℂ) - (j : ℂ))
      (H.centralChar * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ)))
/-- Summed Hecke pole-multiplicity bound of the reflected product $b_m^*(-s, \chi^\vee)$. -/
def reflPoleSum {A : Type*} [CommMonoidWithZero A] (H : HeckeFamily A) (s : ℂ) : ℕ :=
  ∑ j ∈ Finset.range H.rank, heckePoleOrd (2 * (-s) + (H.rank : ℂ) - (j : ℂ))
      (H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ)))
/-- On $\mathrm{Re}(s) \ge 0$, $\mathrm{normPoleSum}(H, s) \le 1$, and on $\mathrm{Re}(s) > 0$ it
vanishes identically. -/
theorem normPoleSum_eq_zero_and_le_one {A : Type*} [CommMonoidWithZero A]
    (H : HeckeFamily A) {s : ℂ} (hs : 0 ≤ s.re) :
    normPoleSum H s ≤ 1 ∧ (0 < s.re → normPoleSum H s = 0) := by
  constructor
  · by_cases hm : H.rank = 0
    · simp [normPoleSum, hm]
    · have hm1 : 1 ≤ H.rank := Nat.one_le_iff_ne_zero.mpr hm
      rw [normPoleSum, Finset.sum_eq_single (H.rank - 1)]
      · exact heckePoleOrd_le_one _ _
      · intro j hj hne
        have hj_lt : j < H.rank := Finset.mem_range.mp hj
        have hj_real : (j : ℝ) + 2 ≤ (H.rank : ℝ) := by
          exact_mod_cast (show j + 2 ≤ H.rank by omega)
        refine heckePoleOrd_eq_zero_of_one_lt_re ?_ _
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        linarith
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · intro hs_pos
    refine Finset.sum_eq_zero fun j hj ↦ heckePoleOrd_eq_zero_of_one_lt_re ?_ _
    have hj_real : (j : ℝ) + 1 ≤ (H.rank : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
/-- **Tan Half-Integer Pole-Locus Theorem** (Tan 1999, Prop. 3.2 and Thm. 1.1): on
$\mathrm{Re}(s) > 0$, any positive pole contribution in $b_m^*(-s, \chi^\vee)$ occurs only at
$2s \in \{1, \dots, m\}$ where $\chi|_{F^\times} \omega_{E/F}^{m - j} = 1$. -/
theorem reflPoleSum_pos_half_int_locus {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H) {s : ℂ} (hs : 0 < s.re) (hpos : 0 < reflPoleSum H s) :
    (∃ k ∈ Finset.Icc 1 H.rank, 2 * s = (k : ℂ)) ∧ ∃ j ∈ Finset.range H.rank,
    H.centralChar * H.quadChar ^ (H.rank - j) = 1 := by
  obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hj_lt : j < H.rank := Finset.mem_range.mp hj_mem
  have hj_le : j ≤ H.rank := hj_lt.le
  obtain ⟨hchar_inv, hw⟩ := heckePoleOrd_ne_zero_iff.mp hj_ne
  have htriv_j : H.centralChar * H.quadChar ^ (H.rank - j) = 1 := by
    rw [(Int.ofNat_sub hj_le).symm, zpow_natCast] at hchar_inv
    refine inv_eq_one.mp ?_
    rwa [mul_inv, ← inv_pow, (MulChar.isQuadratic_iff_sq_eq_one.mpr hH.2.1).inv]
  rcases hw with hw0 | hw1
  · refine ⟨⟨H.rank - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, j, hj_mem, htriv_j⟩
    rw [Nat.cast_sub hj_le]
    linear_combination -hw0
  · have h2s_eq : 2 * s = ((H.rank - j : ℕ) : ℂ) - 1 := by
      rw [Nat.cast_sub hj_le]
      linear_combination -hw1
    have hgt1 : 1 < H.rank - j := by
      have hre := congrArg Complex.re h2s_eq
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.sub_re, Complex.natCast_re, Complex.one_re] at hre
      exact Nat.one_lt_cast.mp (by linarith : (1 : ℝ) < (H.rank - j : ℕ))
    refine ⟨⟨H.rank - (j + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, j, hj_mem, htriv_j⟩
    have hc : ((H.rank - (j + 1) : ℕ) : ℂ) + 1 = ((H.rank - j : ℕ) : ℂ) := by
      exact_mod_cast (show H.rank - (j + 1) + 1 = H.rank - j by omega)
    linear_combination h2s_eq - hc
private theorem poleSums_zero_of_nontrivial {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H)
    (hnt : ∀ j ∈ Finset.range H.rank, H.centralChar * H.quadChar ^ (H.rank - j) ≠ 1) (s : ℂ) :
    normPoleSum H s = 0 ∧ reflPoleSum H s = 0 := by
  have hquad_inv : H.quadChar⁻¹ = H.quadChar := (MulChar.isQuadratic_iff_sq_eq_one.mpr hH.2.1).inv
  refine ⟨Finset.sum_eq_zero fun j hj ↦ ?_, Finset.sum_eq_zero fun j hj ↦ ?_⟩
  · refine not_ne_iff.mp (mt heckePoleOrd_ne_zero_iff.mp fun ⟨hc, _⟩ ↦ hnt j hj ?_)
    rwa [(Int.ofNat_sub (Finset.mem_range.mp hj).le).symm, zpow_natCast] at hc
  · refine not_ne_iff.mp (mt heckePoleOrd_ne_zero_iff.mp fun ⟨hc, _⟩ ↦ hnt j hj ?_)
    rw [(Int.ofNat_sub (Finset.mem_range.mp hj).le).symm, zpow_natCast] at hc
    refine inv_eq_one.mp ?_
    rwa [mul_inv, ← inv_pow, hquad_inv]
/-- **Tan Vanishing of Poles for Nontrivial Central Twists** (Tan 1999, Thm. 1.1(1)): when
$\chi|_{F^\times} \omega_{E/F}^{m - j} \ne 1$ for all $j \in \mathrm{range}\,m$, both pole sums
vanish identically and $a_m^*(s, \chi)$, $b_m^*(s, \chi)$ are entire. -/
theorem poleSum_zero_and_entire {A : Type*} [CommMonoidWithZero A]
    {H : HeckeFamily A} (hH : IsHeckeRefl H)
    (hnt : ∀ j ∈ Finset.range H.rank, H.centralChar * H.quadChar ^ (H.rank - j) ≠ 1)
    (hent : ∀ (w : ℂ) (η : MulChar A ℂ), η ≠ 1 →
    DifferentiableAt ℂ (fun z : ℂ ↦ H.completedL z η) w) :
    (∀ s : ℂ, normPoleSum H s = 0 ∧ reflPoleSum H s = 0) ∧
    Differentiable ℂ (completedNorm H) ∧ Differentiable ℂ (completedGk H) := by
  refine ⟨poleSums_zero_of_nontrivial hH hnt, fun s ↦ ?_, fun s ↦ ?_⟩
  · refine differentiableAt_finset_prod (Finset.range H.rank) _ s fun j hj ↦ ?_
    have hne : H.centralChar * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ)) ≠ 1 := by
      rw [(Int.ofNat_sub (Finset.mem_range.mp hj).le).symm, zpow_natCast]
      exact hnt j hj
    exact (hent _ _ hne).comp s (differentiableAt_two_mul_shift (H.rank : ℂ) (j : ℂ) s)
  · refine differentiableAt_finset_prod (Finset.range H.rank) _ s fun j hj ↦ ?_
    have hj_succ : j + 1 ≤ H.rank := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hgk_ne : H.centralChar * H.quadChar ^ (j + 1) ≠ 1 := by
      rw [← (refl_sub_and_arg hH.1 hj_succ 0).2.1]
      exact hnt (H.rank - 1 - j) (refl_sub_and_arg hH.1 hj_succ 0).1
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z - (j : ℂ)) s := by
      simpa only [add_zero] using differentiableAt_two_mul_shift 0 (j : ℂ) s
    exact (hent _ _ hgk_ne).comp s hlin
/-- **Tan Simple-Pole Multiplicity Bound** (Tan 1999, Thm. 1.1): when $\omega_{E/F} \ne 1$,
adjacent factors at $w = 0$ and $w = 1$ carry distinct $\omega_{E/F}$-twists, so
$\mathrm{reflPoleSum}(H, s) \le 1$ at every $s \in \mathbb{C}$. -/
theorem reflPoleSum_le_one_of_quad_ne_one {A : Type*} [CommMonoidWithZero A]
    (H : HeckeFamily A) (hq_ne : H.quadChar ≠ 1) (s : ℂ) : reflPoleSum H s ≤ 1 := by
  let active : Finset ℕ := (Finset.range H.rank).filter fun j : ℕ ↦
    heckePoleOrd (2 * (-s) + (H.rank : ℂ) - (j : ℂ))
      (H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ))) ≠ 0
  have hsum_le : reflPoleSum H s ≤ active.card := by
    calc
      reflPoleSum H s = ∑ j ∈ active, heckePoleOrd (2 * (-s) + (H.rank : ℂ) - (j : ℂ))
            (H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - (j : ℤ))) :=
        (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm
      _ ≤ ∑ _j ∈ active, (1 : ℕ) := Finset.sum_le_sum fun _ _ ↦ heckePoleOrd_le_one _ _
      _ = active.card := by simp
  have hadj : ∀ x y : ℕ, (y : ℂ) - (x : ℂ) = 0 - 1 →
      H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - (x : ℤ)) = 1 →
      H.centralChar⁻¹ * H.quadChar ^ ((H.rank : ℤ) - (y : ℤ)) = 1 → False := by
    intro x y hxy hcx hcy
    have hre := congrArg Complex.re hxy
    simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re, Complex.one_re] at hre
    have hx_eq : x = y + 1 := by exact_mod_cast (show (x : ℝ) = (y : ℝ) + 1 by linarith)
    have hstep : (H.rank : ℤ) - (y : ℤ) = ((H.rank : ℤ) - (x : ℤ)) + 1 := by omega
    rw [hstep, zpow_add, zpow_one, ← mul_assoc, hcx, one_mul] at hcy
    exact hq_ne hcy
  refine hsum_le.trans (Finset.card_le_one.mpr fun a ha b hb ↦ ?_)
  obtain ⟨hcha, hwa⟩ := heckePoleOrd_ne_zero_iff.mp (Finset.mem_filter.mp ha).2
  obtain ⟨hchb, hwb⟩ := heckePoleOrd_ne_zero_iff.mp (Finset.mem_filter.mp hb).2
  have hdiff : ((b : ℂ) - (a : ℂ)) =
      (2 * (-s) + (H.rank : ℂ) - (a : ℂ)) - (2 * (-s) + (H.rank : ℂ) - (b : ℂ)) := by ring
  rcases hwa with hwa0 | hwa1
  · rcases hwb with hwb0 | hwb1
    · rw [hwa0, hwb0, sub_self] at hdiff
      exact Nat.cast_injective (sub_eq_zero.mp hdiff).symm
    · rw [hwa0, hwb1] at hdiff
      exact False.elim (hadj a b hdiff hcha hchb)
  · rcases hwb with hwb0 | hwb1
    · have hdiff' : (a : ℂ) - (b : ℂ) = 0 - 1 := by linear_combination -hdiff - hwa1 + hwb0
      exact False.elim (hadj b a hdiff' hchb hcha)
    · rw [hwa1, hwb1, sub_self] at hdiff
      exact Nat.cast_injective (sub_eq_zero.mp hdiff).symm
/-- Exact derivative $2 \log q_v \ne 0$ and simple zero of $1 - q_v^{-(2s - j)}$ at $s_0 = j / 2$
for $q_v \ge 2$. -/
theorem hasDerivAt_eulerDenom_half_int {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    eulerDenom 1 q (2 * ((j : ℂ) / 2) - (j : ℂ)) = 0 ∧ 2 * Complex.log (q : ℂ) ≠ 0 ∧
    HasDerivAt (fun s : ℂ ↦ eulerDenom 1 q (2 * s - (j : ℂ)))
    (2 * Complex.log (q : ℂ)) ((j : ℂ) / 2) := by
  have hzero_arg : 2 * ((j : ℂ) / 2) - (j : ℂ) = 0 := by
    rw [mul_div_cancel₀ (j : ℂ) two_ne_zero, sub_self]
  have heval : eulerDenom 1 q (2 * ((j : ℂ) / 2) - (j : ℂ)) = 0 := by
    rw [hzero_arg, eulerDenom, neg_zero, Complex.cpow_zero, mul_one, sub_self]
  have hlog_ne : 2 * Complex.log (q : ℂ) ≠ 0 := by
    have hq_gt : (1 : ℝ) < (q : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      linarith
    have hclog : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg q)).symm
    rw [hclog]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos hq_gt).ne')
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hlin0 : HasDerivAt (fun s : ℂ ↦ -(2 * s - (j : ℂ))) (-((2 : ℂ) * 1)) ((j : ℂ) / 2) :=
    (((hasDerivAt_id ((j : ℂ) / 2)).const_mul (2 : ℂ)).sub_const (j : ℂ)).neg
  have hlin : HasDerivAt (fun s : ℂ ↦ -(2 * s - (j : ℂ))) (-2 : ℂ) ((j : ℂ) / 2) := by
    simpa only [mul_one] using hlin0
  have hden : HasDerivAt (fun s : ℂ ↦ eulerDenom 1 q (2 * s - (j : ℂ)))
      (2 * Complex.log (q : ℂ)) ((j : ℂ) / 2) := by
    unfold eulerDenom
    have h1 := (hasDerivAt_const ((j : ℂ) / 2) (1 : ℂ)).sub
      ((hlin.const_cpow (c := (q : ℂ)) (Or.inl hq0)).const_mul (1 : ℂ))
    rw [hzero_arg, neg_zero, Complex.cpow_zero] at h1
    convert h1 using 1
    ring
  exact ⟨heval, hlog_ne, hden⟩
/-- **Punctured Simple-Pole Laurent Limit and Norm Blowup** at $s_0 = j / 2$: for $q \ge 2$,
$(1 - q^{-(2s - j)})^{-1}$ blows up in norm along $\mathcal{N}_{\ne}(j / 2)$ with residue
$(2 \log q)^{-1}$, while the normalized spherical output converges to $f_{v, -j/2}^0$. -/
theorem tendsto_eulerFactor_laurent {L : LocalEulerParam} (hL : IsUnramified L)
    (hsat : L.satake = 1) (hquad : L.quadSign = 1) {j : ℕ} (hj : j < L.rank) :
    localGkDenom L ((j : ℂ) / 2) = 0 ∧
    Tendsto (fun s : ℂ ↦ ‖eulerFactor 1 L.card (2 * s - (j : ℂ))‖) (𝓝[≠] ((j : ℂ) / 2)) atTop ∧
    Tendsto (fun s : ℂ ↦ (s - (j : ℂ) / 2) * eulerFactor 1 L.card (2 * s - (j : ℂ)))
    (𝓝[≠] ((j : ℂ) / 2)) (𝓝 ((2 * Complex.log (L.card : ℂ))⁻¹)) ∧
    Tendsto (fun s : ℂ ↦ normLocalOp L (unramifiedOp L) s (sphericalSec L s))
    (𝓝[≠] ((j : ℂ) / 2)) (𝓝 (sphericalSec L (-((j : ℂ) / 2)))) := by
  set s₀ : ℂ := (j : ℂ) / 2
  obtain ⟨heval0, hlog_ne, hderiv⟩ := hasDerivAt_eulerDenom_half_int hL.2.1 j
  have heval : eulerDenom 1 L.card (2 * s₀ - (j : ℂ)) = 0 := heval0
  have hgk_zero : localGkDenom L s₀ = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (by rw [hsat, hquad, one_pow, mul_one, heval])
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hev_den_ne : ∀ᶠ s : ℂ in 𝓝[≠] s₀, eulerDenom 1 L.card (2 * s - (j : ℂ)) ≠ 0 := by
    filter_upwards [hslope.eventually (isOpen_compl_singleton.mem_nhds hlog_ne)] with s hs_ne h0
    apply hs_ne
    rw [slope_def_field, h0, heval, sub_self, zero_div]
    rfl
  have hres : Tendsto (fun s : ℂ ↦ (s - s₀) * eulerFactor 1 L.card (2 * s - (j : ℂ)))
      (𝓝[≠] s₀) (𝓝 ((2 * Complex.log (L.card : ℂ))⁻¹)) := by
    refine (hslope.inv₀ hlog_ne).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [slope_def_field, heval, sub_zero, inv_div, div_eq_mul_inv, eulerFactor]
  have hnorm_pos : Tendsto (fun s : ℂ ↦ ‖eulerDenom 1 L.card (2 * s - (j : ℂ))‖)
      (𝓝[≠] s₀) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_den_ne.mono fun _ hs_ne ↦ norm_pos_iff.mpr hs_ne⟩
    have hcont : Tendsto (fun s : ℂ ↦ eulerDenom 1 L.card (2 * s - (j : ℂ))) (𝓝[≠] s₀) (𝓝 0) :=
      heval ▸ hderiv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [norm_zero] using hcont.norm
  have hblowup : Tendsto (fun s : ℂ ↦ ‖eulerFactor 1 L.card (2 * s - (j : ℂ))‖)
      (𝓝[≠] s₀) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hnorm_pos).congr fun s ↦ by simp [eulerFactor]
  have hs0_re : -((1 : ℝ) / 2) < s₀.re := by
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hs0_eq : s₀.re = (j : ℝ) / 2 := by simp [s₀]
    linarith
  have hev_all_gk : ∀ᶠ s : ℂ in 𝓝[≠] s₀, localGkNum L s ≠ 0 := by
    have hall : ∀ k ∈ Finset.range L.rank, ∀ᶠ s : ℂ in 𝓝[≠] s₀,
          eulerFactor (L.satake * L.quadSign ^ (k + 1)) L.card (2 * s - (k : ℂ)) ≠ 0 := by
      intro k _
      rw [hsat, hquad, one_pow, mul_one]
      by_cases hkj : k = j
      · exact hkj ▸ hev_den_ne.mono fun _ hs_ne ↦ inv_ne_zero hs_ne
      · have harg_re : (2 * s₀ - (k : ℂ)).re ≠ 0 := by
          simp only [s₀, mul_div_cancel₀ (j : ℂ) two_ne_zero, Complex.sub_re, Complex.natCast_re]
          exact fun h0 ↦ hkj (Nat.cast_injective (sub_eq_zero.mp h0).symm)
        have hopen : IsOpen {s : ℂ | (2 * s - (k : ℂ)).re ≠ 0} :=
          isOpen_ne_fun (Complex.continuous_re.comp
            ((continuous_const.mul continuous_id).sub continuous_const)) continuous_const
        exact (Filter.eventually_mem_set.mpr (nhdsWithin_le_nhds (hopen.mem_nhds harg_re))).mono
          fun _ hs_re ↦ inv_ne_zero (eulerDenom_ne_zero_of_re_ne norm_one hL.2.1 hs_re)
    exact ((Finset.eventually_all (I := Finset.range L.rank)).mpr hall).mono
      fun _ hs_all ↦ Finset.prod_ne_zero_iff.mpr hs_all
  have hev_norm_ne : ∀ᶠ s : ℂ in 𝓝[≠] s₀, localNormFactor L s ≠ 0 := by
    have hopen : IsOpen {s : ℂ | -((1 : ℝ) / 2) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (Filter.eventually_mem_set.mpr (nhdsWithin_le_nhds (hopen.mem_nhds hs0_re))).mono
      fun _ hs ↦ (localNormFactor_ne_zero_of_half_lt hL hs).2
  have hcont_sph : Tendsto (fun s : ℂ ↦ sphericalSec L (-s)) (𝓝[≠] s₀)
      (𝓝 (sphericalSec L (-s₀))) := by
    have hq0 : (L.card : ℂ) ≠ 0 := by
      have h2 : 2 ≤ L.card := hL.2.1
      exact_mod_cast (show L.card ≠ 0 by omega)
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    by_cases hi : (i : ℕ) = 0
    · simp only [sphericalSec, hi, ↓reduceIte, neg_neg]
      exact (differentiableAt_id.const_cpow (Or.inl hq0)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    · simp only [sphericalSec, hi, ↓reduceIte]
      exact tendsto_const_nhds
  refine ⟨hgk_zero, hblowup, hres, hcont_sph.congr' ?_⟩
  filter_upwards [hev_all_gk, hev_norm_ne] with s ha_s hb_s
  exact (normLocalOp_spherical L (unramifiedOp L) (sphericalSec L)
    (unramifiedOp_sphericalSec hL s) ha_s hb_s).symm
private theorem eulerDenom_ofReal_one (q : ℕ) (x : ℝ) :
    eulerDenom 1 q (x : ℂ) = ((1 - (q : ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [eulerDenom, one_mul, Complex.ofReal_sub, Complex.ofReal_one, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow (Nat.cast_nonneg q), Complex.ofReal_neg]
/-- **Sharpness Counterexample (a)**: without normalization by $\gamma_{m, v}(s, \chi_v)$,
$M_v(\sigma) f_{v, \sigma}^0 \ne f_{v, -\sigma}^0$ on the real Siegel ray $\sigma > m / 2$. -/
theorem unramifiedOp_ne_spherical_of_gt {L : LocalEulerParam} (hL : IsUnramified L)
    (hsat : L.satake = 1) (hquad : L.quadSign = 1) {σ : ℝ} (hσ : (L.rank : ℝ) / 2 < σ) :
    unramifiedOp L (σ : ℂ) (sphericalSec L (σ : ℂ)) ≠ sphericalSec L (-(σ : ℂ)) := by
  intro heq
  rw [unramifiedOp_sphericalSec hL (σ : ℂ)] at heq
  have i0_lt : 0 < L.rank := lt_of_lt_of_le zero_lt_one hL.1
  have hval := congrFun heq ⟨0, i0_lt⟩
  simp only [Pi.smul_apply, smul_eq_mul, sphericalSec, ↓reduceIte, neg_neg] at hval
  have hq0 : (L.card : ℂ) ≠ 0 := by
    have h2 : 2 ≤ L.card := hL.2.1
    exact_mod_cast (show L.card ≠ 0 by omega)
  have hratio_one : localGkRatio L (σ : ℂ) = 1 :=
    mul_right_cancel₀ (cpow_ne_zero_of_ne_zero hq0 (σ : ℂ)) (hval.trans (one_mul _).symm)
  have hσ_pos : 0 < ((σ : ℂ)).re := by
    simp only [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) L.rank]
  have hb_all := localNormFactor_ne_zero_and_diffAt hL hσ_pos
  have ha_all := localGkNum_ne_zero_and_diffAt hL (s := (σ : ℂ))
    (by simpa only [Complex.ofReal_re] using hσ)
  have hden_eq : localGkDenom L (σ : ℂ) = localNormDenom L (σ : ℂ) := inv_injective (by
    rw [← (localGkNum_eq_inv_denom L ha_all.1).1, ← (localNormFactor_eq_inv_denom L hb_all.1).1,
      (div_eq_one_iff_eq hb_all.2.1).mp hratio_one])
  have hq_gt : (1 : ℝ) < (L.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (L.card : ℝ) := Nat.ofNat_le_cast.mpr hL.2.1
    linarith
  have hreal_lt : (∏ j ∈ Finset.range L.rank, (1 - (L.card : ℝ) ^ (-(2 * σ - (j : ℝ))))) <
      ∏ j ∈ Finset.range L.rank, (1 - (L.card : ℝ) ^ (-(2 * σ + (L.rank : ℝ) - (j : ℝ)))) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      ⟨0, Finset.mem_range.mpr i0_lt⟩
    · have hj_lt : (j : ℝ) < (L.rank : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
      linarith [Real.rpow_lt_one_of_one_lt_of_neg hq_gt (show -(2 * σ - (j : ℝ)) < 0 by linarith)]
    · have hm_pos : (0 : ℝ) < (L.rank : ℝ) := Nat.cast_pos.mpr i0_lt
      linarith [Real.rpow_lt_rpow_of_exponent_lt hq_gt
        (show -(2 * σ + (L.rank : ℝ) - (j : ℝ)) < -(2 * σ - (j : ℝ)) by linarith)]
  have hL_cast : localGkDenom L (σ : ℂ) =
      ((∏ j ∈ Finset.range L.rank, (1 - (L.card : ℝ) ^ (-(2 * σ - (j : ℝ)))) : ℝ) : ℂ) := by
    rw [localGkDenom, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hsat, hquad, one_pow, mul_one, ← eulerDenom_ofReal_one]
    push_cast
    rfl
  have hR_cast : localNormDenom L (σ : ℂ) = ((∏ j ∈ Finset.range L.rank,
        (1 - (L.card : ℝ) ^ (-(2 * σ + (L.rank : ℝ) - (j : ℝ)))) : ℝ) : ℂ) := by
    rw [localNormDenom, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hsat, hquad, one_zpow, mul_one, ← eulerDenom_ofReal_one]
    push_cast
    rfl
  rw [hL_cast, hR_cast] at hden_eq
  exact hreal_lt.ne (Complex.ofReal_injective hden_eq)
/-- **Sharpness Counterexample (c)**: without $j \mapsto m - 1 - j$, $j \mapsto j$ fails to match
the reflected Hecke argument at $j = 0$ for $m \ge 2$ and fails on $\omega_v = -1$ for even $m$. -/
theorem naive_reindex_failure {m : ℕ} (hm : 2 ≤ m) (j : ℕ) (s : ℂ) :
    1 - (2 * s - (0 : ℂ)) ≠ 2 * (-s) + (m : ℂ) - (0 : ℂ) ∧
    (Even m → j ≤ m → (-1 : ℂ) ^ (j + 1) ≠ (-1 : ℂ) ^ (m - j)) := by
  constructor
  · intro heq
    have hm_nat : m = 1 :=
      Nat.cast_injective ((by linear_combination -heq : (m : ℂ) = 1).trans Nat.cast_one.symm)
    omega
  · intro ⟨k, hk⟩ hj hpow
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Odd.neg_one_pow ⟨r, by omega⟩, Even.neg_one_pow ⟨k - r, by omega⟩] at hpow
      norm_num at hpow
    · rw [Even.neg_one_pow ⟨r + 1, by omega⟩, Odd.neg_one_pow ⟨k - r - 1, by omega⟩] at hpow
      norm_num at hpow

/-! ### 6. Concrete Ground Producers and Non-Vacuity Verification Theorems -/
/-- Polar-conductor completed Hecke kernel $\Lambda_N(w, \eta)$ with Dedekind-type simple poles
$(w(1 - w))^{-1}$ at $\eta = 1$ and entire conductor power $N^{1/2 - w}$ at $\eta \ne 1$. -/
def polarHeckeL {A : Type*} [CommMonoidWithZero A] (N : ℕ) (w : ℂ) (η : MulChar A ℂ) : ℂ := by
  classical
  exact if η = 1 then (w * (1 - w))⁻¹ else (N : ℂ) ^ ((1 : ℂ) / 2 - w)
/-- Conductor root-number factor $\varepsilon_N(w, \eta)$ paired with $\Lambda_N(w, \eta)$. -/
def polarHeckeEps {A : Type*} [CommMonoidWithZero A] (N : ℕ) (w : ℂ) (η : MulChar A ℂ) : ℂ := by
  classical
  exact if η = 1 then 1 else (N : ℂ) ^ (1 - 2 * w)
/-- Complex-valued Dirichlet character $\chi_4$ modulo $4$ of $\mathbb{Q}(i) / \mathbb{Q}$. -/
def quadCharFour : MulChar (ZMod 4) ℂ := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
/-- Complex Dirichlet character $\chi_8$ modulo $8$ of $\mathbb{Q}(\sqrt{2}) / \mathbb{Q}$. -/
def quadCharEight : MulChar (ZMod 8) ℂ := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
/-- Complex Dirichlet character $\chi_8'$ modulo $8$ of $\mathbb{Q}(\sqrt{-2}) / \mathbb{Q}$. -/
def twistCharEight : MulChar (ZMod 8) ℂ := ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)
/-- Rank-$2$ global completed Hecke ground family modulo $4$ with trivial central character. -/
def gaussHeckeTwo : HeckeFamily (ZMod 4) := ⟨2, 1, quadCharFour, polarHeckeL 4, polarHeckeEps 4⟩
/-- Rank-$3$ global completed Hecke ground family modulo $8$ with central twist $\chi_8'$. -/
def dyadicHeckeThree : HeckeFamily (ZMod 8) :=
  ⟨3, twistCharEight, quadCharEight, polarHeckeL 8, polarHeckeEps 8⟩
private theorem quadAlg_eq {a b : ℚ} {x y : QuadraticAlgebra ℚ a b}
    (hre : x.re = y.re) (him : x.im = y.im) : x = y :=
  (QuadraticAlgebra.equivProd a b).injective (Prod.ext hre him)
/-- Ground verification for rank-$2$ and rank-$3$ Siegel parabolic elements over $\mathbb{Q}(i)$
and $\mathbb{Q}(\sqrt{-3})$. -/
theorem ground_siegel_two_and_three :
    IsSiegelElem gaussSiegelTwo ∧ IsSplitUnitary (siegelEmbed gaussSiegelTwo) ∧
    gaussSiegelTwo.unip 0 1 ≠ gaussSiegelTwo.unip 1 0 ∧ IsSiegelElem eisenSiegelThree := by
  have hdet2 : gaussSiegelTwo.levi.det = ⟨3, -1⟩ := by
    rw [Matrix.det_fin_two]
    refine quadAlg_eq ?_ ?_
    · dsimp [gaussSiegelTwo]
      norm_num
    · dsimp [gaussSiegelTwo]
      norm_num
  have hunit2 : IsUnit gaussSiegelTwo.levi.det := by
    rw [hdet2]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hr := congrArg QuadraticAlgebra.re h0
    norm_num at hr
  have hherm2 : gaussSiegelTwo.unipᴴ = gaussSiegelTwo.unip := by
    dsimp only [gaussSiegelTwo]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hP2 : IsSiegelElem gaussSiegelTwo := ⟨by omega, hunit2, hherm2⟩
  have hneq2 : gaussSiegelTwo.unip 0 1 ≠ gaussSiegelTwo.unip 1 0 := by
    intro heq
    suffices h : (2 : ℚ) = -2 by norm_num at h
    simpa [gaussSiegelTwo] using congrArg QuadraticAlgebra.im heq
  have hdet3 : eisenSiegelThree.levi.det = ⟨8, 0⟩ := by
    rw [Matrix.det_fin_three]
    refine quadAlg_eq ?_ ?_
    · dsimp [eisenSiegelThree]
      norm_num
    · dsimp [eisenSiegelThree]
      norm_num
  have hunit3 : IsUnit eisenSiegelThree.levi.det := by
    rw [hdet3]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hr := congrArg QuadraticAlgebra.re h0
    norm_num at hr
  have hherm3 : eisenSiegelThree.unipᴴ = eisenSiegelThree.unip := by
    dsimp only [eisenSiegelThree]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  exact ⟨hP2, isSplitUnitary_siegelEmbed hP2, hneq2, ⟨by omega, hunit3, hherm3⟩⟩
/-- Ground verification for local Euler parameters in ranks $2$ and $3$ ($q = 3$ and $q = 5$),
including the bundled linear equivalence at $s = 7 / 4$. -/
theorem ground_localEuler_two_and_three :
    IsUnramified inertLocalTwo ∧ IsUnramified splitLocalThree ∧
    localNormFactor inertLocalTwo 2 ≠ 0 ∧
    (∃ e : (Fin splitLocalThree.rank → ℂ) ≃ₗ[ℂ] (Fin splitLocalThree.rank → ℂ),
    e (sphericalSec splitLocalThree ((7 : ℂ) / 4)) =
    sphericalSec splitLocalThree (-((7 : ℂ) / 4))) := by
  have hI : IsUnramified inertLocalTwo :=
    ⟨by norm_num [inertLocalTwo], by norm_num [inertLocalTwo],
      by simp [inertLocalTwo], by simp [inertLocalTwo]⟩
  have hS : IsUnramified splitLocalThree :=
    ⟨by norm_num [splitLocalThree], by norm_num [splitLocalThree],
      by simp [splitLocalThree], by simp [splitLocalThree]⟩
  have hb2 : localNormFactor inertLocalTwo 2 ≠ 0 :=
    (localNormFactor_ne_zero_and_diffAt hI (by norm_num)).2.1
  set s₀ : ℂ := (7 : ℂ) / 4
  have hs0_gt : (splitLocalThree.rank : ℝ) / 2 < s₀.re := by
    dsimp [splitLocalThree, s₀]
    norm_num
  have hs0_pos : 0 < s₀.re := by
    dsimp [s₀]
    norm_num
  have ha_pos : localGkNum splitLocalThree s₀ ≠ 0 := (localGkNum_ne_zero_and_diffAt hS hs0_gt).2.1
  have hb_pos : localNormFactor splitLocalThree s₀ ≠ 0 :=
    (localNormFactor_ne_zero_and_diffAt hS hs0_pos).2.1
  have ha_neg : localGkNum splitLocalThree (-s₀) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero ?_
    have h1 : ‖splitLocalThree.satake * splitLocalThree.quadSign ^ (j + 1)‖ = 1 :=
      zpow_natCast splitLocalThree.quadSign (j + 1) ▸ norm_quadSign_zpow_eq_one hS _
    refine eulerDenom_ne_zero_of_re_ne h1 hS.2.1 ?_
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    simp only [s₀, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.natCast_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, zero_mul, sub_zero]
    linarith
  have hb_neg : localNormFactor splitLocalThree (-s₀) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero ?_
    refine eulerDenom_ne_zero_of_re_ne (norm_quadSign_zpow_eq_one hS _) hS.2.1 ?_
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    simp only [s₀, splitLocalThree, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.natCast_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, zero_mul, sub_zero]
    linarith
  let e := normLocalEquiv splitLocalThree (unramifiedOp splitLocalThree)
    (unramifiedOp_plancherel hS s₀)
    (fun f ↦ by simpa only [neg_neg] using unramifiedOp_plancherel hS (-s₀) f)
    ha_pos hb_pos ha_neg hb_neg
  refine ⟨hI, hS, hb2, e, ?_⟩
  exact normLocalOp_spherical splitLocalThree (unramifiedOp splitLocalThree)
    (sphericalSec splitLocalThree) (unramifiedOp_sphericalSec hS s₀) ha_pos hb_pos
private theorem isHeckeRefl_polar {A : Type*} [CommMonoidWithZero A] {N m : ℕ}
    (hm : 1 ≤ m) (hN : 2 ≤ N) (χ ω : MulChar A ℂ) (hω : ω.IsQuadratic) :
    IsHeckeRefl ⟨m, χ, ω, polarHeckeL N, polarHeckeEps N⟩ := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine ⟨hm, hω.sq_eq_one, fun w η ↦ ?_⟩
  dsimp only [polarHeckeL, polarHeckeEps]
  classical
  by_cases hη : η = 1
  · simp only [hη, inv_one, ↓reduceIte, one_mul]
    refine ⟨?_, trivial⟩
    congr 1
    ring
  · simp only [hη, mt inv_eq_one.mp hη, ↓reduceIte]
    constructor
    · rw [← Complex.cpow_add _ _ hN0]
      congr 1
      ring
    · rw [← Complex.cpow_add _ _ hN0, show 1 - 2 * w + (1 - 2 * (1 - w)) = 0 by ring,
        Complex.cpow_zero]
private theorem polarHeckeL_ne_zero {A : Type*} [CommMonoidWithZero A] {N : ℕ} (hN : 2 ≤ N)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (η : MulChar A ℂ) : polarHeckeL N w η ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold polarHeckeL
  classical
  split_ifs with hη
  · exact inv_ne_zero (mul_ne_zero hw0 (sub_ne_zero.mpr hw1.symm))
  · exact cpow_ne_zero_of_ne_zero hN0 _
/-- Completed global Hecke reflection for the Gaussian rank-$2$ and dyadic rank-$3$ families. -/
theorem isHeckeRefl_gauss_and_dyadic :
    IsHeckeRefl gaussHeckeTwo ∧ IsHeckeRefl dyadicHeckeThree :=
  ⟨isHeckeRefl_polar (by norm_num) (by norm_num) 1 quadCharFour
      (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)),
    isHeckeRefl_polar (by norm_num) (by norm_num) twistCharEight quadCharEight
      (ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℂ))⟩
/-- Closed evaluation of the polar Hecke kernel and root number at $(N, w, \eta) = (4, 2, 1)$. -/
theorem polarHecke_trivial_eval_two :
    polarHeckeL 4 (2 : ℂ) (1 : MulChar (ZMod 4) ℂ) = -(1 / 2 : ℂ) ∧
    polarHeckeEps 4 (2 : ℂ) (1 : MulChar (ZMod 4) ℂ) = 1 := by
  constructor
  · unfold polarHeckeL
    simp only [↓reduceIte]
    norm_num
  · unfold polarHeckeEps
    simp only [↓reduceIte]
/-- Closed odd-residue evaluations $\chi_4(3) = -1$, $\chi_8(3) = -1$, and $\chi_8'(5) = -1$. -/
theorem ground_dirichlet_chars_neg_one :
    quadCharFour 3 = -1 ∧ quadCharEight 3 = -1 ∧ twistCharEight 5 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · change (ZMod.χ₄ (3 : ℕ) : ℂ) = -1
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  · change (ZMod.χ₈ (3 : ℕ) : ℂ) = -1
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  · change (ZMod.χ₈' (5 : ℕ) : ℂ) = -1
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    norm_num
/-- Ground verification for the global completed Hecke families modulo $4$ and $8$. -/
theorem ground_heckeFamily_four_and_eight :
    IsHeckeRefl gaussHeckeTwo ∧ IsHeckeRefl dyadicHeckeThree ∧
    reflPoleSum gaussHeckeTwo 1 = 1 ∧ (∀ s : ℂ, reflPoleSum dyadicHeckeThree s = 0) := by
  have hq4 : quadCharFour.IsQuadratic := ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)
  have hq8 : quadCharEight.IsQuadratic := ZMod.isQuadratic_χ₈.comp (Int.castRingHom ℂ)
  have hH4 : IsHeckeRefl gaussHeckeTwo := isHeckeRefl_gauss_and_dyadic.1
  have hH8 : IsHeckeRefl dyadicHeckeThree := isHeckeRefl_gauss_and_dyadic.2
  have hq4_ne : quadCharFour ≠ 1 := fun h1 ↦ by
    have hv := DFunLike.congr_fun h1 (3 : ZMod 4)
    rw [MulChar.one_apply ⟨⟨3, 3, rfl, rfl⟩, rfl⟩, ground_dirichlet_chars_neg_one.1] at hv
    norm_num at hv
  have hpol4 : reflPoleSum gaussHeckeTwo 1 = 1 := by
    have hle1 := reflPoleSum_le_one_of_quad_ne_one gaussHeckeTwo hq4_ne 1
    have hj0 : heckePoleOrd (2 * -(1 : ℂ) + ((2 : ℕ) : ℂ) - ((0 : ℕ) : ℂ))
        ((1 : MulChar (ZMod 4) ℂ)⁻¹ * quadCharFour ^ (((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) = 1 := by
      have hch0 : (1 : MulChar (ZMod 4) ℂ)⁻¹ *
          quadCharFour ^ (((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 1 := by
        rw [inv_one, one_mul]
        exact hq4.sq_eq_one
      unfold heckePoleOrd
      classical
      rw [hch0, show 2 * -(1 : ℂ) + ((2 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) = 0 by ring]
      simp
    have hge1 : 1 ≤ reflPoleSum gaussHeckeTwo 1 := by
      rw [reflPoleSum]
      dsimp only [gaussHeckeTwo]
      rw [Finset.sum_range_succ, Finset.sum_range_one, hj0]
      omega
    omega
  have hnt8 : ∀ j ∈ Finset.range dyadicHeckeThree.rank, dyadicHeckeThree.centralChar *
        dyadicHeckeThree.quadChar ^ (dyadicHeckeThree.rank - j) ≠ 1 := by
    intro j _
    change twistCharEight * quadCharEight ^ (3 - j) ≠ 1
    rcases Nat.even_or_odd (3 - j) with hev | hodd
    · rw [hq8.pow_even hev, mul_one]
      intro h1
      have hv := DFunLike.congr_fun h1 (5 : ZMod 8)
      rw [MulChar.one_apply ⟨⟨5, 5, rfl, rfl⟩, rfl⟩] at hv
      change (ZMod.χ₈' (5 : ℕ) : ℂ) = 1 at hv
      rw [ZMod.χ₈'_nat_eq_if_mod_eight] at hv
      norm_num at hv
    · rw [hq8.pow_odd hodd]
      intro h1
      have hv := DFunLike.congr_fun h1 (3 : ZMod 8)
      rw [MulChar.one_apply ⟨⟨3, 3, rfl, rfl⟩, rfl⟩, MulChar.mul_apply] at hv
      change (ZMod.χ₈' (3 : ℕ) : ℂ) * (ZMod.χ₈ (3 : ℕ) : ℂ) = 1 at hv
      rw [ZMod.χ₈'_nat_eq_if_mod_eight, ZMod.χ₈_nat_eq_if_mod_eight] at hv
      norm_num at hv
  exact ⟨hH4, hH8, hpol4, fun s ↦ (poleSums_zero_of_nontrivial hH8 hnt8 s).2⟩
/-- Closed ground verification of the normalized Siegel Eisenstein functional equation $E^*(h,
s, f) = E^*(h, -s, M^*(s) f)$ on $U(2, 2)(\mathbb{Q}(i))$ at $s = 3 / 2$. -/
theorem ground_normEisenstein_fe_two :
    let Eis : Matrix (Fin 4) (Fin 4) (QuadraticAlgebra ℚ (-1 : ℚ) 0) → ℂ → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) :=
      fun _ s ↦ completedGk gaussHeckeTwo (-s) • LinearMap.proj (0 : Fin 2) +
        LinearMap.proj (1 : Fin 2)
    let M : ℂ → ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) := fun s ↦ LinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (completedGk gaussHeckeTwo (-s) / completedGk gaussHeckeTwo s) •
          LinearMap.proj (0 : Fin 2)
        else LinearMap.proj i
    ∀ f : Fin 2 → ℂ,
      normEisenstein gaussHeckeTwo Eis (siegelEmbed gaussSiegelTwo) ((3 : ℂ) / 2) f =
        normEisenstein gaussHeckeTwo Eis (siegelEmbed gaussSiegelTwo) (-((3 : ℂ) / 2))
          (normGlobalOp gaussHeckeTwo M ((3 : ℂ) / 2) f) := by
  intro Eis M f
  have hH4 : IsHeckeRefl gaussHeckeTwo := ground_heckeFamily_four_and_eight.1
  have hgk_pos : completedGk gaussHeckeTwo ((3 : ℂ) / 2) ≠ 0 := by
    rw [completedGk, show gaussHeckeTwo.rank = 2 from rfl, Finset.prod_range_succ,
      Finset.prod_range_one]
    exact mul_ne_zero (polarHeckeL_ne_zero (by norm_num) (by norm_num) (by norm_num) _)
      (polarHeckeL_ne_zero (by norm_num) (by norm_num) (by norm_num) _)
  have hb_pos : completedNorm gaussHeckeTwo ((3 : ℂ) / 2) ≠ 0 := by
    rw [completedNorm, show gaussHeckeTwo.rank = 2 from rfl, Finset.prod_range_succ,
      Finset.prod_range_one]
    exact mul_ne_zero (polarHeckeL_ne_zero (by norm_num) (by norm_num) (by norm_num) _)
      (polarHeckeL_ne_zero (by norm_num) (by norm_num) (by norm_num) _)
  have hb_neg : completedNorm gaussHeckeTwo (-((3 : ℂ) / 2)) ≠ 0 := by
    have hdual : dualHecke gaussHeckeTwo = gaussHeckeTwo :=
      HeckeFamily.ext rfl inv_one rfl rfl rfl
    have hrefl := completedGk_eq_refl_completedNorm hH4 ((3 : ℂ) / 2)
    rw [hdual] at hrefl
    exact fun h0 ↦ hgk_pos (by rw [hrefl, h0, mul_zero])
  refine normEisenstein_selfDual_fe hH4 inv_one Eis M (siegelEmbed gaussSiegelTwo) f ?_ hb_pos
    hb_neg
  have h10 : (1 : Fin 2) ≠ 0 := by omega
  simp only [Eis, M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, ↓reduceIte, h10, smul_eq_mul]
  rw [neg_neg, ← mul_assoc, mul_div_cancel₀ _ hgk_pos]

end NumberTheory.Automorphic.NormalizedUnitaryEisenstein
