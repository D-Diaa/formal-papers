module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Surface Foliation Singularity Indices and Point-Blowup Transformation Laws

At an isolated singular point of an algebraic surface foliation, blowing up the origin of
$\mathbb{A}^2_k$ in its two standard affine charts $(X_0, X_1) = (u_0, u_0 u_1)$ and
$(X_0, X_1) = (v_0 v_1, v_1)$ transforms a diagonal linear derivation
$\lambda_1 X_0 \partial_{X_0} + \lambda_2 X_1 \partial_{X_1}$ into infinitely near derivations
with eigenvalue pairs $(\lambda_1, \lambda_2 - \lambda_1)$ and
$(\lambda_1 - \lambda_2, \lambda_2)$. This module constructs the two affine point-blowup chart
homomorphisms, diagonal plane derivations, reduced (nondegenerate and saddle-node) eigenvalue
predicates over $\mathbb{Q}$-algebras, and the Camacho--Sad, Baum--Bott, and Brunella local
indices, establishing chart derivation compatibility, similarity invariance, reciprocity, and
point-blowup transformation laws.

## Main declarations

- `AlgebraicGeometry.blowupChart₁`, `AlgebraicGeometry.blowupChart₁_def`,
  `AlgebraicGeometry.blowupChart₂`, `AlgebraicGeometry.blowupChart₂_def`: first and second affine
  point-blowup chart $k$-algebra homomorphisms on `MvPolynomial (Fin 2) k`.
- `AlgebraicGeometry.diagonalPlaneDerivation`, `AlgebraicGeometry.diagonalPlaneDerivation_def`,
  `AlgebraicGeometry.blowupEigenpair₁`, `AlgebraicGeometry.blowupEigenpair₁_def`,
  `AlgebraicGeometry.blowupEigenpair₂`, `AlgebraicGeometry.blowupEigenpair₂_def`: diagonal linear
  derivation $\lambda_1 X_0 \partial_{X_0} + \lambda_2 X_1 \partial_{X_1}$ and its two
  point-blowup eigenvalue branches.
- `AlgebraicGeometry.diagonalPlaneDerivation_blowupChart₁_apply`,
  `AlgebraicGeometry.diagonalPlaneDerivation_blowupChart₂_apply`,
  `AlgebraicGeometry.diagonalPlaneDerivation_comp_blowupChart₁`,
  `AlgebraicGeometry.diagonalPlaneDerivation_comp_blowupChart₂`: compatibility of diagonal
  derivations across both affine point-blowup charts.
- `AlgebraicGeometry.HasPosRatRatio`, `AlgebraicGeometry.IsNondegenerateEigenpair`,
  `AlgebraicGeometry.IsSaddleNodeEigenpair`, `AlgebraicGeometry.IsReducedEigenpair`: positive
  rational resonance and reduced eigenvalue pair predicates over $\mathbb{Q}$-algebras.
- `AlgebraicGeometry.camachoSad₁`, `AlgebraicGeometry.camachoSad₁_def`,
  `AlgebraicGeometry.camachoSad₂`, `AlgebraicGeometry.camachoSad₂_def`,
  `AlgebraicGeometry.baumBottEigenpair`, `AlgebraicGeometry.baumBottEigenpair_def`,
  `AlgebraicGeometry.baumBottMatrix`, `AlgebraicGeometry.baumBottMatrix_def`,
  `AlgebraicGeometry.brunellaLocal`, `AlgebraicGeometry.brunellaLocal_def`,
  `AlgebraicGeometry.brunellaBlowup`, `AlgebraicGeometry.brunellaBlowup_def`: Camacho--Sad,
  Baum--Bott, and Brunella local singularity indices and their similarity and blowup laws.
-/

public section

namespace AlgebraicGeometry

/-! ### Blowup Chart Maps, Diagonal Derivations, and Eigenvalue Branches -/

section BlowupChart

/-- The first affine point-blowup chart homomorphism $\pi_1^* : k[X_0, X_1] \to k[X_0, X_1]$
sending $X_0 \mapsto X_0$ and $X_1 \mapsto X_0 X_1$. -/
noncomputable def blowupChart₁ (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]

/-- Definitional unfolding of `AlgebraicGeometry.blowupChart₁`. -/
theorem blowupChart₁_def (k : Type*) [CommRing k] :
    blowupChart₁ k =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] := by
  rfl

/-- The first blowup chart sends $X_0$ to $X_0$. -/
@[simp, grind =]
theorem blowupChart₁_X_zero (k : Type*) [CommRing k] :
    blowupChart₁ k (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [blowupChart₁]

/-- The first blowup chart sends $X_1$ to $X_0 X_1$. -/
@[simp, grind =]
theorem blowupChart₁_X_one (k : Type*) [CommRing k] :
    blowupChart₁ k (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [blowupChart₁]

/-- The second affine point-blowup chart homomorphism $\pi_2^* : k[X_0, X_1] \to k[X_0, X_1]$
sending $X_0 \mapsto X_0 X_1$ and $X_1 \mapsto X_1$. -/
noncomputable def blowupChart₂ (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]

/-- Definitional unfolding of `AlgebraicGeometry.blowupChart₂`. -/
theorem blowupChart₂_def (k : Type*) [CommRing k] :
    blowupChart₂ k =
      MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] := by
  rfl

/-- The second blowup chart sends $X_0$ to $X_0 X_1$. -/
@[simp, grind =]
theorem blowupChart₂_X_zero (k : Type*) [CommRing k] :
    blowupChart₂ k (MvPolynomial.X 0) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [blowupChart₂]

/-- The second blowup chart sends $X_1$ to $X_1$. -/
@[simp, grind =]
theorem blowupChart₂_X_one (k : Type*) [CommRing k] :
    blowupChart₂ k (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [blowupChart₂]

variable {k : Type*} [CommRing k]

/-- The diagonal linear plane derivation
$D_p = \lambda_1 X_0 \partial_{X_0} + \lambda_2 X_1 \partial_{X_1}$ associated with an
eigenvalue pair $p = (\lambda_1, \lambda_2) \in k^2$. -/
noncomputable def diagonalPlaneDerivation (p : k × k) :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  p.1 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv (0 : Fin 2) +
    p.2 • (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv (1 : Fin 2)

/-- Definitional unfolding of `AlgebraicGeometry.diagonalPlaneDerivation`. -/
theorem diagonalPlaneDerivation_def (p : k × k) :
    diagonalPlaneDerivation p =
      p.1 • (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv (0 : Fin 2) +
        p.2 • (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) • MvPolynomial.pderiv (1 : Fin 2) := by
  rfl

/-- Evaluation of `diagonalPlaneDerivation p` on a bivariate polynomial $f \in k[X_0, X_1]$. -/
theorem diagonalPlaneDerivation_apply (p : k × k) (f : MvPolynomial (Fin 2) k) :
    diagonalPlaneDerivation p f =
      p.1 • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 f) +
        p.2 • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 f) := by
  rfl

/-- Action of `diagonalPlaneDerivation p` on the first coordinate $X_0$. -/
@[simp, grind =]
theorem diagonalPlaneDerivation_X_zero (p : k × k) :
    diagonalPlaneDerivation p (MvPolynomial.X 0) = p.1 • MvPolynomial.X 0 := by
  simp [diagonalPlaneDerivation]

/-- Action of `diagonalPlaneDerivation p` on the second coordinate $X_1$. -/
@[simp, grind =]
theorem diagonalPlaneDerivation_X_one (p : k × k) :
    diagonalPlaneDerivation p (MvPolynomial.X 1) = p.2 • MvPolynomial.X 1 := by
  simp [diagonalPlaneDerivation]

/-- The first point-blowup eigenvalue branch $p^{(1)} = (\lambda_1, \lambda_2 - \lambda_1)$ of
$p = (\lambda_1, \lambda_2) \in k^2$. -/
def blowupEigenpair₁ (p : k × k) : k × k :=
  (p.1, p.2 - p.1)

/-- Definitional unfolding of `AlgebraicGeometry.blowupEigenpair₁`. -/
theorem blowupEigenpair₁_def (p : k × k) : blowupEigenpair₁ p = (p.1, p.2 - p.1) := by
  rfl

/-- First coordinate of the first blowup eigenvalue branch `blowupEigenpair₁ p`. -/
@[simp, grind =]
theorem blowupEigenpair₁_fst (p : k × k) : (blowupEigenpair₁ p).1 = p.1 := by
  rfl

/-- Second coordinate of the first blowup eigenvalue branch `blowupEigenpair₁ p`. -/
@[simp, grind =]
theorem blowupEigenpair₁_snd (p : k × k) : (blowupEigenpair₁ p).2 = p.2 - p.1 := by
  rfl

/-- Evaluation of `blowupEigenpair₁` on an explicit pair `(a, b)`. -/
@[simp, grind =]
theorem blowupEigenpair₁_mk (a b : k) : blowupEigenpair₁ (a, b) = (a, b - a) := by
  rfl

/-- The second point-blowup eigenvalue branch $p^{(2)} = (\lambda_1 - \lambda_2, \lambda_2)$ of
$p = (\lambda_1, \lambda_2) \in k^2$. -/
def blowupEigenpair₂ (p : k × k) : k × k :=
  (p.1 - p.2, p.2)

/-- Definitional unfolding of `AlgebraicGeometry.blowupEigenpair₂`. -/
theorem blowupEigenpair₂_def (p : k × k) : blowupEigenpair₂ p = (p.1 - p.2, p.2) := by
  rfl

/-- First coordinate of the second blowup eigenvalue branch `blowupEigenpair₂ p`. -/
@[simp, grind =]
theorem blowupEigenpair₂_fst (p : k × k) : (blowupEigenpair₂ p).1 = p.1 - p.2 := by
  rfl

/-- Second coordinate of the second blowup eigenvalue branch `blowupEigenpair₂ p`. -/
@[simp, grind =]
theorem blowupEigenpair₂_snd (p : k × k) : (blowupEigenpair₂ p).2 = p.2 := by
  rfl

/-- Evaluation of `blowupEigenpair₂` on an explicit pair `(a, b)`. -/
@[simp, grind =]
theorem blowupEigenpair₂_mk (a b : k) : blowupEigenpair₂ (a, b) = (a - b, b) := by
  rfl

/-- Across the first affine point-blowup chart $\pi_1^*$, the blown-up diagonal derivation
$D_{p^{(1)}}$ intertwines $D_p$: $D_{p^{(1)}}(\pi_1^*(f)) = \pi_1^*(D_p(f))$. -/
theorem diagonalPlaneDerivation_blowupChart₁_apply (p : k × k) (f : MvPolynomial (Fin 2) k) :
    diagonalPlaneDerivation (blowupEigenpair₁ p) (blowupChart₁ k f) =
      blowupChart₁ k (diagonalPlaneDerivation p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => simp [hg, hh]
  | mul_X g i hg =>
    fin_cases i
    · simp [Derivation.leibniz, smul_eq_mul, hg]
    · simp only [Fin.mk_one, map_mul, Derivation.leibniz, smul_eq_mul, map_add, map_smul,
        blowupChart₁_X_one, diagonalPlaneDerivation_X_zero, diagonalPlaneDerivation_X_one,
        blowupEigenpair₁_fst, blowupEigenpair₁_snd, hg]
      simp only [Algebra.smul_def, map_sub]
      ring

/-- Function-level intertwining identity $D_{p^{(1)}} \circ \pi_1^* = \pi_1^* \circ D_p$ on
$k[X_0, X_1]$. -/
theorem diagonalPlaneDerivation_comp_blowupChart₁ (p : k × k) :
    ⇑(diagonalPlaneDerivation (blowupEigenpair₁ p)) ∘ ⇑(blowupChart₁ k) =
      ⇑(blowupChart₁ k) ∘ ⇑(diagonalPlaneDerivation p) := by
  funext f
  exact diagonalPlaneDerivation_blowupChart₁_apply p f

/-- Across the second affine point-blowup chart $\pi_2^*$, the blown-up diagonal derivation
$D_{p^{(2)}}$ intertwines $D_p$: $D_{p^{(2)}}(\pi_2^*(f)) = \pi_2^*(D_p(f))$. -/
theorem diagonalPlaneDerivation_blowupChart₂_apply (p : k × k) (f : MvPolynomial (Fin 2) k) :
    diagonalPlaneDerivation (blowupEigenpair₂ p) (blowupChart₂ k f) =
      blowupChart₂ k (diagonalPlaneDerivation p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add g h hg hh => simp [hg, hh]
  | mul_X g i hg =>
    fin_cases i
    · simp only [Fin.zero_eta, map_mul, Derivation.leibniz, smul_eq_mul, map_add, map_smul,
        blowupChart₂_X_zero, diagonalPlaneDerivation_X_zero, diagonalPlaneDerivation_X_one,
        blowupEigenpair₂_fst, blowupEigenpair₂_snd, hg]
      simp only [Algebra.smul_def, map_sub]
      ring
    · simp [Derivation.leibniz, smul_eq_mul, hg]

/-- Function-level intertwining identity $D_{p^{(2)}} \circ \pi_2^* = \pi_2^* \circ D_p$ on
$k[X_0, X_1]$. -/
theorem diagonalPlaneDerivation_comp_blowupChart₂ (p : k × k) :
    ⇑(diagonalPlaneDerivation (blowupEigenpair₂ p)) ∘ ⇑(blowupChart₂ k) =
      ⇑(blowupChart₂ k) ∘ ⇑(diagonalPlaneDerivation p) := by
  funext f
  exact diagonalPlaneDerivation_blowupChart₂_apply p f

end BlowupChart

/-! ### Reduced Eigenvalue Pairs over Rational Algebras -/

section SaddleNodeEigenpair

variable {k : Type*} [CommRing k]

/-- An eigenvalue pair $p = (\lambda_1, \lambda_2) \in k^2$ is a saddle-node if exactly one
coordinate vanishes and the other coordinate is nonzero. -/
def IsSaddleNodeEigenpair (p : k × k) : Prop :=
  (p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.2 ≠ 0 ∧ p.1 = 0)

/-- Definitional unfolding of `AlgebraicGeometry.IsSaddleNodeEigenpair`. -/
theorem isSaddleNodeEigenpair_def (p : k × k) :
    IsSaddleNodeEigenpair p = ((p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.2 ≠ 0 ∧ p.1 = 0)) := by
  rfl

/-- Characterization of `AlgebraicGeometry.IsSaddleNodeEigenpair` as having exactly one nonzero
coordinate. -/
@[grind =]
theorem isSaddleNodeEigenpair_iff {p : k × k} :
    IsSaddleNodeEigenpair p ↔ (p.1 ≠ 0 ∧ p.2 = 0) ∨ (p.2 ≠ 0 ∧ p.1 = 0) := by
  rfl

/-- Over any nontrivial commutative ring, $(1, 0)$ is a saddle-node eigenvalue pair. -/
theorem isSaddleNodeEigenpair_one_zero [Nontrivial k] :
    IsSaddleNodeEigenpair ((1 : k), 0) :=
  Or.inl ⟨one_ne_zero, rfl⟩

/-- Over any nontrivial commutative ring, $(0, 1)$ is a saddle-node eigenvalue pair. -/
theorem isSaddleNodeEigenpair_zero_one [Nontrivial k] :
    IsSaddleNodeEigenpair ((0 : k), 1) :=
  Or.inr ⟨one_ne_zero, rfl⟩

end SaddleNodeEigenpair

section ReducedEigenpair

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- An eigenvalue pair $p = (\lambda_1, \lambda_2) \in k^2$ over a $\mathbb{Q}$-algebra has a
positive rational ratio if $\lambda_1 = q \cdot \lambda_2$ for some $q \in \mathbb{Q}$ with
$q > 0$. -/
def HasPosRatRatio (p : k × k) : Prop :=
  ∃ q : ℚ, 0 < q ∧ p.1 = q • p.2

/-- Definitional unfolding of `AlgebraicGeometry.HasPosRatRatio`. -/
theorem hasPosRatRatio_def (p : k × k) :
    HasPosRatRatio p = (∃ q : ℚ, 0 < q ∧ p.1 = q • p.2) := by
  rfl

/-- Characterization of `AlgebraicGeometry.HasPosRatRatio` via existence of a positive rational
ratio $q > 0$ with $\lambda_1 = q \cdot \lambda_2$. -/
@[grind =]
theorem hasPosRatRatio_iff {p : k × k} :
    HasPosRatRatio p ↔ ∃ q : ℚ, 0 < q ∧ p.1 = q • p.2 := by
  rfl

/-- An eigenvalue pair $p = (\lambda_1, \lambda_2) \in k^2$ over a $\mathbb{Q}$-algebra is
nondegenerate if $\lambda_1 \ne 0$, $\lambda_2 \ne 0$, and $p$ does not have a positive
rational ratio. -/
def IsNondegenerateEigenpair (p : k × k) : Prop :=
  p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ¬ HasPosRatRatio p

/-- Definitional unfolding of `AlgebraicGeometry.IsNondegenerateEigenpair`. -/
theorem isNondegenerateEigenpair_def (p : k × k) :
    IsNondegenerateEigenpair p = (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ¬ HasPosRatRatio p) := by
  rfl

/-- Characterization of `AlgebraicGeometry.IsNondegenerateEigenpair` by nonvanishing coordinates
and absence of a positive rational ratio. -/
@[grind =]
theorem isNondegenerateEigenpair_iff {p : k × k} :
    IsNondegenerateEigenpair p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ¬ HasPosRatRatio p := by
  rfl

/-- An eigenvalue pair $p \in k^2$ over a $\mathbb{Q}$-algebra is reduced (in Seidenberg's sense)
if it is either nondegenerate or a saddle-node. -/
def IsReducedEigenpair (p : k × k) : Prop :=
  IsNondegenerateEigenpair p ∨ IsSaddleNodeEigenpair p

/-- Definitional unfolding of `AlgebraicGeometry.IsReducedEigenpair`. -/
theorem isReducedEigenpair_def (p : k × k) :
    IsReducedEigenpair p = (IsNondegenerateEigenpair p ∨ IsSaddleNodeEigenpair p) := by
  rfl

/-- Characterization of `AlgebraicGeometry.IsReducedEigenpair` as either nondegenerate or a
saddle-node. -/
@[grind =]
theorem isReducedEigenpair_iff {p : k × k} :
    IsReducedEigenpair p ↔ IsNondegenerateEigenpair p ∨ IsSaddleNodeEigenpair p := by
  rfl

/-- Every nondegenerate eigenvalue pair is reduced. -/
theorem IsNondegenerateEigenpair.isReducedEigenpair {p : k × k}
    (hp : IsNondegenerateEigenpair p) : IsReducedEigenpair p :=
  Or.inl hp

/-- Every saddle-node eigenvalue pair is reduced. -/
theorem IsSaddleNodeEigenpair.isReducedEigenpair {p : k × k}
    (hp : IsSaddleNodeEigenpair p) : IsReducedEigenpair p :=
  Or.inr hp

/-- Nondegenerate and saddle-node eigenvalue pairs are mutually exclusive. -/
theorem not_isNondegenerateEigenpair_and_isSaddleNodeEigenpair (p : k × k) :
    ¬ (IsNondegenerateEigenpair p ∧ IsSaddleNodeEigenpair p) := by
  rintro ⟨⟨hp₁, hp₂, -⟩, ⟨-, h₂⟩ | ⟨-, h₁⟩⟩
  · exact hp₂ h₂
  · exact hp₁ h₁

/-- Every reduced eigenvalue pair has at least one nonzero coordinate. -/
theorem fst_ne_zero_or_snd_ne_zero_of_isReducedEigenpair {p : k × k}
    (hp : IsReducedEigenpair p) : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
  rcases hp with ⟨hp₁, -, -⟩ | (⟨hp₁, -⟩ | ⟨hp₂, -⟩)
  · exact Or.inl hp₁
  · exact Or.inl hp₁
  · exact Or.inr hp₂

/-- Every reduced eigenvalue pair is distinct from $(0, 0)$. -/
theorem ne_zero_of_isReducedEigenpair {p : k × k} (hp : IsReducedEigenpair p) :
    p ≠ (0, 0) := by
  rintro rfl
  rcases fst_ne_zero_or_snd_ne_zero_of_isReducedEigenpair hp with h | h <;> exact h rfl

/-- The zero pair $(0, 0)$ is never reduced over any $\mathbb{Q}$-algebra. -/
theorem not_isReducedEigenpair_zero : ¬ IsReducedEigenpair ((0 : k), 0) :=
  fun h ↦ ne_zero_of_isReducedEigenpair h rfl

/-- The radial pair $(1, 1)$ has positive rational ratio $q = 1$. -/
theorem hasPosRatRatio_one_one : HasPosRatRatio ((1 : k), 1) :=
  ⟨1, zero_lt_one, (one_smul ℚ (1 : k)).symm⟩

/-- The radial pair $(1, 1)$ is never reduced over any $\mathbb{Q}$-algebra. -/
theorem not_isReducedEigenpair_one_one : ¬ IsReducedEigenpair ((1 : k), 1) := by
  rintro (⟨-, -, hrat⟩ | ⟨h₁, h₀⟩ | ⟨h₁, h₀⟩)
  · exact hrat hasPosRatRatio_one_one
  · exact h₁ h₀
  · exact h₁ h₀

/-- Over any nontrivial $\mathbb{Q}$-algebra, $(1, 0)$ is a reduced eigenvalue pair. -/
theorem isReducedEigenpair_one_zero [Nontrivial k] :
    IsReducedEigenpair ((1 : k), 0) :=
  isSaddleNodeEigenpair_one_zero.isReducedEigenpair

/-- Over any nontrivial $\mathbb{Q}$-algebra, $(0, 1)$ is a reduced eigenvalue pair. -/
theorem isReducedEigenpair_zero_one [Nontrivial k] :
    IsReducedEigenpair ((0 : k), 1) :=
  isSaddleNodeEigenpair_zero_one.isReducedEigenpair

/-- Over any nontrivial $\mathbb{Q}$-algebra, there exists a nonzero eigenvalue pair that is not
reduced, witnessed by $(1, 1)$. -/
theorem exists_ne_zero_not_isReducedEigenpair [Nontrivial k] :
    ∃ p : k × k, p ≠ (0, 0) ∧ ¬ IsReducedEigenpair p :=
  ⟨(1, 1), fun h ↦ one_ne_zero (congrArg Prod.fst h), not_isReducedEigenpair_one_one⟩

end ReducedEigenpair

section RatReducedWitness

/-- Over $\mathbb{Q}$, the hyperbolic pair $(1, -1)$ does not have a positive rational ratio. -/
theorem not_hasPosRatRatio_one_neg_one_rat : ¬ HasPosRatRatio ((1 : ℚ), -1) := by
  rintro ⟨q, hq, heq⟩
  simp only [smul_eq_mul, mul_neg, mul_one] at heq
  linarith

/-- Over $\mathbb{Q}$, $(1, -1)$ is a nondegenerate eigenvalue pair. -/
theorem isNondegenerateEigenpair_one_neg_one_rat :
    IsNondegenerateEigenpair ((1 : ℚ), -1) :=
  ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, not_hasPosRatRatio_one_neg_one_rat⟩

/-- Over $\mathbb{Q}$, $(1, -1)$ is a reduced eigenvalue pair. -/
theorem isReducedEigenpair_one_neg_one_rat :
    IsReducedEigenpair ((1 : ℚ), -1) :=
  isNondegenerateEigenpair_one_neg_one_rat.isReducedEigenpair

end RatReducedWitness

/-! ### Camacho--Sad, Baum--Bott, and Brunella Indices -/

section FieldIndices

variable {k : Type*} [Field k]

/-- First Camacho--Sad separatrix residue index
$\mathrm{CS}_1(\lambda_1, \lambda_2) = \lambda_2 / \lambda_1$ at an eigenvalue pair
$p = (\lambda_1, \lambda_2) \in k^2$ with $\lambda_1 \ne 0$. -/
def camachoSad₁ (p : k × k) (hp₁ : p.1 ≠ 0) : k :=
  p.2 * (Units.mk0 p.1 hp₁)⁻¹.val

/-- Definitional quotient formula $\mathrm{CS}_1(p) = \lambda_2 / \lambda_1$. -/
theorem camachoSad₁_def (p : k × k) (hp₁ : p.1 ≠ 0) :
    camachoSad₁ p hp₁ = p.2 / p.1 := by
  rw [camachoSad₁, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]

/-- Evaluation of `camachoSad₁` on an explicit pair `(a, b)` with `a ≠ 0`. -/
@[simp, grind =]
theorem camachoSad₁_mk (a b : k) (ha : a ≠ 0) :
    camachoSad₁ (a, b) ha = b / a :=
  camachoSad₁_def (a, b) ha

/-- Second Camacho--Sad separatrix residue index
$\mathrm{CS}_2(\lambda_1, \lambda_2) = \lambda_1 / \lambda_2$ at an eigenvalue pair
$p = (\lambda_1, \lambda_2) \in k^2$ with $\lambda_2 \ne 0$. -/
def camachoSad₂ (p : k × k) (hp₂ : p.2 ≠ 0) : k :=
  p.1 * (Units.mk0 p.2 hp₂)⁻¹.val

/-- Definitional quotient formula $\mathrm{CS}_2(p) = \lambda_1 / \lambda_2$. -/
theorem camachoSad₂_def (p : k × k) (hp₂ : p.2 ≠ 0) :
    camachoSad₂ p hp₂ = p.1 / p.2 := by
  rw [camachoSad₂, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]

/-- Evaluation of `camachoSad₂` on an explicit pair `(a, b)` with `b ≠ 0`. -/
@[simp, grind =]
theorem camachoSad₂_mk (a b : k) (hb : b ≠ 0) :
    camachoSad₂ (a, b) hb = a / b :=
  camachoSad₂_def (a, b) hb

/-- Eigenvalue Baum--Bott residue index
$\mathrm{BB}(\lambda_1, \lambda_2) = (\lambda_1 + \lambda_2)^2 / (\lambda_1 \lambda_2)$ at an
eigenvalue pair $p = (\lambda_1, \lambda_2) \in k^2$ with $\lambda_1 \ne 0$ and
$\lambda_2 \ne 0$. -/
def baumBottEigenpair (p : k × k) (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) : k :=
  (p.1 + p.2) ^ 2 * (Units.mk0 (p.1 * p.2) (mul_ne_zero hp₁ hp₂))⁻¹.val

/-- Definitional quotient formula
$\mathrm{BB}(p) = (\lambda_1 + \lambda_2)^2 / (\lambda_1 \lambda_2)$. -/
theorem baumBottEigenpair_def (p : k × k) (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) :
    baumBottEigenpair p hp₁ hp₂ = (p.1 + p.2) ^ 2 / (p.1 * p.2) := by
  rw [baumBottEigenpair, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]

/-- Evaluation of `baumBottEigenpair` on an explicit pair `(a, b)` with `a ≠ 0` and `b ≠ 0`. -/
@[simp, grind =]
theorem baumBottEigenpair_mk (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    baumBottEigenpair (a, b) ha hb = (a + b) ^ 2 / (a * b) :=
  baumBottEigenpair_def (a, b) ha hb

/-- Matrix Baum--Bott residue index
$\mathrm{BB}_{\mathrm{mat}}(M) = \mathrm{tr}(M)^2 / \det(M)$ for a nonsingular $2 \times 2$
Jacobian matrix $M \in \mathrm{M}_2(k)$ with $\det(M) \ne 0$. -/
def baumBottMatrix (M : Matrix (Fin 2) (Fin 2) k) (hM : M.det ≠ 0) : k :=
  M.trace ^ 2 * (Units.mk0 M.det hM)⁻¹.val

/-- Definitional quotient formula $\mathrm{BB}_{\mathrm{mat}}(M) = \mathrm{tr}(M)^2 / \det(M)$. -/
theorem baumBottMatrix_def (M : Matrix (Fin 2) (Fin 2) k) (hM : M.det ≠ 0) :
    baumBottMatrix M hM = M.trace ^ 2 / M.det := by
  rw [baumBottMatrix, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_mul_inv]

/-- Determinant invariance under $\mathrm{GL}_2(k)$-conjugation:
$\det(P M P^{-1}) = \det(M)$. -/
theorem det_conj_generalLinearGroup (M : Matrix (Fin 2) (Fin 2) k)
    (P : Matrix.GeneralLinearGroup (Fin 2) k) :
    ((P : Matrix (Fin 2) (Fin 2) k) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) k)).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, P.mul_inv, Matrix.det_one,
    one_mul]

/-- Nonsingularity preservation under $\mathrm{GL}_2(k)$-conjugation: if $\det(M) \ne 0$, then
$\det(P M P^{-1}) \ne 0$. -/
theorem det_conj_generalLinearGroup_ne_zero {M : Matrix (Fin 2) (Fin 2) k} (hM : M.det ≠ 0)
    (P : Matrix.GeneralLinearGroup (Fin 2) k) :
    ((P : Matrix (Fin 2) (Fin 2) k) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) k)).det ≠ 0 := by
  rwa [det_conj_generalLinearGroup]

/-- Similarity invariance of the matrix Baum--Bott index under $\mathrm{GL}_2(k)$-conjugation for
every $M \in \mathrm{M}_2(k)$ with $\det(M) \ne 0$:
$\mathrm{BB}_{\mathrm{mat}}(P M P^{-1}) = \mathrm{BB}_{\mathrm{mat}}(M)$. -/
theorem baumBottMatrix_conj (M : Matrix (Fin 2) (Fin 2) k) (hM : M.det ≠ 0)
    (P : Matrix.GeneralLinearGroup (Fin 2) k) :
    baumBottMatrix
      ((P : Matrix (Fin 2) (Fin 2) k) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) k))
      (det_conj_generalLinearGroup_ne_zero hM P) =
      baumBottMatrix M hM := by
  rw [baumBottMatrix_def, baumBottMatrix_def, det_conj_generalLinearGroup]
  have htr : ((P : Matrix (Fin 2) (Fin 2) k) * M * (↑P⁻¹ : Matrix (Fin 2) (Fin 2) k)).trace =
      M.trace := by
    rw [Matrix.trace_mul_cycle, P.inv_mul, one_mul]
  rw [htr]

/-- The diagonal matrix $\mathrm{diag}(\lambda_1, \lambda_2)$ is nonsingular when
$\lambda_1 \ne 0$ and $\lambda_2 \ne 0$. -/
theorem det_diagonal_pair_ne_zero {p : k × k} (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) :
    (Matrix.diagonal ![p.1, p.2]).det ≠ 0 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_two]
  exact mul_ne_zero hp₁ hp₂

/-- On a nonsingular diagonal $2 \times 2$ matrix $\mathrm{diag}(\lambda_1, \lambda_2)$
($\lambda_1 \ne 0$, $\lambda_2 \ne 0$), the matrix Baum--Bott index agrees with the eigenvalue
Baum--Bott index $\mathrm{BB}(p)$. -/
@[simp, grind =]
theorem baumBottMatrix_diagonal (p : k × k) (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) :
    baumBottMatrix (Matrix.diagonal ![p.1, p.2]) (det_diagonal_pair_ne_zero hp₁ hp₂) =
      baumBottEigenpair p hp₁ hp₂ := by
  simp [baumBottMatrix_def, baumBottEigenpair_def, Matrix.trace_diagonal, Matrix.det_diagonal,
    Fin.sum_univ_two, Fin.prod_univ_two]

/-- Camacho--Sad separatrix reciprocity: when $\lambda_1 \ne 0$ and $\lambda_2 \ne 0$, one has
$\mathrm{CS}_1(p) \cdot \mathrm{CS}_2(p) = 1$. -/
theorem camachoSad₁_mul_camachoSad₂ {p : k × k} (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) :
    camachoSad₁ p hp₁ * camachoSad₂ p hp₂ = 1 := by
  rw [camachoSad₁_def, camachoSad₂_def]
  field_simp

/-- Relation between the Baum--Bott index and the two Camacho--Sad indices: for $\lambda_1 \ne 0$
and $\lambda_2 \ne 0$, $\mathrm{BB}(p) = \mathrm{CS}_1(p) + \mathrm{CS}_2(p) + 2$. -/
theorem baumBottEigenpair_eq_camachoSad₁_add_camachoSad₂_add_two {p : k × k}
    (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) :
    baumBottEigenpair p hp₁ hp₂ = camachoSad₁ p hp₁ + camachoSad₂ p hp₂ + 2 := by
  rw [baumBottEigenpair_def, camachoSad₁_def, camachoSad₂_def]
  field_simp
  ring

/-- First coordinate of `blowupEigenpair₁ p` is nonzero when `p.1 ≠ 0`. -/
theorem blowupEigenpair₁_fst_ne_zero {p : k × k} (hp₁ : p.1 ≠ 0) :
    (blowupEigenpair₁ p).1 ≠ 0 := by
  rwa [blowupEigenpair₁_fst]

/-- Second coordinate of `blowupEigenpair₁ p` is nonzero when `p.1 ≠ p.2`. -/
theorem blowupEigenpair₁_snd_ne_zero {p : k × k} (hne : p.1 ≠ p.2) :
    (blowupEigenpair₁ p).2 ≠ 0 := by
  rw [blowupEigenpair₁_snd]
  exact sub_ne_zero.mpr hne.symm

/-- First coordinate of `blowupEigenpair₂ p` is nonzero when `p.1 ≠ p.2`. -/
theorem blowupEigenpair₂_fst_ne_zero {p : k × k} (hne : p.1 ≠ p.2) :
    (blowupEigenpair₂ p).1 ≠ 0 := by
  rw [blowupEigenpair₂_fst]
  exact sub_ne_zero.mpr hne

/-- Second coordinate of `blowupEigenpair₂ p` is nonzero when `p.2 ≠ 0`. -/
theorem blowupEigenpair₂_snd_ne_zero {p : k × k} (hp₂ : p.2 ≠ 0) :
    (blowupEigenpair₂ p).2 ≠ 0 := by
  rwa [blowupEigenpair₂_snd]

/-- Camacho--Sad index theorem along the exceptional $(-1)$-curve of a point blowup: when
$\lambda_1 \ne \lambda_2$, $\mathrm{CS}_2(p^{(1)}) + \mathrm{CS}_1(p^{(2)}) = -1$. -/
theorem camachoSad₂_blowupEigenpair₁_add_camachoSad₁_blowupEigenpair₂ {p : k × k}
    (hne : p.1 ≠ p.2) :
    camachoSad₂ (blowupEigenpair₁ p) (blowupEigenpair₁_snd_ne_zero hne) +
      camachoSad₁ (blowupEigenpair₂ p) (blowupEigenpair₂_fst_ne_zero hne) = -1 := by
  have hsub₂₁ : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub₁₂ : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
  rw [camachoSad₂_def, camachoSad₁_def, blowupEigenpair₁_fst, blowupEigenpair₁_snd,
    blowupEigenpair₂_fst, blowupEigenpair₂_snd]
  field_simp
  ring

/-- Baum--Bott point-blowup transformation law: when $\lambda_1 \ne 0$, $\lambda_2 \ne 0$, and
$\lambda_1 \ne \lambda_2$, one has
$\mathrm{BB}(p^{(1)}) + \mathrm{BB}(p^{(2)}) = \mathrm{BB}(p) - 1$. -/
theorem baumBottEigenpair_blowupEigenpair₁_add_blowupEigenpair₂ {p : k × k}
    (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0) (hne : p.1 ≠ p.2) :
    baumBottEigenpair (blowupEigenpair₁ p) (blowupEigenpair₁_fst_ne_zero hp₁)
        (blowupEigenpair₁_snd_ne_zero hne) +
      baumBottEigenpair (blowupEigenpair₂ p) (blowupEigenpair₂_fst_ne_zero hne)
        (blowupEigenpair₂_snd_ne_zero hp₂) =
      baumBottEigenpair p hp₁ hp₂ - 1 := by
  have hsub₂₁ : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub₁₂ : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
  rw [baumBottEigenpair_def, baumBottEigenpair_def, baumBottEigenpair_def,
    blowupEigenpair₁_fst, blowupEigenpair₁_snd, blowupEigenpair₂_fst, blowupEigenpair₂_snd]
  field_simp
  ring

end FieldIndices

section BrunellaIndices

/-- Local Brunella index $Z_{\mathrm{loc}}(t, m) = t - m$ for integer local tangency order $t$ and
curve multiplicity $m$. -/
def brunellaLocal (t m : ℤ) : ℤ :=
  t - m

/-- Definitional formula $Z_{\mathrm{loc}}(t, m) = t - m$ for the local Brunella index. -/
theorem brunellaLocal_def (t m : ℤ) : brunellaLocal t m = t - m := by
  rfl

/-- Blown-up Brunella index $Z_{\mathrm{bl}}(Z, m, \ell) = Z - m \ell$ for base index $Z$, curve
multiplicity $m$, and foliation tangency order $\ell$. -/
def brunellaBlowup (Z m l : ℤ) : ℤ :=
  Z - m * l

/-- Definitional formula $Z_{\mathrm{bl}}(Z, m, \ell) = Z - m \ell$ for the blown-up Brunella
index. -/
theorem brunellaBlowup_def (Z m l : ℤ) : brunellaBlowup Z m l = Z - m * l := by
  rfl

/-- Along a non-invariant blowup center where $\ell = m$, the Brunella index drops by $m^2$:
$Z_{\mathrm{bl}}(Z_{\mathrm{loc}}(t, m), m, m) = Z_{\mathrm{loc}}(t, m) - m^2$. -/
@[simp, grind =]
theorem brunellaBlowup_brunellaLocal_self (t m : ℤ) :
    brunellaBlowup (brunellaLocal t m) m m = brunellaLocal t m - m ^ 2 := by
  rw [brunellaBlowup_def, sq]

end BrunellaIndices

section RatIndexWitness

/-- Active rational witness at $p = (2, 1) \in \mathbb{Q}^2$ (with $2 \ne 0$, $1 \ne 0$, $2 \ne 1$,
and $\det(\mathrm{diag}(2, 1)) = 2 \ne 0$): $\mathrm{CS}_1(2, 1) = 1 / 2$,
$\mathrm{CS}_2(2, 1) = 2$, and
$\mathrm{BB}_{\mathrm{mat}}(\mathrm{diag}(2, 1)) = \mathrm{BB}(2, 1) = 9 / 2$. -/
theorem camachoSad_and_baumBott_two_one_rat :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num
    let h1 : (1 : ℚ) ≠ 0 := one_ne_zero
    (Matrix.diagonal ![(2 : ℚ), 1]).det ≠ 0 ∧
      camachoSad₁ ((2 : ℚ), 1) h2 = 1 / 2 ∧
      camachoSad₂ ((2 : ℚ), 1) h1 = 2 ∧
      baumBottEigenpair ((2 : ℚ), 1) h2 h1 = 9 / 2 ∧
      baumBottMatrix (Matrix.diagonal ![(2 : ℚ), 1])
        (det_diagonal_pair_ne_zero (p := ((2 : ℚ), 1)) h2 h1) = 9 / 2 := by
  dsimp only
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
  refine ⟨det_diagonal_pair_ne_zero (p := ((2 : ℚ), 1)) h2 h1, ?_, ?_, ?_, ?_⟩
  · rw [camachoSad₁_mk]
  · rw [camachoSad₂_mk]; norm_num
  · rw [baumBottEigenpair_mk]; norm_num
  · rw [baumBottMatrix_diagonal ((2 : ℚ), 1) h2 h1, baumBottEigenpair_mk]; norm_num

end RatIndexWitness

end AlgebraicGeometry
