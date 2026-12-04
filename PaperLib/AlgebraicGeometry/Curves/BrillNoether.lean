module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

/-!
# Brill–Noether Numerics, Castelnuovo's Base-Point-Free Pencil Trick, and the Petri Map

This module develops Brill–Noether dimension numerics and Brill–Noether loci on schemes over a
field, Castelnuovo's base-point-free pencil trick over arbitrary commutative rings, function-field
Riemann–Roch multiplication and pencil intersections, and the Petri multiplication map with its
rank–nullity excess identity on `TauCeti.riemannRochSpace`:

* **Brill–Noether numerics and loci**: the Brill–Noether number
  `AlgebraicGeometry.brillNoetherNumber`, projective general linear dimension
  `AlgebraicGeometry.pglDim`, expected map space dimension `AlgebraicGeometry.expectedMapDim`,
  Plücker inflection weight `AlgebraicGeometry.pluckerInflectionWeight`, canonical Weierstrass
  weight `(g - 1) * g * (g + 1)`, Serre duality symmetry of `AlgebraicGeometry.brillNoetherNumber`,
  and the Brill–Noether predicates `TauCeti.AlgebraicGeometry.InvertibleSheaf.InBrillNoetherLocus`
  and `TauCeti.AlgebraicGeometry.InvertibleSheaf.InStrictBrillNoetherLocus` on
  `TauCeti.AlgebraicGeometry.InvertibleSheaf` with witnesses on `projectiveLine ℚ`.
* **Castelnuovo's base-point-free pencil trick**: coordinate projections
  `AlgebraicGeometry.pencilTensorCoord` and the pair isomorphism
  `AlgebraicGeometry.pencilTensorPairEquiv` along any `2`-element basis
  `b : Module.Basis (Fin 2) R V`, the base-point-free Koszul exactness relation
  `AlgebraicGeometry.IsBasePointFreePencilRelation`, the anti-diagonal Koszul map
  `AlgebraicGeometry.pencilTrickLinearMap`, and the induced `R`-linear equivalence
  `AlgebraicGeometry.pencilTrickEquiv : U ≃ₗ[R] LinearMap.ker μ`.
* **Function-field Riemann–Roch multiplication and Petri excess**: the bilinear section
  multiplication map `TauCeti.Divisor.riemannRochMulLinearMap`, the pencil intersection identity
  `TauCeti.riemannRochSpace_inf_sub_principal`, the Petri multiplication map
  `TauCeti.Divisor.petriMap`, the Petri rank–nullity excess formula
  `TauCeti.Divisor.finrank_ker_petriMap_add_brillNoetherNumber`, the Gieseker–Petri injectivity
  specializations `TauCeti.Divisor.brillNoetherNumber_eq_of_injective_petriMap` and
  `TauCeti.Divisor.brillNoetherNumber_nonneg_of_injective_petriMap`, and polynomial pencil
  witnesses separating the base-point-free `(1, X)` pencil from the base-pointed `(X, X^2)` pencil
  over any nontrivial commutative ring.

## Main declarations

* `AlgebraicGeometry.brillNoetherNumber`, `AlgebraicGeometry.pglDim`,
  `AlgebraicGeometry.expectedMapDim`, `AlgebraicGeometry.pluckerInflectionWeight`: integer
  Brill–Noether and Plücker dimension polynomials.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.InBrillNoetherLocus`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.InStrictBrillNoetherLocus`: membership predicates for
  the Brill–Noether loci $W^r_d(X)$ and $W^{r,\circ}_d(X)$ of invertible sheaves on a scheme over
  $\mathrm{Spec}(k)$.
* `AlgebraicGeometry.pencilTensorCoord`, `AlgebraicGeometry.pencilTensorPairEquiv`,
  `AlgebraicGeometry.IsBasePointFreePencilRelation`, `AlgebraicGeometry.pencilTrickLinearMap`,
  `AlgebraicGeometry.pencilTrickEquiv`: module-theoretic base-point-free pencil trick over any
  commutative ring.
* `TauCeti.Divisor.riemannRochMulLinearMap`, `TauCeti.riemannRochSpace_inf_sub_principal`:
  bilinear multiplication $L(A) \otimes_k L(B) \to L(A + B)$ and pencil intersection
  $L(A) \cap L(A - \mathrm{div}(z)) = L(A - (z)_0)$.
* `TauCeti.Divisor.petriMap`, `TauCeti.Divisor.finrank_ker_petriMap_add_brillNoetherNumber`:
  the Petri multiplication map $L(D) \otimes_k L(K - D) \to L(K)$ and its rank–nullity excess
  identity.
* `AlgebraicGeometry.polyLinearPencilMulBilin`, `AlgebraicGeometry.polyLinearPencilMulMap`,
  `AlgebraicGeometry.polyBasePointedPencilMulBilin`,
  `AlgebraicGeometry.polyBasePointedPencilMulMap`: polynomial pencil multiplication maps witnessing
  satisfaction and failure of `AlgebraicGeometry.IsBasePointFreePencilRelation` over any nontrivial
  commutative ring.
-/

@[expose] public section

/-! ### Brill–Noether numbers, expected map dimensions, and Plücker weights -/

section BrillNoetherNumerics

namespace AlgebraicGeometry

/-- The **Brill–Noether number** $\rho(g, r, d) := g - (r + 1)(g - d + r) \in \mathbb{Z}$, governing
the expected dimension of the variety of linear series of projective rank $r$ and degree $d$ on a
curve of genus $g$. -/
def brillNoetherNumber (g r d : ℤ) : ℤ :=
  g - (r + 1) * (g - d + r)

/-- Unfolding identity for `brillNoetherNumber`. -/
theorem brillNoetherNumber_def (g r d : ℤ) :
    brillNoetherNumber g r d = g - (r + 1) * (g - d + r) :=
  rfl

/-- The **projective general linear dimension** $\dim(\mathrm{PGL}_{r+1}) := (r + 1)^2 - 1$. -/
def pglDim (r : ℤ) : ℤ :=
  (r + 1) ^ 2 - 1

/-- Unfolding identity for `pglDim`. -/
theorem pglDim_def (r : ℤ) : pglDim r = (r + 1) ^ 2 - 1 :=
  rfl

/-- The dimension of $\mathrm{PGL}_{r+1}$ factors as $(r + 1)^2 - 1 = r(r + 2)$. -/
theorem pglDim_eq_mul (r : ℤ) : pglDim r = r * (r + 2) := by
  rw [pglDim_def]
  ring

/-- The **expected map space dimension** $M(g, r, d) := (r + 1)d - r g + r$ of degree-$d$ morphisms
from a curve of genus $g$ to $\mathbb{P}^r$. -/
def expectedMapDim (g r d : ℤ) : ℤ :=
  (r + 1) * d - r * g + r

/-- Unfolding identity for `expectedMapDim`. -/
theorem expectedMapDim_def (g r d : ℤ) :
    expectedMapDim g r d = (r + 1) * d - r * g + r :=
  rfl

/-- The **Plücker inflection weight** $W_{\mathrm{Pl}}(g, r, d) := (r + 1)(d - r + r g)$ of a linear
series $g^r_d$ on a curve of genus $g$. -/
def pluckerInflectionWeight (g r d : ℤ) : ℤ :=
  (r + 1) * (d - r + r * g)

/-- Unfolding identity for `pluckerInflectionWeight`. -/
theorem pluckerInflectionWeight_def (g r d : ℤ) :
    pluckerInflectionWeight g r d = (r + 1) * (d - r + r * g) :=
  rfl

/-- **Quotient decomposition of the Brill–Noether number**:
$\rho(g, r, d) = M(g, r, d) - \dim(\mathrm{PGL}_{r+1})$. -/
theorem brillNoetherNumber_eq_expectedMapDim_sub_pglDim (g r d : ℤ) :
    brillNoetherNumber g r d = expectedMapDim g r d - pglDim r := by
  rw [brillNoetherNumber_def, expectedMapDim_def, pglDim_def]
  ring

/-- **Serre duality symmetry of the Brill–Noether number**: passing to the residual rank
$r' = g - d + r - 1$ and residual degree $d' = 2g - 2 - d$ preserves $\rho$:
$\rho(g, g - d + r - 1, 2g - 2 - d) = \rho(g, r, d)$. -/
theorem brillNoetherNumber_serreDual (g r d : ℤ) :
    brillNoetherNumber g (g - d + r - 1) (2 * g - 2 - d) = brillNoetherNumber g r d := by
  rw [brillNoetherNumber_def, brillNoetherNumber_def]
  ring

/-- At projective rank $r = 0$, the Brill–Noether number equals $\rho(g, 0, d) = d$. -/
@[simp, grind =]
theorem brillNoetherNumber_zero_rank (g d : ℤ) :
    brillNoetherNumber g 0 d = d := by
  rw [brillNoetherNumber_def]
  ring

/-- At projective rank $r = 0$ and degree $d = g$, the Brill–Noether number equals
$\rho(g, 0, g) = g$. -/
theorem brillNoetherNumber_zero_rank_self (g : ℤ) :
    brillNoetherNumber g 0 g = g :=
  brillNoetherNumber_zero_rank g g

/-- For the canonical parameters $r = g - 1$ and $d = 2g - 2$, the Brill–Noether number vanishes:
$\rho(g, g - 1, 2g - 2) = 0$. -/
@[simp, grind =]
theorem brillNoetherNumber_canonical (g : ℤ) :
    brillNoetherNumber g (g - 1) (2 * g - 2) = 0 := by
  rw [brillNoetherNumber_def]
  ring

/-- In genus $g = 0$, the Brill–Noether number factors as $\rho(0, r, d) = (r + 1)(d - r)$. -/
@[simp, grind =]
theorem brillNoetherNumber_zero_genus (r d : ℤ) :
    brillNoetherNumber 0 r d = (r + 1) * (d - r) := by
  rw [brillNoetherNumber_def]
  ring

/-- For pencils ($r = 1$), the Brill–Noether number equals $\rho(g, 1, d) = 2d - g - 2$. -/
theorem brillNoetherNumber_one (g d : ℤ) :
    brillNoetherNumber g 1 d = 2 * d - g - 2 := by
  rw [brillNoetherNumber_def]
  ring

/-- For pencils ($r = 1$), $\rho(g, 1, d) \ge 0$ if and only if $g + 2 \le 2d$. -/
theorem nonneg_brillNoetherNumber_one_iff (g d : ℤ) :
    0 ≤ brillNoetherNumber g 1 d ↔ g + 2 ≤ 2 * d := by
  rw [brillNoetherNumber_one]
  omega

/-- For $r \ge 0$, the Brill–Noether number is strictly increasing in the degree $d$:
$d_1 < d_2$ implies $\rho(g, r, d_1) < \rho(g, r, d_2)$. -/
theorem brillNoetherNumber_strictMono_degree {g r d₁ d₂ : ℤ} (hr : 0 ≤ r) (hd : d₁ < d₂) :
    brillNoetherNumber g r d₁ < brillNoetherNumber g r d₂ := by
  have hdiff : brillNoetherNumber g r d₂ - brillNoetherNumber g r d₁ = (r + 1) * (d₂ - d₁) := by
    rw [brillNoetherNumber_def, brillNoetherNumber_def]
    ring
  have hpos : 0 < (r + 1) * (d₂ - d₁) := mul_pos (by omega) (by omega)
  omega

/-- Monotonicity of `brillNoetherNumber g r` in the degree $d$ for $r \ge 0$, bundled as
`StrictMono`. -/
theorem strictMono_brillNoetherNumber {g r : ℤ} (hr : 0 ≤ r) :
    StrictMono (brillNoetherNumber g r) :=
  fun _ _ hd ↦ brillNoetherNumber_strictMono_degree hr hd

/-- **Canonical Weierstrass weight**: for the canonical linear series ($r = g - 1$, $d = 2g - 2$),
the Plücker inflection weight equals $(g - 1) g (g + 1)$. -/
theorem pluckerInflectionWeight_canonical (g : ℤ) :
    pluckerInflectionWeight g (g - 1) (2 * g - 2) = (g - 1) * g * (g + 1) := by
  rw [pluckerInflectionWeight_def]
  ring

end AlgebraicGeometry

end BrillNoetherNumerics

/-! ### Brill–Noether loci of invertible sheaves on schemes over a field -/

section BrillNoetherLoci

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- An invertible sheaf `L` on a scheme `X` over `Spec k` lies in the **Brill–Noether locus**
$W^r_d(X)$ if $\deg_k(L) = d$ (via `L.eulerDegree k`) and $\dim_k H^0(X, L) \ge r + 1$ (via
`Module.finrank k`, which forces $H^0(X, L)$ to be finite-dimensional since $r + 1 \ge 1$). -/
def InBrillNoetherLocus (r : ℕ) (d : ℤ) (L : InvertibleSheaf X) : Prop :=
  L.eulerDegree k = d ∧ r + 1 ≤ Module.finrank k (Scheme.Modules.Cohomology L.obj 0)

/-- Propositional unfolding identity for `InBrillNoetherLocus`. -/
theorem inBrillNoetherLocus_def (r : ℕ) (d : ℤ) (L : InvertibleSheaf X) :
    L.InBrillNoetherLocus k r d =
      (L.eulerDegree k = d ∧ r + 1 ≤ Module.finrank k (Scheme.Modules.Cohomology L.obj 0)) :=
  rfl

/-- Membership characterization for the Brill–Noether locus $W^r_d(X)$. -/
@[simp, grind =]
theorem inBrillNoetherLocus_iff {r : ℕ} {d : ℤ} {L : InvertibleSheaf X} :
    L.InBrillNoetherLocus k r d ↔
      L.eulerDegree k = d ∧ r + 1 ≤ Module.finrank k (Scheme.Modules.Cohomology L.obj 0) :=
  Iff.rfl

/-- An invertible sheaf `L` on a scheme `X` over `Spec k` lies in the **strict Brill–Noether locus**
$W^{r,\circ}_d(X)$ if $\deg_k(L) = d$ (via `L.eulerDegree k`) and $\dim_k H^0(X, L) = r + 1$. -/
def InStrictBrillNoetherLocus (r : ℕ) (d : ℤ) (L : InvertibleSheaf X) : Prop :=
  L.eulerDegree k = d ∧ Module.finrank k (Scheme.Modules.Cohomology L.obj 0) = r + 1

/-- Propositional unfolding identity for `InStrictBrillNoetherLocus`. -/
theorem inStrictBrillNoetherLocus_def (r : ℕ) (d : ℤ) (L : InvertibleSheaf X) :
    L.InStrictBrillNoetherLocus k r d =
      (L.eulerDegree k = d ∧ Module.finrank k (Scheme.Modules.Cohomology L.obj 0) = r + 1) :=
  rfl

/-- Membership characterization for the strict Brill–Noether locus $W^{r,\circ}_d(X)$. -/
@[simp, grind =]
theorem inStrictBrillNoetherLocus_iff {r : ℕ} {d : ℤ} {L : InvertibleSheaf X} :
    L.InStrictBrillNoetherLocus k r d ↔
      L.eulerDegree k = d ∧ Module.finrank k (Scheme.Modules.Cohomology L.obj 0) = r + 1 :=
  Iff.rfl

variable {k}

/-- Every sheaf in the strict Brill–Noether locus $W^{r,\circ}_d(X)$ lies in $W^r_d(X)$. -/
theorem InStrictBrillNoetherLocus.inBrillNoetherLocus {r : ℕ} {d : ℤ} {L : InvertibleSheaf X}
    (hL : L.InStrictBrillNoetherLocus k r d) : L.InBrillNoetherLocus k r d :=
  ⟨hL.1, hL.2.symm.le⟩

/-- Characterization of the strict Brill–Noether locus as the set difference
$W^{r,\circ}_d(X) = W^r_d(X) \setminus W^{r+1}_d(X)$. -/
theorem inStrictBrillNoetherLocus_iff_not_succ {r : ℕ} {d : ℤ} {L : InvertibleSheaf X} :
    L.InStrictBrillNoetherLocus k r d ↔
      L.InBrillNoetherLocus k r d ∧ ¬ L.InBrillNoetherLocus k (r + 1) d := by
  rw [inStrictBrillNoetherLocus_iff, inBrillNoetherLocus_iff, inBrillNoetherLocus_iff]
  omega

/-- Downward monotonicity in projective rank: if $r_1 \le r_2$, then
$W^{r_2}_d(X) \subseteq W^{r_1}_d(X)$. -/
theorem InBrillNoetherLocus.mono_rank {r₁ r₂ : ℕ} {d : ℤ} {L : InvertibleSheaf X}
    (hr : r₁ ≤ r₂) (hL : L.InBrillNoetherLocus k r₂ d) : L.InBrillNoetherLocus k r₁ d :=
  ⟨hL.1, (Nat.add_le_add_right hr 1).trans hL.2⟩

/-- Isomorphism invariance of `InBrillNoetherLocus` across `L.obj ≅ M.obj`. -/
theorem inBrillNoetherLocus_congr {r : ℕ} {d : ℤ} {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.InBrillNoetherLocus k r d ↔ M.InBrillNoetherLocus k r d := by
  rw [inBrillNoetherLocus_iff, inBrillNoetherLocus_iff, eulerDegree_congr k e,
    Scheme.Modules.finrank_cohomology_congr k e 0]

/-- Isomorphism invariance of `InStrictBrillNoetherLocus` across `L.obj ≅ M.obj`. -/
theorem inStrictBrillNoetherLocus_congr {r : ℕ} {d : ℤ} {L M : InvertibleSheaf X}
    (e : L.obj ≅ M.obj) :
    L.InStrictBrillNoetherLocus k r d ↔ M.InStrictBrillNoetherLocus k r d := by
  rw [inStrictBrillNoetherLocus_iff, inStrictBrillNoetherLocus_iff, eulerDegree_congr k e,
    Scheme.Modules.finrank_cohomology_congr k e 0]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

end BrillNoetherLoci

/-! ### Castelnuovo's base-point-free pencil trick over commutative rings -/

section BasePointFreePencilTrick

open TensorProduct

namespace AlgebraicGeometry

section TensorCoords

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]

/-- The $i$-th coordinate projection $(V \otimes_R M) \to_R M$ along a $2$-element $R$-basis $b$ of
$V$, sending $v \otimes m \mapsto b_i^*(v) \cdot m$. -/
noncomputable def pencilTensorCoord (b : Module.Basis (Fin 2) R V) (i : Fin 2) :
    (V ⊗[R] M) →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp ((b.coord i).rTensor M)

/-- Unfolding identity for `pencilTensorCoord`. -/
theorem pencilTensorCoord_def (b : Module.Basis (Fin 2) R V) (i : Fin 2) :
    (pencilTensorCoord b i : (V ⊗[R] M) →ₗ[R] M) =
      (TensorProduct.lid R M).toLinearMap.comp ((b.coord i).rTensor M) :=
  rfl

/-- Evaluation of `pencilTensorCoord b i` on a pure tensor $v \otimes m$. -/
@[simp, grind =]
theorem pencilTensorCoord_tmul (b : Module.Basis (Fin 2) R V) (i : Fin 2) (v : V) (m : M) :
    pencilTensorCoord b i (v ⊗ₜ[R] m) = b.coord i v • m :=
  rfl

/-- Every tensor $z \in V \otimes_R M$ over a free rank-$2$ module with basis $(b_0, b_1)$
decomposes canonically as $b_0 \otimes c_0(z) + b_1 \otimes c_1(z)$. -/
theorem pencilTensor_eq_add_tmul (b : Module.Basis (Fin 2) R V) (z : V ⊗[R] M) :
    z = b 0 ⊗ₜ[R] pencilTensorCoord b 0 z + b 1 ⊗ₜ[R] pencilTensorCoord b 1 z := by
  refine TensorProduct.inductionOn z (fun v m ↦ ?_) (fun x y hx hy ↦ ?_)
  · have hv := b.sum_repr v
    rw [Fin.sum_univ_two] at hv
    conv_lhs => rw [← hv]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    rfl
  · rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [hx, hy]
    exact add_add_add_comm _ _ _ _

/-- Canonical $R$-linear isomorphism $(V \otimes_R M) \simeq_R M \times M$ induced by a $2$-element
basis $b$ of $V$, sending $z \mapsto (c_0(z), c_1(z))$ with inverse
$(m_0, m_1) \mapsto b_0 \otimes m_0 + b_1 \otimes m_1$. -/
noncomputable def pencilTensorPairEquiv (b : Module.Basis (Fin 2) R V) :
    (V ⊗[R] M) ≃ₗ[R] M × M where
  toFun z := (pencilTensorCoord b 0 z, pencilTensorCoord b 1 z)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  invFun p := b 0 ⊗ₜ[R] p.1 + b 1 ⊗ₜ[R] p.2
  left_inv z := (pencilTensor_eq_add_tmul b z).symm
  right_inv p := by
    rcases p with ⟨m₀, m₁⟩
    ext <;> simp

/-- Evaluation of `pencilTensorPairEquiv b` at $z \in V \otimes_R M$. -/
@[simp, grind =]
theorem pencilTensorPairEquiv_apply (b : Module.Basis (Fin 2) R V) (z : V ⊗[R] M) :
    pencilTensorPairEquiv b z = (pencilTensorCoord b 0 z, pencilTensorCoord b 1 z) :=
  rfl

/-- Evaluation of `(pencilTensorPairEquiv b).symm` at a pair $(m_0, m_1) \in M \times M$. -/
@[simp, grind =]
theorem pencilTensorPairEquiv_symm_apply (b : Module.Basis (Fin 2) R V) (p : M × M) :
    (pencilTensorPairEquiv b).symm p = b 0 ⊗ₜ[R] p.1 + b 1 ⊗ₜ[R] p.2 :=
  rfl

end TensorCoords

section KoszulSequence

variable {R V U M N : Type*} [CommRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Given a $2$-element $R$-basis $b = (b_0, b_1)$ of $V$ and $R$-linear maps
$\tau : V \otimes_R U \to M$ and $\mu : V \otimes_R M \to N$, the triple $(b, \tau, \mu)$ satisfies
the **base-point-free Koszul relation** if for all $m_0, m_1 \in M$,
$\mu(b_0 \otimes m_1) = \mu(b_1 \otimes m_0)$ holds if and only if there exists a unique $u \in U$
with $m_0 = \tau(b_0 \otimes u)$ and $m_1 = \tau(b_1 \otimes u)$. -/
def IsBasePointFreePencilRelation (b : Module.Basis (Fin 2) R V)
    (τ : (V ⊗[R] U) →ₗ[R] M) (μ : (V ⊗[R] M) →ₗ[R] N) : Prop :=
  ∀ m₀ m₁ : M, μ (b 0 ⊗ₜ[R] m₁) = μ (b 1 ⊗ₜ[R] m₀) ↔
    ∃! u : U, m₀ = τ (b 0 ⊗ₜ[R] u) ∧ m₁ = τ (b 1 ⊗ₜ[R] u)

/-- Propositional unfolding identity for `IsBasePointFreePencilRelation`. -/
theorem isBasePointFreePencilRelation_def (b : Module.Basis (Fin 2) R V)
    (τ : (V ⊗[R] U) →ₗ[R] M) (μ : (V ⊗[R] M) →ₗ[R] N) :
    IsBasePointFreePencilRelation b τ μ =
      (∀ m₀ m₁ : M, μ (b 0 ⊗ₜ[R] m₁) = μ (b 1 ⊗ₜ[R] m₀) ↔
        ∃! u : U, m₀ = τ (b 0 ⊗ₜ[R] u) ∧ m₁ = τ (b 1 ⊗ₜ[R] u)) :=
  rfl

/-- Logical equivalence unfolding `IsBasePointFreePencilRelation b τ μ` to the Koszul cross-relation
criterion. -/
@[grind =]
theorem isBasePointFreePencilRelation_iff {b : Module.Basis (Fin 2) R V}
    {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N} :
    IsBasePointFreePencilRelation b τ μ ↔
      ∀ m₀ m₁ : M, μ (b 0 ⊗ₜ[R] m₁) = μ (b 1 ⊗ₜ[R] m₀) ↔
        ∃! u : U, m₀ = τ (b 0 ⊗ₜ[R] u) ∧ m₁ = τ (b 1 ⊗ₜ[R] u) :=
  Iff.rfl

/-- Joint non-vanishing on $U$: if $\tau(b_0 \otimes u) = 0$ and $\tau(b_1 \otimes u) = 0$ under
`IsBasePointFreePencilRelation b τ μ`, then $u = 0$. -/
theorem IsBasePointFreePencilRelation.eq_zero_of_tmul_eq_zero
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) {u : U}
    (hu₀ : τ (b 0 ⊗ₜ[R] u) = 0) (hu₁ : τ (b 1 ⊗ₜ[R] u) = 0) : u = 0 := by
  obtain ⟨u₀, _, hu_uniq⟩ := (h 0 0).mp (by simp)
  exact (hu_uniq u ⟨hu₀.symm, hu₁.symm⟩).trans (hu_uniq 0 ⟨by simp, by simp⟩).symm

/-- Joint injectivity of multiplication by $(b_0, b_1)$ on $U$ under
`IsBasePointFreePencilRelation b τ μ`. -/
theorem IsBasePointFreePencilRelation.eq_of_tmul_eq
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) {u₁ u₂ : U}
    (h0 : τ (b 0 ⊗ₜ[R] u₁) = τ (b 0 ⊗ₜ[R] u₂)) (h1 : τ (b 1 ⊗ₜ[R] u₁) = τ (b 1 ⊗ₜ[R] u₂)) :
    u₁ = u₂ := by
  apply sub_eq_zero.mp
  refine h.eq_zero_of_tmul_eq_zero ?_ ?_
  · rw [TensorProduct.tmul_sub, map_sub, h0, sub_self]
  · rw [TensorProduct.tmul_sub, map_sub, h1, sub_self]

/-- Cross-commutativity
$\mu(b_0 \otimes \tau(b_1 \otimes u)) = \mu(b_1 \otimes \tau(b_0 \otimes u))$ deduced from
`IsBasePointFreePencilRelation b τ μ`. -/
theorem IsBasePointFreePencilRelation.mul_tmul_comm
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (u : U) :
    μ (b 0 ⊗ₜ[R] τ (b 1 ⊗ₜ[R] u)) = μ (b 1 ⊗ₜ[R] τ (b 0 ⊗ₜ[R] u)) :=
  (h (τ (b 0 ⊗ₜ[R] u)) (τ (b 1 ⊗ₜ[R] u))).mpr
    ⟨u, ⟨rfl, rfl⟩, fun _ ⟨h0, h1⟩ ↦ h.eq_of_tmul_eq h0.symm h1.symm⟩

/-- Post-composing $\mu$ with an injective $R$-linear map $\iota : N \to_R N'$ preserves
`IsBasePointFreePencilRelation`. -/
theorem IsBasePointFreePencilRelation.comp_injective {N' : Type*} [AddCommGroup N'] [Module R N']
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) {ι : N →ₗ[R] N'} (hι : Function.Injective ι) :
    IsBasePointFreePencilRelation b τ (ι.comp μ) :=
  fun m₀ m₁ ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hι.eq_iff]
    exact h m₀ m₁

/-- The **anti-diagonal Koszul map** $\kappa_{b,\tau} : U \to_R V \otimes_R M$ associated to a
$2$-element basis $b = (b_0, b_1)$ of $V$ and $\tau : V \otimes_R U \to_R M$, sending
$u \mapsto b_0 \otimes \tau(b_1 \otimes u) - b_1 \otimes \tau(b_0 \otimes u)$. -/
noncomputable def pencilTrickLinearMap (b : Module.Basis (Fin 2) R V) (τ : (V ⊗[R] U) →ₗ[R] M) :
    U →ₗ[R] V ⊗[R] M :=
  (TensorProduct.mk R V M (b 0)).comp (τ.comp (TensorProduct.mk R V U (b 1))) -
    (TensorProduct.mk R V M (b 1)).comp (τ.comp (TensorProduct.mk R V U (b 0)))

/-- Unfolding identity for `pencilTrickLinearMap`. -/
theorem pencilTrickLinearMap_def (b : Module.Basis (Fin 2) R V) (τ : (V ⊗[R] U) →ₗ[R] M) :
    pencilTrickLinearMap b τ =
      (TensorProduct.mk R V M (b 0)).comp (τ.comp (TensorProduct.mk R V U (b 1))) -
        (TensorProduct.mk R V M (b 1)).comp (τ.comp (TensorProduct.mk R V U (b 0))) :=
  rfl

/-- Evaluation of `pencilTrickLinearMap b τ` at $u \in U$. -/
@[simp, grind =]
theorem pencilTrickLinearMap_apply (b : Module.Basis (Fin 2) R V) (τ : (V ⊗[R] U) →ₗ[R] M)
    (u : U) :
    pencilTrickLinearMap b τ u = b 0 ⊗ₜ[R] τ (b 1 ⊗ₜ[R] u) - b 1 ⊗ₜ[R] τ (b 0 ⊗ₜ[R] u) :=
  rfl

/-- Under `IsBasePointFreePencilRelation b τ μ`, every element in the image of
`pencilTrickLinearMap b τ` lies in $\ker(\mu)$. -/
theorem pencilTrickLinearMap_mem_ker
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (u : U) :
    pencilTrickLinearMap b τ u ∈ LinearMap.ker μ := by
  rw [LinearMap.mem_ker, pencilTrickLinearMap_apply, map_sub, h.mul_tmul_comm u, sub_self]

/-- Under `IsBasePointFreePencilRelation b τ μ`, the composite $\mu \circ \kappa_{b,\tau}$
vanishes. -/
theorem comp_pencilTrickLinearMap_eq_zero
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) :
    μ.comp (pencilTrickLinearMap b τ) = 0 := by
  ext u
  exact pencilTrickLinearMap_mem_ker h u

/-- Under `IsBasePointFreePencilRelation b τ μ`, the anti-diagonal Koszul map
`pencilTrickLinearMap b τ` is injective. -/
theorem pencilTrickLinearMap_injective
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) :
    Function.Injective (pencilTrickLinearMap b τ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hc0 : pencilTensorCoord b 0 (pencilTrickLinearMap b τ u) = 0 := by
    rw [hu, map_zero]
  have hc1 : pencilTensorCoord b 1 (pencilTrickLinearMap b τ u) = 0 := by
    rw [hu, map_zero]
  simp only [pencilTrickLinearMap_apply, map_sub, pencilTensorCoord_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at hc0 hc1
  have h10 : (Finsupp.single (1 : Fin 2) (1 : R)) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h01 : (Finsupp.single (0 : Fin 2) (1 : R)) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
  rw [h10, zero_smul, sub_zero] at hc0
  rw [h01, zero_smul, zero_sub, neg_eq_zero] at hc1
  exact h.eq_zero_of_tmul_eq_zero hc1 hc0

/-- Under `IsBasePointFreePencilRelation b τ μ`, every element $z \in \ker(\mu)$ determines a
unique $u \in U$ with $-c_1(z) = \tau(b_0 \otimes u)$ and $c_0(z) = \tau(b_1 \otimes u)$. -/
theorem IsBasePointFreePencilRelation.existsUnique_of_mem_ker
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (z : LinearMap.ker μ) :
    ∃! u : U, -pencilTensorCoord b 1 (z : V ⊗[R] M) = τ (b 0 ⊗ₜ[R] u) ∧
      pencilTensorCoord b 0 (z : V ⊗[R] M) = τ (b 1 ⊗ₜ[R] u) := by
  refine (h (-pencilTensorCoord b 1 (z : V ⊗[R] M))
    (pencilTensorCoord b 0 (z : V ⊗[R] M))).mp ?_
  have hz' : μ (b 0 ⊗ₜ[R] pencilTensorCoord b 0 (z : V ⊗[R] M) +
      b 1 ⊗ₜ[R] pencilTensorCoord b 1 (z : V ⊗[R] M)) = 0 := by
    rw [← pencilTensor_eq_add_tmul b (z : V ⊗[R] M)]
    exact z.2
  rw [map_add] at hz'
  rw [TensorProduct.tmul_neg, map_neg]
  exact eq_neg_of_add_eq_zero_left hz'

/-- Under `IsBasePointFreePencilRelation b τ μ`, the image of `pencilTrickLinearMap b τ` equals
$\ker(\mu)$. -/
theorem range_pencilTrickLinearMap_eq_ker
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) :
    LinearMap.range (pencilTrickLinearMap b τ) = LinearMap.ker μ := by
  ext z
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ pencilTrickLinearMap_mem_ker h u, fun hz ↦ ?_⟩
  obtain ⟨u, ⟨hu0, hu1⟩, _⟩ := h.existsUnique_of_mem_ker ⟨z, hz⟩
  refine ⟨u, ?_⟩
  rw [pencilTrickLinearMap_apply, ← hu1, ← hu0, TensorProduct.tmul_neg, sub_neg_eq_add]
  exact (pencilTensor_eq_add_tmul b z).symm

/-- **Castelnuovo's base-point-free pencil trick**: under `IsBasePointFreePencilRelation b τ μ`,
the anti-diagonal Koszul map
$u \mapsto b_0 \otimes \tau(b_1 \otimes u) - b_1 \otimes \tau(b_0 \otimes u)$ induces a canonical
$R$-linear isomorphism $U \simeq_R \ker(\mu)$. -/
noncomputable def pencilTrickEquiv
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) :
    U ≃ₗ[R] LinearMap.ker μ where
  toFun u := ⟨pencilTrickLinearMap b τ u, pencilTrickLinearMap_mem_ker h u⟩
  map_add' u₁ u₂ := by ext; exact map_add (pencilTrickLinearMap b τ) u₁ u₂
  map_smul' c u := by ext; exact map_smul (pencilTrickLinearMap b τ) c u
  invFun z := Classical.choose (h.existsUnique_of_mem_ker z).exists
  left_inv u := by
    let z : LinearMap.ker μ := ⟨pencilTrickLinearMap b τ u, pencilTrickLinearMap_mem_ker h u⟩
    have hspec := Classical.choose_spec (h.existsUnique_of_mem_ker z).exists
    have h10 : (Finsupp.single (1 : Fin 2) (1 : R)) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
    have h01 : (Finsupp.single (0 : Fin 2) (1 : R)) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
    have hc1 : -pencilTensorCoord b 1 (z : V ⊗[R] M) = τ (b 0 ⊗ₜ[R] u) := by
      simp only [z, pencilTrickLinearMap_apply, map_sub, pencilTensorCoord_tmul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul,
        h01, zero_smul, zero_sub, neg_neg]
    have hc0 : pencilTensorCoord b 0 (z : V ⊗[R] M) = τ (b 1 ⊗ₜ[R] u) := by
      simp only [z, pencilTrickLinearMap_apply, map_sub, pencilTensorCoord_tmul,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul,
        h10, zero_smul, sub_zero]
    exact h.eq_of_tmul_eq (hspec.1.symm.trans hc1) (hspec.2.symm.trans hc0)
  right_inv z := by
    have hspec := Classical.choose_spec (h.existsUnique_of_mem_ker z).exists
    ext
    dsimp only
    rw [pencilTrickLinearMap_apply, ← hspec.2, ← hspec.1, TensorProduct.tmul_neg, sub_neg_eq_add]
    exact (pencilTensor_eq_add_tmul b (z : V ⊗[R] M)).symm

/-- Underlying tensor value of `pencilTrickEquiv h u`. -/
@[simp, grind =]
theorem pencilTrickEquiv_apply
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (u : U) :
    (pencilTrickEquiv h u : V ⊗[R] M) =
      b 0 ⊗ₜ[R] τ (b 1 ⊗ₜ[R] u) - b 1 ⊗ₜ[R] τ (b 0 ⊗ₜ[R] u) :=
  rfl

/-- Applying `pencilTrickLinearMap b τ` to `(pencilTrickEquiv h).symm z` recovers `z`. -/
theorem pencilTrickEquiv_symm_apply
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (z : LinearMap.ker μ) :
    pencilTrickLinearMap b τ ((pencilTrickEquiv h).symm z) = (z : V ⊗[R] M) :=
  congrArg Subtype.val ((pencilTrickEquiv h).apply_symm_apply z)

/-- Evaluating $\tau(b_0 \otimes \cdot)$ on `(pencilTrickEquiv h).symm z` recovers $-c_1(z)$. -/
@[simp, grind =]
theorem pencilTrickEquiv_symm_tmul_zero
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (z : LinearMap.ker μ) :
    τ (b 0 ⊗ₜ[R] (pencilTrickEquiv h).symm z) = -pencilTensorCoord b 1 (z : V ⊗[R] M) :=
  (Classical.choose_spec (h.existsUnique_of_mem_ker z).exists).1.symm

/-- Evaluating $\tau(b_1 \otimes \cdot)$ on `(pencilTrickEquiv h).symm z` recovers $c_0(z)$. -/
@[simp, grind =]
theorem pencilTrickEquiv_symm_tmul_one
    {b : Module.Basis (Fin 2) R V} {τ : (V ⊗[R] U) →ₗ[R] M} {μ : (V ⊗[R] M) →ₗ[R] N}
    (h : IsBasePointFreePencilRelation b τ μ) (z : LinearMap.ker μ) :
    τ (b 1 ⊗ₜ[R] (pencilTrickEquiv h).symm z) = pencilTensorCoord b 0 (z : V ⊗[R] M) :=
  (Classical.choose_spec (h.existsUnique_of_mem_ker z).exists).2.symm

end KoszulSequence

end AlgebraicGeometry

end BasePointFreePencilTrick

/-! ### Function-field Riemann–Roch multiplication, pencil intersection, and the Petri map -/

section FunctionFieldPetri

open AlgebraicGeometry TensorProduct

namespace TauCeti

open TauCeti.AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Divisor

/-- The $k$-bilinear multiplication map $L(A) \to_k L(B) \to_k L(A + B)$ induced by field
multiplication in $F$. -/
noncomputable def riemannRochMulBilin (A B : Divisor k F) :
    riemannRochSpace A →ₗ[k] riemannRochSpace B →ₗ[k] riemannRochSpace (A + B) :=
  LinearMap.mk₂ k
    (fun f g ↦ ⟨(f : F) * (g : F), mul_mem_riemannRochSpace_add f.2 g.2⟩)
    (fun f₁ f₂ g ↦ Subtype.ext (add_mul (f₁ : F) (f₂ : F) (g : F)))
    (fun c f g ↦ Subtype.ext (smul_mul_assoc c (f : F) (g : F)))
    (fun f g₁ g₂ ↦ Subtype.ext (mul_add (f : F) (g₁ : F) (g₂ : F)))
    (fun c f g ↦ Subtype.ext (mul_smul_comm c (f : F) (g : F)))

/-- Underlying field product of `riemannRochMulBilin A B f g`. -/
@[simp, grind =]
theorem riemannRochMulBilin_apply_coe (A B : Divisor k F)
    (f : riemannRochSpace A) (g : riemannRochSpace B) :
    (riemannRochMulBilin A B f g : F) = (f : F) * (g : F) :=
  rfl

/-- The $k$-linear multiplication map $\mu_{A,B} : L(A) \otimes_k L(B) \to_k L(A + B)$ induced by
multiplication of rational functions in $F$. -/
noncomputable def riemannRochMulLinearMap (A B : Divisor k F) :
    (riemannRochSpace A ⊗[k] riemannRochSpace B) →ₗ[k] riemannRochSpace (A + B) :=
  TensorProduct.lift (riemannRochMulBilin A B)

/-- Unfolding identity for `riemannRochMulLinearMap`. -/
theorem riemannRochMulLinearMap_def (A B : Divisor k F) :
    riemannRochMulLinearMap A B = TensorProduct.lift (riemannRochMulBilin A B) :=
  rfl

/-- Underlying field value of `riemannRochMulLinearMap A B` on a pure tensor $f \otimes g$. -/
@[simp, grind =]
theorem riemannRochMulLinearMap_tmul (A B : Divisor k F)
    (f : riemannRochSpace A) (g : riemannRochSpace B) :
    (riemannRochMulLinearMap A B (f ⊗ₜ[k] g) : F) = (f : F) * (g : F) :=
  rfl

end Divisor

/-- **Function-field pencil intersection identity**: for an algebraic function field $F / k$, any
divisor $A \in \mathrm{Div}_k(F)$, and any unit $z \in F^\times$ with zero divisor $(z)_0$,
$L(A) \cap L(A - \mathrm{div}(z)) = L(A - (z)_0)$. -/
theorem riemannRochSpace_inf_sub_principal (hF : IsFunctionField k F) (A : Divisor k F) (z : Fˣ) :
    riemannRochSpace A ⊓ riemannRochSpace (A - Divisor.principal hF z) =
      riemannRochSpace (A - Divisor.zeros hF z) := by
  rw [← riemannRochSpace_inf]
  congr 1
  ext P
  simp only [WeilDivisor.coeff_inf, WeilDivisor.coeff_sub, Divisor.coeff_principal,
    Divisor.coeff_zeros]
  omega

namespace Divisor

/-- The **Petri multiplication map** $\mu_0(D, K) : L(D) \otimes_k L(K - D) \to_k L(K)$ induced by
multiplication of sections $f \otimes h \mapsto f h \in L(D + (K - D)) = L(K)$. -/
noncomputable def petriMap (D K : Divisor k F) :
    (riemannRochSpace D ⊗[k] riemannRochSpace (K - D)) →ₗ[k] riemannRochSpace K :=
  (Submodule.inclusion (riemannRochSpace_mono (add_sub_cancel D K).le)).comp
    (riemannRochMulLinearMap D (K - D))

/-- Unfolding identity for `petriMap`. -/
theorem petriMap_def (D K : Divisor k F) :
    petriMap D K =
      (Submodule.inclusion (riemannRochSpace_mono (add_sub_cancel D K).le)).comp
        (riemannRochMulLinearMap D (K - D)) :=
  rfl

/-- Underlying field value of `petriMap D K` on a pure tensor $f \otimes h$. -/
@[simp, grind =]
theorem petriMap_tmul (D K : Divisor k F)
    (f : riemannRochSpace D) (h : riemannRochSpace (K - D)) :
    (petriMap D K (f ⊗ₜ[k] h) : F) = (f : F) * (h : F) :=
  rfl

/-- **Petri rank–nullity excess identity**: for an algebraic function field $F / k$ with exact
constant field $k$, a Riemann–Roch canonical divisor $K$ (`K.IsRiemannRochDivisor g₀`), and any
divisor $D$ with $\ell(D) = r + 1$,
$\dim_k \ker(\mu_0(D, K)) + \rho(g, r, \deg(D)) = g - \dim_k \mathrm{im}(\mu_0(D, K))$. -/
theorem finrank_ker_petriMap_add_brillNoetherNumber (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1) :
    (Module.finrank k (LinearMap.ker (petriMap D K)) : ℤ) +
        brillNoetherNumber (genus k F) r (Divisor.degree D) =
      (genus k F : ℤ) - Module.finrank k (LinearMap.range (petriMap D K)) := by
  let := finiteDimensional_riemannRochSpace hF D
  let := finiteDimensional_riemannRochSpace hF (K - D)
  have hg₀ : g₀ = genus k F := hK.genus_eq hF hex
  have hrr := Divisor.isRiemannRochDivisor_iff.mp hK D
  rw [hg₀, hD] at hrr
  have hdimKD : (Divisor.dim (K - D) : ℤ) = (genus k F : ℤ) - Divisor.degree D + r := by
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := k)
    (V := riemannRochSpace D ⊗[k] riemannRochSpace (K - D)) (V₂ := riemannRochSpace K)
    (petriMap D K)
  have hten : Module.finrank k (riemannRochSpace D ⊗[k] riemannRochSpace (K - D)) =
      Divisor.dim D * Divisor.dim (K - D) := by
    rw [Module.finrank_tensorProduct, Divisor.dim_def, Divisor.dim_def]
  have hrk_int : (Module.finrank k (LinearMap.range (petriMap D K)) : ℤ) +
      (Module.finrank k (LinearMap.ker (petriMap D K)) : ℤ) =
      ((r : ℤ) + 1) * ((genus k F : ℤ) - Divisor.degree D + r) := by
    rw [hten] at hrk
    have hrk' : (Module.finrank k (LinearMap.range (petriMap D K)) : ℤ) +
        (Module.finrank k (LinearMap.ker (petriMap D K)) : ℤ) =
        (Divisor.dim D : ℤ) * (Divisor.dim (K - D) : ℤ) := by
      exact_mod_cast hrk
    rw [hrk', hD, Nat.cast_add, Nat.cast_one, hdimKD]
  rw [brillNoetherNumber_def]
  linarith

/-- Under the **Gieseker–Petri condition** (`Function.Injective (petriMap D K)`), the Brill–Noether
number equals the codimension of $\mathrm{im}(\mu_0(D, K))$ inside $L(K)$:
$\rho(g, r, \deg(D)) = g - \dim_k \mathrm{im}(\mu_0(D, K))$. -/
theorem brillNoetherNumber_eq_of_injective_petriMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1)
    (hinj : Function.Injective (petriMap D K)) :
    brillNoetherNumber (genus k F) r (Divisor.degree D) =
      (genus k F : ℤ) - Module.finrank k (LinearMap.range (petriMap D K)) := by
  have h := finrank_ker_petriMap_add_brillNoetherNumber hF hex hK hD
  have hker : Module.finrank k (LinearMap.ker (petriMap D K)) = 0 := by
    rw [LinearMap.ker_eq_bot_of_injective (f := petriMap D K) hinj, finrank_bot]
  rw [hker, Nat.cast_zero, zero_add] at h
  exact h

/-- Under the **Gieseker–Petri condition** (`Function.Injective (petriMap D K)`), the Brill–Noether
number is non-negative: $0 \le \rho(g, r, \deg(D))$. -/
theorem brillNoetherNumber_nonneg_of_injective_petriMap (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {K : Divisor k F} {g₀ : ℕ}
    (hK : K.IsRiemannRochDivisor g₀) {D : Divisor k F} {r : ℕ} (hD : Divisor.dim D = r + 1)
    (hinj : Function.Injective (petriMap D K)) :
    0 ≤ brillNoetherNumber (genus k F) r (Divisor.degree D) := by
  rw [brillNoetherNumber_eq_of_injective_petriMap hF hex hK hD hinj]
  let := finiteDimensional_riemannRochSpace hF K
  have hle : Module.finrank k (LinearMap.range (petriMap D K)) ≤ genus k F := by
    calc Module.finrank k (LinearMap.range (petriMap D K))
        ≤ Module.finrank k (riemannRochSpace K) := Submodule.finrank_le _
      _ = Divisor.dim K := (Divisor.dim_def K).symm
      _ = g₀ := hK.dim_eq hF hex
      _ = genus k F := hK.genus_eq hF hex
  omega

end Divisor

end TauCeti

end FunctionFieldPetri

/-! ### Polynomial pencil witnesses and projective-line Brill–Noether witnesses -/

section PencilAndCurveWitnesses

open Polynomial TensorProduct CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

variable (R : Type*) [CommRing R]

/-- The $R$-bilinear multiplication map $(R \times R) \to_R R[X] \to_R R[X]$ for the
base-point-free linear pencil $(1, X)$ on $R[X]$, sending $(a, b)$ and $f$ to $(a + b X) f$. -/
noncomputable def polyLinearPencilMulBilin :
    (R × R) →ₗ[R] R[X] →ₗ[R] R[X] :=
  LinearMap.mk₂ R
    (fun p f ↦ (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X) * f)
    (fun p₁ p₂ f ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c p f ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
      ring)
    (fun p f₁ f₂ ↦ mul_add _ f₁ f₂)
    (fun c p f ↦ mul_smul_comm c _ f)

/-- Evaluation of `polyLinearPencilMulBilin R` on $(a, b) \in R \times R$ and $f \in R[X]$. -/
@[simp, grind =]
theorem polyLinearPencilMulBilin_apply (p : R × R) (f : R[X]) :
    polyLinearPencilMulBilin R p f =
      (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X) * f :=
  rfl

/-- The $R$-linear multiplication map $((R \times R) \otimes_R R[X]) \to_R R[X]$ for the
base-point-free linear pencil $(1, X)$ on $R[X]$, sending
$(a, b) \otimes f \mapsto (a + b X) f$. -/
noncomputable def polyLinearPencilMulMap :
    ((R × R) ⊗[R] R[X]) →ₗ[R] R[X] :=
  TensorProduct.lift (polyLinearPencilMulBilin R)

/-- Unfolding identity for `polyLinearPencilMulMap`. -/
theorem polyLinearPencilMulMap_def :
    polyLinearPencilMulMap R = TensorProduct.lift (polyLinearPencilMulBilin R) :=
  rfl

/-- Evaluation of `polyLinearPencilMulMap R` on a pure tensor $(a, b) \otimes f$. -/
@[simp, grind =]
theorem polyLinearPencilMulMap_tmul (p : R × R) (f : R[X]) :
    polyLinearPencilMulMap R (p ⊗ₜ[R] f) =
      (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X) * f :=
  rfl

/-- Over any commutative ring $R$, the linear pencil $R^2$ acting via $(1, X)$ on $R[X]$ satisfies
the base-point-free Koszul relation $1 \cdot m_1 = X \cdot m_0 \iff \exists!\, u \in R[X],\;
m_0 = u \wedge m_1 = X u$. -/
theorem isBasePointFreePencilRelation_polyLinearPencil :
    IsBasePointFreePencilRelation (Module.Basis.finTwoProd R)
      (polyLinearPencilMulMap R) (polyLinearPencilMulMap R) := by
  intro m₀ m₁
  simp only [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    polyLinearPencilMulMap_tmul, map_one, map_zero, zero_mul, add_zero, zero_add, one_mul]
  exact ⟨fun h ↦ ⟨m₀, ⟨rfl, h⟩, fun _ ⟨hu, _⟩ ↦ hu.symm⟩,
    fun ⟨u, ⟨hm₀, hm₁⟩, _⟩ ↦ hm₁.trans (congrArg (Polynomial.X * ·) hm₀.symm)⟩

/-- Nontrivial witness for `IsBasePointFreePencilRelation`: over any nontrivial commutative ring
$R$, the carrier $R[X]$ is nontrivial and the $(1, X)$ pencil satisfies the base-point-free Koszul
relation. -/
theorem exists_nontrivial_isBasePointFreePencilRelation [Nontrivial R] :
    Nontrivial R[X] ∧
      IsBasePointFreePencilRelation (Module.Basis.finTwoProd R)
        (polyLinearPencilMulMap R) (polyLinearPencilMulMap R) :=
  ⟨inferInstance, isBasePointFreePencilRelation_polyLinearPencil R⟩

/-- The $R$-bilinear multiplication map $(R \times R) \to_R R[X] \to_R R[X]$ for the
base-pointed pencil $(X, X^2)$ on $R[X]$, sending $(a, b)$ and $f$ to $(a X + b X^2) f$. -/
noncomputable def polyBasePointedPencilMulBilin :
    (R × R) →ₗ[R] R[X] →ₗ[R] R[X] :=
  LinearMap.mk₂ R
    (fun p f ↦ (Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2 * Polynomial.X ^ 2) * f)
    (fun p₁ p₂ f ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c p f ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
      ring)
    (fun p f₁ f₂ ↦ mul_add _ f₁ f₂)
    (fun c p f ↦ mul_smul_comm c _ f)

/-- Evaluation of `polyBasePointedPencilMulBilin R` on $(a, b) \in R \times R$ and $f \in R[X]$. -/
@[simp, grind =]
theorem polyBasePointedPencilMulBilin_apply (p : R × R) (f : R[X]) :
    polyBasePointedPencilMulBilin R p f =
      (Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2 * Polynomial.X ^ 2) * f :=
  rfl

/-- The $R$-linear multiplication map $((R \times R) \otimes_R R[X]) \to_R R[X]$ for the
base-pointed pencil $(X, X^2)$ on $R[X]$, sending $(a, b) \otimes f \mapsto (a X + b X^2) f$. -/
noncomputable def polyBasePointedPencilMulMap :
    ((R × R) ⊗[R] R[X]) →ₗ[R] R[X] :=
  TensorProduct.lift (polyBasePointedPencilMulBilin R)

/-- Unfolding identity for `polyBasePointedPencilMulMap`. -/
theorem polyBasePointedPencilMulMap_def :
    polyBasePointedPencilMulMap R = TensorProduct.lift (polyBasePointedPencilMulBilin R) :=
  rfl

/-- Evaluation of `polyBasePointedPencilMulMap R` on a pure tensor $(a, b) \otimes f$. -/
@[simp, grind =]
theorem polyBasePointedPencilMulMap_tmul (p : R × R) (f : R[X]) :
    polyBasePointedPencilMulMap R (p ⊗ₜ[R] f) =
      (Polynomial.C p.1 * Polynomial.X + Polynomial.C p.2 * Polynomial.X ^ 2) * f :=
  rfl

/-- Over any nontrivial commutative ring $R$, the base-pointed pencil $(X, X^2)$ on $R[X]$ fails
`IsBasePointFreePencilRelation` at $(m_0, m_1) = (1, X)$. -/
theorem not_isBasePointFreePencilRelation_polyBasePointedPencil [Nontrivial R] :
    ¬ IsBasePointFreePencilRelation (Module.Basis.finTwoProd R)
        (polyBasePointedPencilMulMap R) (polyBasePointedPencilMulMap R) := by
  intro h
  have hmul : polyBasePointedPencilMulMap R (Module.Basis.finTwoProd R 0 ⊗ₜ[R] Polynomial.X) =
      polyBasePointedPencilMulMap R (Module.Basis.finTwoProd R 1 ⊗ₜ[R] (1 : R[X])) := by
    simp only [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      polyBasePointedPencilMulMap_tmul, map_one, map_zero]
    ring
  obtain ⟨u, ⟨hu0, _⟩, _⟩ := (h 1 Polynomial.X).mp hmul
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 0) hu0
  simp only [Module.Basis.finTwoProd_zero, polyBasePointedPencilMulMap_tmul, map_one, map_zero,
    one_mul, zero_mul, add_zero, (AddMonoidAlgebra.coeff_one_zero (M := ℕ)),
      Polynomial.coeff_X_mul_zero] at hcoeff
  exact one_ne_zero hcoeff

end AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

/-- On the projective line $\mathbb{P}^1_k$ over any field $k$, the trivial invertible sheaf
$\mathcal{O}_{\mathbb{P}^1_k}$ lies in the strict Brill–Noether locus
$W^{0,\circ}_0(\mathbb{P}^1_k)$. -/
theorem inStrictBrillNoetherLocus_trivial (k : Type u) [Field k] :
    (InvertibleSheaf.trivial (projectiveLine k)).InStrictBrillNoetherLocus k 0 0 := by
  rw [InvertibleSheaf.inStrictBrillNoetherLocus_iff]
  exact ⟨InvertibleSheaf.eulerDegree_trivial k,
    (cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)⟩

/-- On the projective line $\mathbb{P}^1_k$ over any field $k$, the trivial invertible sheaf
$\mathcal{O}_{\mathbb{P}^1_k}$ does not lie in $W^1_0(\mathbb{P}^1_k)$. -/
theorem not_inBrillNoetherLocus_trivial_one (k : Type u) [Field k] :
    ¬ (InvertibleSheaf.trivial (projectiveLine k)).InBrillNoetherLocus k 1 0 := by
  rw [InvertibleSheaf.inBrillNoetherLocus_iff]
  rintro ⟨_, hh0⟩
  have h0 : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectiveLine k)).obj 0) = 1 :=
    (cohomologyZeroTrivialLinearEquiv k).finrank_eq.trans (Module.finrank_self k)
  omega

/-- On the projective line $\mathbb{P}^1_k$ over any field $k$, the trivial invertible sheaf
$\mathcal{O}_{\mathbb{P}^1_k}$ does not lie in the strict Brill–Noether locus
$W^{1,\circ}_0(\mathbb{P}^1_k)$. -/
theorem not_inStrictBrillNoetherLocus_trivial_one (k : Type u) [Field k] :
    ¬ (InvertibleSheaf.trivial (projectiveLine k)).InStrictBrillNoetherLocus k 1 0 :=
  fun h ↦ not_inBrillNoetherLocus_trivial_one k h.inBrillNoetherLocus

/-- Concrete rational curve witness on `projectiveLine ℚ`:
`InvertibleSheaf.trivial (projectiveLine ℚ)` lies in $W^{0,\circ}_0(\mathbb{P}^1_{\mathbb{Q}})$
and lies neither in $W^1_0(\mathbb{P}^1_{\mathbb{Q}})$ nor in
$W^{1,\circ}_0(\mathbb{P}^1_{\mathbb{Q}})$. -/
theorem inStrictBrillNoetherLocus_trivial_rat :
    (InvertibleSheaf.trivial (projectiveLine ℚ)).InStrictBrillNoetherLocus ℚ 0 0 ∧
      ¬ (InvertibleSheaf.trivial (projectiveLine ℚ)).InBrillNoetherLocus ℚ 1 0 ∧
      ¬ (InvertibleSheaf.trivial (projectiveLine ℚ)).InStrictBrillNoetherLocus ℚ 1 0 :=
  ⟨inStrictBrillNoetherLocus_trivial ℚ,
    not_inBrillNoetherLocus_trivial_one ℚ,
    not_inStrictBrillNoetherLocus_trivial_one ℚ⟩

end TauCeti.AlgebraicGeometry.projectiveLine

end PencilAndCurveWitnesses
