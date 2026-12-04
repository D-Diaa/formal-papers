module

public import PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.HermitianSiegel
public import TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
public import TauCeti.LinearAlgebra.FiniteBilinearModule.KleinFour
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Finite Weil Fourier Transform, Discrete Poisson Summation, and Higher Theta Modularity

This module develops the discrete Weil Fourier transform, general subgroup Poisson summation,
Fourier inversion, Plancherel unitarity, higher-genus Levi–Weyl contragredient intertwining (via
`PaperLib.Matrix.tupleAction` and `Matrix.GeneralLinearGroup.inverseTranspose`), unipotent
quadratic matrix trace laws, and simultaneous Siegel modular invariance of higher theta
functionals on `TauCeti.FiniteBilinearModule` and `TauCeti.FiniteQuadraticModule`.

## Main definitions

* `PaperLib.FiniteBilinearModule.weilFourier` and `PaperLib.FiniteBilinearModule.subgroupTheta`:
  the discrete Weil Fourier transform $\mathcal{F}_A$ and subgroup theta functional $\Theta_{A, H}$.
* `PaperLib.FiniteBilinearModule.coordPrecomp`: Levi right precomposition $R_g$ via
  `PaperLib.Matrix.tupleAction`.
* `PaperLib.FiniteQuadraticModule.quadMatrixTrace` and
  `PaperLib.FiniteQuadraticModule.siegelUnipotentOp`: the quadratic matrix trace
  $\mathrm{qtr}_{A, m}(B, x)$ and Siegel unipotent Weil operator $U_{A, m}(B)$.
* `PaperLib.FiniteQuadraticModule.hyperbolicKleinFour` and
  `PaperLib.FiniteQuadraticModule.hyperbolicKleinFourLagrangian`: domain-authentic `[Nontrivial]`
  witnesses on $(\mathbb{Z}/2\mathbb{Z})^2$.

## Main results

* `PaperLib.AddSubgroup.tupleAction_mem_pi_univ`: stability of $H^\iota$ under
  `PaperLib.Matrix.tupleAction`.
* `PaperLib.FiniteBilinearModule.finsum_expCircle_pairing_subgroup`,
  `PaperLib.FiniteBilinearModule.subgroupTheta_weilFourier`, and
  `PaperLib.FiniteBilinearModule.subgroupTheta_weilFourier_of_isLagrangian`: subgroup character
  orthogonality, general discrete Poisson summation, and its Lagrangian specialization.
* `PaperLib.FiniteBilinearModule.IsNondegenerate.weilFourier_weilFourier`,
  `PaperLib.FiniteBilinearModule.IsNondegenerate.finsum_weilFourier_mul_conj`, and
  `PaperLib.FiniteBilinearModule.Isometry.weilFourier_comp`: Fourier inversion, Plancherel
  identity, and isometry equivariance.
* `PaperLib.FiniteBilinearModule.coordinatePower_pairing_tupleAction`,
  `PaperLib.FiniteBilinearModule.weilFourier_coordPrecomp`,
  `PaperLib.FiniteBilinearModule.orthogonalComplement_coordinatePower_pi_univ`,
  `PaperLib.FiniteBilinearModule.isLagrangian_coordinatePower_pi_univ_iff`,
  `PaperLib.FiniteBilinearModule.subgroupTheta_coordPrecomp`, and
  `PaperLib.FiniteBilinearModule.subgroupTheta_coordinatePower_weilFourier_of_isLagrangian`:
  higher-genus pairing adjointness, Levi contragredient intertwining, dual uniform coordinate
  subgroups, and higher-genus theta invariance.
* `PaperLib.FiniteQuadraticModule.quadMatrixTrace_add_right`,
  `PaperLib.FiniteQuadraticModule.quadMatrixTrace_tupleAction`,
  `PaperLib.FiniteQuadraticModule.coordPrecomp_comp_siegelUnipotentOp`, and
  `PaperLib.FiniteQuadraticModule.subgroupTheta_siegel_of_isLagrangian`: polarization, congruence,
  Levi–unipotent intertwining, and simultaneous Siegel theta modularity.

## References

* David Mumford, *Tata Lectures on Theta I*, Birkhäuser, 2007,
  doi:10.1007/978-0-8176-4577-9.
* Jan Hendrik Bruinier, Gerard van der Geer, Günter Harder, and Don Zagier,
  *The 1-2-3 of Modular Forms*, Springer, 2008, doi:10.1007/978-3-540-74119-0.
* André Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Mathematica (1964),
  doi:10.1007/bf02391012.
-/

public section

open Complex ComplexConjugate
open scoped Matrix

namespace PaperLib.AddSubgroup

open _root_.AddSubgroup
open PaperLib.Matrix

/-- The uniform product subgroup $H^\iota$ of an additive group $A$ is carried into $H^\kappa$ by
right multiplication `PaperLib.Matrix.tupleAction` by any integer matrix
$M \in \mathrm{M}_{\iota \times \kappa}(\mathbb{Z})$. -/
theorem tupleAction_mem_pi_univ {A ι κ : Type*} [AddCommGroup A] [Fintype ι]
    (H : AddSubgroup A) {x : ι → A} (hx : x ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ H)
    (M : Matrix ι κ ℤ) :
    tupleAction x M ∈ AddSubgroup.pi Set.univ fun _ : κ ↦ H := by
  rw [AddSubgroup.mem_pi] at hx ⊢
  exact fun j _ ↦ H.sum_mem fun i _ ↦ H.zsmul_mem (hx i (Set.mem_univ i)) (M i j)

end PaperLib.AddSubgroup

universe u v w

namespace PaperLib.FiniteBilinearModule

open TauCeti PaperLib.Matrix

/-! ## Discrete Weil Fourier transform and subgroup theta functionals -/

section WeilFourier

variable (A : TauCeti.FiniteBilinearModule.{u})

/-- The discrete Weil Fourier transform $\mathcal{F}_A : \mathbb{C}^A \to \mathbb{C}^A$ sending
$\varphi$ to $x \mapsto \sum_{y \in A} e(\langle x, y \rangle)\,\varphi(y)$. -/
noncomputable def weilFourier : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun φ x := ∑ᶠ y : A, expCircle (A.pairing x y) * φ y
  map_add' φ ψ := by
    obtain ⟨_⟩ := nonempty_fintype A
    funext x; simp only [finsum_eq_sum_of_fintype, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    obtain ⟨_⟩ := nonempty_fintype A; funext x
    simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm, ← Finset.mul_sum]

/-- Function-level unfolding of `weilFourier`. -/
theorem weilFourier_def (φ : A → ℂ) :
    weilFourier A φ = fun x ↦ ∑ᶠ y : A, expCircle (A.pairing x y) * φ y := by rfl

/-- Pointwise evaluation of `weilFourier`. -/
@[simp, grind =] theorem weilFourier_apply (φ : A → ℂ) (x : A) :
    weilFourier A φ x = ∑ᶠ y : A, expCircle (A.pairing x y) * φ y := by rfl

/-- Evaluation of `weilFourier` as a `Finset.univ` sum when a `Fintype` instance is supplied. -/
theorem weilFourier_apply_eq_sum [Fintype A] (φ : A → ℂ) (x : A) :
    weilFourier A φ x = ∑ y : A, expCircle (A.pairing x y) * φ y :=
  finsum_eq_sum_of_fintype _

/-- The $\mathbb{C}$-linear subgroup theta functional $\Theta_{A, H} : \mathbb{C}^A \to \mathbb{C}$
summing $\varphi$ over an additive subgroup $H \le A$. -/
noncomputable def subgroupTheta (H : AddSubgroup A) : (A → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ᶠ h : H, φ (h : A)
  map_add' φ ψ := by
    obtain ⟨_⟩ := nonempty_fintype H
    simp only [finsum_eq_sum_of_fintype, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    obtain ⟨_⟩ := nonempty_fintype H
    simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]

/-- Function-level unfolding of `subgroupTheta`. -/
theorem subgroupTheta_def (H : AddSubgroup A) :
    ⇑(subgroupTheta A H) = fun φ ↦ ∑ᶠ h : H, φ (h : A) := by rfl

/-- Evaluation of `subgroupTheta` on a test function $\varphi : A \to \mathbb{C}$. -/
@[simp, grind =] theorem subgroupTheta_apply (H : AddSubgroup A) (φ : A → ℂ) :
    subgroupTheta A H φ = ∑ᶠ h : H, φ (h : A) := by rfl

/-- Evaluation of `subgroupTheta` as a `Finset.univ` sum when `H` carries a `Fintype` instance. -/
theorem subgroupTheta_apply_eq_sum (H : AddSubgroup A) [Fintype H] (φ : A → ℂ) :
    subgroupTheta A H φ = ∑ h : H, φ (h : A) :=
  finsum_eq_sum_of_fintype _

end WeilFourier

/-! ## Levi coordinate precomposition -/

section CoordPrecomp

variable (A : TauCeti.FiniteBilinearModule.{u}) {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The $\mathbb{C}$-linear Levi right precomposition operator
$R_g : \mathbb{C}^{A^\iota} \to \mathbb{C}^{A^\iota}$ sending $\varphi$ to
$x \mapsto \varphi(x \cdot g)$ for $g \in \mathrm{GL}_\iota(\mathbb{Z})$. -/
def coordPrecomp (g : GL ι ℤ) : ((ι → A) → ℂ) →ₗ[ℂ] ((ι → A) → ℂ) where
  toFun φ x := φ (tupleAction x g.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Function-level unfolding of `coordPrecomp`. -/
theorem coordPrecomp_def (g : GL ι ℤ) (φ : (ι → A) → ℂ) :
    coordPrecomp A g φ = fun x ↦ φ (tupleAction x g.val) := by rfl

/-- Pointwise evaluation of `coordPrecomp`. -/
@[simp, grind =] theorem coordPrecomp_apply (g : GL ι ℤ) (φ : (ι → A) → ℂ) (x : ι → A) :
    coordPrecomp A g φ x = φ (tupleAction x g.val) := by rfl

/-- Right precomposition by `1 : GL ι ℤ` is the identity operator. -/
@[simp] theorem coordPrecomp_one : coordPrecomp A (1 : GL ι ℤ) = LinearMap.id := by
  ext φ x; simp

/-- Covariant group homomorphism law $R_{g h} = R_g \circ R_h$ for `coordPrecomp`. -/
theorem coordPrecomp_mul (g h : GL ι ℤ) :
    coordPrecomp A (g * h) = coordPrecomp A g ∘ₗ coordPrecomp A h := by
  ext φ x; simp [tupleAction_mul]

end CoordPrecomp

/-! ## Subgroup character orthogonality, Poisson summation, inversion, and Plancherel -/

/-- Orthogonality of the pairing character over any additive subgroup $H \le A$:
$\sum_{h \in H} e(\langle h, y \rangle)$ equals $|H|$ if $y \in H^\perp$ and $0$ otherwise. -/
theorem finsum_expCircle_pairing_subgroup (A : TauCeti.FiniteBilinearModule.{u}) (H : AddSubgroup A)
    (y : A) [Decidable (y ∈ A.orthogonalComplement H)] :
    (∑ᶠ h : H, expCircle (A.pairing (h : A) y)) =
      if y ∈ A.orthogonalComplement H then (Nat.card H : ℂ) else 0 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype H; rw [finsum_eq_sum_of_fintype]
  have hcomm : ∀ h : H, A.pairing (h : A) y = A.pairingRestrict H y h := fun h ↦ by
    rw [A.pairing_comm, A.pairingRestrict_apply]
  simp_rw [hcomm]
  rw [CharacterModule.sum_expCircle (A.pairingRestrict H y), Nat.card_eq_fintype_card]
  exact if_congr (by rw [← AddMonoidHom.mem_ker, A.pairingRestrict_ker]) rfl rfl

/-- **General discrete Poisson summation** on a finite bilinear module $A$ (without assuming
nondegeneracy): $\Theta_{A, H}(\mathcal{F}_A \varphi) = |H| \cdot \Theta_{A, H^\perp}(\varphi)$. -/
theorem subgroupTheta_weilFourier (A : TauCeti.FiniteBilinearModule.{u}) (H : AddSubgroup A)
    (φ : A → ℂ) :
    subgroupTheta A H (weilFourier A φ) =
      (Nat.card H : ℂ) * subgroupTheta A (A.orthogonalComplement H) φ := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A
  rw [subgroupTheta_apply_eq_sum A, subgroupTheta_apply_eq_sum A]
  simp_rw [weilFourier_apply_eq_sum A]; rw [Finset.sum_comm]
  have hinner : ∀ y : A, (∑ h : H, expCircle (A.pairing (h : A) y) * φ y) =
      (if y ∈ A.orthogonalComplement H then (Nat.card H : ℂ) else 0) * φ y := fun y ↦ by
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, finsum_expCircle_pairing_subgroup A H y]
  simp_rw [hinner]
  have hsub := Finset.sum_subtype
    (F := inferInstanceAs (Fintype (A.orthogonalComplement H)))
    (p := fun y : A ↦ y ∈ A.orthogonalComplement H)
    (Finset.univ.filter (fun y : A ↦ y ∈ A.orthogonalComplement H)) (by simp) φ
  rw [← hsub, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring

/-- **Lagrangian Poisson summation**: if $H \le A$ is Lagrangian ($H = H^\perp$), then
$\Theta_{A, H}(\mathcal{F}_A \varphi) = |H| \cdot \Theta_{A, H}(\varphi)$. -/
theorem subgroupTheta_weilFourier_of_isLagrangian {A : TauCeti.FiniteBilinearModule.{u}}
    {H : AddSubgroup A} (hH : A.IsLagrangian H) (φ : A → ℂ) :
    subgroupTheta A H (weilFourier A φ) = (Nat.card H : ℂ) * subgroupTheta A H φ := by
  rw [subgroupTheta_weilFourier A H φ, ← (A.isLagrangian_def H).mp hH]

/-- Character orthogonality over the ambient group of a nondegenerate finite bilinear module:
$\sum_{z \in A} e(\langle z, w \rangle)$ equals $|A|$ when $w = 0$ and $0$ otherwise. -/
theorem IsNondegenerate.finsum_expCircle_pairing {A : TauCeti.FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) (w : A) [Decidable (w = 0)] :
    (∑ᶠ z : A, expCircle (A.pairing z w)) = if w = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A; rw [finsum_eq_sum_of_fintype]
  simp_rw [A.pairing_comm _ w]
  rw [CharacterModule.sum_expCircle (A.pairing w), Nat.card_eq_fintype_card]
  exact if_congr (map_eq_zero_iff A.pairing hA.injective) rfl rfl

/-- **Fourier inversion** on a nondegenerate finite bilinear module:
$(\mathcal{F}_A (\mathcal{F}_A \varphi))(x) = |A| \cdot \varphi(-x)$. -/
theorem IsNondegenerate.weilFourier_weilFourier {A : TauCeti.FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) (φ : A → ℂ) (x : A) :
    weilFourier A (weilFourier A φ) x = (Nat.card A : ℂ) * φ (-x) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A; rw [weilFourier_apply_eq_sum A]
  simp_rw [weilFourier_apply_eq_sum A, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ y : A,
      (∑ z : A, expCircle (A.pairing x z) * (expCircle (A.pairing z y) * φ y)) =
        (if x + y = 0 then (Nat.card A : ℂ) else 0) * φ y := fun y ↦ by
    have hpair : ∀ z : A,
        expCircle (A.pairing x z) * (expCircle (A.pairing z y) * φ y) =
          expCircle (A.pairing z (x + y)) * φ y := fun z ↦ by
      rw [A.pairing_comm x z, ← mul_assoc, ← AddChar.map_add_eq_mul, ← A.pairing_add_right]
    simp_rw [hpair]
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
      IsNondegenerate.finsum_expCircle_pairing hA (x + y)]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (-x)]
  · simp
  · intro y _ hy
    have hxy : x + y ≠ 0 := fun h ↦ hy (eq_neg_of_add_eq_zero_right h)
    simp [hxy]
  · simp

/-- **Plancherel identity** on a nondegenerate finite bilinear module:
$\sum_{z \in A} (\mathcal{F}_A \varphi)(z)\,\overline{(\mathcal{F}_A \psi)(z)} =
|A| \sum_{y \in A} \varphi(y)\,\overline{\psi(y)}$. -/
theorem IsNondegenerate.finsum_weilFourier_mul_conj {A : TauCeti.FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) (φ ψ : A → ℂ) :
    (∑ᶠ z : A, weilFourier A φ z * conj (weilFourier A ψ z)) =
      (Nat.card A : ℂ) * ∑ᶠ y : A, φ y * conj (ψ y) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A; rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [weilFourier_apply_eq_sum A, map_sum, map_mul, ← expCircle_neg, ← A.pairing_neg_right,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ y' : A,
      (∑ z : A, (expCircle (A.pairing z y) * φ y) *
          (expCircle (A.pairing z (-y')) * conj (ψ y'))) =
        (if y - y' = 0 then (Nat.card A : ℂ) else 0) * (φ y * conj (ψ y')) := fun y' ↦ by
    have hpair : ∀ z : A,
        (expCircle (A.pairing z y) * φ y) * (expCircle (A.pairing z (-y')) * conj (ψ y')) =
          expCircle (A.pairing z (y - y')) * (φ y * conj (ψ y')) := fun z ↦ by
      have hexp : expCircle (A.pairing z y) * expCircle (A.pairing z (-y')) =
          expCircle (A.pairing z (y - y')) := by
        rw [← AddChar.map_add_eq_mul, ← A.pairing_add_right, sub_eq_add_neg]
      calc (expCircle (A.pairing z y) * φ y) * (expCircle (A.pairing z (-y')) * conj (ψ y'))
          = (expCircle (A.pairing z y) * expCircle (A.pairing z (-y'))) *
              (φ y * conj (ψ y')) := by ring
        _ = expCircle (A.pairing z (y - y')) * (φ y * conj (ψ y')) := by rw [hexp]
    simp_rw [hpair]
    rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
      IsNondegenerate.finsum_expCircle_pairing hA (y - y')]
  simp_rw [hinner]
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'; simp [sub_eq_zero, hy'.symm]
  · simp

/-- **Isometry equivariance** of `weilFourier`: for any isometry $f : A \xrightarrow{\sim} B$,
$\mathcal{F}_A(\varphi \circ f)(x) = (\mathcal{F}_B \varphi)(f(x))$. -/
theorem Isometry.weilFourier_comp {A : TauCeti.FiniteBilinearModule.{u}}
    {B : TauCeti.FiniteBilinearModule.{v}}
    (f : TauCeti.FiniteBilinearModule.Isometry A B) (φ : B → ℂ) (x : A) :
    weilFourier A (φ ∘ f) x = weilFourier B φ (f x) := by
  obtain ⟨_⟩ := nonempty_fintype A; obtain ⟨_⟩ := nonempty_fintype B
  rw [weilFourier_apply_eq_sum A, weilFourier_apply_eq_sum B]
  exact Fintype.sum_equiv f.toAddEquiv.toEquiv _ _ fun y ↦ by simp [Function.comp_apply]

/-! ## Higher-genus Levi contragredient intertwining and uniform coordinate codes -/

/-- Transpose adjointness of `PaperLib.Matrix.tupleAction` with respect to the coordinate-power
pairing: $\langle x \cdot M, y \rangle_\kappa = \langle x, y \cdot M^{\mathsf{T}} \rangle_\iota$. -/
theorem coordinatePower_pairing_tupleAction (A : TauCeti.FiniteBilinearModule.{u})
    {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ)
    (x : ι → A) (y : κ → A) :
    (A.coordinatePower κ).pairing (tupleAction x M) y =
      (A.coordinatePower ι).pairing x (tupleAction y Mᵀ) := by
  rw [A.coordinatePower_pairing, A.coordinatePower_pairing]
  have hlhs : ∀ j : κ, A.pairing (tupleAction x M j) (y j) =
      ∑ i : ι, M i j • A.pairing (x i) (y j) := fun j ↦ by
    rw [tupleAction_apply, ← A.toBilin_apply, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, A.toBilin_apply]
  have hrhs : ∀ i : ι, A.pairing (x i) (tupleAction y Mᵀ i) =
      ∑ j : κ, M i j • A.pairing (x i) (y j) := fun i ↦ by
    rw [tupleAction_apply, ← A.toBilin_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Matrix.transpose_apply, A.toBilin_apply]
  simp_rw [hlhs, hrhs]; exact Finset.sum_comm

private def tupleActionEquiv {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : GL ι ℤ) : (ι → A) ≃ (ι → A) where
  toFun x := tupleAction x g.val
  invFun x := tupleAction x g⁻¹.val
  left_inv x := by dsimp only; rw [tupleAction_mul, Units.mul_inv, tupleAction_one]
  right_inv x := by dsimp only; rw [tupleAction_mul, Units.inv_mul, tupleAction_one]

private theorem tupleActionEquiv_apply {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : GL ι ℤ) (x : ι → A) :
    tupleActionEquiv g x = tupleAction x g.val := by rfl

/-- **Levi–Weyl contragredient intertwining**: on the coordinate power $A^\iota$,
$\mathcal{F}_{A^\iota}(R_g \varphi) = R_{(g^{-1})^{\mathsf{T}}}(\mathcal{F}_{A^\iota} \varphi)$. -/
theorem weilFourier_coordPrecomp (A : TauCeti.FiniteBilinearModule.{u}) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (g : GL ι ℤ) (φ : (ι → A) → ℂ) :
    weilFourier (A.coordinatePower ι) (coordPrecomp A g φ) =
      coordPrecomp A (Matrix.GeneralLinearGroup.inverseTranspose g)
        (weilFourier (A.coordinatePower ι) φ) := by
  obtain ⟨_⟩ := nonempty_fintype A; funext x
  change weilFourier (A.coordinatePower ι) (coordPrecomp A g φ) x =
    weilFourier (A.coordinatePower ι) φ
      (tupleAction x (Matrix.GeneralLinearGroup.inverseTranspose g).val)
  rw [weilFourier_apply_eq_sum (A.coordinatePower ι),
    weilFourier_apply_eq_sum (A.coordinatePower ι),
    Matrix.GeneralLinearGroup.coe_inverseTranspose, ← (tupleActionEquiv g⁻¹).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tupleActionEquiv_apply, coordPrecomp_apply A, tupleAction_mul, Units.inv_mul,
    tupleAction_one,
    coordinatePower_pairing_tupleAction A (↑g⁻¹ : Matrix ι ι ℤ)ᵀ x y,
    Matrix.transpose_transpose]

/-- In $A^\iota$, the orthogonal complement of $H^\iota$ is $(H^\perp)^\iota$. -/
theorem orthogonalComplement_coordinatePower_pi_univ (A : TauCeti.FiniteBilinearModule.{u})
    {ι : Type v} [Fintype ι] (H : AddSubgroup A) :
    (A.coordinatePower ι).orthogonalComplement (AddSubgroup.pi Set.univ fun _ : ι ↦ H) =
      AddSubgroup.pi Set.univ fun _ : ι ↦ A.orthogonalComplement H := by
  classical
  ext x; rw [A.mem_orthogonalComplement_coordinatePower_iff, AddSubgroup.mem_pi]
  refine ⟨fun hx i _ ↦ ?_, fun hx y hy ↦ ?_⟩
  · rw [A.mem_orthogonalComplement_iff]; intro h hh
    have hmem : Pi.single i h ∈ AddSubgroup.pi Set.univ fun _ : ι ↦ H := by
      rw [AddSubgroup.mem_pi]; intro j _
      rcases eq_or_ne j i with rfl | hji
      · simpa using hh
      · simp [Pi.single_eq_of_ne hji, H.zero_mem]
    have hsum := hx (Pi.single i h) hmem
    rwa [← A.coordinatePower_pairing, A.coordinatePower_pairing_single_right] at hsum
  · rw [AddSubgroup.mem_pi] at hy
    exact Finset.sum_eq_zero fun i _ ↦
      (A.mem_orthogonalComplement_iff H (x i)).mp (hx i (Set.mem_univ i))
        (y i) (hy i (Set.mem_univ i))

/-- For nonempty $\iota$, $H^\iota \le A^\iota$ is Lagrangian iff $H \le A$ is Lagrangian. -/
theorem isLagrangian_coordinatePower_pi_univ_iff (A : TauCeti.FiniteBilinearModule.{u})
    {ι : Type v} [Fintype ι] [Nonempty ι] (H : AddSubgroup A) :
    (A.coordinatePower ι).IsLagrangian (AddSubgroup.pi Set.univ fun _ : ι ↦ H) ↔
      A.IsLagrangian H := by
  rw [(A.coordinatePower ι).isLagrangian_def, A.isLagrangian_def,
    orthogonalComplement_coordinatePower_pi_univ A]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h]⟩
  ext a
  simpa only [AddSubgroup.mem_pi, Set.mem_univ, forall_const] using
    AddSubgroup.ext_iff.mp h (fun _ ↦ a)

/-- Over an empty index type $\iota$, $H^\iota \le A^\iota$ is always Lagrangian. -/
theorem isLagrangian_coordinatePower_pi_univ_of_isEmpty
    (A : TauCeti.FiniteBilinearModule.{u}) {ι : Type v} [Fintype ι] [IsEmpty ι]
    (H : AddSubgroup A) :
    (A.coordinatePower ι).IsLagrangian (AddSubgroup.pi Set.univ fun _ : ι ↦ H) := by
  rw [(A.coordinatePower ι).isLagrangian_def, orthogonalComplement_coordinatePower_pi_univ A]
  ext x; simp [AddSubgroup.mem_pi]

/-- **Levi theta invariance**: for any subgroup $H \le A$ and $g \in \mathrm{GL}_\iota(\mathbb{Z})$,
$\Theta_{A^\iota, H^\iota}(R_g \varphi) = \Theta_{A^\iota, H^\iota}(\varphi)$. -/
theorem subgroupTheta_coordPrecomp (A : TauCeti.FiniteBilinearModule.{u}) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (H : AddSubgroup A) (g : GL ι ℤ) (φ : (ι → A) → ℂ) :
    subgroupTheta (A.coordinatePower ι) (AddSubgroup.pi Set.univ fun _ : ι ↦ H)
        (coordPrecomp A g φ) =
      subgroupTheta (A.coordinatePower ι) (AddSubgroup.pi Set.univ fun _ : ι ↦ H) φ := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A
  let e : (AddSubgroup.pi Set.univ fun _ : ι ↦ H) ≃
      (AddSubgroup.pi Set.univ fun _ : ι ↦ H) :=
    { toFun := fun x ↦ ⟨tupleAction x.1 g.val,
        PaperLib.AddSubgroup.tupleAction_mem_pi_univ H x.2 g.val⟩
      invFun := fun x ↦ ⟨tupleAction x.1 g⁻¹.val,
        PaperLib.AddSubgroup.tupleAction_mem_pi_univ H x.2 g⁻¹.val⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [tupleAction_mul, Units.mul_inv, tupleAction_one])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; rw [tupleAction_mul, Units.inv_mul, tupleAction_one]) }
  rw [subgroupTheta_apply_eq_sum (A.coordinatePower ι),
    subgroupTheta_apply_eq_sum (A.coordinatePower ι)]
  exact e.sum_comp (fun x : AddSubgroup.pi Set.univ (fun _ : ι ↦ H) ↦ φ x.1)

private theorem natCard_pi_univ {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]
    (H : AddSubgroup A) :
    Nat.card (AddSubgroup.pi Set.univ fun _ : ι ↦ H) = Nat.card H ^ Fintype.card ι := by
  let e : (AddSubgroup.pi Set.univ fun _ : ι ↦ H) ≃ (ι → H) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i : A), fun i _ ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_const, Finset.card_univ]

/-- **Higher-genus Weyl–Fourier theta eigenrelation**: if $H \le A$ is Lagrangian, then
$\Theta_{A^\iota, H^\iota}(\mathcal{F}_{A^\iota} \varphi) =
|H|^{|\iota|} \cdot \Theta_{A^\iota, H^\iota}(\varphi)$. -/
theorem subgroupTheta_coordinatePower_weilFourier_of_isLagrangian
    {A : TauCeti.FiniteBilinearModule.{u}} {ι : Type v} [Fintype ι] {H : AddSubgroup A}
    (hH : A.IsLagrangian H) (φ : (ι → A) → ℂ) :
    subgroupTheta (A.coordinatePower ι) (AddSubgroup.pi Set.univ fun _ : ι ↦ H)
        (weilFourier (A.coordinatePower ι) φ) =
      (Nat.card H ^ Fintype.card ι : ℂ) *
        subgroupTheta (A.coordinatePower ι) (AddSubgroup.pi Set.univ fun _ : ι ↦ H) φ := by
  have hHι : (A.coordinatePower ι).IsLagrangian (AddSubgroup.pi Set.univ fun _ : ι ↦ H) := by
    rw [(A.coordinatePower ι).isLagrangian_def, orthogonalComplement_coordinatePower_pi_univ A,
      ← (A.isLagrangian_def H).mp hH]
  rw [subgroupTheta_weilFourier_of_isLagrangian hHι φ, natCard_pi_univ, Nat.cast_pow]

end PaperLib.FiniteBilinearModule

namespace PaperLib.FiniteQuadraticModule

open TauCeti PaperLib.Matrix PaperLib.FiniteBilinearModule

/-! ## Quadratic matrix trace and Siegel unipotent Weil operators -/

section QuadMatrixTrace

variable (A : TauCeti.FiniteQuadraticModule.{u}) {m : ℕ}

/-- The quadratic matrix trace
$\mathrm{qtr}_{A, m}(B, x) = \sum_{i = 0}^{m - 1} B_{i, i}\,q(x_i) +
\sum_{0 \le i < j < m} B_{i, j}\,\langle x_i, x_j \rangle \in \mathbb{Q}/\mathbb{Z}$. -/
def quadMatrixTrace (B : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → A) : AddCircle (1 : ℚ) :=
  (∑ i : Fin m, B i i • A.quadratic (x i)) +
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
      B i j • A.toFiniteBilinearModule.pairing (x i) (x j)

/-- Unfolding of `quadMatrixTrace`. -/
theorem quadMatrixTrace_def (B : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → A) :
    quadMatrixTrace A B x =
      (∑ i : Fin m, B i i • A.quadratic (x i)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          B i j • A.toFiniteBilinearModule.pairing (x i) (x j) := by rfl

/-- `quadMatrixTrace` vanishes when the matrix $B$ is zero. -/
@[simp] theorem quadMatrixTrace_zero_left (x : Fin m → A) :
    quadMatrixTrace A (0 : Matrix (Fin m) (Fin m) ℤ) x = 0 := by simp [quadMatrixTrace_def]

/-- `quadMatrixTrace` vanishes on the zero tuple $x = 0$. -/
@[simp] theorem quadMatrixTrace_zero_right (B : Matrix (Fin m) (Fin m) ℤ) :
    quadMatrixTrace A B (0 : Fin m → A) = 0 := by simp [quadMatrixTrace_def]

/-- Entrywise additivity of `quadMatrixTrace` in the matrix argument $B$. -/
theorem quadMatrixTrace_add_left (B₁ B₂ : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → A) :
    quadMatrixTrace A (B₁ + B₂) x = quadMatrixTrace A B₁ x + quadMatrixTrace A B₂ x := by
  simp only [quadMatrixTrace_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib]; abel

/-- The $\mathbb{C}$-linear Siegel unipotent Weil operator
$U_{A, m}(B) : \mathbb{C}^{A^m} \to \mathbb{C}^{A^m}$ multiplying $\varphi(x)$ by
$e(\mathrm{qtr}_{A, m}(B, x))$. -/
noncomputable def siegelUnipotentOp (B : Matrix (Fin m) (Fin m) ℤ) :
    ((Fin m → A) → ℂ) →ₗ[ℂ] ((Fin m → A) → ℂ) where
  toFun φ x := expCircle (quadMatrixTrace A B x) * φ x
  map_add' _ _ := by funext x; simp [mul_add]
  map_smul' _ _ := by funext x; simp [mul_left_comm]

/-- Function-level unfolding of `siegelUnipotentOp`. -/
theorem siegelUnipotentOp_def (B : Matrix (Fin m) (Fin m) ℤ) (φ : (Fin m → A) → ℂ) :
    siegelUnipotentOp A B φ = fun x ↦ expCircle (quadMatrixTrace A B x) * φ x := by rfl

/-- Pointwise evaluation of `siegelUnipotentOp`. -/
@[simp, grind =] theorem siegelUnipotentOp_apply (B : Matrix (Fin m) (Fin m) ℤ)
    (φ : (Fin m → A) → ℂ) (x : Fin m → A) :
    siegelUnipotentOp A B φ x = expCircle (quadMatrixTrace A B x) * φ x := by rfl

/-- The Siegel unipotent Weil operator at $B = 0$ is the identity operator. -/
@[simp] theorem siegelUnipotentOp_zero :
    siegelUnipotentOp A (0 : Matrix (Fin m) (Fin m) ℤ) = LinearMap.id := by ext φ x; simp

/-- Unipotent group law $U_{A, m}(B_1 + B_2) = U_{A, m}(B_1) \circ U_{A, m}(B_2)$. -/
theorem siegelUnipotentOp_add (B₁ B₂ : Matrix (Fin m) (Fin m) ℤ) :
    siegelUnipotentOp A (B₁ + B₂) = siegelUnipotentOp A B₁ ∘ₗ siegelUnipotentOp A B₂ := by
  ext φ x; simp [quadMatrixTrace_add_left A, AddChar.map_add_eq_mul, mul_assoc]

end QuadMatrixTrace

private theorem sum_diag_add_upper_add_lower {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin m → Fin m → M) :
    (∑ i : Fin m, F i i) + (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F j i) =
      ∑ i : Fin m, ∑ j : Fin m, F i j := by
  have hdiag : (∑ i : Fin m, F i i) = ∑ i : Fin m, ∑ j : Fin m, if i = j then F i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_ite_eq]; simp
  have hupper : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then F i j else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  have hlower : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F j i) =
      ∑ i : Fin m, ∑ j : Fin m, if j < i then F i j else 0 :=
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_filter (j < ·) (fun i ↦ F i j)).trans
      Finset.sum_comm
  rw [hdiag, hupper, hlower, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, ne_of_lt hij, lt_asymm hij]
  · simp
  · simp [hji, ne_of_gt hji, lt_asymm hji]

/-- **Polarization identity** for `quadMatrixTrace` of a symmetric matrix $B^{\mathsf{T}} = B$:
$\mathrm{qtr}_{A, m}(B, x + y) = \mathrm{qtr}_{A, m}(B, x) + \mathrm{qtr}_{A, m}(B, y) +
\langle x \cdot B, y \rangle_m$. -/
theorem quadMatrixTrace_add_right (A : TauCeti.FiniteQuadraticModule.{u}) {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSymm) (x y : Fin m → A) :
    quadMatrixTrace A B (x + y) = quadMatrixTrace A B x + quadMatrixTrace A B y +
        (A.toFiniteBilinearModule.coordinatePower (Fin m)).pairing
          (tupleAction x B) y := by
  have hq : ∀ i : Fin m, B i i • A.quadratic ((x + y) i) =
      B i i • A.quadratic (x i) + B i i • A.quadratic (y i) +
        B i i • A.toFiniteBilinearModule.pairing (x i) (y i) := fun i ↦ by
    rw [Pi.add_apply, QuadraticMap.map_add A.quadratic (x i) (y i), A.polar_eq_pairing,
      smul_add, smul_add]
  have hterm : ∀ i j : Fin m,
      B i j • A.toFiniteBilinearModule.pairing ((x + y) i) ((x + y) j) =
        (B i j • A.toFiniteBilinearModule.pairing (x i) (x j) +
            B i j • A.toFiniteBilinearModule.pairing (y i) (y j)) +
          B i j • A.toFiniteBilinearModule.pairing (x i) (y j) +
          B j i • A.toFiniteBilinearModule.pairing (x j) (y i) := fun i j ↦ by
    rw [Pi.add_apply, Pi.add_apply, A.toFiniteBilinearModule.pairing_add_left,
      A.toFiniteBilinearModule.pairing_add_right, A.toFiniteBilinearModule.pairing_add_right,
      A.toFiniteBilinearModule.pairing_comm (y i) (x j), hB.apply j i]
    simp only [smul_add]; abel
  have hcross : (∑ i : Fin m, B i i • A.toFiniteBilinearModule.pairing (x i) (y i)) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            B i j • A.toFiniteBilinearModule.pairing (x i) (y j)) +
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            B j i • A.toFiniteBilinearModule.pairing (x j) (y i)) =
      (A.toFiniteBilinearModule.coordinatePower (Fin m)).pairing
        (tupleAction x B) y := by
    rw [sum_diag_add_upper_add_lower
      (fun i j ↦ B i j • A.toFiniteBilinearModule.pairing (x i) (y j)),
      Finset.sum_comm, A.toFiniteBilinearModule.coordinatePower_pairing]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tupleAction_apply, ← A.toFiniteBilinearModule.toBilin_apply,
      map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, A.toFiniteBilinearModule.toBilin_apply]
  rw [quadMatrixTrace_def A, quadMatrixTrace_def A, quadMatrixTrace_def A]
  simp_rw [hq, hterm, Finset.sum_add_distrib]; rw [← hcross]; abel

private theorem quadMatrixTrace_tupleAction_single (A : TauCeti.FiniteQuadraticModule.{u}) {k m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSymm) (g : Matrix (Fin k) (Fin m) ℤ)
    (p : Fin k) (a : A) :
    quadMatrixTrace A B (tupleAction (Pi.single p a) g) =
      quadMatrixTrace A (g * B * gᵀ) (Pi.single p a) := by
  have hlhs : quadMatrixTrace A B (tupleAction (Pi.single p a) g) =
      ((g * B * gᵀ) p p) • A.quadratic a := by
    rw [quadMatrixTrace_def A]
    have hdiag : ∀ i : Fin m,
        B i i • A.quadratic (tupleAction (Pi.single p a) g i) =
          (g p i * B i i * g p i) • A.quadratic a := fun i ↦ by
      rw [single_tupleAction, QuadraticMap.map_smul, smul_smul]
      exact congrArg (· • A.quadratic a) (by ring)
    have hupper : ∀ i j : Fin m,
        B i j • A.toFiniteBilinearModule.pairing
            (tupleAction (Pi.single p a) g i)
            (tupleAction (Pi.single p a) g j) =
          (g p i * B i j * g p j) • A.quadratic a +
            (g p j * B j i * g p i) • A.quadratic a := fun i j ↦ by
      have hp : A.toFiniteBilinearModule.pairing (g p i • a) (g p j • a) =
          (g p i * g p j) • A.toFiniteBilinearModule.pairing a a := by
        rw [A.toFiniteBilinearModule.pairing_comm (g p i • a) (g p j • a), map_zsmul,
          A.toFiniteBilinearModule.pairing_comm (g p j • a) a, map_zsmul, smul_smul]
      rw [single_tupleAction, single_tupleAction,
        hp, ← A.polar_eq_pairing, QuadraticMap.polar_self, ← ofNat_zsmul, smul_smul, smul_smul,
        hB.apply j i, ← add_smul]
      exact congrArg (· • A.quadratic a) (by ring)
    simp_rw [hdiag, hupper, Finset.sum_add_distrib]
    rw [← add_assoc, sum_diag_add_upper_add_lower
      (fun i j ↦ (g p i * B i j * g p j) • A.quadratic a)]
    simp_rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hrhs : quadMatrixTrace A (g * B * gᵀ) (Pi.single p a) =
      ((g * B * gᵀ) p p) • A.quadratic a := by
    rw [quadMatrixTrace_def A]
    have hdiag : (∑ q : Fin k, (g * B * gᵀ) q q • A.quadratic ((Pi.single p a : Fin k → A) q)) =
        ((g * B * gᵀ) p p) • A.quadratic a := by
      rw [Finset.sum_eq_single p]
      · rw [Pi.single_eq_same]
      · intro q _ hqp; rw [Pi.single_eq_of_ne hqp, map_zero, smul_zero]
      · simp
    have hupper : (∑ q : Fin k, ∑ r ∈ Finset.univ.filter (q < ·),
        (g * B * gᵀ) q r • A.toFiniteBilinearModule.pairing
          ((Pi.single p a : Fin k → A) q) ((Pi.single p a : Fin k → A) r)) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r hr ↦ by
        have hqr : q ≠ r := ne_of_lt (Finset.mem_filter.mp hr).2
        rcases eq_or_ne q p with rfl | hqp
        · rw [Pi.single_eq_of_ne hqr.symm, A.toFiniteBilinearModule.pairing_zero_right, smul_zero]
        · rw [Pi.single_eq_of_ne hqp, A.toFiniteBilinearModule.pairing_zero_left, smul_zero]
    rw [hdiag, hupper, add_zero]
  exact hlhs.trans hrhs.symm

/-- **Congruence law** for `quadMatrixTrace` of a symmetric matrix $B^{\mathsf{T}} = B$:
for every $g \in \mathrm{M}_{k \times m}(\mathbb{Z})$ and $z \in A^k$,
$\mathrm{qtr}_{A, m}(B, z \cdot g) = \mathrm{qtr}_{A, k}(g B g^{\mathsf{T}}, z)$. -/
theorem quadMatrixTrace_tupleAction (A : TauCeti.FiniteQuadraticModule.{u}) {k m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSymm) (g : Matrix (Fin k) (Fin m) ℤ)
    (z : Fin k → A) :
    quadMatrixTrace A B (tupleAction z g) =
      quadMatrixTrace A (g * B * gᵀ) z := by
  have hC : (g * B * gᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hB.eq, Matrix.mul_assoc]
  suffices ∀ s : Finset (Fin k),
      quadMatrixTrace A B
          (tupleAction (∑ p ∈ s, Pi.single p (z p)) g) =
        quadMatrixTrace A (g * B * gᵀ) (∑ p ∈ s, Pi.single p (z p)) by
    have hz : (∑ p : Fin k, Pi.single p (z p)) = z := by ext q; simp
    simpa only [hz] using this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, add_tupleAction,
      quadMatrixTrace_add_right A hB, quadMatrixTrace_add_right A hC,
      quadMatrixTrace_tupleAction_single A hB g p (z p), ih]
    congr 1
    have hpair := coordinatePower_pairing_tupleAction
      A.toFiniteBilinearModule gᵀ
      (tupleAction (tupleAction
        (Pi.single p (z p)) g) B) (∑ q ∈ s, Pi.single q (z q))
    rw [Matrix.transpose_transpose] at hpair
    rw [← hpair, tupleAction_mul,
      tupleAction_mul, Matrix.mul_assoc]

/-- **Levi–unipotent intertwining**: for a symmetric matrix $B^{\mathsf{T}} = B$ and
$g \in \mathrm{GL}_m(\mathbb{Z})$,
$R_g \circ U_{A, m}(B) = U_{A, m}(g B g^{\mathsf{T}}) \circ R_g$. -/
theorem coordPrecomp_comp_siegelUnipotentOp (A : TauCeti.FiniteQuadraticModule.{u}) {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsSymm) (g : GL (Fin m) ℤ) :
    coordPrecomp A.toFiniteBilinearModule g ∘ₗ siegelUnipotentOp A B =
      siegelUnipotentOp A (g.val * B * g.valᵀ) ∘ₗ
        coordPrecomp A.toFiniteBilinearModule g := by
  ext φ x; simp [quadMatrixTrace_tupleAction A hB g.val x]

/-! ## Simultaneous Siegel modular invariance of higher theta functionals -/

/-- If $H \le A$ is quadratically isotropic, `quadMatrixTrace B x` vanishes on $H^m$. -/
theorem quadMatrixTrace_eq_zero_of_isIsotropic {A : TauCeti.FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : A.IsIsotropic H) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    {x : Fin m → A} (hx : x ∈ AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) :
    quadMatrixTrace A B x = 0 := by
  rw [AddSubgroup.mem_pi] at hx
  have hq := A.isIsotropic_def.mp hH
  have hbi := A.toFiniteBilinearModule.isIsotropic_def.mp hH.toFiniteBilinearModule
  rw [quadMatrixTrace_def A]
  have hdiag : (∑ i : Fin m, B i i • A.quadratic (x i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hq (x i) (hx i (Set.mem_univ i)), smul_zero]
  have hupper : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
      B i j • A.toFiniteBilinearModule.pairing (x i) (x j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hbi (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j)), smul_zero]
  rw [hdiag, hupper, add_zero]

/-- **Siegel unipotent theta invariance** under quadratic isotropy of $H \le A$. -/
theorem subgroupTheta_siegelUnipotentOp_of_isIsotropic {A : TauCeti.FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : A.IsIsotropic H) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (φ : (Fin m → A) → ℂ) :
    subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) (siegelUnipotentOp A B φ) =
      subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ := by
  classical
  obtain ⟨_⟩ := nonempty_fintype A; rw [subgroupTheta_apply_eq_sum,
    subgroupTheta_apply_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [siegelUnipotentOp_apply A, quadMatrixTrace_eq_zero_of_isIsotropic hH B x.2,
    AddChar.map_zero_eq_one, one_mul]

/-- **Siegel unipotent theta invariance** for a quadratic Lagrangian $H \le A$:
$\Theta_{A^m, H^m}(U_{A, m}(B)\varphi) = \Theta_{A^m, H^m}(\varphi)$. -/
theorem subgroupTheta_siegelUnipotentOp_of_isLagrangian {A : TauCeti.FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : A.IsLagrangian H) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (φ : (Fin m → A) → ℂ) :
    subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) (siegelUnipotentOp A B φ) =
      subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ :=
  subgroupTheta_siegelUnipotentOp_of_isIsotropic hH.isIsotropic B φ

/-- **Levi theta invariance** on the genus-$m$ quadratic coordinate power $A^m$. -/
theorem subgroupTheta_coordPrecomp_coordinatePower (A : TauCeti.FiniteQuadraticModule.{u})
    (H : AddSubgroup A) {m : ℕ} (g : GL (Fin m) ℤ) (φ : (Fin m → A) → ℂ) :
    subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H)
        (coordPrecomp A.toFiniteBilinearModule g φ) =
      subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ :=
  subgroupTheta_coordPrecomp A.toFiniteBilinearModule H g φ

/-- **Weyl–Fourier theta eigenrelation** on $A^m$ for a quadratic Lagrangian $H \le A$:
$\Theta_{A^m, H^m}(\mathcal{F}_{A^m} \varphi) = |H|^m \cdot \Theta_{A^m, H^m}(\varphi)$. -/
theorem subgroupTheta_weilFourier_coordinatePower_of_isLagrangian
    {A : TauCeti.FiniteQuadraticModule.{u}} {H : AddSubgroup A} (hH : A.IsLagrangian H) {m : ℕ}
    (φ : (Fin m → A) → ℂ) :
    subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H)
        (weilFourier (A.coordinatePower (Fin m)).toFiniteBilinearModule φ) =
      (Nat.card H ^ m : ℂ) *
        subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
          (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ := by
  simpa only [TauCeti.FiniteQuadraticModule.coordinatePower_toFiniteBilinearModule,
    Fintype.card_fin] using
    subgroupTheta_coordinatePower_weilFourier_of_isLagrangian
      (ι := Fin m) hH.toFiniteBilinearModule φ

/-- **Simultaneous higher-genus Siegel modular theta invariance**: for any quadratic Lagrangian
$H \le A$, $\Theta_{A^m, H^m}$ satisfies the unipotent, Levi, and Weyl transformation laws. -/
theorem subgroupTheta_siegel_of_isLagrangian {A : TauCeti.FiniteQuadraticModule.{u}}
    {H : AddSubgroup A} (hH : A.IsLagrangian H) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (g : GL (Fin m) ℤ) (φ : (Fin m → A) → ℂ) :
    (subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) (siegelUnipotentOp A B φ) =
      subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ) ∧
    (subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H)
        (coordPrecomp A.toFiniteBilinearModule g φ) =
      subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ) ∧
    (subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H)
        (weilFourier (A.coordinatePower (Fin m)).toFiniteBilinearModule φ) =
      (Nat.card H ^ m : ℂ) *
        subgroupTheta (A.coordinatePower (Fin m)).toFiniteBilinearModule
          (AddSubgroup.pi Set.univ fun _ : Fin m ↦ H) φ) :=
  ⟨subgroupTheta_siegelUnipotentOp_of_isLagrangian hH B φ,
    subgroupTheta_coordPrecomp_coordinatePower A H g φ,
    subgroupTheta_weilFourier_coordinatePower_of_isLagrangian hH φ⟩

/-! ## Domain-authentic witnesses on the hyperbolic Klein-four quadratic module -/

private theorem half_addCircle_ne_zero : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := fun h ↦ by
  have hexp := congrArg expCircle h
  rw [expCircle_one_div_two, AddChar.map_zero_eq_one] at hexp; norm_num at hexp

/-- The hyperbolic Klein-four finite quadratic module on $(\mathbb{Z}/2\mathbb{Z})^2$, with
$q(1, 0) = 0$, $q(0, 1) = 0$, $q(1, 1) = \tfrac{1}{2} \bmod \mathbb{Z}$, and polar pairing
$\langle (1, 0), (0, 1) \rangle = \tfrac{1}{2} \bmod \mathbb{Z}$. -/
@[expose] noncomputable def hyperbolicKleinFour : TauCeti.FiniteQuadraticModule :=
  TauCeti.FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) (by simp) (by simp)
    (by rw [two_zsmul, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]; exact ⟨1, by norm_num⟩)

/-- The hyperbolic Klein-four quadratic module is nontrivial. -/
scoped instance instNontrivialHyperbolicKleinFour : Nontrivial hyperbolicKleinFour :=
  inferInstanceAs (Nontrivial (ZMod 2 × ZMod 2))

/-- Evaluation of the hyperbolic Klein-four quadratic form at `(1, 0)` is `0`. -/
@[simp] theorem hyperbolicKleinFour_quadratic_one_zero :
    hyperbolicKleinFour.quadratic (1, 0) = 0 := by
  change (TauCeti.FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    _ _ _).quadratic (1, 0) = 0; simp

/-- Evaluation of the hyperbolic Klein-four quadratic form at `(0, 1)` is `0`. -/
@[simp] theorem hyperbolicKleinFour_quadratic_zero_one :
    hyperbolicKleinFour.quadratic (0, 1) = 0 := by
  change (TauCeti.FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    _ _ _).quadratic (0, 1) = 0; simp

/-- Evaluation of the hyperbolic Klein-four quadratic form at `(1, 1)` is `1 / 2 mod ℤ`. -/
@[simp] theorem hyperbolicKleinFour_quadratic_one_one :
    hyperbolicKleinFour.quadratic (1, 1) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  change (TauCeti.FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    _ _ _).quadratic (1, 1) = _; simp

/-- Polar pairing of `(1, 0)` and `(0, 1)` in `hyperbolicKleinFour` is `1 / 2 mod ℤ`. -/
@[simp] theorem hyperbolicKleinFour_pairing_one_zero_zero_one :
    hyperbolicKleinFour.toFiniteBilinearModule.pairing (1, 0) (0, 1) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  change (TauCeti.FiniteQuadraticModule.kleinFour 0 0 ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
    _ _ _).toFiniteBilinearModule.pairing (1, 0) (0, 1) = _; simp

/-- The first-coordinate subgroup $(\mathbb{Z}/2\mathbb{Z}) \times \{0\}$ inside
`hyperbolicKleinFour`. -/
def hyperbolicKleinFourLagrangian : AddSubgroup hyperbolicKleinFour :=
  (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2))

/-- Unfolding of `hyperbolicKleinFourLagrangian`. -/
theorem hyperbolicKleinFourLagrangian_def :
    hyperbolicKleinFourLagrangian =
      (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2)) := by rfl

/-- Membership in `hyperbolicKleinFourLagrangian` is equivalent to vanishing of the second
coordinate. -/
@[simp, grind =] theorem mem_hyperbolicKleinFourLagrangian_iff (x : hyperbolicKleinFour) :
    x ∈ hyperbolicKleinFourLagrangian ↔ x.2 = 0 :=
  (AddSubgroup.mem_prod (H := (⊤ : AddSubgroup (ZMod 2)))
    (K := (⊥ : AddSubgroup (ZMod 2))) (p := x)).trans
    (and_iff_right (AddSubgroup.mem_top x.1))

/-- `hyperbolicKleinFour` has cardinality $4$. -/
theorem natCard_hyperbolicKleinFour : Nat.card hyperbolicKleinFour = 4 := by
  change Nat.card (ZMod 2 × ZMod 2) = 4; simp

/-- `hyperbolicKleinFourLagrangian` has cardinality $2$. -/
theorem natCard_hyperbolicKleinFourLagrangian : Nat.card hyperbolicKleinFourLagrangian = 2 := by
  let e : hyperbolicKleinFourLagrangian ≃ ZMod 2 :=
    { toFun := fun x ↦ x.1.1
      invFun := fun a ↦ ⟨((a, 0) : hyperbolicKleinFour),
        (mem_hyperbolicKleinFourLagrangian_iff ((a, 0) : hyperbolicKleinFour)).mpr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with ⟨a, b⟩
        have hb : b = 0 :=
          (mem_hyperbolicKleinFourLagrangian_iff ((a, b) : hyperbolicKleinFour)).mp hx
        subst hb; rfl
      right_inv := fun _ ↦ rfl }; rw [Nat.card_congr e, Nat.card_zmod]

/-- The hyperbolic Klein-four quadratic module is nondegenerate. -/
theorem isNondegenerate_hyperbolicKleinFour : hyperbolicKleinFour.IsNondegenerate := by
  refine (TauCeti.FiniteBilinearModule.isNondegenerate_iff_injective _).mpr
    ((injective_iff_map_eq_zero _).mpr ?_)
  intro x hcd
  let e10 : hyperbolicKleinFour := (1, 0)
  let e01 : hyperbolicKleinFour := (0, 1)
  have h10 : hyperbolicKleinFour.toFiniteBilinearModule.pairing x e10 = 0 :=
    DFunLike.congr_fun hcd e10
  have h01 : hyperbolicKleinFour.toFiniteBilinearModule.pairing x e01 = 0 :=
    DFunLike.congr_fun hcd e01
  have hself01 : hyperbolicKleinFour.toFiniteBilinearModule.pairing e01 e01 = 0 := by
    rw [← hyperbolicKleinFour.polar_eq_pairing, QuadraticMap.polar_self,
      show hyperbolicKleinFour.quadratic e01 = 0 from hyperbolicKleinFour_quadratic_zero_one,
      smul_zero]
  rcases x with ⟨c, d⟩
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) d with rfl | rfl
  · rfl
  · change hyperbolicKleinFour.toFiniteBilinearModule.pairing e01 e10 = 0 at h10
    rw [hyperbolicKleinFour.toFiniteBilinearModule.pairing_comm] at h10
    exact absurd (h10.symm.trans hyperbolicKleinFour_pairing_one_zero_zero_one)
      half_addCircle_ne_zero.symm
  · change hyperbolicKleinFour.toFiniteBilinearModule.pairing e10 e01 = 0 at h01
    exact absurd (h01.symm.trans hyperbolicKleinFour_pairing_one_zero_zero_one)
      half_addCircle_ne_zero.symm
  · have hsum : ((1, 1) : hyperbolicKleinFour) = e10 + e01 := by
      change ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1); decide
    change hyperbolicKleinFour.toFiniteBilinearModule.pairing ((1, 1) : hyperbolicKleinFour) e01 =
      0 at h01
    rw [hsum, hyperbolicKleinFour.toFiniteBilinearModule.pairing_add_left,
      hself01, add_zero] at h01
    exact absurd (h01.symm.trans hyperbolicKleinFour_pairing_one_zero_zero_one)
      half_addCircle_ne_zero.symm

/-- $(\mathbb{Z}/2\mathbb{Z}) \times \{0\}$ is quadratically isotropic in `hyperbolicKleinFour`. -/
theorem isIsotropic_hyperbolicKleinFourLagrangian :
    hyperbolicKleinFour.IsIsotropic hyperbolicKleinFourLagrangian := by
  rw [hyperbolicKleinFour.isIsotropic_def]; intro x hx
  have hd : x.2 = 0 := (mem_hyperbolicKleinFourLagrangian_iff x).mp hx
  rcases x with ⟨c, d⟩; dsimp only at hd; subst hd
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
  · exact map_zero hyperbolicKleinFour.quadratic
  · exact hyperbolicKleinFour_quadratic_one_zero

/-- $(\mathbb{Z}/2\mathbb{Z}) \times \{0\}$ is a quadratic Lagrangian in `hyperbolicKleinFour`. -/
theorem isLagrangian_hyperbolicKleinFourLagrangian :
    hyperbolicKleinFour.IsLagrangian hyperbolicKleinFourLagrangian :=
  TauCeti.FiniteQuadraticModule.IsIsotropic.isLagrangian_of_card_sq_eq hyperbolicKleinFour
    isIsotropic_hyperbolicKleinFourLagrangian isNondegenerate_hyperbolicKleinFour
    (by rw [natCard_hyperbolicKleinFourLagrangian, natCard_hyperbolicKleinFour]; norm_num)

/-- Genus-$m$ Siegel unipotent theta invariance on `hyperbolicKleinFour`. -/
theorem subgroupTheta_siegelUnipotentOp_hyperbolicKleinFour {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (φ : (Fin m → hyperbolicKleinFour) → ℂ) :
    subgroupTheta
        (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian)
        (siegelUnipotentOp hyperbolicKleinFour B φ) =
      subgroupTheta
        (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian) φ :=
  subgroupTheta_siegelUnipotentOp_of_isLagrangian isLagrangian_hyperbolicKleinFourLagrangian B φ

/-- Genus-$m$ Levi theta invariance on `hyperbolicKleinFour`. -/
theorem subgroupTheta_coordPrecomp_hyperbolicKleinFour {m : ℕ}
    (g : GL (Fin m) ℤ) (φ : (Fin m → hyperbolicKleinFour) → ℂ) :
    subgroupTheta
        (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian)
        (coordPrecomp hyperbolicKleinFour.toFiniteBilinearModule g φ) =
      subgroupTheta
        (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian) φ :=
  subgroupTheta_coordPrecomp_coordinatePower hyperbolicKleinFour
    hyperbolicKleinFourLagrangian g φ

/-- Genus-$m$ Weyl–Fourier theta transformation law on `hyperbolicKleinFour` (eigenvalue $2^m$). -/
theorem subgroupTheta_weilFourier_hyperbolicKleinFour {m : ℕ}
    (φ : (Fin m → hyperbolicKleinFour) → ℂ) :
    subgroupTheta
        (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
        (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian)
        (weilFourier
          (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule φ) =
      (2 ^ m : ℂ) *
        subgroupTheta
          (hyperbolicKleinFour.coordinatePower (Fin m)).toFiniteBilinearModule
          (AddSubgroup.pi Set.univ fun _ : Fin m ↦ hyperbolicKleinFourLagrangian) φ := by
  simpa only [natCard_hyperbolicKleinFourLagrangian, Nat.cast_ofNat] using
    subgroupTheta_weilFourier_coordinatePower_of_isLagrangian
      isLagrangian_hyperbolicKleinFourLagrangian φ

/-- The trivial subgroup $\bot \le \text{`hyperbolicKleinFour`}$ is quadratically isotropic. -/
theorem isIsotropic_bot_hyperbolicKleinFour : hyperbolicKleinFour.IsIsotropic ⊥ :=
  hyperbolicKleinFour.isIsotropic_bot

private theorem natCard_bot_hyperbolicKleinFour :
    Nat.card (⊥ : AddSubgroup hyperbolicKleinFour) = 1 :=
  Nat.card_of_subsingleton ⟨0, (⊥ : AddSubgroup hyperbolicKleinFour).zero_mem⟩

/-- The trivial subgroup $\bot$ is not bilinearly Lagrangian in `hyperbolicKleinFour`. -/
theorem not_bilinear_isLagrangian_bot_hyperbolicKleinFour :
    ¬ hyperbolicKleinFour.toFiniteBilinearModule.IsLagrangian ⊥ := fun h ↦ by
  have hsq := TauCeti.FiniteBilinearModule.IsLagrangian.card_sq
    hyperbolicKleinFour.toFiniteBilinearModule h isNondegenerate_hyperbolicKleinFour
  rw [natCard_bot_hyperbolicKleinFour, natCard_hyperbolicKleinFour] at hsq; norm_num at hsq

/-- The trivial subgroup $\bot$ is not a quadratic Lagrangian in `hyperbolicKleinFour`. -/
theorem not_isLagrangian_bot_hyperbolicKleinFour :
    ¬ hyperbolicKleinFour.IsLagrangian ⊥ := fun h ↦
  not_bilinear_isLagrangian_bot_hyperbolicKleinFour h.toFiniteBilinearModule

/-- Evaluating $\Theta_{A, \bot}(\mathcal{F}_A 1)$ on `hyperbolicKleinFour` gives $4$. -/
theorem subgroupTheta_bot_weilFourier_const_one :
    subgroupTheta hyperbolicKleinFour.toFiniteBilinearModule ⊥
        (weilFourier hyperbolicKleinFour.toFiniteBilinearModule (fun _ ↦ 1)) = 4 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype hyperbolicKleinFour
  have hcard : Fintype.card hyperbolicKleinFour.carrier = 4 :=
    Nat.card_eq_fintype_card.symm.trans natCard_hyperbolicKleinFour
  rw [subgroupTheta_weilFourier hyperbolicKleinFour.toFiniteBilinearModule ⊥ (fun _ ↦ 1),
    hyperbolicKleinFour.toFiniteBilinearModule.orthogonalComplement_bot,
    natCard_bot_hyperbolicKleinFour, Nat.cast_one, one_mul,
    subgroupTheta_apply_eq_sum hyperbolicKleinFour.toFiniteBilinearModule]
  simp [hcard]

/-- Non-Lagrangian obstruction on `hyperbolicKleinFour`: for $H_0 = \bot$ and $\varphi = 1$,
$\Theta_{A, H_0}(\mathcal{F}_A 1) = 4 \neq 1 = |H_0| \cdot \Theta_{A, H_0}(1)$. -/
theorem subgroupTheta_bot_weilFourier_const_one_ne :
    subgroupTheta hyperbolicKleinFour.toFiniteBilinearModule ⊥
        (weilFourier hyperbolicKleinFour.toFiniteBilinearModule (fun _ ↦ 1)) ≠
      (Nat.card (⊥ : AddSubgroup hyperbolicKleinFour) : ℂ) *
        subgroupTheta hyperbolicKleinFour.toFiniteBilinearModule ⊥ (fun _ ↦ 1) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype hyperbolicKleinFour
  have hrhs : (Nat.card (⊥ : AddSubgroup hyperbolicKleinFour) : ℂ) *
      subgroupTheta hyperbolicKleinFour.toFiniteBilinearModule ⊥ (fun _ ↦ 1) = 1 := by
    rw [natCard_bot_hyperbolicKleinFour, Nat.cast_one, one_mul,
      subgroupTheta_apply_eq_sum hyperbolicKleinFour.toFiniteBilinearModule]
    simp
  rw [subgroupTheta_bot_weilFourier_const_one, hrhs]; norm_num

private theorem exists_isLagrangian_weil_theta_eigen :
    ∃ (A : TauCeti.FiniteQuadraticModule.{0}) (H : AddSubgroup A),
      Nontrivial A ∧ A.IsNondegenerate ∧ A.IsLagrangian H ∧
        ∀ φ : A → ℂ,
          subgroupTheta A.toFiniteBilinearModule H
              (weilFourier A.toFiniteBilinearModule φ) =
            (Nat.card H : ℂ) * subgroupTheta A.toFiniteBilinearModule H φ :=
  ⟨hyperbolicKleinFour, hyperbolicKleinFourLagrangian, inferInstance,
    isNondegenerate_hyperbolicKleinFour, isLagrangian_hyperbolicKleinFourLagrangian,
    fun φ ↦ subgroupTheta_weilFourier_of_isLagrangian
      isLagrangian_hyperbolicKleinFourLagrangian.toFiniteBilinearModule φ⟩

private theorem exists_not_weil_theta_eigen :
    ∃ (A : TauCeti.FiniteQuadraticModule.{0}) (H : AddSubgroup A) (φ : A → ℂ),
      Nontrivial A ∧ A.IsNondegenerate ∧ A.IsIsotropic H ∧ ¬ A.IsLagrangian H ∧
        subgroupTheta A.toFiniteBilinearModule H
            (weilFourier A.toFiniteBilinearModule φ) ≠
          (Nat.card H : ℂ) * subgroupTheta A.toFiniteBilinearModule H φ :=
  ⟨hyperbolicKleinFour, ⊥, fun _ ↦ 1, inferInstance, isNondegenerate_hyperbolicKleinFour,
    isIsotropic_bot_hyperbolicKleinFour, not_isLagrangian_bot_hyperbolicKleinFour,
    subgroupTheta_bot_weilFourier_const_one_ne⟩

end PaperLib.FiniteQuadraticModule
